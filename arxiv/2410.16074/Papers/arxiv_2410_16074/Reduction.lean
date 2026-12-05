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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Papers.arxiv_2410_16074.Auxiliary

/-!
# Reduction of the Equality Problem and First-Order Necessary Conditions

Generator-inversion reduction of the local and global equality problems for $n$-variable
generalized Bajraktarević means (`arXiv:2410.16074v1`, Section 3, first half), diagonal
first-order necessary conditions, weight proportionality and local validity of the reduced
functional equation, fractional-linear sufficiency, and the first two-variable cross-multiplied
functional-differential equation.

## Main declarations

* `Papers.arxiv_2410_16074.locallyEqualOn_iff_reduced`,
  `Papers.arxiv_2410_16074.globallyEqualOn_iff_reduced`: equivalence of local and global
  equality of $A_{f,p}$ and $A_{g,q}$ on $I^n$ with local and global equality of $A_{\mathrm{id},P}$
  and $A_{h,Q}$ on $f(I)^n$, where $h = g \circ f^{-1}$, $P_i = p_i \circ f^{-1}$, and
  $Q_i = q_i \circ f^{-1}$.
* `Papers.arxiv_2410_16074.weight_div_weightSum_eq_of_locallyEqualOn`: diagonal partial
  differentiation yields $P_i / P_0 = Q_i / Q_0$ on $J$.
* `Papers.arxiv_2410_16074.exists_pos_ratio_and_locallyEqualOn_eq3`: continuity of $Q$,
  existence of a positive continuous proportionality factor $r : J \to \mathbb{R}_+$ with
  $Q = r P$, and local validity of the reduced $n$-variable equation on $J^n$.
* `Papers.arxiv_2410_16074.globallyEqualOn_eq3_of_affine_div`: global validity of the reduced
  $n$-variable equation when $r(u) = c u + d > 0$ and $h(u) = (a u + b) / (c u + d)$ on $J$.
* `Papers.arxiv_2410_16074.contDiffOn_one_and_pairCross_of_locallyEqualOn_eq3`: continuous
  differentiability of $r$ on $J$ and local validity of the cross-multiplied two-variable
  functional-differential equation on $J^2$.

## Source correspondence

* `\label{TRed}`: `locallyEqualOn_iff_reduced`, `globallyEqualOn_iff_reduced`.
* `\label{T1NC}`: `weight_div_weightSum_eq_of_locallyEqualOn`.
* `\label{C1NC}`: `exists_pos_ratio_and_locallyEqualOn_eq3`.
* `\label{TSC}`: `globallyEqualOn_eq3_of_affine_div`.
* `\label{P1st}`: `contDiffOn_one_and_pairCross_of_locallyEqualOn_eq3`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2410_16074

/-! ### 1. Generator-Inversion Reduction of the Equality Problem -/

private lemma isStrictMonoOn_genInv_image {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hfm : IsStrictMonoOn I f) :
    IsStrictMonoOn (f '' I) (genInv I f) := by
  have hch : ∀ {u : ℝ}, u ∈ f '' I → u ∈ convexHull ℝ (f '' I) :=
    fun hu ↦ subset_convexHull ℝ (f '' I) hu
  have hne : ∀ {u₁ u₂ : ℝ}, u₁ ∈ f '' I → u₂ ∈ f '' I → u₁ ≠ u₂ →
      genInv I f u₁ ≠ genInv I f u₂ := fun hu₁ hu₂ h12 heq ↦ h12 <| by
    rw [← apply_genInv_of_mem_image hI hfm hu₁, ← apply_genInv_of_mem_image hI hfm hu₂, heq]
  rcases isStrictMonoOn_iff.mp hfm with hm | ha
  · exact isStrictMonoOn_iff.mpr (Or.inl fun u₁ hu₁ u₂ hu₂ hlt ↦
      (monotoneOn_genInv hm (hch hu₁) (hch hu₂) hlt.le).lt_of_ne (hne hu₁ hu₂ hlt.ne))
  · exact isStrictMonoOn_iff.mpr (Or.inr fun u₁ hu₁ u₂ hu₂ hlt ↦
      (antitoneOn_genInv hI ha (hch hu₁) (hch hu₂) hlt.le).lt_of_ne
        (hne hu₂ hu₁ hlt.ne'))

private lemma isStrictMonoOn_comp {A B : Set ℝ} {ψ φ : ℝ → ℝ}
    (hψ : IsStrictMonoOn B ψ) (hφ : IsStrictMonoOn A φ) (hmaps : Set.MapsTo φ A B) :
    IsStrictMonoOn A (ψ ∘ φ) := by
  rw [isStrictMonoOn_iff]
  rcases isStrictMonoOn_iff.mp hψ with hψm | hψa <;>
    rcases isStrictMonoOn_iff.mp hφ with hφm | hφa
  · exact Or.inl fun x hx y hy hxy ↦ hψm (hmaps hx) (hmaps hy) (hφm hx hy hxy)
  · exact Or.inr fun x hx y hy hxy ↦ hψm (hmaps hy) (hmaps hx) (hφa hx hy hxy)
  · exact Or.inr fun x hx y hy hxy ↦ hψa (hmaps hx) (hmaps hy) (hφm hx hy hxy)
  · exact Or.inl fun x hx y hy hxy ↦ hψa (hmaps hy) (hmaps hx) (hφa hx hy hxy)

private lemma reduced_bajraktarevicMean_eq_apply {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {f g : ℝ → ℝ}
    {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q) {x : Fin n → ℝ} (hx : x ∈ boxSet n I) :
    bajraktarevicMean (f '' I) id (fun i ↦ p i ∘ genInv I f) (f ∘ x) =
        f (bajraktarevicMean I f p x) ∧
      bajraktarevicMean (f '' I) (g ∘ genInv I f) (fun i ↦ q i ∘ genInv I f) (f ∘ x) =
        f (bajraktarevicMean I g q x) := by
  have hJ : Real.IsOpenInterval (f '' I) :=
    isOpenInterval_image_of_continuousOn_isStrictMonoOn hI hfc hfm
  have hmaps : Set.MapsTo (genInv I f) (f '' I) I :=
    fun _ hy ↦ genInv_mem hI hfm (subset_convexHull ℝ (f '' I) hy)
  have hP : IsPosWeightOn (f '' I) (fun i ↦ p i ∘ genInv I f) :=
    isPosWeightOn_iff.mpr fun i _ hy ↦ hp i _ (hmaps hy)
  have hfx : f ∘ x ∈ boxSet n (f '' I) :=
    mem_boxSet.mpr fun i ↦ ⟨x i, mem_boxSet.mp hx i, rfl⟩
  have hleft_inv : ∀ i, genInv I f (f (x i)) = x i :=
    fun i ↦ genInv_apply_self hI hfm (mem_boxSet.mp hx i)
  refine ⟨?_, ?_⟩
  · rw [bajraktarevicMean_id hn hJ hP hfx,
      apply_bajraktarevicMean_of_continuousOn hn hI hfc hfm hp hx,
      weightedRatio_apply, weightedRatio_apply]
    simp only [Function.comp_apply, id_eq, hleft_inv]
  · have hhm : IsStrictMonoOn (f '' I) (g ∘ genInv I f) :=
      isStrictMonoOn_comp hgm (isStrictMonoOn_genInv_image hI hfm) hmaps
    have hR : weightedRatio (g ∘ genInv I f) (fun i ↦ q i ∘ genInv I f) (f ∘ x) =
        weightedRatio g q x := by
      rw [weightedRatio_apply, weightedRatio_apply]
      simp only [Function.comp_apply, hleft_inv]
    let z : ℝ := bajraktarevicMean I g q x
    have hzI : z ∈ I := bajraktarevicMean_mem hn hI hgm hq hx
    have hgz : g z = weightedRatio g q x :=
      apply_bajraktarevicMean_of_continuousOn hn hI hgc hgm hq hx
    have hhfz : (g ∘ genInv I f) (f z) = weightedRatio g q x := by
      simp only [Function.comp_apply, genInv_apply_self hI hfm hzI, hgz]
    rw [bajraktarevicMean_apply, hR, ← hhfz, genInv_apply_self hJ hhm ⟨z, hzI, rfl⟩]

/-- Local equality of $n$-variable generalized Bajraktarević means `bajraktarevicMean I f p` and
`bajraktarevicMean I g q` on $I^n$ (`1 ≤ n`) with continuous strictly monotone generators `f` and
`g` is equivalent to local equality on `(f '' I)^n` of the reduced means with generators `id` and
`g ∘ genInv I f` and weights `p i ∘ genInv I f` and `q i ∘ genInv I f`. -/
theorem locallyEqualOn_iff_reduced {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {f g : ℝ → ℝ}
    {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q) :
    LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) ↔
      LocallyEqualOn (f '' I)
        (bajraktarevicMean (f '' I) id (fun i ↦ p i ∘ genInv I f))
        (bajraktarevicMean (f '' I) (g ∘ genInv I f) (fun i ↦ q i ∘ genInv I f)) := by
  have hJ : Real.IsOpenInterval (f '' I) :=
    isOpenInterval_image_of_continuousOn_isStrictMonoOn hI hfc hfm
  let F : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ f (x i)
  let G : (Fin n → ℝ) → (Fin n → ℝ) := fun u i ↦ genInv I f (u i)
  have hF_cont : ContinuousOn F (boxSet n I) :=
    continuousOn_pi.mpr fun i ↦ hfc.comp (continuous_apply i).continuousOn
      fun _ hx ↦ mem_boxSet.mp hx i
  have hginv_cont : ContinuousOn (genInv I f) (f '' I) :=
    convexHull_image_eq_of_continuousOn hI hfc ▸ continuousOn_genInv hI hfm
  have hG_cont : ContinuousOn G (boxSet n (f '' I)) :=
    continuousOn_pi.mpr fun i ↦ hginv_cont.comp (continuous_apply i).continuousOn
      fun _ hu ↦ mem_boxSet.mp hu i
  refine ⟨fun hloc ↦ ?_, fun hloc ↦ ?_⟩
  · obtain ⟨V, hVo, hVb, hdV, heqV⟩ := locallyEqualOn_iff.mp hloc
    refine locallyEqualOn_iff.mpr
      ⟨boxSet n (f '' I) ∩ G ⁻¹' V, hG_cont.isOpen_inter_preimage (isOpen_boxSet hJ.isOpen) hVo,
        Set.inter_subset_left, ?_, fun u ⟨huJ, huV⟩ ↦ ?_⟩
    · rintro _ ⟨y, ⟨x, hxI, rfl⟩, rfl⟩
      refine ⟨diagVec_mem_boxSet ⟨x, hxI, rfl⟩, ?_⟩
      have hGdiag : G (diagVec n (f x)) = diagVec n x := by
        ext i; simp only [G, diagVec_apply, genInv_apply_self hI hfm hxI]
      change G (diagVec n (f x)) ∈ V
      rw [hGdiag]; exact hdV (mem_diagSet.mpr ⟨x, hxI, rfl⟩)
    · have hxI : G u ∈ boxSet n I := hVb huV
      have hFGu : F (G u) = u := by
        ext i; exact apply_genInv_of_mem_image hI hfm (mem_boxSet.mp huJ i)
      obtain ⟨h1, h2⟩ := reduced_bajraktarevicMean_eq_apply hn hI hfc hfm hgc hgm hp hq hxI
      change f ∘ G u = u at hFGu
      rw [← hFGu, h1, h2, heqV huV]
  · obtain ⟨U, hUo, hUb, hdU, heqU⟩ := locallyEqualOn_iff.mp hloc
    refine locallyEqualOn_iff.mpr
      ⟨boxSet n I ∩ F ⁻¹' U, hF_cont.isOpen_inter_preimage (isOpen_boxSet hI.isOpen) hUo,
        Set.inter_subset_left, ?_, fun x ⟨hxI, hxU⟩ ↦ ?_⟩
    · rintro _ ⟨x, hxI, rfl⟩
      refine ⟨diagVec_mem_boxSet hxI, ?_⟩
      have hFdiag : F (diagVec n x) = diagVec n (f x) := by ext i; simp only [F, diagVec_apply]
      change F (diagVec n x) ∈ U
      rw [hFdiag]; exact hdU (mem_diagSet.mpr ⟨f x, ⟨x, hxI, rfl⟩, rfl⟩)
    · obtain ⟨h1, h2⟩ := reduced_bajraktarevicMean_eq_apply hn hI hfc hfm hgc hgm hp hq hxI
      have hf_eq : f (bajraktarevicMean I f p x) = f (bajraktarevicMean I g q x) :=
        h1.symm.trans ((heqU hxU).trans h2)
      exact hfm.injOn (bajraktarevicMean_mem hn hI hfm hp hxI)
        (bajraktarevicMean_mem hn hI hgm hq hxI) hf_eq

/-- Global equality of $n$-variable generalized Bajraktarević means `bajraktarevicMean I f p` and
`bajraktarevicMean I g q` on $I^n$ (`1 ≤ n`) with continuous strictly monotone generators `f` and
`g` is equivalent to global equality on `(f '' I)^n` of the reduced means with generators `id` and
`g ∘ genInv I f` and weights `p i ∘ genInv I f` and `q i ∘ genInv I f`. -/
theorem globallyEqualOn_iff_reduced {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {f g : ℝ → ℝ}
    {p q : Fin n → ℝ → ℝ} (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : IsStrictMonoOn I f) (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q) :
    GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) ↔
      GloballyEqualOn (f '' I)
        (bajraktarevicMean (f '' I) id (fun i ↦ p i ∘ genInv I f))
        (bajraktarevicMean (f '' I) (g ∘ genInv I f) (fun i ↦ q i ∘ genInv I f)) := by
  refine ⟨fun hglob ↦ globallyEqualOn_iff.mpr fun u huJ ↦ ?_,
    fun hglob ↦ globallyEqualOn_iff.mpr fun x hxI ↦ ?_⟩
  · let x : Fin n → ℝ := fun i ↦ genInv I f (u i)
    have hxI : x ∈ boxSet n I := mem_boxSet.mpr fun i ↦
      genInv_mem hI hfm (subset_convexHull ℝ (f '' I) (mem_boxSet.mp huJ i))
    have hfx : f ∘ x = u := by
      ext i; exact apply_genInv_of_mem_image hI hfm (mem_boxSet.mp huJ i)
    obtain ⟨h1, h2⟩ := reduced_bajraktarevicMean_eq_apply hn hI hfc hfm hgc hgm hp hq hxI
    rw [← hfx, h1, h2, globallyEqualOn_iff.mp hglob hxI]
  · have hfx : f ∘ x ∈ boxSet n (f '' I) :=
      mem_boxSet.mpr fun i ↦ ⟨x i, mem_boxSet.mp hxI i, rfl⟩
    obtain ⟨h1, h2⟩ := reduced_bajraktarevicMean_eq_apply hn hI hfc hfm hgc hgm hp hq hxI
    have hf_eq : f (bajraktarevicMean I f p x) = f (bajraktarevicMean I g q x) :=
      h1.symm.trans ((globallyEqualOn_iff.mp hglob hfx).trans h2)
    exact hfm.injOn (bajraktarevicMean_mem hn hI hfm hp hxI)
      (bajraktarevicMean_mem hn hI hgm hq hxI) hf_eq

/-! ### 2. First-Order Necessary Condition, Proportionality, and Fractional-Linear Sufficiency -/

/-- First-order necessary condition: if `h` is differentiable on `J` with nonvanishing derivative,
`2 ≤ n`, `P` and `Q` are positive weights on `J` with `P i` continuous on `J`, and
`bajraktarevicMean J id P` is locally equal to `bajraktarevicMean J h Q` on `J^n`, then
`P i u / weightSum P u = Q i u / weightSum Q u` for all `u ∈ J`. -/
theorem weight_div_weightSum_eq_of_locallyEqualOn {n : ℕ} (hn : 2 ≤ n) {J : Set ℝ} {h : ℝ → ℝ}
    {P Q : Fin n → ℝ → ℝ} (hJ : Real.IsOpenInterval J) (hh : DifferentiableOn ℝ h J)
    (hh' : ∀ u ∈ J, deriv h u ≠ 0) (hP : IsPosWeightOn J P) (hQ : IsPosWeightOn J Q) (i : Fin n)
    (hPi : ContinuousOn (P i) J)
    (hloc : LocallyEqualOn J (bajraktarevicMean J id P) (bajraktarevicMean J h Q)) :
    ∀ u ∈ J, P i u / weightSum P u = Q i u / weightSum Q u := by
  have hid_m : IsStrictMonoOn J (id : ℝ → ℝ) := isStrictMonoOn_iff.mpr (Or.inl fun _ _ _ _ h ↦ h)
  have hid' : ∀ u ∈ J, deriv (id : ℝ → ℝ) u ≠ 0 := fun u _ ↦ by rw [deriv_id]; exact one_ne_zero
  have hhm : IsStrictMonoOn J h := isStrictMonoOn_of_differentiableOn_deriv_ne_zero hJ hh hh'
  have hQi : ContinuousOn (Q i) J := (continuousOn_weight_iff_of_locallyEqualOn hn hJ
    continuousOn_id hid_m hh.continuousOn hhm hP hQ hloc i).mp hPi
  obtain ⟨U, hUo, _, hdU, heqU⟩ := locallyEqualOn_iff.mp hloc
  intro u hu
  have hdP := hasPartialDerivAt_iff.mp (hasPartialDerivAt_bajraktarevicMean_diagVec hJ
    differentiableOn_id hid' hP i hPi hu)
  have hdQ := hasPartialDerivAt_iff.mp (hasPartialDerivAt_bajraktarevicMean_diagVec hJ
    hh hh' hQ i hQi hu)
  rw [diagVec_apply] at hdP hdQ
  let φ : ℝ → (Fin n → ℝ) := fun t ↦ Function.update (diagVec n u) i t
  have hφ_cont : Continuous φ := continuous_pi fun j ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa only [φ, Function.update_self] using continuous_id'
    · simpa only [φ, Function.update_of_ne hne] using continuous_const
  have hφu : φ u ∈ U := by
    have heq_diag : φ u = diagVec n u := Function.update_eq_self_iff.mpr (diagVec_apply n u i).symm
    rw [heq_diag]; exact hdU (mem_diagSet.mpr ⟨u, hu, rfl⟩)
  have hev : (fun t ↦ bajraktarevicMean J id P (φ t)) =ᶠ[𝓝 u]
      (fun t ↦ bajraktarevicMean J h Q (φ t)) :=
    (hφ_cont.continuousAt.eventually (hUo.mem_nhds hφu)).mono fun _ ht ↦ heqU ht
  exact (hdP.congr_of_eventuallyEq hev.symm).unique hdQ

private lemma continuousOn_sum_univ {n : ℕ} {J : Set ℝ} {F : Fin n → ℝ → ℝ}
    (hF : ∀ i, ContinuousOn (F i) J) : ContinuousOn (fun u ↦ ∑ i, F i u) J := by
  classical
  refine Finset.induction_on Finset.univ ?_ fun i s his ih ↦ ?_
  · simpa only [Finset.sum_empty] using continuousOn_const
  · exact ((hF i).add ih).congr fun u _ ↦ by simp only [Finset.sum_insert his, Pi.add_apply]

/-- Weight proportionality and reduced equation: if `h` is differentiable on `J` with nonvanishing
derivative, `2 ≤ n`, `P` and `Q` are positive weights on `J` with every `P i` continuous on `J`,
and `bajraktarevicMean J id P` is locally equal to `bajraktarevicMean J h Q` on `J^n`, then every
`Q i` is continuous on `J`, there exists a continuous positive function `r : ℝ → ℝ` on `J` with
`Q i u = r u * P i u` on `J`, and `h (weightedRatio id P u)` is locally equal on `J^n` to
`(∑ i, r (u i) * h (u i) * P i (u i)) / ∑ i, r (u i) * P i (u i)`. -/
theorem exists_pos_ratio_and_locallyEqualOn_eq3 {n : ℕ} (hn : 2 ≤ n) {J : Set ℝ} {h : ℝ → ℝ}
    {P Q : Fin n → ℝ → ℝ} (hJ : Real.IsOpenInterval J) (hh : DifferentiableOn ℝ h J)
    (hh' : ∀ u ∈ J, deriv h u ≠ 0) (hP : IsPosWeightOn J P) (hQ : IsPosWeightOn J Q)
    (hPc : ∀ i, ContinuousOn (P i) J)
    (hloc : LocallyEqualOn J (bajraktarevicMean J id P) (bajraktarevicMean J h Q)) :
    (∀ i, ContinuousOn (Q i) J) ∧ ∃ r : ℝ → ℝ, ContinuousOn r J ∧ (∀ u ∈ J, 0 < r u) ∧
      (∀ i, ∀ u ∈ J, Q i u = r u * P i u) ∧
      LocallyEqualOn J (fun u ↦ h (weightedRatio id P u))
        (fun u ↦ (∑ i, r (u i) * h (u i) * P i (u i)) / ∑ i, r (u i) * P i (u i)) := by
  have hn1 : 1 ≤ n := by omega
  have hid_m : IsStrictMonoOn J (id : ℝ → ℝ) := isStrictMonoOn_iff.mpr (Or.inl fun _ _ _ _ h ↦ h)
  have hhm : IsStrictMonoOn J h := isStrictMonoOn_of_differentiableOn_deriv_ne_zero hJ hh hh'
  have hQc : ∀ i, ContinuousOn (Q i) J := fun i ↦ (continuousOn_weight_iff_of_locallyEqualOn hn hJ
    continuousOn_id hid_m hh.continuousOn hhm hP hQ hloc i).mp (hPc i)
  have hQR : ∀ i, ∀ u ∈ J, Q i u = weightRatio P Q u * P i u := by
    intro i u hu
    have hdiv := weight_div_weightSum_eq_of_locallyEqualOn hn hJ hh hh' hP hQ i (hPc i) hloc u hu
    have hP0 : weightSum P u ≠ 0 := (weightSum_pos hn1 hP hu).ne'
    have hQ0 : weightSum Q u ≠ 0 := (weightSum_pos hn1 hQ hu).ne'
    have hmul := (div_eq_div_iff hP0 hQ0).mp hdiv
    rw [weightRatio_apply, div_mul_eq_mul_div]
    symm
    rw [div_eq_iff hP0]
    linarith
  refine ⟨hQc, weightRatio P Q, ?_, fun u hu ↦ weightRatio_pos hn1 hP hQ hu, hQR, ?_⟩
  · have hPsum_c : ContinuousOn (weightSum P) J :=
      (continuousOn_sum_univ hPc).congr fun u _ ↦ (weightSum_apply P u).symm
    have hQsum_c : ContinuousOn (weightSum Q) J :=
      (continuousOn_sum_univ hQc).congr fun u _ ↦ (weightSum_apply Q u).symm
    exact (hQsum_c.div hPsum_c fun u hu ↦ (weightSum_pos hn1 hP hu).ne').congr
      fun u _ ↦ (weightRatio_apply P Q u).symm
  · obtain ⟨U, hUo, hUb, hdU, heqU⟩ := locallyEqualOn_iff.mp hloc
    refine locallyEqualOn_iff.mpr ⟨U, hUo, hUb, hdU, fun u huU ↦ ?_⟩
    have huJ : u ∈ boxSet n J := hUb huU
    have h1 := congrArg h (heqU huU)
    rw [bajraktarevicMean_id hn1 hJ hP huJ,
      apply_bajraktarevicMean_of_continuousOn hn1 hJ hh.continuousOn hhm hQ huJ,
      weightedRatio_apply h Q u] at h1
    refine h1.trans ?_
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hQR i (u i) (mem_boxSet.mp huJ i)]; ring
    · exact Finset.sum_congr rfl fun i _ ↦ hQR i (u i) (mem_boxSet.mp huJ i)

/-- Sufficient condition for global validity of the reduced $n$-variable equation: if `1 ≤ n`, `P`
is a positive weight tuple on a nonempty open interval `J`, and `r(u) = c * u + d > 0` and
`h(u) = (a * u + b) / (c * u + d)` for all `u ∈ J`, then `h (weightedRatio id P u)` equals
`(∑ i, r (u i) * h (u i) * P i (u i)) / ∑ i, r (u i) * P i (u i)` for all `u ∈ boxSet n J`. -/
theorem globallyEqualOn_eq3_of_affine_div {n : ℕ} (hn : 1 ≤ n) {J : Set ℝ} {h r : ℝ → ℝ}
    {P : Fin n → ℝ → ℝ} {a b c d : ℝ} (hJ : Real.IsOpenInterval J) (hP : IsPosWeightOn J P)
    (hr : ∀ u ∈ J, r u = c * u + d) (hr_pos : ∀ u ∈ J, 0 < r u)
    (hh : ∀ u ∈ J, h u = (a * u + b) / (c * u + d)) :
    GloballyEqualOn J (fun u ↦ h (weightedRatio id P u))
      (fun u ↦ (∑ i, r (u i) * h (u i) * P i (u i)) / ∑ i, r (u i) * P i (u i)) := by
  refine globallyEqualOn_iff.mpr fun u huJ ↦ ?_
  have hwJ : weightedRatio id P u ∈ J := by
    have hch := weightedRatio_mem_convexHull (f := id) hn hP huJ
    rwa [Set.image_id, hJ.convex.convexHull_eq] at hch
  have hS_pos : 0 < ∑ i, P i (u i) :=
    Finset.sum_pos (fun i _ ↦ hP i (u i) (mem_boxSet.mp huJ i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS_ne : ∑ i, P i (u i) ≠ 0 := hS_pos.ne'
  rw [hh _ hwJ, weightedRatio_apply]
  have hnum : (a * ((∑ i, P i (u i) * id (u i)) / ∑ i, P i (u i)) + b) * ∑ i, P i (u i) =
      ∑ i, r (u i) * h (u i) * P i (u i) := by
    have hlhs : (a * ((∑ i, P i (u i) * id (u i)) / ∑ i, P i (u i)) + b) * ∑ i, P i (u i) =
        a * (∑ i, P i (u i) * u i) + b * ∑ i, P i (u i) := by
      simp only [id_eq]; field_simp [hS_ne]
    rw [hlhs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui : u i ∈ J := mem_boxSet.mp huJ i
    have hden_ne : c * u i + d ≠ 0 := (hr (u i) hui ▸ hr_pos (u i) hui).ne'
    rw [hr (u i) hui, hh (u i) hui, mul_div_cancel₀ _ hden_ne]; ring
  have hden : (c * ((∑ i, P i (u i) * id (u i)) / ∑ i, P i (u i)) + d) * ∑ i, P i (u i) =
      ∑ i, r (u i) * P i (u i) := by
    have hlhs : (c * ((∑ i, P i (u i) * id (u i)) / ∑ i, P i (u i)) + d) * ∑ i, P i (u i) =
        c * (∑ i, P i (u i) * u i) + d * ∑ i, P i (u i) := by
      simp only [id_eq]; field_simp [hS_ne]
    rw [hlhs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hr (u i) (mem_boxSet.mp huJ i)]; ring
  rw [← hnum, ← hden, mul_div_mul_right _ _ hS_ne]

/-! ### 3. First Two-Variable Functional-Differential Equation -/

private lemma hasDerivAt_weighted_pair {A f : ℝ → ℝ} {A' f' B C t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hf : HasDerivAt f f' t₀) (hden : A t₀ + B ≠ 0) :
    HasDerivAt (fun t ↦ (A t * f t + B * C) / (A t + B))
      ((f' * A t₀ * (A t₀ + B) + A' * B * (f t₀ - C)) / (A t₀ + B) ^ 2) t₀ := by
  refine (((hA.mul hf).add (hasDerivAt_const t₀ (B * C))).div
    (hA.add (hasDerivAt_const t₀ B)) hden).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]; congr 1; ring

private lemma hasDerivAt_of_contDiffOn_one {J : Set ℝ} {g : ℝ → ℝ}
    (hJ : Real.IsOpenInterval J) (hg : ContDiffOn ℝ 1 g J) {u : ℝ} (hu : u ∈ J) :
    HasDerivAt g (deriv g u) u :=
  ((hg.contDiffAt (hJ.isOpen.mem_nhds hu)).differentiableAt one_ne_zero).hasDerivAt

private lemma locallyEqualOn_means_of_eq3 {n : ℕ} (hn1 : 1 ≤ n) {J : Set ℝ} {h r : ℝ → ℝ}
    {P : Fin n → ℝ → ℝ} (hJ : Real.IsOpenInterval J) (hhm : IsStrictMonoOn J h)
    (hP : IsPosWeightOn J P)
    (heq3 : LocallyEqualOn J (fun u ↦ h (weightedRatio id P u))
      (fun u ↦ (∑ k, r (u k) * h (u k) * P k (u k)) / ∑ k, r (u k) * P k (u k))) :
    LocallyEqualOn J (bajraktarevicMean J id P) (bajraktarevicMean J h (fun k ↦ r * P k)) := by
  obtain ⟨U, hUo, hUb, hdU, heqU⟩ := locallyEqualOn_iff.mp heq3
  refine locallyEqualOn_iff.mpr ⟨U, hUo, hUb, hdU, fun u huU ↦ ?_⟩
  have huJ : u ∈ boxSet n J := hUb huU
  have hwJ : weightedRatio id P u ∈ J := by
    have hch := weightedRatio_mem_convexHull (f := id) hn1 hP huJ
    rwa [Set.image_id, hJ.convex.convexHull_eq] at hch
  have hR_eq : (∑ k, r (u k) * h (u k) * P k (u k)) / ∑ k, r (u k) * P k (u k) =
      weightedRatio h (fun k ↦ r * P k) u := by
    rw [weightedRatio_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.mul_apply]; ring
  have hginv := congrArg (genInv J h) ((heqU huU).trans hR_eq)
  rwa [genInv_apply_self hJ hhm hwJ, ← bajraktarevicMean_id hn1 hJ hP huJ,
    ← bajraktarevicMean_apply] at hginv

/-- First functional-differential proposition: if `h` is continuously differentiable on a nonempty
open interval `J` with nonvanishing derivative, `r` is positive on `J`, `P` is a positive weight
tuple on `J` with `P i` and `P j` continuously differentiable on `J` for distinct indices `i ≠ j`,
and the reduced $n$-variable equation holds locally on `J^n`, then `r` is continuously
differentiable on `J` and the cross-multiplied two-variable functional-differential equation holds
locally on `J^2`. -/
theorem contDiffOn_one_and_pairCross_of_locallyEqualOn_eq3 {n : ℕ} {J : Set ℝ} {h r : ℝ → ℝ}
    {P : Fin n → ℝ → ℝ} (hJ : Real.IsOpenInterval J) (hh : ContDiffOn ℝ 1 h J)
    (hh' : ∀ u ∈ J, deriv h u ≠ 0) (hr_pos : ∀ u ∈ J, 0 < r u) (hP : IsPosWeightOn J P)
    {i j : Fin n} (hij : i ≠ j) (hPi : ContDiffOn ℝ 1 (P i) J) (hPj : ContDiffOn ℝ 1 (P j) J)
    (heq3 : LocallyEqualOn J (fun u ↦ h (weightedRatio id P u))
      (fun u ↦ (∑ k, r (u k) * h (u k) * P k (u k)) / ∑ k, r (u k) * P k (u k))) :
    ContDiffOn ℝ 1 r J ∧
      LocallyEqualOn J
        (fun x : Fin 2 → ℝ ↦
          (P i (x 0) * (P i (x 0) + P j (x 1)) + deriv (P i) (x 0) * P j (x 1) * (x 0 - x 1)) *
            (deriv h (x 1) * r (x 1) * P j (x 1) * (r (x 0) * P i (x 0) + r (x 1) * P j (x 1)) +
              deriv (r * P j) (x 1) * (r (x 0) * P i (x 0)) * (h (x 1) - h (x 0))))
        (fun x : Fin 2 → ℝ ↦
          (P j (x 1) * (P i (x 0) + P j (x 1)) + deriv (P j) (x 1) * P i (x 0) * (x 1 - x 0)) *
            (deriv h (x 0) * r (x 0) * P i (x 0) * (r (x 0) * P i (x 0) + r (x 1) * P j (x 1)) +
              deriv (r * P i) (x 0) * (r (x 1) * P j (x 1)) * (h (x 0) - h (x 1)))) := by
  have hn2 : 2 ≤ n := by by_contra! hlt; exact hij (Fin.ext (by omega))
  have hn1 : 1 ≤ n := by omega
  have hhd : DifferentiableOn ℝ h J := hh.differentiableOn one_ne_zero
  have hhm : IsStrictMonoOn J h := isStrictMonoOn_of_differentiableOn_deriv_ne_zero hJ hhd hh'
  have hid_m : IsStrictMonoOn J (id : ℝ → ℝ) := isStrictMonoOn_iff.mpr (Or.inl fun _ _ _ _ h ↦ h)
  have hid' : ∀ u ∈ J, deriv (id : ℝ → ℝ) u ≠ 0 := fun u _ ↦ by rw [deriv_id]; exact one_ne_zero
  have hQ : IsPosWeightOn J (fun k ↦ r * P k) :=
    isPosWeightOn_iff.mpr fun k u hu ↦ mul_pos (hr_pos u hu) (hP k u hu)
  have hloc_n : LocallyEqualOn J (bajraktarevicMean J id P)
      (bajraktarevicMean J h (fun k ↦ r * P k)) :=
    locallyEqualOn_means_of_eq3 hn1 hJ hhm hP heq3
  have hQi_c1 : ContDiffOn ℝ 1 (r * P i) J :=
    (contDiffOn_one_weight_iff_of_locallyEqualOn hn2 hJ contDiffOn_id hid' hh hh' hP hQ hloc_n i).mp
      hPi
  have hr_c1 : ContDiffOn ℝ 1 r J :=
    (hQi_c1.fun_div hPi fun u hu ↦ (hP i u hu).ne').congr fun u hu ↦ by
      simp only [Pi.mul_apply]; exact (mul_div_cancel_right₀ (r u) (hP i u hu).ne').symm
  have hQj_c1 : ContDiffOn ℝ 1 (r * P j) J := hr_c1.mul hPj
  have hloc_2 : LocallyEqualOn J (bajraktarevicMean J id ![P i, P j])
      (bajraktarevicMean J h ![r * P i, r * P j]) :=
    locallyEqualOn_pair_of_ne hJ hid_m hhm hP hQ hloc_n hij
  obtain ⟨V, hVo, hVb, hdV, heqV⟩ := locallyEqualOn_iff.mp hloc_2
  refine ⟨hr_c1, locallyEqualOn_iff.mpr ⟨V, hVo, hVb, hdV, fun x hxV ↦ ?_⟩⟩
  have hP2 : IsPosWeightOn J ![P i, P j] := isPosWeightOn_iff.mpr fun α z hz ↦ by
    fin_cases α; exacts [hP i z hz, hP j z hz]
  have hQ2 : IsPosWeightOn J ![r * P i, r * P j] := isPosWeightOn_iff.mpr fun α z hz ↦ by
    fin_cases α; exacts [mul_pos (hr_pos z hz) (hP i z hz), mul_pos (hr_pos z hz) (hP j z hz)]
  have heq2 : ∀ y ∈ V,
      h ((P i (y 0) * y 0 + P j (y 1) * y 1) / (P i (y 0) + P j (y 1))) =
        ((r * P i) (y 0) * h (y 0) + (r * P j) (y 1) * h (y 1)) /
          ((r * P i) (y 0) + (r * P j) (y 1)) := by
    intro y hyV
    have hyJ : y ∈ boxSet 2 J := hVb hyV
    have hy := congrArg h (heqV hyV)
    rw [bajraktarevicMean_id (by decide) hJ hP2 hyJ,
      apply_bajraktarevicMean_of_continuousOn (by decide) hJ hhd.continuousOn hhm hQ2 hyJ,
      weightedRatio_apply, weightedRatio_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two] at hy
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, id_eq] using hy
  have hxJ : x ∈ boxSet 2 J := hVb hxV
  have huJ : x 0 ∈ J := mem_boxSet.mp hxJ 0
  have hvJ : x 1 ∈ J := mem_boxSet.mp hxJ 1
  have hx_eta : ![x 0, x 1] = x := by ext α; fin_cases α <;> rfl
  let w : ℝ := (P i (x 0) * x 0 + P j (x 1) * x 1) / (P i (x 0) + P j (x 1))
  have hwJ : w ∈ J := by
    have hch := weightedRatio_mem_convexHull (f := id) (by decide) hP2 hxJ
    rw [Set.image_id, hJ.convex.convexHull_eq, weightedRatio_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at hch
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, id_eq] using hch
  have hden1_pos : 0 < P i (x 0) + P j (x 1) := add_pos (hP i (x 0) huJ) (hP j (x 1) hvJ)
  have hden2_pos : 0 < (r * P i) (x 0) + (r * P j) (x 1) :=
    add_pos (mul_pos (hr_pos (x 0) huJ) (hP i (x 0) huJ))
      (mul_pos (hr_pos (x 1) hvJ) (hP j (x 1) hvJ))
  let L₁ : ℝ := P i (x 0) * (P i (x 0) + P j (x 1)) + deriv (P i) (x 0) * P j (x 1) * (x 0 - x 1)
  let R₁ : ℝ := deriv h (x 0) * r (x 0) * P i (x 0) * (r (x 0) * P i (x 0) + r (x 1) * P j (x 1)) +
    deriv (r * P i) (x 0) * (r (x 1) * P j (x 1)) * (h (x 0) - h (x 1))
  let L₂ : ℝ := P j (x 1) * (P i (x 0) + P j (x 1)) + deriv (P j) (x 1) * P i (x 0) * (x 1 - x 0)
  let R₂ : ℝ := deriv h (x 1) * r (x 1) * P j (x 1) * (r (x 0) * P i (x 0) + r (x 1) * P j (x 1)) +
    deriv (r * P j) (x 1) * (r (x 0) * P i (x 0)) * (h (x 1) - h (x 0))
  have hd_u_lhs : HasDerivAt
      (fun t ↦ h ((P i t * t + P j (x 1) * x 1) / (P i t + P j (x 1))))
      (deriv h w * (L₁ / (P i (x 0) + P j (x 1)) ^ 2)) (x 0) := by
    refine (hasDerivAt_of_contDiffOn_one hJ hh hwJ).comp (x 0) ?_
    refine (hasDerivAt_weighted_pair (hasDerivAt_of_contDiffOn_one hJ hPi huJ)
      (hasDerivAt_id (x 0)) hden1_pos.ne').congr_deriv ?_
    simp only [L₁, id_eq, one_mul]
  have hd_u_rhs : HasDerivAt
      (fun t ↦ ((r * P i) t * h t + (r * P j) (x 1) * h (x 1)) / ((r * P i) t + (r * P j) (x 1)))
      (R₁ / ((r * P i) (x 0) + (r * P j) (x 1)) ^ 2) (x 0) := by
    refine (hasDerivAt_weighted_pair (hasDerivAt_of_contDiffOn_one hJ hQi_c1 huJ)
      (hasDerivAt_of_contDiffOn_one hJ hh huJ) hden2_pos.ne').congr_deriv ?_
    simp only [R₁, Pi.mul_apply]; ring
  have hev_u : (fun t ↦ h ((P i t * t + P j (x 1) * x 1) / (P i t + P j (x 1)))) =ᶠ[𝓝 (x 0)]
      (fun t ↦ ((r * P i) t * h t + (r * P j) (x 1) * h (x 1)) /
        ((r * P i) t + (r * P j) (x 1))) := by
    have hcont : Continuous fun t : ℝ ↦ (![t, x 1] : Fin 2 → ℝ) :=
      continuous_pi fun α ↦ by fin_cases α; exacts [continuous_id, continuous_const]
    exact (hcont.continuousAt.eventually (hVo.mem_nhds (hx_eta.symm ▸ hxV))).mono
      fun t ht ↦ heq2 ![t, x 1] ht
  have heq_u : deriv h w * (L₁ / (P i (x 0) + P j (x 1)) ^ 2) =
      R₁ / ((r * P i) (x 0) + (r * P j) (x 1)) ^ 2 :=
    (hd_u_lhs.congr_of_eventuallyEq hev_u.symm).unique hd_u_rhs
  have hd_v_lhs : HasDerivAt
      (fun t ↦ h ((P i (x 0) * x 0 + P j t * t) / (P i (x 0) + P j t)))
      (deriv h w * (L₂ / (P i (x 0) + P j (x 1)) ^ 2)) (x 1) := by
    have hw_comm : (P j (x 1) * x 1 + P i (x 0) * x 0) / (P j (x 1) + P i (x 0)) = w := by
      dsimp only [w]; rw [add_comm (P j (x 1) * x 1), add_comm (P j (x 1))]
    have hfun_eq : (fun t ↦ h ((P i (x 0) * x 0 + P j t * t) / (P i (x 0) + P j t))) =
        (fun t ↦ h ((P j t * t + P i (x 0) * x 0) / (P j t + P i (x 0)))) := by
      ext t; rw [add_comm (P i (x 0) * x 0), add_comm (P i (x 0))]
    have hd_in := hasDerivAt_weighted_pair (C := x 0) (hasDerivAt_of_contDiffOn_one hJ hPj hvJ)
      (hasDerivAt_id (x 1)) (add_comm (P i (x 0)) (P j (x 1)) ▸ hden1_pos.ne')
    rw [hfun_eq]
    refine ((hw_comm ▸ hasDerivAt_of_contDiffOn_one hJ hh hwJ).comp (x 1) hd_in).congr_deriv ?_
    simp only [L₂, id_eq]; congr 2 <;> ring
  have hd_v_rhs : HasDerivAt
      (fun t ↦ ((r * P i) (x 0) * h (x 0) + (r * P j) t * h t) / ((r * P i) (x 0) + (r * P j) t))
      (R₂ / ((r * P i) (x 0) + (r * P j) (x 1)) ^ 2) (x 1) := by
    have hfun_eq :
        (fun t ↦ ((r * P i) (x 0) * h (x 0) + (r * P j) t * h t) /
          ((r * P i) (x 0) + (r * P j) t)) =
        (fun t ↦ ((r * P j) t * h t + (r * P i) (x 0) * h (x 0)) /
          ((r * P j) t + (r * P i) (x 0))) := by
      ext t; rw [add_comm ((r * P i) (x 0) * h (x 0)), add_comm ((r * P i) (x 0))]
    rw [hfun_eq]
    refine (hasDerivAt_weighted_pair (hasDerivAt_of_contDiffOn_one hJ hQj_c1 hvJ)
      (hasDerivAt_of_contDiffOn_one hJ hh hvJ)
      (add_comm ((r * P i) (x 0)) ((r * P j) (x 1)) ▸ hden2_pos.ne')).congr_deriv ?_
    simp only [R₂, Pi.mul_apply]; congr 1 <;> ring
  have hev_v : (fun t ↦ h ((P i (x 0) * x 0 + P j t * t) / (P i (x 0) + P j t))) =ᶠ[𝓝 (x 1)]
      (fun t ↦ ((r * P i) (x 0) * h (x 0) + (r * P j) t * h t) /
        ((r * P i) (x 0) + (r * P j) t)) := by
    have hcont : Continuous fun t : ℝ ↦ (![x 0, t] : Fin 2 → ℝ) :=
      continuous_pi fun α ↦ by fin_cases α; exacts [continuous_const, continuous_id]
    exact (hcont.continuousAt.eventually (hVo.mem_nhds (hx_eta.symm ▸ hxV))).mono
      fun t ht ↦ heq2 ![x 0, t] ht
  have heq_v : deriv h w * (L₂ / (P i (x 0) + P j (x 1)) ^ 2) =
      R₂ / ((r * P i) (x 0) + (r * P j) (x 1)) ^ 2 :=
    (hd_v_lhs.congr_of_eventuallyEq hev_v.symm).unique hd_v_rhs
  have hD1_ne : (P i (x 0) + P j (x 1)) ^ 2 ≠ 0 := pow_ne_zero 2 hden1_pos.ne'
  have hD2_ne : ((r * P i) (x 0) + (r * P j) (x 1)) ^ 2 ≠ 0 := pow_ne_zero 2 hden2_pos.ne'
  have hw_ne : deriv h w ≠ 0 := hh' w hwJ
  rw [← mul_div_assoc] at heq_u heq_v
  have he1 := (div_eq_div_iff hD1_ne hD2_ne).mp heq_u
  have he2 := (div_eq_div_iff hD1_ne hD2_ne).mp heq_v
  have hzero : deriv h w * ((P i (x 0) + P j (x 1)) ^ 2 *
      ((r * P i) (x 0) + (r * P j) (x 1)) ^ 2) * (L₁ * R₂ - L₂ * R₁) = 0 := by
    linear_combination ((P i (x 0) + P j (x 1)) ^ 2 * R₂) * he1 -
      ((P i (x 0) + P j (x 1)) ^ 2 * R₁) * he2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
    (mul_ne_zero hw_ne (mul_ne_zero hD1_ne hD2_ne)))

end Papers.arxiv_2410_16074
