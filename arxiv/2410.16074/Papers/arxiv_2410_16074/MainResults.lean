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
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2410_16074.AffineRigidity
import Papers.arxiv_2410_16074.Aull
import Papers.arxiv_2410_16074.Auxiliary
import Papers.arxiv_2410_16074.Reduction

/-!
# Main Equality Characterization Theorems for Generalized Bajraktarević Means

Complete characterizations of local and global equality of $n$-variable generalized
Bajraktarević means $A_{f,p}$ and $A_{g,q}$ on a nonempty open real interval
$I \subseteq \mathbb{R}$ under first-order differentiability assumptions (`arXiv:2410.16074v1`,
Section 3).

## Main declarations

* `Papers.arxiv_2410_16074.equality_iff_isCanonicalRelOn_of_two_distinct_weights`:
  for $n \ge 2$, continuous strictly monotone generators $f, g$ on $I$, positive weights $p, q$
  with $p$ continuous on $I$, and two distinct indices $i \neq j$ such that $p_i(x) \neq p_j(x)$ on
  a nonempty open subinterval $I_0 \subseteq I$ and $p_i \circ f^{-1}$, $p_j \circ f^{-1}$, and
  $g \circ f^{-1}$ are $C^1$ on $f(I_0)$ with $(g \circ f^{-1})' \neq 0$, global equality of
  $A_{f,p}$ and $A_{g,q}$ on $I^n$, local equality near $\mathrm{diag}(I^n)$, and the canonical
  fractional-linear relation on $I$ with $a d \neq b c$ are mutually equivalent.
* `Papers.arxiv_2410_16074.equality_iff_isCanonicalRelOn_of_three_smooth_weights`:
  for $n \ge 3$ and three indices $i < j < k$ such that $p_i \circ f^{-1}$, $p_j \circ f^{-1}$,
  $p_k \circ f^{-1}$, and $g \circ f^{-1}$ are $C^1$ on $f(I_0)$ with $(g \circ f^{-1})' \neq 0$
  (without assuming $p_i \neq p_j$), global equality, local equality, and the canonical relation
  on $I$ with $a d \neq b c$ are mutually equivalent.
* `Papers.arxiv_2410_16074.moebius_three_weight_benchmark`:
  intended-domain non-vacuity witness on $(0, 1)$ with non-constant polynomial weights and a
  non-affine Möbius generator.

## Source correspondence

* `main.tex` (`arXiv:2410.16074v1`, Section 3):
  * `\label{TMain}`: `equality_iff_isCanonicalRelOn_of_two_distinct_weights`.
  * `\label{TMain+}`: `equality_iff_isCanonicalRelOn_of_three_smooth_weights`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2410_16074

/-! ### 1. Subinterval Restriction and Affine-Ratio Helpers -/

private lemma locallyEqualOn_subinterval {n : ℕ} {I I₀ : Set ℝ} {F G : (Fin n → ℝ) → ℝ}
    (hI₀_open : IsOpen I₀) (hsub : I₀ ⊆ I) (hloc : LocallyEqualOn I F G) :
    LocallyEqualOn I₀ F G := by
  obtain ⟨U, hUo, _, hdU, heqU⟩ := locallyEqualOn_iff.mp hloc
  refine locallyEqualOn_iff.mpr
    ⟨U ∩ boxSet n I₀, hUo.inter (isOpen_boxSet hI₀_open), Set.inter_subset_right, ?_,
      fun _ hx ↦ heqU hx.1⟩
  rintro _ ⟨x, hxI₀, rfl⟩
  exact ⟨hdU (mem_diagSet.mpr ⟨x, hsub hxI₀, rfl⟩), diagVec_mem_boxSet hxI₀⟩

private lemma locallyEqualOn_bajraktarevicMean_subinterval {n : ℕ} (hn : 1 ≤ n)
    {I I₀ : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hI₀ : Real.IsOpenInterval I₀) (hsub : I₀ ⊆ I)
    (hfm : IsStrictMonoOn I f) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q)) :
    LocallyEqualOn I₀ (bajraktarevicMean I₀ f p) (bajraktarevicMean I₀ g q) := by
  obtain ⟨V, hVo, hVb, hdV, heqV⟩ :=
    locallyEqualOn_iff.mp (locallyEqualOn_subinterval hI₀.isOpen hsub hloc)
  refine locallyEqualOn_iff.mpr ⟨V, hVo, hVb, hdV, fun x hxV ↦ ?_⟩
  have hxI₀ : x ∈ boxSet n I₀ := hVb hxV
  rw [bajraktarevicMean_subinterval_eq hn hI hI₀ hsub hfm hp hxI₀,
    bajraktarevicMean_subinterval_eq hn hI hI₀ hsub hgm hq hxI₀]
  exact heqV hxV

private lemma contDiffOn_one_of_eqOn_open {J : Set ℝ} {F G : ℝ → ℝ}
    (hJo : IsOpen J) (heq : Set.EqOn F G J) (hF : ContDiffOn ℝ 1 F J) :
    ContDiffOn ℝ 1 G J := by
  intro u hu
  have hev : F =ᶠ[𝓝 u] G := Filter.eventually_of_mem (hJo.mem_nhds hu) fun _ hz ↦ heq hz
  exact ((hF.contDiffAt (hJo.mem_nhds hu)).congr_of_eventuallyEq hev.symm).contDiffWithinAt

private lemma contDiffOn_one_comp_genInv_subinterval {I I₀ : Set ℝ} {f φ : ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hI₀ : Real.IsOpenInterval I₀) (hsub : I₀ ⊆ I)
    (hfc : ContinuousOn f I) (hfm : IsStrictMonoOn I f)
    (hφ : ContDiffOn ℝ 1 (φ ∘ genInv I f) (f '' I₀)) :
    ContDiffOn ℝ 1 (φ ∘ genInv I₀ f) (f '' I₀) ∧
      ∀ u ∈ f '' I₀, deriv (φ ∘ genInv I₀ f) u = deriv (φ ∘ genInv I f) u := by
  have hJ₀ : Real.IsOpenInterval (f '' I₀) :=
    isOpenInterval_image_of_continuousOn_isStrictMonoOn hI₀ (hfc.mono hsub) (hfm.mono hsub)
  have heq : Set.EqOn (φ ∘ genInv I f) (φ ∘ genInv I₀ f) (f '' I₀) := fun u hu ↦ by
    simp only [Function.comp_apply, genInv_subinterval_eq hI hI₀ hsub hfm hu]
  refine ⟨contDiffOn_one_of_eqOn_open hJ₀.isOpen heq hφ, fun u hu ↦ ?_⟩
  have hev : (φ ∘ genInv I₀ f) =ᶠ[𝓝 u] (φ ∘ genInv I f) :=
    Filter.eventually_of_mem (hJ₀.isOpen.mem_nhds hu) fun _ hz ↦ (heq hz).symm
  exact hev.deriv_eq

private lemma exists_affine_mul_of_const_deriv_mul_sq {J : Set ℝ} {h r : ℝ → ℝ} {c d γ : ℝ}
    (hJ : Real.IsOpenInterval J) (hh : ContDiffOn ℝ 2 h J)
    (hr_pos : ∀ u ∈ J, 0 < r u) (hr_aff : ∀ u ∈ J, r u = c * u + d)
    (hγ : ∀ u ∈ J, deriv h u * r u ^ 2 = γ) :
    ∃ a b : ℝ, ∀ u ∈ J, h u * r u = a * u + b := by
  have hh1 : ContDiffOn ℝ 1 h J := hh.of_le one_le_two
  have hh_deriv : ∀ u ∈ J, HasDerivAt h (deriv h u) u := fun _ hu ↦
    ((hh1.contDiffAt (hJ.isOpen.mem_nhds hu)).differentiableAt one_ne_zero).hasDerivAt
  have hr_deriv : ∀ u ∈ J, HasDerivAt r c u := fun u hu ↦ by
    have haff : HasDerivAt (fun x : ℝ ↦ c * x + d) c u := by
      simpa using ((hasDerivAt_id u).const_mul c).add_const d
    refine haff.congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (hJ.isOpen.mem_nhds hu) fun _ hz ↦ hr_aff _ hz
  have hdh_eq : ∀ u ∈ J, deriv h u = γ / r u ^ 2 := fun u hu ↦
    (eq_div_iff (pow_ne_zero 2 (hr_pos u hu).ne')).mpr (hγ u hu)
  let φ : ℝ → ℝ := fun u ↦ deriv h u * r u + c * h u
  have hφ_eq : Set.EqOn φ (fun u ↦ γ / r u + c * h u) J := fun u hu ↦ by
    have hne : r u ≠ 0 := (hr_pos u hu).ne'
    dsimp [φ]; rw [hdh_eq u hu]; field_simp [hne]
  have hφ_deriv : ∀ u ∈ J, HasDerivAt φ 0 u := fun u hu ↦ by
    have hne : r u ≠ 0 := (hr_pos u hu).ne'
    have hd1 : HasDerivAt (fun x ↦ γ / r x) (-(γ * c) / r u ^ 2) u :=
      (((hasDerivAt_const u γ).div (hr_deriv u hu) hne).congr_deriv (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hd2 : HasDerivAt (fun x ↦ c * h x) (c * deriv h u) u := (hh_deriv u hu).const_mul c
    have hsum : HasDerivAt (fun x ↦ γ / r x + c * h x) 0 u := by
      refine (hd1.add hd2).congr_deriv ?_
      rw [hdh_eq u hu]; field_simp [hne]; ring
    exact hsum.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hJ.isOpen.mem_nhds hu) fun _ hz ↦ hφ_eq hz)
  obtain ⟨a, ha⟩ := exists_const_of_continuousOn_hasSymmDerivAt_zero hJ
    (fun u hu ↦ (hφ_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hφ_deriv u hu).hasSymmDerivAt)
  have hhr_deriv : ∀ u ∈ J, HasDerivAt (fun x ↦ h x * r x - a * x) 0 u := fun u hu ↦ by
    have hmul : HasDerivAt (fun x ↦ h x * r x) (φ u) u :=
      ((hh_deriv u hu).fun_mul (hr_deriv u hu)).congr_deriv (by dsimp [φ]; ring)
    have hlin : HasDerivAt (fun x : ℝ ↦ a * x) a u := by simpa using (hasDerivAt_id u).const_mul a
    exact (hmul.sub hlin).congr_deriv (sub_eq_zero.mpr (ha u hu))
  obtain ⟨b, hb⟩ := exists_const_of_continuousOn_hasSymmDerivAt_zero hJ
    (fun u hu ↦ (hhr_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hhr_deriv u hu).hasSymmDerivAt)
  exact ⟨a, b, fun u hu ↦ by linarith [hb u hu]⟩

private lemma isCanonicalRelOn_of_reduced_affine {n : ℕ} {I₀ : Set ℝ} {f g : ℝ → ℝ}
    {p q : Fin n → ℝ → ℝ} {r : ℝ → ℝ} {a b c d : ℝ}
    (hI₀ : Real.IsOpenInterval I₀) (hfm : IsStrictMonoOn I₀ f) (hgm : IsStrictMonoOn I₀ g)
    (hr_pos : ∀ u ∈ f '' I₀, 0 < r u) (hr_aff : ∀ u ∈ f '' I₀, r u = c * u + d)
    (hhr_aff : ∀ u ∈ f '' I₀, (g ∘ genInv I₀ f) u * r u = a * u + b)
    (hQR : ∀ k, ∀ u ∈ f '' I₀, (q k ∘ genInv I₀ f) u = r u * (p k ∘ genInv I₀ f) u) :
    a * d ≠ b * c ∧ IsCanonicalRelOn I₀ f g p q a b c d := by
  have hden : ∀ x ∈ I₀, 0 < c * f x + d := fun x hx ↦
    hr_aff (f x) ⟨x, hx, rfl⟩ ▸ hr_pos (f x) ⟨x, hx, rfl⟩
  have hg_eq : ∀ x ∈ I₀, g x = (a * f x + b) / (c * f x + d) := fun x hx ↦ by
    have h1 := hhr_aff (f x) ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, genInv_apply_self hI₀ hfm hx, hr_aff (f x) ⟨x, hx, rfl⟩] at h1
    exact (eq_div_iff (hden x hx).ne').mpr h1
  have hq_eq : ∀ k, ∀ x ∈ I₀, q k x = (c * f x + d) * p k x := fun k x hx ↦ by
    have h1 := hQR k (f x) ⟨x, hx, rfl⟩
    simpa only [Function.comp_apply, genInv_apply_self hI₀ hfm hx,
      hr_aff (f x) ⟨x, hx, rfl⟩] using h1
  refine ⟨fun habcd ↦ ?_, isCanonicalRelOn_iff.mpr ⟨hden, hg_eq, hq_eq⟩⟩
  obtain ⟨x₁, hx₁⟩ := hI₀.nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI₀.isOpen x₁ hx₁
  let x₂ : ℝ := x₁ + ε / 2
  have hx₂ : x₂ ∈ I₀ := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hx12 : x₁ < x₂ := by dsimp [x₂]; linarith
  have hne_g : g x₁ ≠ g x₂ := fun heq ↦ hx12.ne (hgm.injOn hx₁ hx₂ heq)
  have hne_f : f x₁ ≠ f x₂ := fun heq ↦ hx12.ne (hfm.injOn hx₁ hx₂ heq)
  have hd1 : c * f x₁ + d ≠ 0 := (hden x₁ hx₁).ne'
  have hd2 : c * f x₂ + d ≠ 0 := (hden x₂ hx₂).ne'
  have hcross : (a * f x₁ + b) * (c * f x₂ + d) = (a * f x₂ + b) * (c * f x₁ + d) := by
    linear_combination (f x₁ - f x₂) * habcd
  apply hne_g
  rw [hg_eq x₁ hx₁, hg_eq x₂ hx₂, div_eq_div_iff hd1 hd2]
  exact hcross

/-! ### 2. Main Characterization with Two Distinct Smooth Weights -/

/-- **First main theorem**: let $f, g : I \to \mathbb{R}$ be continuous strictly
monotone functions on a nonempty open interval $I$, let $n \ge 2$, and let
$p, q : I \to \mathbb{R}_+^n$ be positive weight tuples with $p$ continuous on $I$. Suppose there
exist indices $i \neq j$ and a nonempty open subinterval $I_0 \subseteq I$ such that:
(a) $p_i(x) \neq p_j(x)$ for all $x \in I_0$;
(b) $p_i \circ f^{-1}$ and $p_j \circ f^{-1}$ are continuously differentiable on $f(I_0)$;
(c) $g \circ f^{-1}$ is continuously differentiable on $f(I_0)$ with nonvanishing derivative.
Then global equality of $A_{f,p}$ and $A_{g,q}$ on $I^n$, local equality near $\mathrm{diag}(I^n)$,
and the existence of $a, b, c, d \in \mathbb{R}$ with $a d \neq b c$ satisfying the canonical
fractional-linear relation on $I$ are mutually equivalent. -/
theorem equality_iff_isCanonicalRelOn_of_two_distinct_weights {n : ℕ} (hn : 2 ≤ n)
    {I I₀ : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} {i j : Fin n}
    (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I) (hfm : IsStrictMonoOn I f)
    (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hpc : ∀ k, ContinuousOn (p k) I)
    (hij : i ≠ j) (hI₀ : Real.IsOpenInterval I₀) (hI₀_sub : I₀ ⊆ I)
    (hp_ne : ∀ x ∈ I₀, p i x ≠ p j x)
    (hpi : ContDiffOn ℝ 1 (p i ∘ genInv I f) (f '' I₀))
    (hpj : ContDiffOn ℝ 1 (p j ∘ genInv I f) (f '' I₀))
    (hgf : ContDiffOn ℝ 1 (g ∘ genInv I f) (f '' I₀))
    (hgf' : ∀ u ∈ f '' I₀, deriv (g ∘ genInv I f) u ≠ 0) :
    (GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) ↔
      LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q)) ∧
    (LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) ↔
      ∃ a b c d : ℝ, a * d ≠ b * c ∧ IsCanonicalRelOn I f g p q a b c d) := by
  have hn1 : 1 ≤ n := by omega
  have h12 : GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) →
      LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) :=
    fun hglob ↦ hglob.locallyEqualOn hI.isOpen
  have h31 : (∃ a b c d : ℝ, a * d ≠ b * c ∧ IsCanonicalRelOn I f g p q a b c d) →
      GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) :=
    fun ⟨_, _, _, _, habcd, hrel⟩ ↦ globallyEqualOn_of_isCanonicalRelOn hn1 hI hfm hp habcd hrel
  have h23 : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) →
      ∃ a b c d : ℝ, a * d ≠ b * c ∧ IsCanonicalRelOn I f g p q a b c d := by
    intro hloc
    have hloc₀ : LocallyEqualOn I₀ (bajraktarevicMean I₀ f p) (bajraktarevicMean I₀ g q) :=
      locallyEqualOn_bajraktarevicMean_subinterval hn1 hI hI₀ hI₀_sub hfm hgm hp hq hloc
    let J₀ : Set ℝ := f '' I₀
    let h : ℝ → ℝ := g ∘ genInv I₀ f
    let P : Fin n → ℝ → ℝ := fun k ↦ p k ∘ genInv I₀ f
    let Q : Fin n → ℝ → ℝ := fun k ↦ q k ∘ genInv I₀ f
    have hJ₀ : Real.IsOpenInterval J₀ :=
      isOpenInterval_image_of_continuousOn_isStrictMonoOn hI₀ (hfc.mono hI₀_sub) (hfm.mono hI₀_sub)
    have hmaps : Set.MapsTo (genInv I₀ f) J₀ I₀ := fun _ hu ↦
      genInv_mem hI₀ (hfm.mono hI₀_sub) (subset_convexHull ℝ J₀ hu)
    have hginv_cont : ContinuousOn (genInv I₀ f) J₀ := by
      have hcont := continuousOn_genInv hI₀ (hfm.mono hI₀_sub)
      rwa [convexHull_image_eq_of_continuousOn hI₀ (hfc.mono hI₀_sub)] at hcont
    have hPi_c1 : ContDiffOn ℝ 1 (P i) J₀ :=
      (contDiffOn_one_comp_genInv_subinterval hI hI₀ hI₀_sub hfc hfm hpi).1
    have hPj_c1 : ContDiffOn ℝ 1 (P j) J₀ :=
      (contDiffOn_one_comp_genInv_subinterval hI hI₀ hI₀_sub hfc hfm hpj).1
    obtain ⟨hh_c1, hh_deriv_eq⟩ :=
      contDiffOn_one_comp_genInv_subinterval hI hI₀ hI₀_sub hfc hfm hgf
    have hh' : ∀ u ∈ J₀, deriv h u ≠ 0 := fun u hu ↦ by
      rw [hh_deriv_eq u hu]; exact hgf' u hu
    have hP_pos : IsPosWeightOn J₀ P :=
      isPosWeightOn_iff.mpr fun k _ hu ↦ hp k _ (hI₀_sub (hmaps hu))
    have hQ_pos : IsPosWeightOn J₀ Q :=
      isPosWeightOn_iff.mpr fun k _ hu ↦ hq k _ (hI₀_sub (hmaps hu))
    have hP_cont : ∀ k, ContinuousOn (P k) J₀ := fun k ↦
      ((hpc k).mono hI₀_sub).comp hginv_cont hmaps
    have hloc_red : LocallyEqualOn J₀ (bajraktarevicMean J₀ id P) (bajraktarevicMean J₀ h Q) :=
      (locallyEqualOn_iff_reduced hn1 hI₀ (hfc.mono hI₀_sub) (hfm.mono hI₀_sub)
        (hgc.mono hI₀_sub) (hgm.mono hI₀_sub) (hp.mono hI₀_sub) (hq.mono hI₀_sub)).mp hloc₀
    obtain ⟨_, r, _, hr_pos, hQR, heq3⟩ := exists_pos_ratio_and_locallyEqualOn_eq3 hn
      hJ₀ (hh_c1.differentiableOn one_ne_zero) hh' hP_pos hQ_pos hP_cont hloc_red
    obtain ⟨hr_c1, hcross⟩ := contDiffOn_one_and_pairCross_of_locallyEqualOn_eq3
      hJ₀ hh_c1 hh' hr_pos hP_pos hij hPi_c1 hPj_c1 heq3
    obtain ⟨⟨γ, hγ⟩, hh_c2, hint⟩ := const_deriv_mul_sq_and_contDiffOn_two_of_pairCross
      hJ₀ hh_c1 hh' hr_c1 hr_pos hPi_c1 (hP_pos i) hPj_c1 (hP_pos j) hcross
    have hPij_ne : ∀ u ∈ J₀, P i u ≠ P j u := by
      rintro _ ⟨x, hxI₀, rfl⟩
      simp only [P, Function.comp_apply, genInv_apply_self hI₀ (hfm.mono hI₀_sub) hxI₀]
      exact hp_ne x hxI₀
    obtain ⟨c, d, hr_aff⟩ := exists_affine_of_intDiff
      hJ₀ hr_c1 hr_pos hPi_c1 (hP_pos i) hPj_c1 (hP_pos j) hPij_ne hint
    obtain ⟨a, b, hhr_aff⟩ :=
      exists_affine_mul_of_const_deriv_mul_sq hJ₀ hh_c2 hr_pos hr_aff hγ
    obtain ⟨habcd, hrel₀⟩ := isCanonicalRelOn_of_reduced_affine
      hI₀ (hfm.mono hI₀_sub) (hgm.mono hI₀_sub) hr_pos hr_aff hhr_aff hQR
    exact ⟨a, b, c, d, habcd,
      isCanonicalRelOn_of_subinterval hn hI hfc hfm hgc hgm hp hpc hq hloc habcd hI₀ hI₀_sub hrel₀⟩
  exact ⟨⟨h12, fun hloc ↦ h31 (h23 hloc)⟩, ⟨h23, fun hrel ↦ h12 (h31 hrel)⟩⟩

/-! ### 3. Main Characterization with Three Smooth Weights -/

private lemma exists_non_sum_index_triple {pA pB pC : ℝ} (hsum_pos : 0 < pA + pB + pC) :
    pA ≠ pB + pC ∨ pB ≠ pA + pC ∨ pC ≠ pA + pB := by
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  linarith

private lemma exists_subinterval_weight_ne_add {I₀ : Set ℝ} {wA wB wC : ℝ → ℝ}
    (hI₀ : Real.IsOpenInterval I₀) (hwA_cont : ContinuousOn wA I₀)
    (hwB_cont : ContinuousOn wB I₀) (hwC_cont : ContinuousOn wC I₀)
    (hwA_pos : ∀ x ∈ I₀, 0 < wA x) (hwB_pos : ∀ x ∈ I₀, 0 < wB x) (hwC_pos : ∀ x ∈ I₀, 0 < wC x) :
    ∃ I₁ : Set ℝ, Real.IsOpenInterval I₁ ∧ I₁ ⊆ I₀ ∧
      ((∀ x ∈ I₁, wA x ≠ wB x + wC x) ∨
       (∀ x ∈ I₁, wB x ≠ wA x + wC x) ∨
       (∀ x ∈ I₁, wC x ≠ wA x + wB x)) := by
  obtain ⟨x₀, hx₀⟩ := hI₀.nonempty
  have hopen_ne : ∀ {u v : ℝ → ℝ}, ContinuousOn u I₀ → ContinuousOn v I₀ →
      u x₀ ≠ v x₀ → ∃ I₁ : Set ℝ, Real.IsOpenInterval I₁ ∧ I₁ ⊆ I₀ ∧ ∀ x ∈ I₁, u x ≠ v x := by
    intro u v hu hv huv
    have hcont_at : ContinuousAt (fun x ↦ u x - v x) x₀ :=
      ((hu.sub hv).continuousAt (hI₀.isOpen.mem_nhds hx₀))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.eventually_and.mpr
        ⟨hI₀.isOpen.mem_nhds hx₀, hcont_at.eventually_ne (sub_ne_zero.mpr huv)⟩)
    refine ⟨Set.Ioo (x₀ - δ) (x₀ + δ), Real.isOpenInterval_Ioo (by linarith),
      fun _ hx ↦ (hball ((Real.ball_eq_Ioo x₀ δ).symm ▸ hx)).1,
      fun _ hx ↦ sub_ne_zero.mp (hball ((Real.ball_eq_Ioo x₀ δ).symm ▸ hx)).2⟩
  have hsum_pos : 0 < wA x₀ + wB x₀ + wC x₀ := by
    linarith [hwA_pos x₀ hx₀, hwB_pos x₀ hx₀, hwC_pos x₀ hx₀]
  rcases exists_non_sum_index_triple hsum_pos with h1 | h2 | h3
  · obtain ⟨I₁, hI₁, hsub₁, hne₁⟩ := hopen_ne hwA_cont (hwB_cont.add hwC_cont) h1
    exact ⟨I₁, hI₁, hsub₁, Or.inl hne₁⟩
  · obtain ⟨I₁, hI₁, hsub₁, hne₁⟩ := hopen_ne hwB_cont (hwA_cont.add hwC_cont) h2
    exact ⟨I₁, hI₁, hsub₁, Or.inr (Or.inl hne₁)⟩
  · obtain ⟨I₁, hI₁, hsub₁, hne₁⟩ := hopen_ne hwC_cont (hwA_cont.add hwB_cont) h3
    exact ⟨I₁, hI₁, hsub₁, Or.inr (Or.inr hne₁)⟩

private lemma coalesced_two_weight_canonical_of_three {n : ℕ} (hn : 3 ≤ n)
    {I I₀ I₁ : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} {α β γ : Fin n}
    (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I) (hfm : IsStrictMonoOn I f)
    (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hpc : ∀ m, ContinuousOn (p m) I)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hI₀_sub : I₀ ⊆ I)
    (hpα : ContDiffOn ℝ 1 (p α ∘ genInv I f) (f '' I₀))
    (hpβ : ContDiffOn ℝ 1 (p β ∘ genInv I f) (f '' I₀))
    (hpγ : ContDiffOn ℝ 1 (p γ ∘ genInv I f) (f '' I₀))
    (hgf : ContDiffOn ℝ 1 (g ∘ genInv I f) (f '' I₀))
    (hgf' : ∀ u ∈ f '' I₀, deriv (g ∘ genInv I f) u ≠ 0)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    (hI₁ : Real.IsOpenInterval I₁) (hI₁_sub : I₁ ⊆ I₀)
    (hne₁ : ∀ x ∈ I₁, p α x ≠ p β x + p γ x) :
    ∃ a b c d : ℝ, a * d ≠ b * c ∧
      IsCanonicalRelOn I f g ![p α, p β + p γ] ![q α, q β + q γ] a b c d := by
  have hn1 : 1 ≤ n := by omega
  have hι : Function.Injective ![α, β, γ] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hαβ.symm, hαγ.symm, hβγ.symm]
  have hloc₃ : LocallyEqualOn I
      (bajraktarevicMean I f ![p α, p β, p γ]) (bajraktarevicMean I g ![q α, q β, q γ]) := by
    have hcomp_p : p ∘ ![α, β, γ] = ![p α, p β, p γ] := by ext m _; fin_cases m <;> rfl
    have hcomp_q : q ∘ ![α, β, γ] = ![q α, q β, q γ] := by ext m _; fin_cases m <;> rfl
    rw [← hcomp_p, ← hcomp_q]
    exact locallyEqualOn_descendant_of_injective hn1 (by decide) hI hfm hgm hp hq hloc hι
  have hloc₂ : LocallyEqualOn I
      (bajraktarevicMean I f ![p α, p β + p γ]) (bajraktarevicMean I g ![q α, q β + q γ]) := by
    have h1 := locallyEqualOn_coalesce_three_to_two hloc₃
    have hvp :
        ![![p α, p β, p γ] 0, ![p α, p β, p γ] 1 + ![p α, p β, p γ] 2] = ![p α, p β + p γ] := by
      ext m; fin_cases m <;> rfl
    have hvq :
        ![![q α, q β, q γ] 0, ![q α, q β, q γ] 1 + ![q α, q β, q γ] 2] = ![q α, q β + q γ] := by
      ext m; fin_cases m <;> rfl
    rwa [hvp, hvq] at h1
  have hp₂_pos : IsPosWeightOn I ![p α, p β + p γ] := isPosWeightOn_iff.mpr fun m x hx ↦ by
    fin_cases m
    · exact hp α x hx
    · exact add_pos (hp β x hx) (hp γ x hx)
  have hq₂_pos : IsPosWeightOn I ![q α, q β + q γ] := isPosWeightOn_iff.mpr fun m x hx ↦ by
    fin_cases m
    · exact hq α x hx
    · exact add_pos (hq β x hx) (hq γ x hx)
  have hp₂_cont : ∀ m : Fin 2, ContinuousOn ((![p α, p β + p γ] : Fin 2 → ℝ → ℝ) m) I := fun m ↦ by
    fin_cases m
    · exact hpc α
    · exact (hpc β).add (hpc γ)
  have hfI₁_sub : f '' I₁ ⊆ f '' I₀ := Set.image_mono hI₁_sub
  have hp₂_0 : ContDiffOn ℝ 1 ((![p α, p β + p γ] : Fin 2 → ℝ → ℝ) 0 ∘ genInv I f) (f '' I₁) :=
    hpα.mono hfI₁_sub
  have hp₂_1 : ContDiffOn ℝ 1 ((![p α, p β + p γ] : Fin 2 → ℝ → ℝ) 1 ∘ genInv I f) (f '' I₁) := by
    have hsum_eq : ((![p α, p β + p γ] : Fin 2 → ℝ → ℝ) 1 ∘ genInv I f) =
        (p β ∘ genInv I f) + (p γ ∘ genInv I f) := by ext u; rfl
    rw [hsum_eq]
    exact (hpβ.mono hfI₁_sub).add (hpγ.mono hfI₁_sub)
  exact ((equality_iff_isCanonicalRelOn_of_two_distinct_weights (le_refl 2)
    hI hfc hfm hgc hgm hp₂_pos hq₂_pos hp₂_cont (by decide : (0 : Fin 2) ≠ 1)
    hI₁ (hI₁_sub.trans hI₀_sub) hne₁ hp₂_0 hp₂_1 (hgf.mono hfI₁_sub)
    (fun u hu ↦ hgf' u (hfI₁_sub hu))).2).mp hloc₂

private lemma canonical_of_three_indices_locallyEqualOn {n : ℕ} (hn : 3 ≤ n)
    {I I₀ : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} {α β γ : Fin n}
    (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I) (hfm : IsStrictMonoOn I f)
    (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hpc : ∀ m, ContinuousOn (p m) I)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hI₀ : Real.IsOpenInterval I₀) (hI₀_sub : I₀ ⊆ I)
    (hpα : ContDiffOn ℝ 1 (p α ∘ genInv I f) (f '' I₀))
    (hpβ : ContDiffOn ℝ 1 (p β ∘ genInv I f) (f '' I₀))
    (hpγ : ContDiffOn ℝ 1 (p γ ∘ genInv I f) (f '' I₀))
    (hgf : ContDiffOn ℝ 1 (g ∘ genInv I f) (f '' I₀))
    (hgf' : ∀ u ∈ f '' I₀, deriv (g ∘ genInv I f) u ≠ 0)
    (hloc : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q))
    {I₁ : Set ℝ} (hI₁ : Real.IsOpenInterval I₁) (hI₁_sub : I₁ ⊆ I₀)
    (hne₁ : ∀ x ∈ I₁, p α x ≠ p β x + p γ x) :
    ∃ a b c d : ℝ, a * d ≠ b * c ∧ IsCanonicalRelOn I f g p q a b c d := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨a, b, c, d, habcd, hrel₂⟩ := coalesced_two_weight_canonical_of_three hn
    hI hfc hfm hgc hgm hp hq hpc hαβ hαγ hβγ hI₀_sub hpα hpβ hpγ hgf hgf' hloc hI₁ hI₁_sub hne₁
  have hloc₀ : LocallyEqualOn I₀ (bajraktarevicMean I₀ f p) (bajraktarevicMean I₀ g q) :=
    locallyEqualOn_bajraktarevicMean_subinterval hn1 hI hI₀ hI₀_sub hfm hgm hp hq hloc
  let J₀ : Set ℝ := f '' I₀
  let h : ℝ → ℝ := g ∘ genInv I₀ f
  let P : Fin n → ℝ → ℝ := fun m ↦ p m ∘ genInv I₀ f
  let Q : Fin n → ℝ → ℝ := fun m ↦ q m ∘ genInv I₀ f
  have hJ₀ : Real.IsOpenInterval J₀ :=
    isOpenInterval_image_of_continuousOn_isStrictMonoOn hI₀ (hfc.mono hI₀_sub) (hfm.mono hI₀_sub)
  have hmaps : Set.MapsTo (genInv I₀ f) J₀ I₀ := fun _ hu ↦
    genInv_mem hI₀ (hfm.mono hI₀_sub) (subset_convexHull ℝ J₀ hu)
  have hginv_cont : ContinuousOn (genInv I₀ f) J₀ := by
    have hcont := continuousOn_genInv hI₀ (hfm.mono hI₀_sub)
    rwa [convexHull_image_eq_of_continuousOn hI₀ (hfc.mono hI₀_sub)] at hcont
  obtain ⟨hh_c1, hh_deriv_eq⟩ :=
    contDiffOn_one_comp_genInv_subinterval hI hI₀ hI₀_sub hfc hfm hgf
  have hh' : ∀ u ∈ J₀, deriv h u ≠ 0 := fun u hu ↦ by
    rw [hh_deriv_eq u hu]; exact hgf' u hu
  have hP_pos : IsPosWeightOn J₀ P :=
    isPosWeightOn_iff.mpr fun m _ hu ↦ hp m _ (hI₀_sub (hmaps hu))
  have hQ_pos : IsPosWeightOn J₀ Q :=
    isPosWeightOn_iff.mpr fun m _ hu ↦ hq m _ (hI₀_sub (hmaps hu))
  have hP_cont : ∀ m, ContinuousOn (P m) J₀ := fun m ↦
    ((hpc m).mono hI₀_sub).comp hginv_cont hmaps
  have hloc_red : LocallyEqualOn J₀ (bajraktarevicMean J₀ id P) (bajraktarevicMean J₀ h Q) :=
    (locallyEqualOn_iff_reduced hn1 hI₀ (hfc.mono hI₀_sub) (hfm.mono hI₀_sub)
      (hgc.mono hI₀_sub) (hgm.mono hI₀_sub) (hp.mono hI₀_sub) (hq.mono hI₀_sub)).mp hloc₀
  obtain ⟨_, r, _, _, hQR, _⟩ := exists_pos_ratio_and_locallyEqualOn_eq3 (by omega : 2 ≤ n)
    hJ₀ (hh_c1.differentiableOn one_ne_zero) hh' hP_pos hQ_pos hP_cont hloc_red
  have hr_aff : ∀ u ∈ J₀, r u = c * u + d := by
    rintro _ ⟨x, hxI₀, rfl⟩
    have hqα := (isCanonicalRelOn_iff.mp hrel₂).2.2 0 x (hI₀_sub hxI₀)
    have hQRα := hQR α (f x) ⟨x, hxI₀, rfl⟩
    simp only [Matrix.cons_val_zero, Q, P, Function.comp_apply,
      genInv_apply_self hI₀ (hfm.mono hI₀_sub) hxI₀] at hqα hQRα
    exact mul_right_cancel₀ (hp α x (hI₀_sub hxI₀)).ne' (hQRα.symm.trans hqα)
  have hrel₀ : IsCanonicalRelOn I₀ f g p q a b c d := by
    refine isCanonicalRelOn_iff.mpr ⟨fun x hx ↦ (isCanonicalRelOn_iff.mp hrel₂).1 x (hI₀_sub hx),
      fun x hx ↦ (isCanonicalRelOn_iff.mp hrel₂).2.1 x (hI₀_sub hx), fun m x hxI₀ ↦ ?_⟩
    have hQRm := hQR m (f x) ⟨x, hxI₀, rfl⟩
    simp only [Q, P, Function.comp_apply, genInv_apply_self hI₀ (hfm.mono hI₀_sub) hxI₀] at hQRm
    rw [hQRm, hr_aff (f x) ⟨x, hxI₀, rfl⟩]
  exact ⟨a, b, c, d, habcd,
    isCanonicalRelOn_of_subinterval (by omega : 2 ≤ n) hI hfc hfm hgc hgm hp hpc hq hloc
      habcd hI₀ hI₀_sub hrel₀⟩

/-- **Second main theorem**: let $f, g : I \to \mathbb{R}$ be continuous strictly
monotone functions on a nonempty open interval $I$, let $n \ge 3$, and let
$p, q : I \to \mathbb{R}_+^n$ be positive weight tuples with $p$ continuous on $I$. Suppose there
exist indices $i < j < k$ and a nonempty open subinterval $I_0 \subseteq I$ such that:
(a) $p_i \circ f^{-1}$, $p_j \circ f^{-1}$, and $p_k \circ f^{-1}$ are continuously differentiable
    on $f(I_0)$;
(b) $g \circ f^{-1}$ is continuously differentiable on $f(I_0)$ with nonvanishing derivative.
Then global equality of $A_{f,p}$ and $A_{g,q}$ on $I^n$, local equality near $\mathrm{diag}(I^n)$,
and the existence of $a, b, c, d \in \mathbb{R}$ with $a d \neq b c$ satisfying the canonical
fractional-linear relation on $I$ are mutually equivalent. -/
theorem equality_iff_isCanonicalRelOn_of_three_smooth_weights {n : ℕ} (hn : 3 ≤ n)
    {I I₀ : Set ℝ} {f g : ℝ → ℝ} {p q : Fin n → ℝ → ℝ} {i j k : Fin n}
    (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I) (hfm : IsStrictMonoOn I f)
    (hgc : ContinuousOn g I) (hgm : IsStrictMonoOn I g)
    (hp : IsPosWeightOn I p) (hq : IsPosWeightOn I q)
    (hpc : ∀ m, ContinuousOn (p m) I)
    (hij : i < j) (hjk : j < k) (hI₀ : Real.IsOpenInterval I₀) (hI₀_sub : I₀ ⊆ I)
    (hpi : ContDiffOn ℝ 1 (p i ∘ genInv I f) (f '' I₀))
    (hpj : ContDiffOn ℝ 1 (p j ∘ genInv I f) (f '' I₀))
    (hpk : ContDiffOn ℝ 1 (p k ∘ genInv I f) (f '' I₀))
    (hgf : ContDiffOn ℝ 1 (g ∘ genInv I f) (f '' I₀))
    (hgf' : ∀ u ∈ f '' I₀, deriv (g ∘ genInv I f) u ≠ 0) :
    (GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) ↔
      LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q)) ∧
    (LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) ↔
      ∃ a b c d : ℝ, a * d ≠ b * c ∧ IsCanonicalRelOn I f g p q a b c d) := by
  have hn1 : 1 ≤ n := by omega
  have h12 : GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) →
      LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) :=
    fun hglob ↦ hglob.locallyEqualOn hI.isOpen
  have h31 : (∃ a b c d : ℝ, a * d ≠ b * c ∧ IsCanonicalRelOn I f g p q a b c d) →
      GloballyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) :=
    fun ⟨_, _, _, _, habcd, hrel⟩ ↦ globallyEqualOn_of_isCanonicalRelOn hn1 hI hfm hp habcd hrel
  have hij_ne : i ≠ j := hij.ne
  have hik_ne : i ≠ k := (hij.trans hjk).ne
  have hjk_ne : j ≠ k := hjk.ne
  have h23 : LocallyEqualOn I (bajraktarevicMean I f p) (bajraktarevicMean I g q) →
      ∃ a b c d : ℝ, a * d ≠ b * c ∧ IsCanonicalRelOn I f g p q a b c d := by
    intro hloc
    obtain ⟨I₁, hI₁, hI₁_sub, hcases⟩ := exists_subinterval_weight_ne_add hI₀
      ((hpc i).mono hI₀_sub) ((hpc j).mono hI₀_sub) ((hpc k).mono hI₀_sub)
      (fun x hx ↦ hp i x (hI₀_sub hx)) (fun x hx ↦ hp j x (hI₀_sub hx))
      (fun x hx ↦ hp k x (hI₀_sub hx))
    rcases hcases with h1 | h2 | h3
    · exact canonical_of_three_indices_locallyEqualOn hn hI hfc hfm hgc hgm hp hq hpc
        hij_ne hik_ne hjk_ne hI₀ hI₀_sub hpi hpj hpk hgf hgf' hloc hI₁ hI₁_sub h1
    · exact canonical_of_three_indices_locallyEqualOn hn hI hfc hfm hgc hgm hp hq hpc
        hij_ne.symm hjk_ne hik_ne hI₀ hI₀_sub hpj hpi hpk hgf hgf' hloc hI₁ hI₁_sub h2
    · exact canonical_of_three_indices_locallyEqualOn hn hI hfc hfm hgc hgm hp hq hpc
        hik_ne.symm hjk_ne.symm hij_ne hI₀ hI₀_sub hpk hpi hpj hgf hgf' hloc hI₁ hI₁_sub h3
  exact ⟨⟨h12, fun hloc ↦ h31 (h23 hloc)⟩, ⟨h23, fun hrel ↦ h12 (h31 hrel)⟩⟩

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

/-- Non-vacuity benchmark on `I = (0, 1)` with `n = 3`, `f = id`, polynomial weights
`p = ![fun _ ↦ 1, fun x ↦ x + 1, fun x ↦ x ^ 2 + 1]`, Möbius generator
`g x = (2 * x + 1) / (x + 2)`, and `q m x = (x + 2) * p m x`: every hypothesis of
`equality_iff_isCanonicalRelOn_of_three_smooth_weights` holds jointly and the two
$3$-variable generalized Bajraktarević means agree globally on `(0, 1)^3`. -/
theorem moebius_three_weight_benchmark :
    let I : Set ℝ := Set.Ioo 0 1
    let p : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x + 1, fun x ↦ x ^ 2 + 1]
    let g : ℝ → ℝ := fun x ↦ (2 * x + 1) / (x + 2)
    let q : Fin 3 → ℝ → ℝ := fun m x ↦ (x + 2) * p m x
    Real.IsOpenInterval I ∧ ContinuousOn id I ∧ IsStrictMonoOn I id ∧
      ContinuousOn g I ∧ IsStrictMonoOn I g ∧
      IsPosWeightOn I p ∧ IsPosWeightOn I q ∧ (∀ m, ContinuousOn (p m) I) ∧
      ContDiffOn ℝ 1 (p 0 ∘ genInv I id) (id '' I) ∧
      ContDiffOn ℝ 1 (p 1 ∘ genInv I id) (id '' I) ∧
      ContDiffOn ℝ 1 (p 2 ∘ genInv I id) (id '' I) ∧
      ContDiffOn ℝ 1 (g ∘ genInv I id) (id '' I) ∧
      (∀ u ∈ id '' I, deriv (g ∘ genInv I id) u ≠ 0) ∧
      GloballyEqualOn I (bajraktarevicMean I id p) (bajraktarevicMean I g q) := by
  intro I p g q
  have hI : Real.IsOpenInterval I := Real.isOpenInterval_Ioo zero_lt_one
  have hid_m : IsStrictMonoOn I id := isStrictMonoOn_iff.mpr (Or.inl fun _ _ _ _ h ↦ h)
  have hp : IsPosWeightOn I p := isPosWeightOn_iff.mpr fun m x hx ↦ by
    fin_cases m <;> dsimp [p] <;> nlinarith [hx.1, hx.2]
  have hrel : IsCanonicalRelOn I id g p q 2 1 1 2 :=
    isCanonicalRelOn_iff.mpr
      ⟨fun x hx ↦ by dsimp [I] at hx; simp only [id_eq, one_mul]; linarith [hx.1],
       fun x _ ↦ by dsimp [g]; ring, fun m x _ ↦ by dsimp [q]; ring⟩
  have habcd : (2 : ℝ) * 2 ≠ 1 * 1 := by norm_num
  have hq : IsPosWeightOn I q := hrel.isPosWeightOn hp
  have hgm : IsStrictMonoOn I g := hrel.isStrictMonoOn hid_m habcd
  have hg_c1 : ContDiffOn ℝ 1 g I :=
    (((contDiffOn_const (c := (2 : ℝ))).mul contDiffOn_id).add
      (contDiffOn_const (c := (1 : ℝ)))).fun_div
      (contDiffOn_id.add (contDiffOn_const (c := (2 : ℝ))))
      fun x hx ↦ by dsimp [I] at hx; linarith [hx.1]
  have hg_deriv : ∀ u ∈ I, deriv g u = 3 / (u + 2) ^ 2 := fun u hu ↦ by
    have hu_ne : u + 2 ≠ 0 := by dsimp [I] at hu; linarith [hu.1]
    have hd : HasDerivAt g (3 / (u + 2) ^ 2) u := by
      have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 u := by
        simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).add_const (1 : ℝ)
      have hden : HasDerivAt (fun x : ℝ ↦ x + 2) 1 u := by
        simpa using (hasDerivAt_id u).add_const (2 : ℝ)
      refine (hnum.div hden hu_ne).congr_deriv ?_
      field_simp [hu_ne]; ring
    exact hd.deriv
  have hp0_c1 : ContDiffOn ℝ 1 (p 0) I := contDiffOn_const
  have hp1_c1 : ContDiffOn ℝ 1 (p 1) I := contDiffOn_id.add contDiffOn_const
  have hp2_c1 : ContDiffOn ℝ 1 (p 2) I := (contDiffOn_id.pow 2).add contDiffOn_const
  have hginv_eq : ∀ {φ : ℝ → ℝ}, ContDiffOn ℝ 1 φ I → ContDiffOn ℝ 1 (φ ∘ genInv I id) (id '' I) :=
    fun {φ} hφ ↦ by
      rw [Set.image_id]
      exact contDiffOn_one_of_eqOn_open hI.isOpen (fun u hu ↦ by simp [genInv_id hu]) hφ
  refine ⟨hI, continuousOn_id, hid_m, hg_c1.continuousOn, hgm, hp, hq, fun m ↦ ?_,
    hginv_eq hp0_c1, hginv_eq hp1_c1, hginv_eq hp2_c1, hginv_eq hg_c1, fun u hu ↦ ?_,
    globallyEqualOn_of_isCanonicalRelOn (by decide) hI hid_m hp habcd hrel⟩
  · fin_cases m
    · exact hp0_c1.continuousOn
    · exact hp1_c1.continuousOn
    · exact hp2_c1.continuousOn
  · rw [Set.image_id] at hu
    have hev : (g ∘ genInv I id) =ᶠ[𝓝 u] g :=
      Filter.eventually_of_mem (hI.isOpen.mem_nhds hu) fun x hx ↦ by simp [genInv_id hx]
    rw [hev.deriv_eq, hg_deriv u hu]
    have hu_ne : u + 2 ≠ 0 := by dsimp [I] at hu; linarith [hu.1]
    positivity

end Papers.arxiv_2410_16074
