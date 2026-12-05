module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolynomialHull.DegreeOne
public import Papers.arxiv_2403_14529.UnitCircleCriteria

import PaperLib.Geometry.Polygon.Convex.Basic
import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.InteriorSector
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Section 4 (Part 2): Roots of Unity, Small-Gap Estimate, and Near-Boundary Family

Formalization of the unit-circle examples in Section 4 of Marko Slapar, *"Polynomial convexity
with degree bounds"* (`arXiv:2403.14529v1`, lines 582–583):
* **Regular $(n + 1)$-gons (`main.tex:582`)**:
  `zero_mem_polyHullDeg₁_rootsOfUnitySet` and `polyHullDeg₁_rootsOfUnitySet_eq`
  ($\mathcal{P}_n(\zeta_{n+1}) = \zeta_{n+1} \cup \{0\}$).
* **Small-gap estimate (`main.tex:582`)**:
  `two_pi_div_sub_lt_gap_of_mem_polyHullDeg₁`.
* **Near-boundary family (`main.tex:582–583`)**:
  `exists_nearBoundary_circlePts_mem_polyHullDeg₁`, `tendsto_nearBoundary_radius`,
  `exists_circlePts_mem_polyHullDeg₁_of_near_boundary`, and
  `exists_circlePts_small_gap_mem_polyHullDeg₁_of_near_boundary`.

## Source correspondence

In `main.tex` (Section 4, `arXiv:2403.14529v1`):
* Roots of unity and small-gap example (`main.tex:582–583`):
  `Papers.arxiv_2403_14529.zero_mem_polyHullDeg₁_rootsOfUnitySet`,
  `Papers.arxiv_2403_14529.polyHullDeg₁_rootsOfUnitySet_eq`,
  `Papers.arxiv_2403_14529.two_pi_div_sub_lt_gap_of_mem_polyHullDeg₁`,
  `Papers.arxiv_2403_14529.exists_nearBoundary_circlePts_mem_polyHullDeg₁`,
  `Papers.arxiv_2403_14529.tendsto_nearBoundary_radius`,
  `Papers.arxiv_2403_14529.exists_circlePts_mem_polyHullDeg₁_of_near_boundary`,
  `Papers.arxiv_2403_14529.exists_circlePts_small_gap_mem_polyHullDeg₁_of_near_boundary`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_14529

open Complex EuclideanGeometry InnerProductGeometry Polygon Set
open scoped EuclideanGeometry Polynomial Real RealInnerProductSpace Topology

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 4.3: Regular $(n+1)$-Gons and Near-Boundary Family (`main.tex:582–583`) -/

private lemma exp_ofReal_mul_I_ne_one {θ : ℝ} (h0 : 0 < θ) (h2π : θ < 2 * π) :
    Complex.exp ((θ : ℂ) * I) ≠ 1 := fun h1 ↦ by
  have hre : Real.cos θ = 1 := by simpa using congrArg Complex.re h1
  have him : Real.sin θ = 0 := by simpa using congrArg Complex.im h1
  rcases lt_trichotomy θ π with hlt | rfl | hgt
  · exact (Real.sin_pos_of_pos_of_lt_pi h0 hlt).ne' him
  · rw [Real.cos_pi] at hre; norm_num at hre
  · have hsin : Real.sin θ < 0 := by
      rw [show θ = -((2 * π - θ) - 2 * π) by ring, Real.sin_neg, Real.sin_sub_two_pi, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact hsin.ne him

private lemma star_exp_ofReal_mul_I_nb (x : ℝ) :
    star (Complex.exp ((x : ℂ) * I)) = Complex.exp (((-x : ℝ) : ℂ) * I) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp

private lemma im_div_mul_eq_div_normSq_nb {z w : ℂ} (hw : w ≠ 0) (u : ℂ) :
    (z / w * u).im = (z * star w * u).im / ‖w‖ ^ 2 := by
  have hsq : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : z / w * u = (z * star w * u) / ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hsq, eq_div_iff (mul_ne_zero hw (star_ne_zero.mpr hw))]
    field_simp [hw]
  rw [h1, Complex.div_ofReal_im]

/-- For every $n \ge 1$, the origin lies in $\mathcal{P}_n(\zeta_{n+1}) \setminus \zeta_{n+1}$
where $\zeta_{n+1}$ is the set of $(n+1)$-st roots of unity (`main.tex:582`). -/
theorem zero_mem_polyHullDeg₁_rootsOfUnitySet {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) (rootsOfUnitySet n) \ rootsOfUnitySet n := by
  refine ⟨?_, by rintro ⟨k, hk⟩; have := congrArg norm hk; simp at this⟩
  rw [mem_polyHullDeg₁_iff]
  intro P hP c hc
  have hdeg : P.natDegree ≤ n := by exact_mod_cast hP
  let ω : ℂ := Complex.exp (((2 * π / ((n : ℝ) + 1) : ℝ) : ℂ) * I)
  have hω_pow : ∀ k : ℕ,
      Complex.exp (((2 * π * (k : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I) = ω ^ k := fun k ↦ by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hω_n1 : ω ^ (n + 1) = 1 := by
    rw [← Complex.exp_nat_mul, show ((n + 1 : ℕ) : ℂ) * (((2 * π / ((n : ℝ) + 1) : ℝ) : ℂ) * I) =
      2 * (π : ℂ) * I by push_cast; field_simp]
    exact Complex.exp_two_pi_mul_I
  have hsum_eval : ∑ k : Fin (n + 1), P.eval (ω ^ (k : ℕ)) = ((n + 1 : ℕ) : ℂ) * P.eval 0 := by
    simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single 0 (fun m hm hm0 ↦ ?_) (fun h0 ↦ (h0 (Finset.mem_range.mpr
      (Nat.succ_pos n))).elim)]
    · rw [Finset.sum_eq_single (M := ℂ) 0 (fun m _ hm0 ↦ by simp [zero_pow hm0])
        (fun h0 ↦ (h0 (Finset.mem_range.mpr (Nat.succ_pos n))).elim)]
      simp [mul_comm]
    · have hm_lt : m < n + 1 := Finset.mem_range.mp hm
      have hωm_ne : ω ^ m ≠ 1 := by
        rw [← hω_pow m]
        exact exp_ofReal_mul_I_ne_one (by positivity)
          (by rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
              have hm_r : (m : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hm_lt
              nlinarith [Real.pi_pos])
      have hgeom : (∑ k : Fin (n + 1), (ω ^ m) ^ (k : ℕ)) * (ω ^ m - 1) = 0 := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_mul, ← pow_mul, mul_comm m (n + 1), pow_mul,
          hω_n1, one_pow, sub_self]
      have hsum0 : ∑ k : Fin (n + 1), (ω ^ (k : ℕ)) ^ m = 0 := by
        have h0 := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωm_ne)
        exact (Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]).trans h0
      rw [hsum0, mul_zero]
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hnorm_le : ((n + 1 : ℕ) : ℝ) * ‖P.eval 0‖ ≤ ((n + 1 : ℕ) : ℝ) * c := by
    calc ((n + 1 : ℕ) : ℝ) * ‖P.eval 0‖ = ‖((n + 1 : ℕ) : ℂ) * P.eval 0‖ := by
          rw [norm_mul, Complex.norm_natCast]
      _ = ‖∑ k : Fin (n + 1), P.eval (ω ^ (k : ℕ))‖ := by rw [hsum_eval]
      _ ≤ ∑ k : Fin (n + 1), ‖P.eval (ω ^ (k : ℕ))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin (n + 1), c := Finset.sum_le_sum fun k _ ↦
          hc _ ⟨k, by dsimp only; rw [hω_pow k.val]⟩
      _ = ((n + 1 : ℕ) : ℝ) * c := by simp
  exact le_of_mul_le_mul_left hnorm_le hn1_pos

/-- For $n > 1$, the $n$-polynomial hull of the $(n + 1)$-st roots of unity is precisely
$\{0\} \cup \zeta_{n+1}$ (`main.tex:582`). -/
theorem polyHullDeg₁_rootsOfUnitySet_eq {n : ℕ} (hn : 1 < n) :
    polyHullDeg₁ (n : ℕ∞) (rootsOfUnitySet n) = insert 0 (rootsOfUnitySet n) := by
  have h0 := zero_mem_polyHullDeg₁_rootsOfUnitySet (by omega : 1 ≤ n)
  refine Set.Subset.antisymm ?_ (Set.insert_subset_iff.mpr ⟨h0.1, subset_polyHullDeg₁ _ _⟩)
  intro w hw
  by_cases hw_mem : w ∈ rootsOfUnitySet n
  · exact Or.inr hw_mem
  · let ζ : Fin (n + 1) → ℂ := fun k ↦
      Complex.exp (((2 * π * (k : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I)
    have hζ_inj : Function.Injective ζ := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
        · rfl
        · exact (this hij.symm hgt).symm
      exfalso
      have hdiv : ζ j / ζ i = 1 := (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr hij.symm
      rw [show ζ j / ζ i = Complex.exp (((2 * π * ((j.val - i.val : ℕ) : ℝ) /
          ((n : ℝ) + 1) : ℝ) : ℂ) * I) by
        dsimp only [ζ]; rw [← Complex.exp_sub]; congr 1; push_cast
        rw [Nat.cast_sub hlt.le]; ring] at hdiv
      have hdiff_pos : 0 < j.val - i.val := Nat.sub_pos_of_lt hlt
      have hdiff_le : j.val - i.val ≤ n := by have := j.isLt; omega
      exact exp_ofReal_mul_I_ne_one (by positivity)
        (by rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
            have hd : ((j.val - i.val : ℕ) : ℝ) ≤ n := by exact_mod_cast hdiff_le
            nlinarith [Real.pi_pos]) hdiv
    exact Or.inl (subsingleton_polyHullDeg₁_sdiff_range hn hζ_inj ⟨hw, hw_mem⟩ h0)

/-- **Small-gap estimate** (`main.tex:582`): if $w \in \mathcal{P}_n(\{z_0,\dots,z_n\}) \setminus
\{z_0,\dots,z_n\}$ ($n > 1$) and $\Delta_j < \varepsilon$, then every other gap satisfies
$2\pi / n - \varepsilon < \Delta_k$. -/
theorem two_pi_div_sub_lt_gap_of_mem_polyHullDeg₁ {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) {w : ℂ}
    (hw : w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) \ Set.range (circlePts φ))
    {j : Fin (n + 1)} {ε : ℝ} (hj : gap φ j < ε) (k : Fin (n + 1)) (hkj : k ≠ j) :
    2 * π / (n : ℝ) - ε < gap φ k := by
  let s : Finset (Fin (n + 1)) := (Finset.univ.erase j).erase k
  have hcard : s.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hsum_lt : ∑ m ∈ s, gap φ m < ∑ _ ∈ s, (2 * π / (n : ℝ)) :=
    Finset.sum_lt_sum (fun m _ ↦ (gap_lt_two_pi_div_of_mem_polyHullDeg₁ hn hmono hspan hw m).le)
      ⟨m₀, hm₀, gap_lt_two_pi_div_of_mem_polyHullDeg₁ hn hmono hspan hw m₀⟩
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    at hsum_lt
  have htot := sum_gap_eq_two_pi φ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩)] at htot
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hcalc : ((n : ℝ) - 1) * (2 * π / (n : ℝ)) = 2 * π - 2 * π / (n : ℝ) := by field_simp [hn0]
  linarith

/-- **Near-boundary family** (`main.tex:582–583`): for any $n > 1$ and $0 < t < \pi / n$, there
exist $n + 1$ points on $S^1$ with $\varphi_0 = t$, $\varphi_n = 2\pi - t$, $\Delta_n = 2t$, and
real hull witness $r(t) = \cos t - \sin t \tan((n - 1)t / 2) \in (-1, 1)$ in
$\mathcal{P}_n(\{z_0,\dots,z_n\}) \setminus \{z_0,\dots,z_n\}$. -/
theorem exists_nearBoundary_circlePts_mem_polyHullDeg₁ {n : ℕ} (hn : 1 < n) {t : ℝ}
    (ht0 : 0 < t) (htn : t < π / (n : ℝ)) :
    let r : ℝ := Real.cos (((n : ℝ) + 1) / 2 * t) / Real.cos (((n : ℝ) - 1) / 2 * t)
    ∃ φ : Fin (n + 1) → ℝ, StrictMono φ ∧ φ 0 = t ∧ φ (Fin.last n) = 2 * π - t ∧
      φ (Fin.last n) - φ 0 < 2 * π ∧ gap φ (Fin.last n) = 2 * t ∧ r ∈ Set.Ioo (-1) 1 ∧
      (t < π / ((n : ℝ) + 1) → 0 < r) ∧
      r = Real.cos t - Real.sin t * Real.tan (((n : ℝ) - 1) / 2 * t) ∧
      (r : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) \ Set.range (circlePts φ) := by
  intro r
  set α := ((n : ℝ) - 1) / 2 * t
  set γ := ((n : ℝ) + 1) / 2 * t
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hnt_lt : (n : ℝ) * t < π := by have h := (lt_div_iff₀ hn_pos).mp htn; linarith
  have hα_pos : 0 < α := mul_pos (by linarith) ht0
  have hα_lt : α < π / 2 := by dsimp only [α]; nlinarith
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hr_tan : r = Real.cos t - Real.sin t * Real.tan α := by
    dsimp only [r]
    rw [show ((n : ℝ) - 1) / 2 * t = α from rfl, Real.tan_eq_sin_div_cos,
      show ((n : ℝ) + 1) / 2 * t = t + α by dsimp only [α]; ring, Real.cos_add]
    field_simp [hcosα.ne']
  have hγ_gt_α : α < γ := by dsimp only [α, γ]; linarith
  have hγ_lt_πα : γ < π - α := by dsimp only [α, γ]; linarith
  have hr_ioo : r ∈ Set.Ioo (-1) 1 := by
    have h1 := Real.strictAntiOn_cos ⟨hα_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ hγ_gt_α
    have h2 := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hγ_lt_πα
    rw [Real.cos_pi_sub] at h2
    exact ⟨by dsimp only [r]; rw [lt_div_iff₀ hcosα]; linarith,
      by dsimp only [r]; rw [div_lt_one hcosα]; exact h1⟩
  have hr_pos_of : t < π / ((n : ℝ) + 1) → 0 < r := fun ht' ↦ by
    have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
    have hγ_lt2 : γ < π / 2 := by
      have h1 : t * ((n : ℝ) + 1) < π := (lt_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mp ht'
      dsimp only [γ]; linarith
    have hγ_gt_neg : -(π / 2) < γ := (neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hγ_pos
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨hγ_gt_neg, hγ_lt2⟩) hcosα
  have ht_lt_pi2 : t < π / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : π / (n : ℝ) ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) this
    linarith
  have ht_le_2pt : t ≤ 2 * π - t := by linarith [Real.pi_pos]
  let f : ℝ → ℂ := fun θ ↦ (r : ℂ) - Complex.exp ((θ : ℂ) * I)
  have hf_slit : ∀ θ ∈ Set.Icc t (2 * π - t), f θ ∈ Complex.slitPlane := fun θ hθ ↦ by
    have h0 : 0 < θ := lt_of_lt_of_le ht0 hθ.1
    have h2π : θ < 2 * π := lt_of_le_of_lt hθ.2 (by linarith)
    rw [Complex.mem_slitPlane_iff]
    rcases lt_trichotomy θ π with hlt | rfl | hgt
    · right; simp [f, (Real.sin_pos_of_pos_of_lt_pi h0 hlt).ne']
    · left; simp [f]; linarith [hr_ioo.1]
    · right
      have hsin : Real.sin θ < 0 := by
        rw [show θ = -((2 * π - θ) - 2 * π) by ring, Real.sin_neg, Real.sin_sub_two_pi,
          neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      simp [f, hsin.ne]
  let β : ℝ → ℝ := fun θ ↦ π + (f θ).arg
  let F : ℝ → ℝ := fun θ ↦ β θ + ((n : ℝ) - 1) / 2 * θ
  have hf_cont : Continuous f :=
    continuous_const.sub (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal).mul continuous_const))
  have hβ_cont : ContinuousOn β (Set.Icc t (2 * π - t)) :=
    continuousOn_const.add (Complex.continuousOn_arg.comp hf_cont.continuousOn hf_slit)
  have hF_cont : ContinuousOn F (Set.Icc t (2 * π - t)) :=
    hβ_cont.add (continuousOn_const.mul continuousOn_id)
  have hβ_deriv : ∀ θ ∈ Set.Ioo t (2 * π - t),
      HasDerivAt β ((1 - r * Real.cos θ) / ‖f θ‖ ^ 2) θ := fun θ hθ ↦ by
    have hθ_icc : θ ∈ Set.Icc t (2 * π - t) := Set.Ioo_subset_Icc_self hθ
    have hfd : HasDerivAt f (-(Complex.exp ((θ : ℂ) * I) * I)) θ := by
      have h := ((Complex.hasDerivAt_exp _).comp θ
        ((hasDerivAt_id θ).ofReal_comp.mul_const I)).const_sub (r : ℂ)
      simpa [f, Function.comp_def] using h
    have hargd : HasDerivAt (fun x ↦ (f x).arg)
        ((-(Complex.exp ((θ : ℂ) * I) * I) / f θ).im) θ := by
      have hc := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hfd.clog_real (hf_slit θ hθ_icc))
      simpa only [Function.comp_def, Complex.log_im, Complex.imCLM_apply] using hc
    have hne : f θ ≠ 0 := Complex.slitPlane_ne_zero (hf_slit θ hθ_icc)
    have him_eq : (-(Complex.exp ((θ : ℂ) * I) * I) / f θ).im =
        (1 - r * Real.cos θ) / ‖f θ‖ ^ 2 := by
      have h1 : (-(Complex.exp ((θ : ℂ) * I) * I) / f θ) =
          (-(Complex.exp ((θ : ℂ) * I) * I) / f θ) * 1 := (mul_one _).symm
      rw [h1, im_div_mul_eq_div_normSq_nb hne, mul_one]
      congr 1
      have hst : star (f θ) = (r : ℂ) - Complex.exp (((-θ : ℝ) : ℂ) * I) := by
        rw [show f θ = (r : ℂ) - Complex.exp ((θ : ℂ) * I) from rfl, star_sub,
          star_exp_ofReal_mul_I_nb, Complex.star_def, Complex.conj_ofReal]
      have hprod_exp : Complex.exp ((θ : ℂ) * I) * I * Complex.exp (((-θ : ℝ) : ℂ) * I) = I := by
        rw [mul_right_comm, ← Complex.exp_add]; simp
      rw [hst, mul_sub, neg_mul, neg_mul, sub_neg_eq_add, hprod_exp]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
    exact ((hasDerivAt_const θ π).add hargd).congr_deriv ((zero_add _).trans him_eq)
  have hβ_mono : StrictMonoOn β (Set.Icc t (2 * π - t)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hβ_cont fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    rw [(hβ_deriv θ hθ).deriv]
    have hrcos : r * Real.cos θ < 1 := by
      have h1 : |r * Real.cos θ| < 1 := by
        rw [abs_mul]
        calc |r| * |Real.cos θ| ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ)
              (abs_nonneg r)
          _ = |r| := mul_one _
          _ < 1 := abs_lt.mpr hr_ioo
      exact (le_abs_self _).trans_lt h1
    exact div_pos (sub_pos.mpr hrcos) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (Complex.slitPlane_ne_zero (hf_slit θ (Set.Ioo_subset_Icc_self hθ)))))
  have hF_mono : StrictMonoOn F (Set.Icc t (2 * π - t)) := fun x hx y hy hxy ↦ by
    have hβxy := hβ_mono hx hy hxy
    have h2 : ((n : ℝ) - 1) / 2 * x < ((n : ℝ) - 1) / 2 * y :=
      mul_lt_mul_of_pos_left hxy (by linarith)
    dsimp only [F]; linarith
  have hft_eq : f t =
      ((Real.sin t / Real.cos α : ℝ) : ℂ) * Complex.exp (((-(π / 2 + α) : ℝ) : ℂ) * I) := by
    apply Complex.ext
    · simp only [f, Complex.sub_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero, Real.cos_neg, Real.cos_add, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      rw [hr_tan, Real.tan_eq_sin_div_cos]; field_simp [hcosα.ne']; ring
    · simp only [f, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.exp_ofReal_mul_I_im,
        Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, Real.sin_neg, Real.sin_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      field_simp [hcosα.ne']
  have hf2_eq : f (2 * π - t) =
      ((Real.sin t / Real.cos α : ℝ) : ℂ) * Complex.exp (((π / 2 + α : ℝ) : ℂ) * I) := by
    apply Complex.ext
    · simp only [f, Complex.sub_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero, Real.cos_two_pi_sub, Real.cos_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [hr_tan, Real.tan_eq_sin_div_cos]; field_simp [hcosα.ne']; ring
    · simp only [f, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.exp_ofReal_mul_I_im,
        Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, Real.sin_two_pi_sub, Real.sin_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      field_simp [hcosα.ne']
  have hsincos : 0 < Real.sin t / Real.cos α :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)) hcosα
  have hβt : β t = π / 2 - α := by
    dsimp only [β]
    rw [hft_eq, Complex.arg_real_mul _ hsincos, Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
    ring
  have hβ2 : β (2 * π - t) = 3 * π / 2 + α := by
    dsimp only [β]
    rw [hf2_eq, Complex.arg_real_mul _ hsincos, Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
    ring
  have hFt : F t = π / 2 := by dsimp only [F]; rw [hβt]; dsimp only [α]; ring
  have hF2 : F (2 * π - t) = π / 2 + (n : ℝ) * π := by
    dsimp only [F]; rw [hβ2]; dsimp only [α]; ring
  have hex_θ : ∀ k : Fin (n + 1), ∃ θ ∈ Set.Icc t (2 * π - t),
      F θ = π / 2 + (k : ℝ) * π ∧ (k = 0 → θ = t) ∧ (k = Fin.last n → θ = 2 * π - t) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨t, Set.left_mem_Icc.mpr ht_le_2pt, by simp [hFt], fun _ ↦ rfl,
        fun h ↦ by have h1 := congrArg Fin.val h; simp at h1; omega⟩
    · by_cases hkn : k = Fin.last n
      · subst hkn; exact ⟨2 * π - t, Set.right_mem_Icc.mpr ht_le_2pt, by simp [hF2],
          fun h ↦ (hk0 h).elim, fun _ ↦ rfl⟩
      · have hk_pos : (0 : ℝ) < k.val :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h))
        have hk_lt : (k.val : ℝ) < n := by
          exact_mod_cast lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun h ↦ hkn (Fin.ext h)
        have hmem_ioo : π / 2 + (k : ℝ) * π ∈ Set.Ioo (F t) (F (2 * π - t)) := by
          rw [hFt, hF2]; exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        obtain ⟨θ, hθ_ioo, hθ_eq⟩ := intermediate_value_Ioo ht_le_2pt hF_cont hmem_ioo
        exact ⟨θ, Set.Ioo_subset_Icc_self hθ_ioo, hθ_eq, fun h ↦ (hk0 h).elim, fun h ↦ (hkn h).elim⟩
  choose φ hφ_icc hφ_F hφ_0 hφ_last using hex_θ
  have hmono : StrictMono φ := fun a b hab ↦ by
    by_contra! hle
    have hF_le := hF_mono.monotoneOn (hφ_icc b) (hφ_icc a) hle
    rw [hφ_F a, hφ_F b] at hF_le
    have hab_r : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    nlinarith [Real.pi_pos]
  have hφ0 : φ 0 = t := hφ_0 0 rfl
  have hφn : φ (Fin.last n) = 2 * π - t := hφ_last (Fin.last n) rfl
  have hspan : φ (Fin.last n) - φ 0 < 2 * π := by rw [hφ0, hφn]; linarith
  have hgap_last : gap φ (Fin.last n) = 2 * t := by
    rw [gap_apply, nextAngle_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hφ0, hφn]; ring
  have hw_not : (r : ℂ) ∉ Set.range (circlePts φ) := by
    rintro ⟨i, hi⟩
    have hnorm := congrArg norm hi
    rw [Complex.norm_real, norm_circlePts, Real.norm_eq_abs] at hnorm
    linarith [abs_lt.mpr hr_ioo]
  have hsub_repr : ∀ θ ∈ Set.Icc t (2 * π - t),
      Complex.exp ((θ : ℂ) * I) - (r : ℂ) =
        ((‖f θ‖ : ℝ) : ℂ) * Complex.exp ((β θ : ℂ) * I) := fun θ _ ↦ by
    have h1 : Complex.exp ((θ : ℂ) * I) - (r : ℂ) = -f θ := by simp [f]
    rw [h1]; conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (f θ)]
    rw [show β θ = (f θ).arg + π from add_comm _ _, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I]
    ring
  have hf_ne_icc : ∀ θ ∈ Set.Icc t (2 * π - t), 0 < ‖f θ‖ := fun θ hθ ↦
    norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hf_slit θ hθ))
  have hangle_eq : ∀ j : Fin (n + 1), j ≠ Fin.last n →
      0 < ((circlePts φ (finRotate (n + 1) j) - (r : ℂ)) / (circlePts φ j - (r : ℂ))).im ∧
      ∠ (circlePts φ j) (r : ℂ) (circlePts φ (finRotate (n + 1) j)) =
        π - ((n : ℝ) - 1) * gap φ j / 2 := fun j hj ↦ by
    have hj_lt : j.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun h ↦ hj (Fin.ext h)
    let j1 : Fin (n + 1) := ⟨j.val + 1, by omega⟩
    have hrot : finRotate (n + 1) j = j1 :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by omega))
    have hj_lt1 : j < j1 := Fin.lt_def.mpr (by simp [j1])
    have hgap_j : gap φ j = φ j1 - φ j := by
      rw [gap_apply, nextAngle_apply, ite_eq_right_iff.mpr fun h ↦ (hj h).elim, hrot]
    have hF_diff : F (φ j1) - F (φ j) = π := by
      rw [hφ_F j1, hφ_F j]; simp [j1]; ring
    have hβ_diff : β (φ j1) - β (φ j) = π - ((n : ℝ) - 1) * gap φ j / 2 := by
      dsimp only [F] at hF_diff; rw [hgap_j]; linarith
    have hβ_pos : 0 < β (φ j1) - β (φ j) :=
      sub_pos.mpr (hβ_mono (hφ_icc j) (hφ_icc j1) (hmono hj_lt1))
    have hgap_pos : 0 < gap φ j := by rw [hgap_j]; exact sub_pos.mpr (hmono hj_lt1)
    have hβ_lt : β (φ j1) - β (φ j) < π := by
      rw [hβ_diff]; linarith [mul_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1) hgap_pos]
    have hquot : (circlePts φ (finRotate (n + 1) j) - (r : ℂ)) / (circlePts φ j - (r : ℂ)) =
        ((‖f (φ j1)‖ / ‖f (φ j)‖ : ℝ) : ℂ) *
          Complex.exp (((β (φ j1) - β (φ j) : ℝ) : ℂ) * I) := by
      rw [hrot, circlePts_apply, circlePts_apply, hsub_repr _ (hφ_icc j1), hsub_repr _ (hφ_icc j),
        mul_div_mul_comm, ← Complex.exp_sub]
      congr 1
      · push_cast; rfl
      · congr 1; push_cast; ring
    have hpos_r : 0 < ‖f (φ j1)‖ / ‖f (φ j)‖ :=
      div_pos (hf_ne_icc _ (hφ_icc j1)) (hf_ne_icc _ (hφ_icc j))
    have him : 0 < ((circlePts φ (finRotate (n + 1) j) - (r : ℂ)) /
        (circlePts φ j - (r : ℂ))).im := by
      rw [hquot, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_pos hpos_r (Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt)
    refine ⟨him, ?_⟩
    rw [angle_eq_arg_of_im_pos him, hquot, Complex.arg_real_mul _ hpos_r, Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith, hβ_lt.le⟩, hβ_diff]
  let P : Polygon ℂ (n + 1) := ⟨circlePts φ⟩
  have hP := circlePts_isStrictlyPosConvex hn hmono hspan
  have hw_int : (r : ℂ) ∈ interior (P.hull ℝ) := by
    rw [hP.interior_hull_eq_iInter_openEdgeHalfPlane, Set.mem_iInter]
    intro j
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    have hnd : P (finRotate (n + 1) j) - P j ≠ 0 :=
      vsub_ne_zero.mpr (hP.isWeaklyPosConvex.hasNondegenerateEdges j).symm
    rw [areaForm_complex_pos_iff_im_div_pos hnd]
    by_cases hj : j = Fin.last n
    · subst hj
      have h0 : finRotate (n + 1) (Fin.last n) = 0 := finRotate_last
      have hdz : P 0 - P (Fin.last n) = ((2 * Real.sin t : ℝ) : ℂ) * I := by
        change circlePts φ 0 - circlePts φ (Fin.last n) = _
        rw [circlePts_apply, circlePts_apply, hφ0, hφn]
        apply Complex.ext <;>
          simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_two_pi_sub,
            Real.sin_two_pi_sub] <;>
          ring
      have hrz : (r : ℂ) - P (Fin.last n) =
          ((r - Real.cos t : ℝ) : ℂ) + (Real.sin t : ℂ) * I := by
        change (r : ℂ) - circlePts φ (Fin.last n) = _
        rw [circlePts_apply, hφn]
        apply Complex.ext <;>
          simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Real.cos_two_pi_sub, Real.sin_two_pi_sub] <;>
          ring
      rw [h0, hrz, hdz]
      have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
      have hquo : (((r - Real.cos t : ℝ) : ℂ) + (Real.sin t : ℂ) * I) /
          (((2 * Real.sin t : ℝ) : ℂ) * I) =
          ((1 / 2 : ℝ) : ℂ) + (((Real.cos t - r) / (2 * Real.sin t) : ℝ) : ℂ) * I := by
        have h2s : ((2 * Real.sin t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        rw [div_eq_iff (mul_ne_zero h2s I_ne_zero)]
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, sub_zero, add_zero, mul_one] <;>
          field_simp [hsin_t.ne'] <;> ring
      rw [hquo, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.I_im, mul_one]
      have hr_lt_cos : r < Real.cos t := by
        rw [hr_tan]
        have htan : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
        nlinarith
      exact div_pos (sub_pos.mpr hr_lt_cos) (by positivity)
    · exact (im_div_sub_pos_iff (hP.isWeaklyPosConvex.hasNondegenerateEdges j)).mp
        (hangle_eq j hj).1
  have hw_conv : (r : ℂ) ∈ convexHull ℝ (Set.range (circlePts φ)) := interior_subset hw_int
  refine ⟨φ, hmono, hφ0, hφn, hspan, hgap_last, hr_ioo, hr_pos_of, hr_tan, ?_, hw_not⟩
  exact (mem_polyHullDeg₁_circle_iff_angles_erase hn hmono hspan (Fin.last n) hw_conv hw_not).mpr
    fun j hj ↦ (hangle_eq j hj).2

/-- As $t \to 0^+$, the near-boundary hull witness $r(t)$ converges to $1 \in S^1$
(`main.tex:582–583`). -/
theorem tendsto_nearBoundary_radius {n : ℕ} :
    Filter.Tendsto
      (fun t : ℝ ↦ Real.cos (((n : ℝ) + 1) / 2 * t) / Real.cos (((n : ℝ) - 1) / 2 * t))
      (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt
      (fun t : ℝ ↦ Real.cos (((n : ℝ) + 1) / 2 * t) / Real.cos (((n : ℝ) - 1) / 2 * t)) 0 := by
    refine ContinuousAt.div ?_ ?_ (by simp) <;> fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma rotate_circlePts_angles {n : ℕ} {ψ : Fin (n + 1) → ℝ}
    (hmono : StrictMono ψ) (h0 : 0 ≤ ψ 0) (h2π : ψ (Fin.last n) < 2 * π)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2π : θ < 2 * π) :
    ∃ φ : Fin (n + 1) → ℝ, StrictMono φ ∧ 0 ≤ φ 0 ∧ φ (Fin.last n) < 2 * π ∧
      Set.range (circlePts φ) =
        (fun z ↦ Complex.exp ((θ : ℂ) * I) * z) '' Set.range (circlePts ψ) ∧
      ∃ j : Fin (n + 1), gap φ j = gap ψ (Fin.last n) := by
  by_cases hwrap : ψ (Fin.last n) + θ < 2 * π
  · let φ : Fin (n + 1) → ℝ := fun i ↦ ψ i + θ
    refine ⟨φ, fun _ _ hab ↦ by dsimp [φ]; linarith [hmono hab], add_nonneg h0 hθ0, hwrap, ?_,
      Fin.last n, ?_⟩
    · have hpt : ∀ i : Fin (n + 1),
          Complex.exp ((φ i : ℂ) * I) = Complex.exp ((θ : ℂ) * I) * Complex.exp ((ψ i : ℂ) * I) :=
        fun i ↦ by dsimp [φ]; rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]
      ext z
      simp only [Set.mem_range, Set.mem_image, circlePts_apply]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨Complex.exp ((ψ i : ℂ) * I), ⟨i, rfl⟩, (hpt i).symm⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, hpt i⟩
    · simp only [gap_apply, nextAngle_apply, ↓reduceIte, φ]
      ring
  · have hge : 2 * π ≤ ψ (Fin.last n) + θ := not_lt.mp hwrap
    let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i ↦ 2 * π ≤ ψ i + θ)
    have hS_ne : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
    let k : Fin (n + 1) := S.min' hS_ne
    have hk_ge : 2 * π ≤ ψ k + θ := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hk_lt : ∀ i : Fin (n + 1), i < k → ψ i + θ < 2 * π := fun i hi ↦ by
      by_contra! hle
      exact (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)).not_gt hi
    have hle_iff : ∀ i : Fin (n + 1), k ≤ i + k ↔ i.val + k.val < n + 1 := fun i ↦ by
      rw [Fin.le_def, Fin.val_add]
      by_cases hik : i.val + k.val < n + 1
      · rw [Nat.mod_eq_of_lt hik]
        exact ⟨fun _ ↦ hik, fun _ ↦ Nat.le_add_left _ _⟩
      · have hsub : (i.val + k.val) % (n + 1) = i.val + k.val - (n + 1) := by
          have hlt : i.val + k.val < 2 * (n + 1) := by have := i.isLt; have := k.isLt; omega
          rw [Nat.mod_eq_sub_mod (not_lt.mp hik), Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        have := i.isLt
        omega
    let φ : Fin (n + 1) → ℝ := fun i ↦
      if k ≤ i + k then ψ (i + k) + θ - 2 * π else ψ (i + k) + θ
    have hφ_mono : StrictMono φ := fun a b hab ↦ by
      have hab_val : a.val < b.val := hab
      by_cases ha : a.val + k.val < n + 1 <;> by_cases hb : b.val + k.val < n + 1
      · have hak : k ≤ a + k := (hle_iff a).mpr ha
        have hbk : k ≤ b + k := (hle_iff b).mpr hb
        have hlt_ab : a + k < b + k := by
          rw [Fin.lt_def, Fin.val_add, Fin.val_add, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
          omega
        simp only [φ, hak, hbk, ↓reduceIte]
        linarith [hmono hlt_ab]
      · have hak : k ≤ a + k := (hle_iff a).mpr ha
        have hbk : ¬ k ≤ b + k := fun h ↦ hb ((hle_iff b).mp h)
        simp only [φ, hak, hbk, ↓reduceIte]
        have ha_le : ψ (a + k) ≤ ψ (Fin.last n) := hmono.monotone (Fin.le_last _)
        have hb_ge : ψ 0 ≤ ψ (b + k) := hmono.monotone (Fin.zero_le _)
        linarith
      · exact absurd (lt_of_le_of_lt (by omega) hb) ha
      · have hak : ¬ k ≤ a + k := fun h ↦ ha ((hle_iff a).mp h)
        have hbk : ¬ k ≤ b + k := fun h ↦ hb ((hle_iff b).mp h)
        have hlt_ab : a + k < b + k := by
          have ha2 : a.val + k.val < 2 * (n + 1) := by have := a.isLt; have := k.isLt; omega
          have hb2 : b.val + k.val < 2 * (n + 1) := by have := b.isLt; have := k.isLt; omega
          rw [Fin.lt_def, Fin.val_add, Fin.val_add,
            Nat.mod_eq_sub_mod (not_lt.mp ha), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (not_lt.mp hb), Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [φ, hak, hbk, ↓reduceIte]
        linarith [hmono hlt_ab]
    have hφ0 : 0 ≤ φ 0 := by
      have h0_eq : φ 0 = ψ k + θ - 2 * π := by
        dsimp only [φ]
        rw [zero_add, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
      linarith
    have hφ_last : φ (Fin.last n) < 2 * π := by
      by_cases hk0 : k = 0
      · have hlast_eq : φ (Fin.last n) = ψ (Fin.last n) + θ - 2 * π := by
          dsimp only [φ]
          rw [hk0, add_zero, ite_eq_left_iff.mpr fun h ↦ (h (Fin.zero_le _)).elim]
        linarith
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        have hnot : ¬ k ≤ Fin.last n + k := by
          rw [hle_iff, Fin.val_last]; omega
        have hlt_k : Fin.last n + k < k := by
          rw [Fin.lt_def, Fin.val_add, Fin.val_last]
          have h2 : n + k.val < 2 * (n + 1) := by have := k.isLt; omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hlast_eq : φ (Fin.last n) = ψ (Fin.last n + k) + θ := by
          dsimp only [φ]
          rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
        rw [hlast_eq]
        exact hk_lt _ hlt_k
    have hpt : ∀ i : Fin (n + 1),
        circlePts φ i = Complex.exp ((θ : ℂ) * I) * circlePts ψ (i + k) := fun i ↦ by
      rw [circlePts_apply, circlePts_apply]
      dsimp only [φ]
      split_ifs
      · rw [Complex.ofReal_sub, Complex.ofReal_add, sub_mul, add_mul, Complex.exp_sub,
          Complex.exp_add]
        push_cast
        rw [Complex.exp_two_pi_mul_I, div_one, mul_comm (Complex.exp _)]
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm (Complex.exp _)]
    have hrange : Set.range (circlePts φ) =
        (fun z ↦ Complex.exp ((θ : ℂ) * I) * z) '' Set.range (circlePts ψ) := by
      ext z
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨circlePts ψ (i + k), ⟨i + k, rfl⟩, (hpt i).symm⟩
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
        exact ⟨m - k, by rw [hpt (m - k), sub_add_cancel]⟩
    refine ⟨φ, hφ_mono, hφ0, hφ_last, hrange, ?_⟩
    by_cases hk0 : k = 0
    · refine ⟨Fin.last n, ?_⟩
      have h0_eq : φ 0 = ψ 0 + θ - 2 * π := by
        dsimp only [φ]; rw [zero_add, hk0, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
      have hlast_eq : φ (Fin.last n) = ψ (Fin.last n) + θ - 2 * π := by
        dsimp only [φ]; rw [hk0, add_zero, ite_eq_left_iff.mpr fun h ↦ (h (Fin.zero_le _)).elim]
      rw [gap_apply, nextAngle_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        gap_apply, nextAngle_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, h0_eq, hlast_eq]
      ring
    · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      have hk_le_n : k.val ≤ n := Nat.le_of_lt_succ k.isLt
      let j : Fin (n + 1) := ⟨n - k.val, by omega⟩
      have hj_ne : j ≠ Fin.last n := fun h ↦ by
        have := congrArg Fin.val h
        simp only [j, Fin.val_last] at this
        omega
      have hj_rot : finRotate (n + 1) j = ⟨n - k.val + 1, by omega⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt (by dsimp [j]; omega))
      have hj_k : j + k = Fin.last n := by
        ext; rw [Fin.val_add, Fin.val_last]; dsimp [j]; rw [Nat.sub_add_cancel hk_le_n]
        exact Nat.mod_eq_of_lt (Nat.lt_succ_self n)
      have hrot_k : finRotate (n + 1) j + k = 0 := by
        ext
        rw [Fin.val_add, Fin.val_zero, hj_rot]
        dsimp
        rw [show n - k.val + 1 + k.val = (n - k.val + k.val) + 1 by ring,
          Nat.sub_add_cancel hk_le_n, Nat.mod_self]
      have hj_eq : φ j = ψ (Fin.last n) + θ - 2 * π := by
        dsimp only [φ]
        rw [hj_k, ite_eq_left_iff.mpr fun h ↦ (h (Fin.le_last k)).elim]
      have hrot_eq : φ (finRotate (n + 1) j) = ψ 0 + θ := by
        dsimp only [φ]
        rw [hrot_k, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr (Fin.pos_of_ne_zero hk0) h).elim]
      refine ⟨j, ?_⟩
      rw [gap_apply, nextAngle_apply, ite_eq_right_iff.mpr fun h ↦ (hj_ne h).elim,
        gap_apply, nextAngle_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hj_eq, hrot_eq]
      ring

private lemma exists_circlePts_mem_polyHullDeg₁_of_le_t0 {n : ℕ} (hn : 1 < n)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀_lt : t₀ < π / ((n : ℝ) + 1)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ w : ℂ, δ ≤ ‖w‖ → ‖w‖ < 1 →
      ∃ (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)),
        StrictMono φ ∧ 0 ≤ φ 0 ∧ φ (Fin.last n) < 2 * π ∧
        gap φ j ≤ 2 * t₀ ∧
        w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) \ Set.range (circlePts φ) := by
  let rFun : ℝ → ℝ := fun t ↦ Real.cos (((n : ℝ) + 1) / 2 * t) / Real.cos (((n : ℝ) - 1) / 2 * t)
  let δ : ℝ := rFun t₀
  have ht₀_n : t₀ < π / (n : ℝ) := lt_of_lt_of_le ht₀_lt
    (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith))
  obtain ⟨_, _, _, _, _, _, hδ_ioo, hδ_pos_fn, _, _, _⟩ :=
    exists_nearBoundary_circlePts_mem_polyHullDeg₁ hn ht₀0 ht₀_n
  have hδ_pos : 0 < δ := hδ_pos_fn ht₀_lt
  have hδ_lt1 : δ < 1 := hδ_ioo.2
  refine ⟨δ, hδ_pos, hδ_lt1, fun w hw_ge hw_lt ↦ ?_⟩
  have hcos_pos : ∀ s ∈ Set.Icc 0 t₀, 0 < Real.cos (((n : ℝ) - 1) / 2 * s) := fun s hs ↦ by
    have hs_ge : -(π / 2) < ((n : ℝ) - 1) / 2 * s := by
      have h1 : (0 : ℝ) ≤ ((n : ℝ) - 1) / 2 * s := by
        have : (1 : ℝ) < n := by exact_mod_cast hn
        exact mul_nonneg (by linarith) hs.1
      linarith [Real.pi_pos]
    have hs_lt : ((n : ℝ) - 1) / 2 * s < π / 2 := by
      have h1 : (1 : ℝ) < n := by exact_mod_cast hn
      have h2 : ((n : ℝ) - 1) / 2 * s ≤ ((n : ℝ) - 1) / 2 * t₀ :=
        mul_le_mul_of_nonneg_left hs.2 (by linarith)
      have h3 : ((n : ℝ) - 1) / 2 * t₀ < ((n : ℝ) + 1) / 2 * (π / ((n : ℝ) + 1)) := by
        have hlt1 : ((n : ℝ) - 1) / 2 < ((n : ℝ) + 1) / 2 := by linarith
        have hpos1 : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
        nlinarith [ht₀_lt]
      have h4 : ((n : ℝ) + 1) / 2 * (π / ((n : ℝ) + 1)) = π / 2 := by
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1]
      linarith
    exact Real.cos_pos_of_mem_Ioo ⟨hs_ge, hs_lt⟩
  have hr_cont : ContinuousOn rFun (Set.Icc 0 t₀) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ (hcos_pos s hs).ne'
  have hr0 : rFun 0 = 1 := by simp [rFun]
  have hw_mem : ‖w‖ ∈ Set.Icc (rFun t₀) (rFun 0) := ⟨hw_ge, by rw [hr0]; exact hw_lt.le⟩
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc' ht₀0.le hr_cont hw_mem
  have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, hr0] at ht_eq; linarith
  have ht0 : 0 < t := lt_of_le_of_ne ht_icc.1 ht_ne0.symm
  have htn : t < π / (n : ℝ) := lt_of_le_of_lt ht_icc.2 ht₀_n
  obtain ⟨ψ, hψ_mono, hψ0, hψn, _, hψ_gap, _, _, _, hψ_hull⟩ :=
    exists_nearBoundary_circlePts_mem_polyHullDeg₁ hn ht0 htn
  have hψ_hull' :
      (‖w‖ : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts ψ)) \ Set.range (circlePts ψ) := by
    simpa [rFun, ht_eq] using hψ_hull
  have hw_ne0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let θ : ℝ := if 0 ≤ w.arg then w.arg else w.arg + 2 * π
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]; split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
  have hθ2π : θ < 2 * π := by
    dsimp only [θ]; split_ifs with h
    · linarith [Complex.arg_le_pi w, Real.pi_pos]
    · linarith [not_le.mp h]
  have hw_polar : Complex.exp ((θ : ℂ) * I) * (‖w‖ : ℂ) = w := by
    have hexp : Complex.exp ((θ : ℂ) * I) = Complex.exp ((w.arg : ℂ) * I) := by
      dsimp only [θ]; split_ifs
      · rfl
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        push_cast; rw [Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨φ, hφ_mono, hφ0, hφn, hφ_range, j, hj_gap⟩ :=
    rotate_circlePts_angles hψ_mono (by rw [hψ0]; exact ht0.le)
      (by rw [hψn]; linarith) hθ0 hθ2π
  let a : ℂ := Complex.exp ((θ : ℂ) * I)
  have ha_ne : a ≠ 0 := Complex.exp_ne_zero _
  have hw_hull : w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) := by
    have haff := (mem_polyHullDeg₁_image_affine (d := (n : ℕ∞)) (K := Set.range (circlePts ψ))
      (a := a) (b := 0) ha_ne (z := (‖w‖ : ℂ))).mpr hψ_hull'.1
    simpa only [add_zero, hw_polar, ← hφ_range, a] using haff
  have hw_not : w ∉ Set.range (circlePts φ) := by
    rw [hφ_range]
    rintro ⟨z, hz, hzw⟩
    have hza : a * z = a * (‖w‖ : ℂ) := hzw.trans hw_polar.symm
    exact hψ_hull'.2 ((mul_left_cancel₀ ha_ne hza) ▸ hz)
  refine ⟨φ, j, hφ_mono, hφ0, hφn, ?_, hw_hull, hw_not⟩
  rw [hj_gap, hψ_gap]
  linarith [ht_icc.2]

/-- **Universal near-boundary existence** (`main.tex:582–583`): for any $n > 1$, there exists
$\delta < 1$ such that every $w \in \mathbb{C}$ with $\delta \le \|w\| < 1$ lies in
$\mathcal{P}_n(\{z_0,\dots,z_n\}) \setminus \{z_0,\dots,z_n\}$ for some $(n + 1)$-tuple
$z_j = e^{i\varphi_j}$ with $0 \le \varphi_0 < \dots < \varphi_n < 2\pi$. -/
theorem exists_circlePts_mem_polyHullDeg₁_of_near_boundary {n : ℕ} (hn : 1 < n) :
    ∃ δ : ℝ, δ < 1 ∧ ∀ w : ℂ, δ ≤ ‖w‖ → ‖w‖ < 1 →
      ∃ φ : Fin (n + 1) → ℝ, StrictMono φ ∧ 0 ≤ φ 0 ∧ φ (Fin.last n) < 2 * π ∧
        w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) \ Set.range (circlePts φ) := by
  let t₀ : ℝ := π / (2 * ((n : ℝ) + 1))
  have ht₀0 : 0 < t₀ := by dsimp only [t₀]; positivity
  have ht₀_lt : t₀ < π / ((n : ℝ) + 1) := by
    dsimp only [t₀]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2n1 : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
    nlinarith [div_mul_cancel₀ π hn1.ne', div_mul_cancel₀ π h2n1]
  obtain ⟨δ, _, hδ_lt1, hmain⟩ := exists_circlePts_mem_polyHullDeg₁_of_le_t0 hn ht₀0 ht₀_lt
  refine ⟨δ, hδ_lt1, fun w hw_ge hw_lt ↦ ?_⟩
  obtain ⟨φ, _, hφ_mono, hφ0, hφn, _, hw_hull⟩ := hmain w hw_ge hw_lt
  exact ⟨φ, hφ_mono, hφ0, hφn, hw_hull⟩

/-- **Near-boundary small-gap and triangle corollary** (`main.tex:582–583`): for any $n > 1$ and
$\varepsilon > 0$, every $w$ sufficiently close to $S^1$ ($\delta \le \|w\| < 1$) lies in
$\mathcal{P}_n(\{z_0,\dots,z_n\}) \setminus \{z_0,\dots,z_n\}$ and in the triangle
$\mathrm{conv}\{z_j, 0, z_{j+1}\}$ for an index $j$ with $\Delta_j < \varepsilon$ and all other
gaps $\Delta_k > 2\pi / n - \varepsilon$. -/
theorem exists_circlePts_small_gap_mem_polyHullDeg₁_of_near_boundary {n : ℕ} (hn : 1 < n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ w : ℂ, δ ≤ ‖w‖ → ‖w‖ < 1 →
      ∃ (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)),
        StrictMono φ ∧ 0 ≤ φ 0 ∧ φ (Fin.last n) < 2 * π ∧
        w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) \ Set.range (circlePts φ) ∧
        gap φ j < ε ∧ (∀ k : Fin (n + 1), k ≠ j → 2 * π / (n : ℝ) - ε < gap φ k) ∧
        w ∈ convexHull ℝ ({circlePts φ j, 0, circlePts φ (finRotate (n + 1) j)} : Set ℂ) := by
  let t₀ : ℝ := min (min (ε / 3) (π / (3 * (n : ℝ)))) (π / (2 * ((n : ℝ) + 1)))
  have ht₀0 : 0 < t₀ := by dsimp only [t₀]; positivity
  have ht₀_lt : t₀ < π / ((n : ℝ) + 1) := by
    have hle : t₀ ≤ π / (2 * ((n : ℝ) + 1)) := min_le_right _ _
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : π / (2 * ((n : ℝ) + 1)) < π / ((n : ℝ) + 1) := by
      nlinarith [div_mul_cancel₀ π hn1.ne',
        div_mul_cancel₀ π (show 2 * ((n : ℝ) + 1) ≠ 0 by positivity)]
    exact hle.trans_lt hlt
  obtain ⟨δ, hδ_pos, hδ_lt1, hmain⟩ := exists_circlePts_mem_polyHullDeg₁_of_le_t0 hn ht₀0 ht₀_lt
  refine ⟨δ, hδ_pos, hδ_lt1, fun w hw_ge hw_lt ↦ ?_⟩
  obtain ⟨φ, j, hφ_mono, hφ0, hφn, hj_le, hw_hull⟩ := hmain w hw_ge hw_lt
  have hspan : φ (Fin.last n) - φ 0 < 2 * π := by linarith
  have hgap_ε : gap φ j < ε := by
    have hle : t₀ ≤ ε / 3 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hgap_pin : gap φ j < π / (n : ℝ) := by
    have hle : t₀ ≤ π / (3 * (n : ℝ)) := (min_le_left _ _).trans (min_le_right _ _)
    have hpos : 0 < π / (n : ℝ) := by positivity
    have h1 : 2 * (π / (3 * (n : ℝ))) = 2 / 3 * (π / (n : ℝ)) := by ring
    linarith
  have hother : ∀ k : Fin (n + 1), k ≠ j → 2 * π / (n : ℝ) - ε < gap φ k := fun k hkj ↦
    two_pi_div_sub_lt_gap_of_mem_polyHullDeg₁ hn hφ_mono hspan hw_hull hgap_ε k hkj
  have hmin : ∀ k : Fin (n + 1), gap φ j ≤ gap φ k := fun k ↦ by
    rcases eq_or_ne k j with rfl | hkj
    · exact le_rfl
    · have hgt := two_pi_div_sub_lt_gap_of_mem_polyHullDeg₁ hn hφ_mono hspan hw_hull hgap_pin k hkj
      have hsub : 2 * π / (n : ℝ) - π / (n : ℝ) = π / (n : ℝ) := by ring
      linarith
  exact ⟨φ, j, hφ_mono, hφ0, hφn, hw_hull, hgap_ε, hother,
    mem_triangle_of_mem_polyHullDeg₁_of_min_gap hn hφ_mono hspan hw_hull j hmin⟩

end Papers.arxiv_2403_14529
