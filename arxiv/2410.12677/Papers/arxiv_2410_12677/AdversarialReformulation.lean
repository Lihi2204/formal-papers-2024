module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Thomas B. Schön, Dave
   Zachariah, Francis Bach, "Efficient Optimization Algorithms for Linear Adversarial Training",
   arXiv:2410.12677 (v2), https://arxiv.org/abs/2410.12677. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12677.Defs

import Mathlib.Algebra.Order.Chebyshev

/-!
# Adversarial Reformulation and Regression Guarantees

Formalization of Appendix A of *Efficient Optimization Algorithms for Linear Adversarial Training*
(`arXiv:2410.12677v2`), establishing the closed-form reformulation of the inner maximization for
convex losses, specializations to regression and binary classification, the zero-solution
threshold, and the slow-rate $\ell_\infty$ prediction error bound.

## Main declarations

* `advSampleLoss_eq_max_endpoints`, `advSampleLoss_eq_sSup_pm`, `advEmpiricalRisk_eq_max_endpoints`:
  reduction of the worst-case inner perturbation over `{d | ν d ≤ δ}` to the two extreme dual
  endpoints `⟪x, β⟫_ℝ ± δ * dualNorm ν β` (`\label{thm:rewriting-adv-error}`,
  `\label{eq:adversarial-risk}`).
* `convexOn_comp_abs_sub`, `advSampleLoss_abs_sub`, `advEmpiricalRisk_sq_eq_advRegObj`: regression
  reformulations for monotone-on-`[0, ∞)` losses `f |z - y|` and squared error.
* `convexOn_comp_mul`, `advSampleLoss_margin`, `advEmpiricalRisk_margin_eq_advClassifObj`:
  classification reformulations for antitone margin losses `h (y * z)`.
* `isMinOn_advRegObj_zero_iff_mul_ge`, `isMinOn_advRegObj_zero_iff`: necessary and sufficient
  threshold for `0` to minimize adversarial squared-error regression (`\label{thm:zero-solution}`).
* `linf_advRegObj_prediction_error_le`: slow-rate prediction error upper bound for
  $\ell_\infty$-adversarial regression (`\label{thm:pred-error-slowrate}`,
  `\label{eq:pred-error-slowrate}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.12677v2`), Appendix A
(`main.tex:941-1011`). Because any finite real-valued convex function on `univ : Set ℝ` is
continuous (`ConvexOn.continuousOn_isOpen`) and hence lower-semicontinuous, no extra redundant
lower-semicontinuity hypothesis is required in `advSampleLoss_eq_max_endpoints`.
-/

public section

noncomputable section

open Finset Set
open scoped InnerProductSpace

namespace Papers.arxiv_2410_12677

/-! ### Reformulation for Arbitrary Convex Losses -/

section Reformulation

variable {n p : ℕ}

private lemma convexOn_le_max_endpoints {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g)
    {a b z : ℝ} (haz : a ≤ z) (hzb : z ≤ b) :
    g z ≤ max (g a) (g b) := by
  rcases eq_or_lt_of_le haz with rfl | haz'
  · exact le_max_left _ _
  rcases eq_or_lt_of_le hzb with rfl | hzb'
  · exact le_max_right _ _
  have hab : 0 < b - a := by linarith
  let u : ℝ := (b - z) / (b - a)
  let v : ℝ := (z - a) / (b - a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hzb) hab.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr haz) hab.le
  have huv : u + v = 1 := by
    dsimp [u, v]
    field_simp
    ring
  have hcomb : u • a + v • b = z := by
    dsimp [u, v]
    field_simp
    ring
  have hconv := hg.2 (mem_univ a) (mem_univ b) hu hv huv
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
  calc g z ≤ u * g a + v * g b := hconv
    _ ≤ u * max (g a) (g b) + v * max (g a) (g b) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = (u + v) * max (g a) (g b) := by ring
    _ = max (g a) (g b) := by rw [huv, one_mul]

/-- A real-valued convex inner loss achieves its worst-case adversarial value over `{d | ν d ≤ δ}`
at one of the two extreme dual endpoints `⟪x, β⟫_ℝ ± δ * dualNorm ν β`. -/
theorem advSampleLoss_eq_max_endpoints
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ z, ν z = 0 → z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {ℓ : ℝ → ℝ → ℝ} {y : ℝ}
    (hconv : ConvexOn ℝ univ (ℓ y)) (x β : EuclideanSpace ℝ (Fin p)) :
    advSampleLoss ν δ ℓ x β y =
      max (ℓ y (⟪x, β⟫_ℝ - δ * dualNorm ν β))
        (ℓ y (⟪x, β⟫_ℝ + δ * dualNorm ν β)) := by
  rw [advSampleLoss_def]
  let S : Set ℝ :=
    {r : ℝ | ∃ d : EuclideanSpace ℝ (Fin p), ν d ≤ δ ∧ r = ℓ y ⟪x + d, β⟫_ℝ}
  let a : ℝ := ⟪x, β⟫_ℝ - δ * dualNorm ν β
  let b : ℝ := ⟪x, β⟫_ℝ + δ * dualNorm ν β
  have hS_ne : S.Nonempty := ⟨ℓ y ⟪x + 0, β⟫_ℝ, 0, by simpa using hδ, rfl⟩
  have hS_le : ∀ r ∈ S, r ≤ max (ℓ y a) (ℓ y b) := by
    rintro r ⟨d, hd, rfl⟩
    have hinner : |⟪d, β⟫_ℝ| ≤ δ * dualNorm ν β := by
      rw [real_inner_comm]
      calc |⟪β, d⟫_ℝ| ≤ dualNorm ν β * ν d := abs_inner_le_dualNorm_mul ν hν β d
        _ ≤ dualNorm ν β * δ := mul_le_mul_of_nonneg_left hd (dualNorm_nonneg ν hν β)
        _ = δ * dualNorm ν β := mul_comm _ _
    have hbounds := abs_le.mp hinner
    rw [inner_add_left]
    exact convexOn_le_max_endpoints hconv (by linarith [hbounds.1]) (by linarith [hbounds.2])
  have hS_bdd : BddAbove S := ⟨max (ℓ y a) (ℓ y b), hS_le⟩
  refine le_antisymm (csSup_le hS_ne hS_le) ?_
  obtain ⟨dPos, dNeg, hdPos, hdNeg, hPos, hNeg⟩ :=
    exists_mem_ball_inner_eq_pm ν hν hδ β
  have ha_mem : ℓ y a ∈ S := by
    refine ⟨dNeg, hdNeg, ?_⟩
    rw [inner_add_left, real_inner_comm β dNeg, hNeg, ← sub_eq_add_neg]
  have hb_mem : ℓ y b ∈ S := by
    refine ⟨dPos, hdPos, ?_⟩
    rw [inner_add_left, real_inner_comm β dPos, hPos]
  exact max_le (le_csSup hS_bdd ha_mem) (le_csSup hS_bdd hb_mem)

/-- Equivalent two-point supremum form of `advSampleLoss_eq_max_endpoints` over `s ∈ {-1, 1}`. -/
theorem advSampleLoss_eq_sSup_pm
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ z, ν z = 0 → z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {ℓ : ℝ → ℝ → ℝ} {y : ℝ}
    (hconv : ConvexOn ℝ univ (ℓ y)) (x β : EuclideanSpace ℝ (Fin p)) :
    advSampleLoss ν δ ℓ x β y =
      sSup {r : ℝ | ∃ s ∈ ({-1, 1} : Set ℝ),
        r = ℓ y (⟪x, β⟫_ℝ + δ * s * dualNorm ν β)} := by
  rw [advSampleLoss_eq_max_endpoints ν hν hδ hconv x β]
  let T : Set ℝ :=
    {r : ℝ | ∃ s ∈ ({-1, 1} : Set ℝ), r = ℓ y (⟪x, β⟫_ℝ + δ * s * dualNorm ν β)}
  have hT_ne : T.Nonempty := ⟨ℓ y (⟪x, β⟫_ℝ + δ * 1 * dualNorm ν β), 1, by simp, rfl⟩
  have hT_le : ∀ r ∈ T,
      r ≤ max (ℓ y (⟪x, β⟫_ℝ - δ * dualNorm ν β))
        (ℓ y (⟪x, β⟫_ℝ + δ * dualNorm ν β)) := by
    rintro r ⟨s, hs, rfl⟩
    rcases mem_insert_iff.mp hs with rfl | hs1
    · convert le_max_left _ _ using 2
      ring_nf
    · rw [mem_singleton_iff.mp hs1]
      convert le_max_right _ _ using 2
      ring_nf
  have hT_bdd : BddAbove T := ⟨_, hT_le⟩
  refine le_antisymm ?_ (csSup_le hT_ne hT_le)
  refine max_le (le_csSup hT_bdd ?_) (le_csSup hT_bdd ?_)
  · refine ⟨-1, by simp, ?_⟩
    ring_nf
  · refine ⟨1, by simp, ?_⟩
    ring_nf

/-- Endpoint reduction for the empirical adversarial risk over `n` training samples. -/
theorem advEmpiricalRisk_eq_max_endpoints
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ z, ν z = 0 → z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {ℓ : ℝ → ℝ → ℝ}
    (hconv : ∀ y : ℝ, ConvexOn ℝ univ (ℓ y))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    advEmpiricalRisk ν δ ℓ x y β =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        max (ℓ (y i) (⟪x i, β⟫_ℝ - δ * dualNorm ν β))
          (ℓ (y i) (⟪x i, β⟫_ℝ + δ * dualNorm ν β)) := by
  rw [advEmpiricalRisk_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    advSampleLoss_eq_max_endpoints ν hν hδ (hconv (y i)) (x i) β

end Reformulation

/-! ### Regression and Classification Specializations -/

section Specializations

variable {n p : ℕ}

/-- Composition `z ↦ f |z - y|` is convex on `ℝ` when `f` is monotone and convex on `[0, ∞)`. -/
lemma convexOn_comp_abs_sub {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0))
    (hf_conv : ConvexOn ℝ (Ici 0) f) (y : ℝ) :
    ConvexOn ℝ univ (fun z ↦ f |z - y|) := by
  refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
  have hcomb : (u • a + v • b) - y = u * (a - y) + v * (b - y) := by
    simp only [smul_eq_mul]
    calc u * a + v * b - y = u * a + v * b - (u + v) * y := by rw [huv, one_mul]
      _ = u * (a - y) + v * (b - y) := by ring
  have hle : |u • a + v • b - y| ≤ u * |a - y| + v * |b - y| := by
    rw [hcomb]
    calc |u * (a - y) + v * (b - y)|
        ≤ |u * (a - y)| + |v * (b - y)| := abs_add_le _ _
      _ = u * |a - y| + v * |b - y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
  have h1 : f |u • a + v • b - y| ≤ f (u * |a - y| + v * |b - y|) :=
    hf_mono (mem_Ici.mpr (abs_nonneg _))
      (mem_Ici.mpr (add_nonneg (mul_nonneg hu (abs_nonneg _)) (mul_nonneg hv (abs_nonneg _)))) hle
  have h2 := hf_conv.2 (mem_Ici.mpr (abs_nonneg (a - y))) (mem_Ici.mpr (abs_nonneg (b - y)))
    hu hv huv
  simp only [smul_eq_mul] at h2 ⊢
  exact h1.trans h2

/-- Closed-form adversarial loss for monotone-on-`[0, ∞)` regression losses `f |z - y|`. -/
theorem advSampleLoss_abs_sub
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ z, ν z = 0 → z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    (x β : EuclideanSpace ℝ (Fin p)) (y : ℝ) :
    advSampleLoss ν δ (fun y' z ↦ f |z - y'|) x β y =
      f (|y - ⟪x, β⟫_ℝ| + δ * dualNorm ν β) := by
  rw [advSampleLoss_def]
  let S : Set ℝ :=
    {r : ℝ | ∃ d : EuclideanSpace ℝ (Fin p), ν d ≤ δ ∧ r = f |⟪x + d, β⟫_ℝ - y|}
  let M : ℝ := |y - ⟪x, β⟫_ℝ| + δ * dualNorm ν β
  have hM_nonneg : 0 ≤ M := add_nonneg (abs_nonneg _) (mul_nonneg hδ (dualNorm_nonneg ν hν β))
  have hS_ne : S.Nonempty := ⟨f |⟪x + 0, β⟫_ℝ - y|, 0, by simpa using hδ, rfl⟩
  have hS_le : ∀ r ∈ S, r ≤ f M := by
    rintro r ⟨d, hd, rfl⟩
    have hinner : |⟪d, β⟫_ℝ| ≤ δ * dualNorm ν β := by
      rw [real_inner_comm]
      calc |⟪β, d⟫_ℝ| ≤ dualNorm ν β * ν d := abs_inner_le_dualNorm_mul ν hν β d
        _ ≤ dualNorm ν β * δ := mul_le_mul_of_nonneg_left hd (dualNorm_nonneg ν hν β)
        _ = δ * dualNorm ν β := mul_comm _ _
    have habs : |⟪x + d, β⟫_ℝ - y| ≤ M := by
      rw [inner_add_left]
      calc |⟪x, β⟫_ℝ + ⟪d, β⟫_ℝ - y|
          = |(⟪x, β⟫_ℝ - y) + ⟪d, β⟫_ℝ| := by ring_nf
        _ ≤ |⟪x, β⟫_ℝ - y| + |⟪d, β⟫_ℝ| := abs_add_le _ _
        _ = |y - ⟪x, β⟫_ℝ| + |⟪d, β⟫_ℝ| := by rw [abs_sub_comm]
        _ ≤ |y - ⟪x, β⟫_ℝ| + δ * dualNorm ν β := by linarith
    exact hf (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr hM_nonneg) habs
  have hS_bdd : BddAbove S := ⟨f M, hS_le⟩
  refine le_antisymm (csSup_le hS_ne hS_le) (le_csSup hS_bdd ?_)
  obtain ⟨dPos, dNeg, hdPos, hdNeg, hPos, hNeg⟩ := exists_mem_ball_inner_eq_pm ν hν hδ β
  have ht : 0 ≤ δ * dualNorm ν β := mul_nonneg hδ (dualNorm_nonneg ν hν β)
  by_cases hyx : ⟪x, β⟫_ℝ ≤ y
  · refine ⟨dNeg, hdNeg, ?_⟩
    rw [inner_add_left, real_inner_comm β dNeg, hNeg]
    have h1 : |⟪x, β⟫_ℝ + -(δ * dualNorm ν β) - y| = (y - ⟪x, β⟫_ℝ) + δ * dualNorm ν β := by
      rw [show ⟪x, β⟫_ℝ + -(δ * dualNorm ν β) - y =
        -((y - ⟪x, β⟫_ℝ) + δ * dualNorm ν β) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
    have h2 : |y - ⟪x, β⟫_ℝ| = y - ⟪x, β⟫_ℝ := abs_of_nonneg (sub_nonneg.mpr hyx)
    rw [h1, h2]
  · refine ⟨dPos, hdPos, ?_⟩
    rw [inner_add_left, real_inner_comm β dPos, hPos]
    have hyx' : y < ⟪x, β⟫_ℝ := lt_of_not_ge hyx
    have h1 : |⟪x, β⟫_ℝ + δ * dualNorm ν β - y| = (⟪x, β⟫_ℝ - y) + δ * dualNorm ν β := by
      rw [show ⟪x, β⟫_ℝ + δ * dualNorm ν β - y = (⟪x, β⟫_ℝ - y) + δ * dualNorm ν β by ring,
        abs_of_nonneg (by linarith)]
    have h2 : |y - ⟪x, β⟫_ℝ| = ⟪x, β⟫_ℝ - y := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hyx'.le)
    rw [h1, h2]

/-- Squared-error empirical adversarial risk equals `advRegObj`. -/
theorem advEmpiricalRisk_sq_eq_advRegObj
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ z, ν z = 0 → z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    advEmpiricalRisk ν δ (fun y' z ↦ (y' - z) ^ 2) x y β = advRegObj ν δ x y β := by
  have hmono : MonotoneOn (fun r : ℝ ↦ r ^ 2) (Ici 0) := fun a ha b _ hab ↦ by
    have ha' : 0 ≤ a := mem_Ici.mp ha
    nlinarith
  have hfun : (fun y' z : ℝ ↦ (y' - z) ^ 2) = fun y' z ↦ |z - y'| ^ 2 := by
    ext y' z
    rw [sq_abs]
    ring
  rw [hfun, advEmpiricalRisk_def, advRegObj_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ advSampleLoss_abs_sub ν hν hδ hmono (x i) β (y i)

/-- Composition `z ↦ h (y * z)` is convex on `ℝ` when `h` is convex on `ℝ`. -/
lemma convexOn_comp_mul {h : ℝ → ℝ} (hh : ConvexOn ℝ univ h) (y : ℝ) :
    ConvexOn ℝ univ (fun z ↦ h (y * z)) := by
  refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [show y * (u * a + v * b) = u • (y * a) + v • (y * b) by simp [smul_eq_mul]; ring]
  exact hh.2 (mem_univ (y * a)) (mem_univ (y * b)) hu hv huv

/-- Closed-form adversarial loss for antitone margin losses `h (y * z)` with `y ∈ {-1, 1}`. -/
theorem advSampleLoss_margin
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ z, ν z = 0 → z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {h : ℝ → ℝ} (hh : Antitone h)
    (x β : EuclideanSpace ℝ (Fin p)) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    advSampleLoss ν δ (fun y' z ↦ h (y' * z)) x β y =
      h (y * ⟪x, β⟫_ℝ - δ * dualNorm ν β) := by
  rw [advSampleLoss_def]
  let S : Set ℝ :=
    {r : ℝ | ∃ d : EuclideanSpace ℝ (Fin p), ν d ≤ δ ∧ r = h (y * ⟪x + d, β⟫_ℝ)}
  have hy_abs : |y| = 1 := by
    rcases hy with rfl | rfl <;> norm_num
  have hS_ne : S.Nonempty := ⟨h (y * ⟪x + 0, β⟫_ℝ), 0, by simpa using hδ, rfl⟩
  have hS_le : ∀ r ∈ S, r ≤ h (y * ⟪x, β⟫_ℝ - δ * dualNorm ν β) := by
    rintro r ⟨d, hd, rfl⟩
    have hinner : |y * ⟪d, β⟫_ℝ| ≤ δ * dualNorm ν β := by
      rw [abs_mul, hy_abs, one_mul, real_inner_comm]
      calc |⟪β, d⟫_ℝ| ≤ dualNorm ν β * ν d := abs_inner_le_dualNorm_mul ν hν β d
        _ ≤ dualNorm ν β * δ := mul_le_mul_of_nonneg_left hd (dualNorm_nonneg ν hν β)
        _ = δ * dualNorm ν β := mul_comm _ _
    have harg : y * ⟪x, β⟫_ℝ - δ * dualNorm ν β ≤ y * ⟪x + d, β⟫_ℝ := by
      rw [inner_add_left, mul_add]
      linarith [(abs_le.mp hinner).1]
    exact hh harg
  have hS_bdd : BddAbove S := ⟨h (y * ⟪x, β⟫_ℝ - δ * dualNorm ν β), hS_le⟩
  refine le_antisymm (csSup_le hS_ne hS_le) (le_csSup hS_bdd ?_)
  obtain ⟨dPos, dNeg, hdPos, hdNeg, hPos, hNeg⟩ := exists_mem_ball_inner_eq_pm ν hν hδ β
  rcases hy with rfl | rfl
  · refine ⟨dNeg, hdNeg, ?_⟩
    rw [inner_add_left, real_inner_comm β dNeg, hNeg]
    ring_nf
  · refine ⟨dPos, hdPos, ?_⟩
    rw [inner_add_left, real_inner_comm β dPos, hPos]
    ring_nf

/-- Margin-loss empirical adversarial risk equals `advClassifObj` for binary labels `±1`. -/
theorem advEmpiricalRisk_margin_eq_advClassifObj
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ z, ν z = 0 → z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {h : ℝ → ℝ} (hh : Antitone h)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (β : EuclideanSpace ℝ (Fin p)) :
    advEmpiricalRisk ν δ (fun y' z ↦ h (y' * z)) x y β = advClassifObj ν δ h x y β := by
  rw [advEmpiricalRisk_def, advClassifObj_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ advSampleLoss_margin ν hν hδ hh (x i) β (hy i)

end Specializations

/-! ### Zero Solution Threshold (`thm:zero-solution`) -/

section ZeroSolution

variable {n p : ℕ}

/-- Value of `advRegObj` at the zero parameter vector `0`. -/
lemma advRegObj_zero (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) :
    advRegObj ν δ x y 0 = (n : ℝ)⁻¹ * ∑ i : Fin n, (y i) ^ 2 := by
  rw [advRegObj_def]
  simp [dualNorm_zero]

/-- Necessary and sufficient denominator-free condition for `0` to minimize `advRegObj`. -/
theorem isMinOn_advRegObj_zero_iff_mul_ge [NeZero n]
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ z, ν z = 0 → z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) :
    IsMinOn (advRegObj ν δ x y) univ 0 ↔
      ν (∑ i : Fin n, y i • x i) ≤ δ * ∑ i : Fin n, |y i| := by
  let z : EuclideanSpace ℝ (Fin p) := ∑ i : Fin n, y i • x i
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  have hdual_nd : ∀ β, dualNormSeminorm ν hν β = 0 → β = 0 := fun β hβ ↦
    (dualNorm_eq_zero_iff ν hν).mp (by simpa [dualNormSeminorm_apply] using hβ)
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hv_le, hv_eq⟩ := exists_mem_unitBall_inner_eq (dualNormSeminorm ν hν) hdual_nd z
    rw [dualNormSeminorm_apply] at hv_le
    rw [dualNorm_dualNormSeminorm ν hν z] at hv_eq
    let Δ : ℝ := ν z - δ * ∑ i : Fin n, |y i|
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    let C : ℝ := ∑ i : Fin n,
      (⟪x i, v⟫_ℝ ^ 2 + 2 * |⟪x i, v⟫_ℝ| * (δ * dualNorm ν v) + (δ * dualNorm ν v) ^ 2)
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by
      have hd : 0 ≤ δ * dualNorm ν v := mul_nonneg hδ (dualNorm_nonneg ν hν v)
      positivity
    let t : ℝ := Δ / (C + 1)
    have ht_pos : 0 < t := div_pos hΔ (by linarith)
    have hobj := hmin (t • v)
    rw [advRegObj_zero, advRegObj_def] at hobj
    have hsum_le : ∑ i : Fin n, (y i) ^ 2 ≤
        ∑ i : Fin n, (|y i - ⟪x i, t • v⟫_ℝ| + δ * dualNorm ν (t • v)) ^ 2 :=
      (mul_le_mul_iff_right₀ hn_pos).mp hobj
    have hdiff_nonneg : 0 ≤ ∑ i : Fin n,
        ((|y i - t * ⟪x i, v⟫_ℝ| + t * (δ * dualNorm ν v)) ^ 2 - (y i) ^ 2) := by
      have hterm : ∑ i : Fin n,
          (|y i - t * ⟪x i, v⟫_ℝ| + t * (δ * dualNorm ν v)) ^ 2 =
          ∑ i : Fin n, (|y i - ⟪x i, t • v⟫_ℝ| + δ * dualNorm ν (t • v)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_right, dualNorm_smul ν hν t v, abs_of_pos ht_pos]
        ring_nf
      rw [Finset.sum_sub_distrib, hterm]
      linarith
    have hbound : ∑ i : Fin n,
        ((|y i - t * ⟪x i, v⟫_ℝ| + t * (δ * dualNorm ν v)) ^ 2 - (y i) ^ 2) ≤
        2 * t * (-⟪z, v⟫_ℝ + δ * ∑ i : Fin n, |y i|) + t ^ 2 * C := by
      have hterm_le : ∀ i : Fin n,
          (|y i - t * ⟪x i, v⟫_ℝ| + t * (δ * dualNorm ν v)) ^ 2 - (y i) ^ 2 ≤
          2 * t * (-(y i * ⟪x i, v⟫_ℝ) + δ * |y i|) +
            t ^ 2 * (⟪x i, v⟫_ℝ ^ 2 + 2 * |⟪x i, v⟫_ℝ| * (δ * dualNorm ν v) +
              (δ * dualNorm ν v) ^ 2) := by
        intro i
        have htri : |y i - t * ⟪x i, v⟫_ℝ| ≤ |y i| + t * |⟪x i, v⟫_ℝ| := by
          calc |y i - t * ⟪x i, v⟫_ℝ| ≤ |y i| + |t * ⟪x i, v⟫_ℝ| := abs_sub _ _
            _ = |y i| + t * |⟪x i, v⟫_ℝ| := by rw [abs_mul, abs_of_pos ht_pos]
        have hdv_nonneg : 0 ≤ δ * dualNorm ν v := mul_nonneg hδ (dualNorm_nonneg ν hν v)
        have hdv_le : δ * dualNorm ν v ≤ δ := mul_le_of_le_one_right hδ hv_le
        have hmul_dv : |y i| * (δ * dualNorm ν v) ≤ δ * |y i| := by
          calc |y i| * (δ * dualNorm ν v) ≤ |y i| * δ :=
              mul_le_mul_of_nonneg_left hdv_le (abs_nonneg _)
            _ = δ * |y i| := mul_comm _ _
        have hsq : (|y i - t * ⟪x i, v⟫_ℝ| + t * (δ * dualNorm ν v)) ^ 2 - (y i) ^ 2 =
            -2 * t * (y i * ⟪x i, v⟫_ℝ) + t ^ 2 * ⟪x i, v⟫_ℝ ^ 2 +
              2 * t * |y i - t * ⟪x i, v⟫_ℝ| * (δ * dualNorm ν v) +
              t ^ 2 * (δ * dualNorm ν v) ^ 2 := by
          rw [add_sq, sq_abs]
          ring
        rw [hsq]
        have hcross : 2 * t * |y i - t * ⟪x i, v⟫_ℝ| * (δ * dualNorm ν v) ≤
            2 * t * (|y i| + t * |⟪x i, v⟫_ℝ|) * (δ * dualNorm ν v) := by
          gcongr
        nlinarith [hmul_dv]
      calc ∑ i : Fin n, ((|y i - t * ⟪x i, v⟫_ℝ| + t * (δ * dualNorm ν v)) ^ 2 - (y i) ^ 2)
          ≤ ∑ i : Fin n, (2 * t * (-(y i * ⟪x i, v⟫_ℝ) + δ * |y i|) +
              t ^ 2 * (⟪x i, v⟫_ℝ ^ 2 + 2 * |⟪x i, v⟫_ℝ| * (δ * dualNorm ν v) +
                (δ * dualNorm ν v) ^ 2)) := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = 2 * t * (-∑ i : Fin n, y i * ⟪x i, v⟫_ℝ + δ * ∑ i : Fin n, |y i|) + t ^ 2 * C := by
            simp only [C, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        _ = 2 * t * (-⟪z, v⟫_ℝ + δ * ∑ i : Fin n, |y i|) + t ^ 2 * C := by
            have hinner_z : ∑ i : Fin n, y i * ⟪x i, v⟫_ℝ = ⟪z, v⟫_ℝ := by
              simp only [z, sum_inner, real_inner_smul_left]
            rw [hinner_z]
    have hlin : 0 ≤ -2 * Δ + t * C := by
      have h1 : 0 ≤ t * (-2 * Δ + t * C) := by
        have h2 : -⟪z, v⟫_ℝ + δ * ∑ i : Fin n, |y i| = -Δ := by
          rw [hv_eq]
          ring
        have h3 : 2 * t * (-⟪z, v⟫_ℝ + δ * ∑ i : Fin n, |y i|) + t ^ 2 * C =
            t * (-2 * Δ + t * C) := by
          rw [h2]
          ring
        linarith
      exact nonneg_of_mul_nonneg_right h1 ht_pos
    have htC : t * C < Δ := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · intro hle β
    rw [advRegObj_zero, advRegObj_def]
    refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
    have hsub : 0 ≤ ∑ i : Fin n,
        ((|y i - ⟪x i, β⟫_ℝ| + δ * dualNorm ν β) ^ 2 - (y i) ^ 2) := by
      have hterm_ge : ∀ i : Fin n,
          2 * (-(y i * ⟪x i, β⟫_ℝ) + δ * |y i| * dualNorm ν β) ≤
            (|y i - ⟪x i, β⟫_ℝ| + δ * dualNorm ν β) ^ 2 - (y i) ^ 2 := by
        intro i
        let f : ℝ := |y i - ⟪x i, β⟫_ℝ| + δ * dualNorm ν β
        have hsq_id : f ^ 2 - (y i) ^ 2 = (f - |y i|) ^ 2 + 2 * |y i| * (f - |y i|) := by
          rw [← sq_abs (y i)]
          ring
        have hprod : (y i) ^ 2 - y i * ⟪x i, β⟫_ℝ ≤ |y i| * |y i - ⟪x i, β⟫_ℝ| := by
          calc (y i) ^ 2 - y i * ⟪x i, β⟫_ℝ = y i * (y i - ⟪x i, β⟫_ℝ) := by ring
            _ ≤ |y i * (y i - ⟪x i, β⟫_ℝ)| := le_abs_self _
            _ = |y i| * |y i - ⟪x i, β⟫_ℝ| := abs_mul _ _
        have hmid : -(y i * ⟪x i, β⟫_ℝ) ≤ |y i| * (|y i - ⟪x i, β⟫_ℝ| - |y i|) := by
          have hsq : |y i| * |y i| = (y i) ^ 2 := by rw [← sq, sq_abs]
          linarith
        have hdiff : 2 * (-(y i * ⟪x i, β⟫_ℝ) + δ * |y i| * dualNorm ν β) ≤
            2 * |y i| * (f - |y i|) := by
          dsimp [f]
          nlinarith
        exact hdiff.trans (by linarith [sq_nonneg (f - |y i|)])
      have hsum_ge : 2 * (-⟪z, β⟫_ℝ + δ * (∑ i : Fin n, |y i|) * dualNorm ν β) ≤
          ∑ i : Fin n, ((|y i - ⟪x i, β⟫_ℝ| + δ * dualNorm ν β) ^ 2 - (y i) ^ 2) := by
        have hinner_z : ∑ i : Fin n, y i * ⟪x i, β⟫_ℝ = ⟪z, β⟫_ℝ := by
          simp only [z, sum_inner, real_inner_smul_left]
        calc 2 * (-⟪z, β⟫_ℝ + δ * (∑ i : Fin n, |y i|) * dualNorm ν β)
            = ∑ i : Fin n, 2 * (-(y i * ⟪x i, β⟫_ℝ) + δ * |y i| * dualNorm ν β) := by
                rw [← hinner_z]
                simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib,
                  Finset.sum_neg_distrib]
          _ ≤ ∑ i : Fin n, ((|y i - ⟪x i, β⟫_ℝ| + δ * dualNorm ν β) ^ 2 - (y i) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hterm_ge i
      have hpair : ⟪z, β⟫_ℝ ≤ ν z * dualNorm ν β := by
        have h := inner_le_dualNorm_mul (dualNormSeminorm ν hν) hdual_nd z β
        rwa [dualNorm_dualNormSeminorm ν hν z, dualNormSeminorm_apply] at h
      have hnonneg : 0 ≤ -⟪z, β⟫_ℝ + δ * (∑ i : Fin n, |y i|) * dualNorm ν β := by
        have h1 : 0 ≤ (δ * ∑ i : Fin n, |y i| - ν z) * dualNorm ν β :=
          mul_nonneg (sub_nonneg.mpr hle) (dualNorm_nonneg ν hν β)
        linarith
      linarith
    rw [Finset.sum_sub_distrib] at hsub
    linarith

/-- Ratio characterization for `0` to minimize `advRegObj` when `y ≠ 0`. -/
theorem isMinOn_advRegObj_zero_iff [NeZero n]
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ z, ν z = 0 → z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    {y : Fin n → ℝ} (hy : y ≠ 0) :
    IsMinOn (advRegObj ν δ x y) univ 0 ↔
      ν (∑ i : Fin n, y i • x i) / (∑ i : Fin n, |y i|) ≤ δ := by
  have hy_pos : 0 < ∑ i : Fin n, |y i| := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    have hi₀_pos : 0 < |y i₀| := abs_pos.mpr hi₀
    exact lt_of_lt_of_le hi₀_pos
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (y i)) (Finset.mem_univ i₀))
  rw [isMinOn_advRegObj_zero_iff_mul_ge ν hν hδ x y, div_le_iff₀ hy_pos]

end ZeroSolution

/-! ### Slow-Rate Prediction Error Bound (`thm:pred-error-slowrate`) -/

section SlowRate

variable {n p : ℕ}

private lemma l1_avg_abs_le_sqrt_avg_sq [NeZero n] (r : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, |r i| ≤ Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ |r i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
  have hsq : ((n : ℝ)⁻¹ * ∑ i : Fin n, |r i|) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2 := by
    calc ((n : ℝ)⁻¹ * ∑ i : Fin n, |r i|) ^ 2
        = (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, |r i|) ^ 2 := by ring
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ i : Fin n, r i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2 := by
          field_simp [hn_pos.ne']
  exact Real.le_sqrt_of_sq_le hsq

/-- Slow-rate prediction error bound for $\ell_\infty$-adversarial linear regression when
`δ > 3 * ‖∑ i, e_i x_i‖_∞ / ∑ i, |e_i|`. -/
theorem linf_advRegObj_prediction_error_le [NeZero n] {δ : ℝ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y e : Fin n → ℝ)
    (βHat βStar : EuclideanSpace ℝ (Fin p))
    (hy : ∀ i, y i = ⟪x i, βStar⟫_ℝ + e i) (he : e ≠ 0)
    (hδ : 3 * linfSeminorm p (∑ i : Fin n, e i • x i) / (∑ i : Fin n, |e i|) < δ)
    (hmin : IsMinOn (advRegObj (linfSeminorm p) δ x y) univ βHat) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪x i, βHat - βStar⟫_ℝ ^ 2 ≤
      8 * δ * l1Seminorm p βStar *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, |e i| + 10 * δ * l1Seminorm p βStar) := by
  let S_e : ℝ := ∑ i : Fin n, |e i|
  have hSe_pos : 0 < S_e := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp he
    exact lt_of_lt_of_le (abs_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (e i)) (Finset.mem_univ i₀))
  have hδ_pos : 0 < δ := by
    have hnn : 0 ≤ 3 * linfSeminorm p (∑ i : Fin n, e i • x i) / S_e :=
      div_nonneg (mul_nonneg (by norm_num) (apply_nonneg _ _)) hSe_pos.le
    exact hnn.trans_lt hδ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hni_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  let r : Fin n → ℝ := fun i ↦ ⟪x i, βHat - βStar⟫_ℝ
  let u : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2
  let a : ℝ := (n : ℝ)⁻¹ * S_e
  let b : ℝ := δ * l1Seminorm p βHat
  let bStar : ℝ := δ * l1Seminorm p βStar
  have hu_nonneg : 0 ≤ u := mul_nonneg hni_pos.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have ha_nonneg : 0 ≤ a := mul_nonneg hni_pos.le hSe_pos.le
  have hb_nonneg : 0 ≤ b := mul_nonneg hδ_pos.le (apply_nonneg _ _)
  have hbStar_nonneg : 0 ≤ bStar := mul_nonneg hδ_pos.le (apply_nonneg _ _)
  have hopt : (n : ℝ)⁻¹ * ∑ i : Fin n, (|e i - r i| + b) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (|e i| + bStar) ^ 2 := by
    have h0 := (isMinOn_univ_iff.mp hmin) βStar
    rw [advRegObj_def, advRegObj_def] at h0
    simp only [dualNorm_linfSeminorm] at h0
    have hleft : ∑ i : Fin n, (|y i - ⟪x i, βHat⟫_ℝ| + δ * l1Seminorm p βHat) ^ 2 =
        ∑ i : Fin n, (|e i - r i| + b) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : y i - ⟪x i, βHat⟫_ℝ = e i - r i := by
        rw [hy i]
        dsimp [r]
        rw [inner_sub_right]
        ring
      rw [hsub]
    have hright : ∑ i : Fin n, (|y i - ⟪x i, βStar⟫_ℝ| + δ * l1Seminorm p βStar) ^ 2 =
        ∑ i : Fin n, (|e i| + bStar) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [bStar]
      rw [hy i]
      ring_nf
    rw [hleft, hright] at h0
    exact h0
  have hconst_b : (n : ℝ)⁻¹ * ∑ _i : Fin n, b ^ 2 = b ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hconst_bStar : (n : ℝ)⁻¹ * ∑ _i : Fin n, bStar ^ 2 = bStar ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hmaster : u + b ^ 2 + 2 * b * ((n : ℝ)⁻¹ * ∑ i : Fin n, |e i - r i|) ≤
      2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, e i * r i) + 2 * bStar * a + bStar ^ 2 := by
    have hexp_l : (n : ℝ)⁻¹ * ∑ i : Fin n, (|e i - r i| + b) ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (e i) ^ 2 - 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, e i * r i) +
          u + 2 * b * ((n : ℝ)⁻¹ * ∑ i : Fin n, |e i - r i|) + b ^ 2 := by
      have hterm : ∑ i : Fin n, (|e i - r i| + b) ^ 2 =
          ∑ i : Fin n, (e i) ^ 2 - 2 * ∑ i : Fin n, e i * r i +
            ∑ i : Fin n, r i ^ 2 + 2 * b * ∑ i : Fin n, |e i - r i| + ∑ _i : Fin n, b ^ 2 := by
        have hpt : ∀ i : Fin n, (|e i - r i| + b) ^ 2 =
            ((e i) ^ 2 - 2 * (e i * r i) + r i ^ 2) + 2 * b * |e i - r i| + b ^ 2 := fun i ↦ by
          rw [add_sq, sq_abs]
          ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hterm]
      calc (n : ℝ)⁻¹ * (∑ i : Fin n, (e i) ^ 2 - 2 * ∑ i : Fin n, e i * r i +
              ∑ i : Fin n, r i ^ 2 + 2 * b * ∑ i : Fin n, |e i - r i| + ∑ _i : Fin n, b ^ 2)
          = (n : ℝ)⁻¹ * ∑ i : Fin n, (e i) ^ 2 - 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, e i * r i) +
              u + 2 * b * ((n : ℝ)⁻¹ * ∑ i : Fin n, |e i - r i|) +
              (n : ℝ)⁻¹ * ∑ _i : Fin n, b ^ 2 := by
              dsimp [u]
              ring
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (e i) ^ 2 - 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, e i * r i) +
              u + 2 * b * ((n : ℝ)⁻¹ * ∑ i : Fin n, |e i - r i|) + b ^ 2 := by
              rw [hconst_b]
    have hexp_r : (n : ℝ)⁻¹ * ∑ i : Fin n, (|e i| + bStar) ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (e i) ^ 2 + 2 * bStar * a + bStar ^ 2 := by
      have hterm : ∑ i : Fin n, (|e i| + bStar) ^ 2 =
          ∑ i : Fin n, (e i) ^ 2 + 2 * bStar * S_e + ∑ _i : Fin n, bStar ^ 2 := by
        simp only [add_sq, sq_abs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp [S_e]
        ring
      rw [hterm]
      calc (n : ℝ)⁻¹ * (∑ i : Fin n, (e i) ^ 2 + 2 * bStar * S_e + ∑ _i : Fin n, bStar ^ 2)
          = (n : ℝ)⁻¹ * ∑ i : Fin n, (e i) ^ 2 + 2 * bStar * a +
              (n : ℝ)⁻¹ * ∑ _i : Fin n, bStar ^ 2 := by
              dsimp [a]
              ring
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (e i) ^ 2 + 2 * bStar * a + bStar ^ 2 := by
              rw [hconst_bStar]
    linarith
  have hcross : (n : ℝ)⁻¹ * ∑ i : Fin n, e i * r i ≤ (1 / 3 : ℝ) * a * (b + bStar) := by
    have hsum_inner : ∑ i : Fin n, e i * r i = ⟪∑ i : Fin n, e i • x i, βHat - βStar⟫_ℝ := by
      simp only [r, sum_inner, real_inner_smul_left]
    have hlinf_le : linfSeminorm p (∑ i : Fin n, e i • x i) ≤ (1 / 3 : ℝ) * δ * S_e := by
      have hmul : 3 * linfSeminorm p (∑ i : Fin n, e i • x i) < δ * S_e :=
        (div_lt_iff₀ hSe_pos).mp hδ
      linarith
    have hl1_sub : l1Seminorm p (βHat - βStar) ≤ l1Seminorm p βHat + l1Seminorm p βStar := by
      have h1 := map_add_le_add (l1Seminorm p) βHat (-βStar)
      rwa [← sub_eq_add_neg, map_neg_eq_map] at h1
    have hpair : |∑ i : Fin n, e i * r i| ≤
        l1Seminorm p (βHat - βStar) * linfSeminorm p (∑ i : Fin n, e i • x i) := by
      rw [hsum_inner, real_inner_comm]
      have h := abs_inner_le_dualNorm_mul (linfSeminorm p)
        (fun _ ↦ (linfSeminorm_eq_zero_iff p).mp) (βHat - βStar) (∑ i : Fin n, e i • x i)
      rwa [dualNorm_linfSeminorm] at h
    have hprod : ∑ i : Fin n, e i * r i ≤ (1 / 3 : ℝ) * S_e * (b + bStar) := by
      calc ∑ i : Fin n, e i * r i ≤ |∑ i : Fin n, e i * r i| := le_abs_self _
        _ ≤ l1Seminorm p (βHat - βStar) * linfSeminorm p (∑ i : Fin n, e i • x i) := hpair
        _ ≤ (l1Seminorm p βHat + l1Seminorm p βStar) * ((1 / 3 : ℝ) * δ * S_e) :=
            mul_le_mul hl1_sub hlinf_le (apply_nonneg _ _)
              (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
        _ = (1 / 3 : ℝ) * S_e * (b + bStar) := by
            dsimp [b, bStar]
            ring
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, e i * r i
        ≤ (n : ℝ)⁻¹ * ((1 / 3 : ℝ) * S_e * (b + bStar)) :=
          mul_le_mul_of_nonneg_left hprod hni_pos.le
      _ = (1 / 3 : ℝ) * a * (b + bStar) := by
          dsimp [a]
          ring
  have hkey : u + b ^ 2 + 2 * b * ((n : ℝ)⁻¹ * ∑ i : Fin n, |e i - r i|) ≤
      (2 / 3 : ℝ) * b * a + (8 / 3 : ℝ) * bStar * a + bStar ^ 2 := by
    linarith
  have hlower_abs : a - Real.sqrt u ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |e i - r i| := by
    have htri : S_e - ∑ i : Fin n, |r i| ≤ ∑ i : Fin n, |e i - r i| := by
      have hterm : ∀ i : Fin n, |e i| - |r i| ≤ |e i - r i| := fun i ↦ by
        have h := abs_add_le (e i - r i) (r i)
        rw [sub_add_cancel] at h
        linarith
      calc S_e - ∑ i : Fin n, |r i| = ∑ i : Fin n, (|e i| - |r i|) := by
              dsimp [S_e]
              rw [Finset.sum_sub_distrib]
        _ ≤ ∑ i : Fin n, |e i - r i| := Finset.sum_le_sum fun i _ ↦ hterm i
    have hcs := l1_avg_abs_le_sqrt_avg_sq r
    calc a - Real.sqrt u ≤ a - (n : ℝ)⁻¹ * ∑ i : Fin n, |r i| := by linarith
      _ = (n : ℝ)⁻¹ * (S_e - ∑ i : Fin n, |r i|) := by
          dsimp [a]
          ring
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |e i - r i| :=
          mul_le_mul_of_nonneg_left htri hni_pos.le
  have hba_bound : (2 / 3 : ℝ) * b * a ≤ (4 / 3 : ℝ) * bStar * a + (1 / 2 : ℝ) * bStar ^ 2 := by
    have h1 : u + b ^ 2 + 2 * b * (a - Real.sqrt u) ≤
        (2 / 3 : ℝ) * b * a + (8 / 3 : ℝ) * bStar * a + bStar ^ 2 := by
      have hmul : 2 * b * (a - Real.sqrt u) ≤ 2 * b * ((n : ℝ)⁻¹ * ∑ i : Fin n, |e i - r i|) :=
        mul_le_mul_of_nonneg_left hlower_abs (by linarith)
      linarith
    have hsq : u + b ^ 2 - 2 * b * Real.sqrt u = (Real.sqrt u - b) ^ 2 := by
      have hsu : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_nonneg
      nlinarith
    have h2 : (Real.sqrt u - b) ^ 2 + (4 / 3 : ℝ) * b * a ≤
        (8 / 3 : ℝ) * bStar * a + bStar ^ 2 := by
      linarith
    linarith [sq_nonneg (Real.sqrt u - b)]
  have hdrop : u + b ^ 2 ≤ (2 / 3 : ℝ) * b * a + (8 / 3 : ℝ) * bStar * a + bStar ^ 2 := by
    have hnn : 0 ≤ 2 * b * ((n : ℝ)⁻¹ * ∑ i : Fin n, |e i - r i|) :=
      mul_nonneg (by linarith) (mul_nonneg hni_pos.le (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
    linarith
  have hu_le : u ≤ 4 * bStar * a + (3 / 2 : ℝ) * bStar ^ 2 := by
    linarith [sq_nonneg b]
  have hba_nn : 0 ≤ bStar * a := mul_nonneg hbStar_nonneg ha_nonneg
  have hbStar2_nn : 0 ≤ bStar ^ 2 := sq_nonneg bStar
  calc u ≤ 4 * bStar * a + (3 / 2 : ℝ) * bStar ^ 2 := hu_le
    _ ≤ 8 * bStar * a + 80 * bStar ^ 2 := by linarith
    _ = 8 * δ * l1Seminorm p βStar *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, |e i| + 10 * δ * l1Seminorm p βStar) := by
        dsimp [a, bStar, S_e]
        ring

end SlowRate

end Papers.arxiv_2410_12677

end

end
