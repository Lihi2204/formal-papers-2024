module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, José M. Ramón, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Weighted Essentially Non-Oscillatory Shepard method",
   arXiv:2412.02286, https://arxiv.org/abs/2412.02286v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02286.SmoothnessIndicators
public import Papers.arxiv_2412_02286.Weights

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Connected Non-Convex Cusp-Domain Counterexample to First-Order Convergence

Formalization under standard Lean axioms of a connected bounded open 2D cubic-cusp domain
$\Omega \subset \mathbb{R}^2$ and a function $f \in C^1(\overline{\Omega}) \cap C^\infty(\Omega)$
with uniformly bounded partial derivatives $|\partial_k f(z)| \le M$ on $\Omega$ and
$\|D_{\overline{\Omega}} f(z)\| \le M$ on $\overline{\Omega}$ for which refining quasi-uniform
point sets $\chi_N \subset \Omega$ ($h_{X,\Omega} \le 8 q_X$) with $h \to 0^+$ fails to converge
at rate $O(h M)$ when Euclidean balls of radius $4h$ bridge across the cubic cusp between the two
lobes of $\Omega$.

## Main declarations

* `Papers.arxiv_2412_02286.counterexample_teo2_connected_nonconvex_domain`: connected bounded
  open 2D cubic-cusp domain counterexample showing that quasi-uniform refinement with $h \to 0^+$
  can incur error $\Omega(h^{2/3}) \gg C h M$ even when $f \in C^1(\overline{\Omega}) \cap
  C^\infty(\Omega)$ if $\Omega$ is not convex.

## Source correspondence

`nonlinearshepard_v3.tex` (`arXiv:2412.02286v1`):
* Section 3, Theorem 3.2: necessity of convexity (or quasi-convexity) of
  $\Omega$ for $O(h)$ accuracy on bounded open domains even for $f \in C^1(\overline{\Omega})$.

## Formalization Notes

This theorem provides a formal counterexample under the paper's standing assumptions for the
omitted convexity hypothesis on $\Omega$ documented in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Function
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_02286

/-! ### 1. Basic Euclidean and Weight Helpers -/

private lemma norm_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ = √((u 0) ^ 2 + (u 1) ^ 2) := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma dist_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v = √((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [dist_eq_norm, norm_fin_two]
  rfl

private lemma sum_shiftedWeight_pos_nonneg_on {N n : ℕ} {ω : ℝ → ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {h : ℝ} (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hω_nonneg : ∀ r ≥ 0, 0 ≤ ω r) (hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ω r) :
    ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x := by
  intro x hx
  have hne_N : Nonempty (Fin N) := by
    by_contra hempty
    have hh0 : h = 0 := by
      rw [hh, Set.range_eq_empty_iff.mpr ⟨fun j ↦ hempty ⟨j⟩⟩, Metric.fillDistance_empty_left]
    linarith
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j ↦ dist x (nodes j))
    Finset.univ_nonempty
  have hdist_le : dist x (nodes j₀) ≤ h :=
    ((Metric.le_infDist (Set.range_nonempty nodes)).mpr (by
      rintro _ ⟨j, rfl⟩; exact hj₀ j (Finset.mem_univ j))).trans
      ((Metric.fillDistance_le_iff hΩ_ne hΩ_bdd).mp hh.symm.le x hx)
  have hmem : ‖nodes j₀ - x‖ / h ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg _) hh_pos.le,
      (div_le_one hh_pos).mpr (by simpa only [dist_eq_norm, norm_sub_rev] using hdist_le)⟩
  exact lt_of_lt_of_le (by rw [shiftedWeight_def]; exact hω_pos _ hmem)
    (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦ by
      rw [shiftedWeight_def]; exact hω_nonneg _ (div_nonneg (norm_nonneg _) hh_pos.le))
      (Finset.mem_univ j₀))

private lemma wendlandW2_le_one {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) : wendlandW2 c r ≤ 1 := by
  rw [← wendlandW2_zero c]
  exact wendlandW2_antitoneOn hc (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr

private lemma ind_le_one_of_zero_one {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ j, 0 ≤ f (nodes j) ∧ f (nodes j) ≤ 1) (k : Fin N) :
    smoothnessIndicator nodes R f k ≤ 1 := by
  let S := stencil nodes R k
  have hS_ne : S.Nonempty := Finset.card_pos.mp (card_stencil_pos nodes hR k)
  rw [smoothnessIndicator_def]
  refine (smoothnessIndicatorOn_le_rms_sub hS_ne f
    (RadialBasis.const_mem_euclideanPolySubspace n 1 0)).trans ?_
  rw [Real.sqrt_le_one]
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hsum_le : ∑ y ∈ S, (f y - 0) ^ 2 ≤ (S.card : ℝ) := by
    calc ∑ y ∈ S, (f y - 0) ^ 2
        ≤ ∑ _y ∈ S, (1 : ℝ) := Finset.sum_le_sum fun y hy ↦ by
          obtain ⟨j, -, rfl⟩ := (mem_stencil_iff nodes R k y).mp hy
          obtain ⟨h0, h1⟩ := hf j; rw [sub_zero]; nlinarith
      _ = S.card := by simp
  calc (S.card : ℝ)⁻¹ * ∑ y ∈ S, (f y - 0) ^ 2 ≤ (S.card : ℝ)⁻¹ * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    _ = 1 := inv_mul_cancel₀ hcard_pos.ne'

private lemma quarter_le_int_add_half_sq (d : ℤ) : (1 / 4 : ℝ) ≤ ((d : ℝ) + 1 / 2) ^ 2 := by
  have hz : 0 ≤ d * (d + 1) := by rcases le_or_gt 0 d with h | h <;> nlinarith
  have hr : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast hz
  nlinarith

/-! ### 2. Connected Bounded Open 2D Cubic-Cusp Domain -/

private def cuspL : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 1 ∈ Set.Ioo (0 : ℝ) 1 ∧ -2 < z 0 ∧ z 0 < -(z 1) ^ 3}

private def cuspR : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (z 1) ^ 3 < z 0 ∧ z 0 < 2}

private def cuspT : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 1 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ -2 < z 0 ∧ z 0 < 2}

private def cuspDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  cuspL ∪ cuspR ∪ cuspT

private def cuspK : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ z 1 ∈ Set.Icc (0 : ℝ) 1 ∧
    ((z 1) ^ 3 ≤ |z 0| ∨ 1 / 2 ≤ z 1)}

private lemma cuspL_open : IsOpen cuspL := by
  have h1 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 1 ∈ Set.Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have h2 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | -2 < z 0} :=
    isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have h3 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 0 < -(z 1) ^ 3} :=
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 3).neg)
  have heq : cuspL = {z | z 1 ∈ Set.Ioo (0 : ℝ) 1} ∩ ({z | -2 < z 0} ∩ {z | z 0 < -(z 1) ^ 3}) :=
    rfl
  rw [heq]
  exact h1.inter (h2.inter h3)

private lemma cuspR_open : IsOpen cuspR := by
  have h1 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 1 ∈ Set.Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have h2 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | (z 1) ^ 3 < z 0} :=
    isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 3)
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have h3 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 0 < 2} :=
    isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have heq : cuspR = {z | z 1 ∈ Set.Ioo (0 : ℝ) 1} ∩ ({z | (z 1) ^ 3 < z 0} ∩ {z | z 0 < 2}) :=
    rfl
  rw [heq]
  exact h1.inter (h2.inter h3)

private lemma cuspT_open : IsOpen cuspT := by
  have h1 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 1 ∈ Set.Ioo (1 / 2 : ℝ) 1} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have h2 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | -2 < z 0} :=
    isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have h3 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 0 < 2} :=
    isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have heq : cuspT = {z | z 1 ∈ Set.Ioo (1 / 2 : ℝ) 1} ∩ ({z | -2 < z 0} ∩ {z | z 0 < 2}) := rfl
  rw [heq]
  exact h1.inter (h2.inter h3)

private lemma cuspDomain_open : IsOpen cuspDomain :=
  (cuspL_open.union cuspR_open).union cuspT_open

private lemma cuspDomain_coord_bounds {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ cuspDomain) :
    z 0 ∈ Set.Ioo (-2 : ℝ) 2 ∧ z 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases hz with (⟨hz1, hz0_gt, hz0_lt⟩ | ⟨hz1, hz0_gt, hz0_lt⟩) | ⟨hz1, hz0_gt, hz0_lt⟩
  · have hcube : 0 < (z 1) ^ 3 := pow_pos hz1.1 3
    exact ⟨⟨hz0_gt, by linarith⟩, hz1⟩
  · have hcube : 0 < (z 1) ^ 3 := pow_pos hz1.1 3
    exact ⟨⟨by linarith, hz0_lt⟩, hz1⟩
  · exact ⟨⟨hz0_gt, hz0_lt⟩, ⟨by linarith [hz1.1], hz1.2⟩⟩

private lemma cuspDomain_bounded : Bornology.IsBounded cuspDomain := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 3)).subset fun z hz ↦ ?_
  obtain ⟨hz0, hz1⟩ := cuspDomain_coord_bounds hz
  rw [Metric.mem_ball, dist_zero_right, norm_fin_two, Real.sqrt_lt' (by norm_num)]
  nlinarith [hz0.1, hz0.2, hz1.1, hz1.2]

private lemma convex_cube_ineq {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * a + (1 - t) * b) ^ 3 ≤ t * a ^ 3 + (1 - t) * b ^ 3 := by
  have hdiff : t * a ^ 3 + (1 - t) * b ^ 3 - (t * a + (1 - t) * b) ^ 3 =
      t * (1 - t) * (a - b) ^ 2 * ((1 + t) * a + (2 - t) * b) := by ring
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h2 : 0 ≤ (1 + t) * a + (2 - t) * b := by nlinarith
  have hprod : 0 ≤ t * (1 - t) * (a - b) ^ 2 * ((1 + t) * a + (2 - t) * b) := by positivity
  linarith

private lemma convex_combination_lt_of_lt {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : x < y) (hu : u < v) :
    a * x + b * u < a * y + b * v := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hu
  · have : a * x < a * y := mul_lt_mul_of_pos_left hx ha_pos
    have : b * u ≤ b * v := mul_le_mul_of_nonneg_left hu.le hb
    linarith

private lemma cuspL_convex : Convex ℝ cuspL := by
  intro x hx y hy a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hc0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  have hc1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
  have hcube : ((a • x + b • y) 1) ^ 3 ≤ a * (x 1) ^ 3 + b * (y 1) ^ 3 := by
    rw [hc1, hb_eq]
    exact convex_cube_ineq hx.1.1.le hy.1.1.le ha ha1
  have h0_gt : -2 < (a • x + b • y) 0 := by
    rw [hc0]
    have := convex_combination_lt_of_lt ha hb hab hx.2.1 hy.2.1
    linarith [show a * (-2 : ℝ) + b * (-2) = -2 by rw [← add_mul, hab, one_mul]]
  have h0_lt : (a • x + b • y) 0 < -((a • x + b • y) 1) ^ 3 := by
    rw [hc0]
    have hlt := convex_combination_lt_of_lt ha hb hab hx.2.2 hy.2.2
    linarith
  refine ⟨⟨?_, ?_⟩, h0_gt, h0_lt⟩
  · rw [hc1]
    have hpos := convex_combination_lt_of_lt ha hb hab hx.1.1 hy.1.1
    linarith [show a * (0 : ℝ) + b * 0 = 0 by ring]
  · rw [hc1]
    have hlt := convex_combination_lt_of_lt ha hb hab hx.1.2 hy.1.2
    linarith [show a * (1 : ℝ) + b * 1 = 1 by rw [← add_mul, hab, one_mul]]

private lemma cuspR_convex : Convex ℝ cuspR := by
  intro x hx y hy a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hc0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  have hc1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
  have hcube : ((a • x + b • y) 1) ^ 3 ≤ a * (x 1) ^ 3 + b * (y 1) ^ 3 := by
    rw [hc1, hb_eq]
    exact convex_cube_ineq hx.1.1.le hy.1.1.le ha ha1
  have h0_gt : ((a • x + b • y) 1) ^ 3 < (a • x + b • y) 0 := by
    rw [hc0]
    have hlt := convex_combination_lt_of_lt ha hb hab hx.2.1 hy.2.1
    linarith
  have h0_lt : (a • x + b • y) 0 < 2 := by
    rw [hc0]
    have hlt := convex_combination_lt_of_lt ha hb hab hx.2.2 hy.2.2
    linarith [show a * (2 : ℝ) + b * 2 = 2 by rw [← add_mul, hab, one_mul]]
  refine ⟨⟨?_, ?_⟩, h0_gt, h0_lt⟩
  · rw [hc1]
    have hpos := convex_combination_lt_of_lt ha hb hab hx.1.1 hy.1.1
    linarith [show a * (0 : ℝ) + b * 0 = 0 by ring]
  · rw [hc1]
    have hlt := convex_combination_lt_of_lt ha hb hab hx.1.2 hy.1.2
    linarith [show a * (1 : ℝ) + b * 1 = 1 by rw [← add_mul, hab, one_mul]]

private lemma cuspT_convex : Convex ℝ cuspT := by
  intro x hx y hy a b ha hb hab
  have hc0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  have hc1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hc1]
    have hlt := convex_combination_lt_of_lt ha hb hab hx.1.1 hy.1.1
    linarith [show a * (1 / 2 : ℝ) + b * (1 / 2) = 1 / 2 by rw [← add_mul, hab, one_mul]]
  · rw [hc1]
    have hlt := convex_combination_lt_of_lt ha hb hab hx.1.2 hy.1.2
    linarith [show a * (1 : ℝ) + b * 1 = 1 by rw [← add_mul, hab, one_mul]]
  · rw [hc0]
    have hlt := convex_combination_lt_of_lt ha hb hab hx.2.1 hy.2.1
    linarith [show a * (-2 : ℝ) + b * (-2) = -2 by rw [← add_mul, hab, one_mul]]
  · rw [hc0]
    have hlt := convex_combination_lt_of_lt ha hb hab hx.2.2 hy.2.2
    linarith [show a * (2 : ℝ) + b * 2 = 2 by rw [← add_mul, hab, one_mul]]

private lemma cuspLT_mem :
    (!₂[-3 / 2, 3 / 4] : EuclideanSpace ℝ (Fin 2)) ∈ cuspL ∧
      (!₂[-3 / 2, 3 / 4] : EuclideanSpace ℝ (Fin 2)) ∈ cuspT := by
  constructor <;> simp [cuspL, cuspT] <;> norm_num

private lemma cuspRT_mem :
    (!₂[3 / 2, 3 / 4] : EuclideanSpace ℝ (Fin 2)) ∈ cuspR ∧
      (!₂[3 / 2, 3 / 4] : EuclideanSpace ℝ (Fin 2)) ∈ cuspT := by
  constructor <;> simp [cuspR, cuspT] <;> norm_num

private lemma cuspDomain_connected : IsConnected cuspDomain := by
  let pLT : EuclideanSpace ℝ (Fin 2) := !₂[-3 / 2, 3 / 4]
  let pRT : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, 3 / 4]
  have hconnL : IsConnected cuspL := ⟨⟨pLT, cuspLT_mem.1⟩, cuspL_convex.isPreconnected⟩
  have hconnR : IsConnected cuspR := ⟨⟨pRT, cuspRT_mem.1⟩, cuspR_convex.isPreconnected⟩
  have hconnT : IsConnected cuspT := ⟨⟨pLT, cuspLT_mem.2⟩, cuspT_convex.isPreconnected⟩
  have hconnLT : IsConnected (cuspL ∪ cuspT) :=
    hconnL.union ⟨pLT, cuspLT_mem.1, cuspLT_mem.2⟩ hconnT
  have hunion : (cuspL ∪ cuspT) ∪ cuspR = cuspDomain := by
    ext z; simp only [cuspDomain, Set.mem_union]; tauto
  exact hunion ▸ hconnLT.union ⟨pRT, Or.inr cuspRT_mem.2, cuspRT_mem.1⟩ hconnR

private lemma cuspDomain_not_convex : ¬ Convex ℝ cuspDomain := by
  intro hconv
  let pL : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, 1 / 4]
  let pR : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 4]
  have hpL : pL ∈ cuspDomain := Or.inl (Or.inl (by simp [cuspL, pL]; norm_num))
  have hpR : pR ∈ cuspDomain := Or.inl (Or.inr (by simp [cuspR, pR]; norm_num))
  have hmid : (1 / 2 : ℝ) • pL + (1 / 2 : ℝ) • pR ∈ cuspDomain :=
    hconv hpL hpR (by norm_num) (by norm_num) (by norm_num)
  have hmid0 : ((1 / 2 : ℝ) • pL + (1 / 2 : ℝ) • pR) 0 = 0 := by simp [pL, pR]; norm_num
  have hmid1 : ((1 / 2 : ℝ) • pL + (1 / 2 : ℝ) • pR) 1 = 1 / 4 := by simp [pL, pR]; norm_num
  rcases hmid with (⟨_, _, hlt⟩ | ⟨_, hgt, _⟩) | ⟨hgt, _⟩
  · rw [hmid0, hmid1] at hlt; norm_num at hlt
  · rw [hmid0, hmid1] at hgt; norm_num at hgt
  · rw [hmid1] at hgt; linarith [hgt.1]

private lemma cuspK_closed : IsClosed cuspK := by
  have hc0 : IsClosed {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Icc (-2 : ℝ) 2} :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hc1 : IsClosed {z : EuclideanSpace ℝ (Fin 2) | z 1 ∈ Set.Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hcusp : IsClosed {z : EuclideanSpace ℝ (Fin 2) | (z 1) ^ 3 ≤ |z 0|} :=
    isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 3)
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs
  have htop : IsClosed {z : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) ≤ z 1} :=
    isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have heq : cuspK = {z | z 0 ∈ Set.Icc (-2 : ℝ) 2} ∩
      ({z | z 1 ∈ Set.Icc (0 : ℝ) 1} ∩ ({z | (z 1) ^ 3 ≤ |z 0|} ∪ {z | (1 / 2 : ℝ) ≤ z 1})) :=
    rfl
  rw [heq]
  exact hc0.inter (hc1.inter (hcusp.union htop))

private lemma closure_cuspDomain_subset_cuspK : closure cuspDomain ⊆ cuspK := by
  refine closure_minimal (fun z hz ↦ ?_) cuspK_closed
  obtain ⟨hz0, hz1⟩ := cuspDomain_coord_bounds hz
  refine ⟨⟨hz0.1.le, hz0.2.le⟩, ⟨hz1.1.le, hz1.2.le⟩, ?_⟩
  rcases hz with (⟨_, _, hz_lt⟩ | ⟨_, hz_gt, _⟩) | ⟨hz_top, _⟩
  · exact Or.inl ((le_of_lt (by linarith : (z 1) ^ 3 < -z 0)).trans (neg_le_abs (z 0)))
  · exact Or.inl (hz_gt.le.trans (le_abs_self (z 0)))
  · exact Or.inr hz_top.1.le

private lemma cuspDomain_closure_uniqueDiffOn : UniqueDiffOn ℝ (closure cuspDomain) := by
  have hL_int : (interior cuspL).Nonempty :=
    ⟨!₂[-3 / 2, 3 / 4], by rw [cuspL_open.interior_eq]; exact cuspLT_mem.1⟩
  have hR_int : (interior cuspR).Nonempty :=
    ⟨!₂[3 / 2, 3 / 4], by rw [cuspR_open.interior_eq]; exact cuspRT_mem.1⟩
  have hT_int : (interior cuspT).Nonempty :=
    ⟨!₂[-3 / 2, 3 / 4], by rw [cuspT_open.interior_eq]; exact cuspLT_mem.2⟩
  intro z hz
  have hz' : z ∈ closure cuspL ∪ closure cuspR ∪ closure cuspT := by
    simpa only [cuspDomain, closure_union] using hz
  rcases hz' with (hzL | hzR) | hzT
  · exact ((uniqueDiffWithinAt_convex cuspL_convex hL_int hzL).mono
      (Set.subset_union_left.trans Set.subset_union_left)).closure
  · exact ((uniqueDiffWithinAt_convex cuspR_convex hR_int hzR).mono
      (Set.subset_union_right.trans Set.subset_union_left)).closure
  · exact ((uniqueDiffWithinAt_convex cuspT_convex hT_int hzT).mono
      Set.subset_union_right).closure

/-! ### 3. $C^1(\overline{\Omega}) \cap C^\infty(\Omega)$ Test Function on the Cusp Domain -/

private noncomputable def cuspYBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def cuspG1 (y : ℝ) : ℝ :=
  cuspYBump y * y ^ 2

private noncomputable def proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1

private lemma proj1_apply (z : EuclideanSpace ℝ (Fin 2)) : proj1 z = z 1 := rfl

private noncomputable def cuspG (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cuspG1 (proj1 z)

private noncomputable def cuspFun (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < z 0 then cuspG z else 0

private noncomputable def cuspFunDeriv (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  if 0 < z 0 then fderiv ℝ cuspG z else 0

private lemma cuspG1_contDiff : ContDiff ℝ (⊤ : ℕ∞) cuspG1 :=
  (cuspYBump.contDiff (n := ⊤)).mul (contDiff_id.pow 2)

private lemma cuspG_contDiff : ContDiff ℝ (⊤ : ℕ∞) cuspG :=
  cuspG1_contDiff.comp proj1.contDiff

private lemma cuspYBump_eq_zero_of_le_abs {y : ℝ} (hy : 1 / 3 ≤ |y|) : cuspYBump y = 0 := by
  apply cuspYBump.zero_of_le_dist
  have hrOut : cuspYBump.rOut = 1 / 3 := rfl
  rw [hrOut, Real.dist_eq, sub_zero]
  exact hy

private lemma cuspYBump_eq_one_of_abs_le {y : ℝ} (hy : |y| ≤ 1 / 4) : cuspYBump y = 1 := by
  apply cuspYBump.one_of_mem_closedBall
  have hrIn : cuspYBump.rIn = 1 / 4 := rfl
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, hrIn]
  exact hy

private lemma cuspG_eq_zero_of_le_abs {z : EuclideanSpace ℝ (Fin 2)} (hz : 1 / 3 ≤ |z 1|) :
    cuspG z = 0 := by
  rw [cuspG, cuspG1, proj1_apply, cuspYBump_eq_zero_of_le_abs hz, zero_mul]

private lemma cuspG_range (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ cuspG z ∧ cuspG z ≤ 1 := by
  rw [cuspG, cuspG1, proj1_apply]
  refine ⟨mul_nonneg cuspYBump.nonneg (sq_nonneg _), ?_⟩
  rcases lt_or_ge |z 1| (1 / 3) with hz | hz
  · have hsq : (z 1) ^ 2 ≤ 1 := by have habs := abs_lt.mp hz; nlinarith
    calc cuspYBump (z 1) * (z 1) ^ 2 ≤ 1 * (z 1) ^ 2 :=
          mul_le_mul_of_nonneg_right cuspYBump.le_one (sq_nonneg _)
      _ ≤ 1 := by linarith
  · rw [cuspYBump_eq_zero_of_le_abs hz, zero_mul]; norm_num

private lemma cuspFun_range (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ cuspFun z ∧ cuspFun z ≤ 1 := by
  dsimp only [cuspFun]
  split_ifs
  · exact cuspG_range z
  · norm_num

private lemma cuspFun_abs_le_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    |cuspFun z| ≤ ‖z‖ ^ 2 := by
  have hz1_sq : (z 1) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_fin_two, Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  dsimp only [cuspFun]
  split_ifs
  · rw [cuspG, cuspG1, proj1_apply, abs_mul, abs_of_nonneg cuspYBump.nonneg,
      abs_of_nonneg (sq_nonneg _)]
    calc cuspYBump (z 1) * (z 1) ^ 2 ≤ 1 * (z 1) ^ 2 :=
          mul_le_mul_of_nonneg_right cuspYBump.le_one (sq_nonneg _)
      _ = (z 1) ^ 2 := one_mul _
      _ ≤ ‖z‖ ^ 2 := hz1_sq
  · rw [abs_zero]; exact sq_nonneg _

private lemma fderiv_cuspG_zero : fderiv ℝ cuspG 0 = 0 := by
  have hb : HasDerivAt cuspYBump (deriv cuspYBump 0) 0 :=
    ((cuspYBump.contDiff (n := 1)).contDiffAt.differentiableAt one_ne_zero).hasDerivAt
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hasDerivAt_pow 2 (0 : ℝ)
  have hg1_mul : HasDerivAt (fun y ↦ cuspYBump y * y ^ 2) 0 0 := by
    convert hb.mul hsq using 1
    ring
  have hg1 : HasDerivAt cuspG1 0 0 := hg1_mul
  have hfd := (hg1.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) proj1.hasFDerivAt).fderiv
  rw [show cuspG = cuspG1 ∘ ⇑proj1 from rfl, hfd]
  ext v
  simp

private lemma cuspFun_hasFDerivAt_on_K :
    ∀ z ∈ cuspK, HasFDerivAt cuspFun (cuspFunDeriv z) z ∧ ContinuousAt cuspFunDeriv z := by
  intro z hz
  rcases lt_trichotomy (z 0) 0 with hz_neg | hz_zero | hz_pos
  · have hU_open : IsOpen {w : EuclideanSpace ℝ (Fin 2) | w 0 < 0} :=
      isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    have hev_f : cuspFun =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU_open.mem_nhds hz_neg] with w hw
      have hw0 : w 0 < 0 := hw
      dsimp only [cuspFun]; split_ifs
      · linarith
      · rfl
    have hev_d : cuspFunDeriv =ᶠ[𝓝 z] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      filter_upwards [hU_open.mem_nhds hz_neg] with w hw
      have hw0 : w 0 < 0 := hw
      dsimp only [cuspFunDeriv]; split_ifs
      · linarith
      · rfl
    rw [hev_d.eq_of_nhds]
    exact ⟨(hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev_f,
      continuousAt_const.congr_of_eventuallyEq hev_d⟩
  · rcases le_or_gt (1 / 2 : ℝ) (z 1) with hz_top | hz_low
    · have hU_open : IsOpen {w : EuclideanSpace ℝ (Fin 2) | (1 / 3 : ℝ) < w 1} :=
        isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
      have hzU : z ∈ {w : EuclideanSpace ℝ (Fin 2) | (1 / 3 : ℝ) < w 1} := by
        change (1 / 3 : ℝ) < z 1; linarith
      have hG_zero : ∀ w ∈ {w : EuclideanSpace ℝ (Fin 2) | (1 / 3 : ℝ) < w 1}, cuspG w = 0 :=
        fun w hw ↦ cuspG_eq_zero_of_le_abs (le_trans (le_of_lt hw) (le_abs_self (w 1)))
      have hGd_zero : ∀ w ∈ {w : EuclideanSpace ℝ (Fin 2) | (1 / 3 : ℝ) < w 1},
          fderiv ℝ cuspG w = 0 := fun w hw ↦ by
        have hev : cuspG =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hU_open.mem_nhds hw] with u hu; exact hG_zero u hu
        rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      have hev_f : cuspFun =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hU_open.mem_nhds hzU] with w hw
        dsimp only [cuspFun]; split_ifs
        · exact hG_zero w hw
        · rfl
      have hev_d : cuspFunDeriv =ᶠ[𝓝 z] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
        filter_upwards [hU_open.mem_nhds hzU] with w hw
        dsimp only [cuspFunDeriv]; split_ifs
        · exact hGd_zero w hw
        · rfl
      rw [hev_d.eq_of_nhds]
      exact ⟨(hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev_f,
        continuousAt_const.congr_of_eventuallyEq hev_d⟩
    · have hz1_cube : (z 1) ^ 3 ≤ 0 := by
        rcases hz.2.2 with hle | htop
        · simpa [hz_zero] using hle
        · linarith
      have hz1_zero : z 1 = 0 := by
        refine le_antisymm ?_ hz.2.1.1
        by_contra hgt
        push Not at hgt
        linarith [pow_pos hgt 3]
      have hz_pt0 : z = 0 := PiLp.ext fun i ↦ by fin_cases i <;> simp [hz_zero, hz1_zero]
      subst hz_pt0
      have hderiv0 : cuspFunDeriv 0 = 0 := by simp [cuspFunDeriv]
      have hf0 : cuspFun 0 = 0 := by simp [cuspFun]
      have hfd0 : HasFDerivAt cuspFun (cuspFunDeriv 0) 0 := by
        rw [hderiv0, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with w hw
        rw [mem_ball_zero_iff] at hw
        rw [hf0, sub_zero, zero_apply, sub_zero, sub_zero, Real.norm_eq_abs]
        calc |cuspFun w| ≤ ‖w‖ ^ 2 := cuspFun_abs_le_norm_sq w
          _ = ‖w‖ * ‖w‖ := sq ‖w‖
          _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hw.le (norm_nonneg w)
      have hcont0 : ContinuousAt cuspFunDeriv 0 := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hG_cont : ContinuousAt (fderiv ℝ cuspG) 0 :=
          (cuspG_contDiff.continuous_fderiv (by simp)).continuousAt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hG_cont ε hε
        refine ⟨δ, hδ_pos, fun {w} hw ↦ ?_⟩
        rw [dist_eq_norm, hderiv0, sub_zero]
        have hle_G : ‖cuspFunDeriv w‖ ≤ ‖fderiv ℝ cuspG w‖ := by
          dsimp only [cuspFunDeriv]; split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
        have hG_lt : ‖fderiv ℝ cuspG w‖ < ε := by
          simpa [dist_eq_norm, fderiv_cuspG_zero] using hδ hw
        exact hle_G.trans_lt hG_lt
      exact ⟨hfd0, hcont0⟩
  · have hU_open : IsOpen {w : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < w 0} :=
      isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    have hev_f : cuspFun =ᶠ[𝓝 z] cuspG := by
      filter_upwards [hU_open.mem_nhds hz_pos] with w hw
      have hw0 : 0 < w 0 := hw
      dsimp only [cuspFun]; split_ifs
      · rfl
      · linarith
    have hev_d : cuspFunDeriv =ᶠ[𝓝 z] fderiv ℝ cuspG := by
      filter_upwards [hU_open.mem_nhds hz_pos] with w hw
      have hw0 : 0 < w 0 := hw
      dsimp only [cuspFunDeriv]; split_ifs
      · rfl
      · linarith
    have hG_cd := cuspG_contDiff.contDiffAt (x := z)
    have hG_fd : HasFDerivAt cuspG (fderiv ℝ cuspG z) z :=
      (hG_cd.differentiableAt (by simp)).hasFDerivAt
    have hG_dcont : ContinuousAt (fderiv ℝ cuspG) z :=
      (cuspG_contDiff.continuous_fderiv (by simp)).continuousAt
    rw [hev_d.eq_of_nhds]
    exact ⟨hG_fd.congr_of_eventuallyEq hev_f, hG_dcont.congr_of_eventuallyEq hev_d⟩

private lemma cuspFun_contDiffOn_domain : ContDiffOn ℝ (⊤ : ℕ∞) cuspFun cuspDomain := by
  intro z hz
  rcases hz with (⟨hz1, _, _⟩ | ⟨hz1, hz0_gt, _⟩) | ⟨hz1, _⟩
  · have hz_neg : z 0 < 0 := by linarith [pow_pos hz1.1 3]
    have hU_open : IsOpen {w : EuclideanSpace ℝ (Fin 2) | w 0 < 0} :=
      isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    have hev : cuspFun =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU_open.mem_nhds hz_neg] with w hw
      have hw0 : w 0 < 0 := hw
      dsimp only [cuspFun]; split_ifs
      · linarith
      · rfl
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hz_pos : 0 < z 0 := lt_trans (pow_pos hz1.1 3) hz0_gt
    have hU_open : IsOpen {w : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < w 0} :=
      isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    have hev : cuspFun =ᶠ[𝓝 z] cuspG := by
      filter_upwards [hU_open.mem_nhds hz_pos] with w hw
      have hw0 : 0 < w 0 := hw
      dsimp only [cuspFun]; split_ifs
      · rfl
      · linarith
    exact (cuspG_contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hU_open : IsOpen {w : EuclideanSpace ℝ (Fin 2) | (1 / 3 : ℝ) < w 1} :=
      isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
    have hzU : (1 / 3 : ℝ) < z 1 := by linarith [hz1.1]
    have hev : cuspFun =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      have hw1 : (1 / 3 : ℝ) < w 1 := hw
      dsimp only [cuspFun]; split_ifs
      · exact cuspG_eq_zero_of_le_abs (le_trans hw1.le (le_abs_self (w 1)))
      · rfl
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma cuspFun_regularity_props :
    ContDiffOn ℝ 1 cuspFun (closure cuspDomain) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) cuspFun cuspDomain ∧
      ∃ M : ℝ, 0 < M ∧
        (∀ z ∈ cuspDomain, ∀ k : Fin 2, |TauCeti.coordinateDeriv [k] cuspFun z| ≤ M) ∧
        (∀ z ∈ closure cuspDomain, ‖fderivWithin ℝ cuspFun (closure cuspDomain) z‖ ≤ M) := by
  have hcd_K : ContDiffOn ℝ 1 cuspFun cuspK := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro z hz
    refine ⟨cuspK, by rw [insert_eq_of_mem hz]; exact self_mem_nhdsWithin,
      fun h ↦ by simp at h, cuspFunDeriv,
      fun y hy ↦ (cuspFun_hasFDerivAt_on_K y hy).1.hasFDerivWithinAt,
      contDiffOn_zero.mpr fun y hy ↦ (cuspFun_hasFDerivAt_on_K y hy).2.continuousWithinAt⟩
  have hg1_cont : Continuous (deriv cuspG1) := cuspG1_contDiff.continuous_deriv (by simp)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn hg1_cont.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hderiv_g1 : ∀ y : ℝ, |deriv cuspG1 y| ≤ M := fun y ↦ by
    rcases le_or_gt |y| 1 with hy | hy
    · have hnorm : ‖deriv cuspG1 y‖ ≤ M₀ :=
        hM₀ y (by simpa [Metric.mem_closedBall, Real.dist_eq] using hy)
      rw [Real.norm_eq_abs] at hnorm
      exact hnorm.trans (le_max_left _ _)
    · have hev : cuspG1 =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_Ioi.preimage continuous_abs).mem_nhds hy] with t ht
        have h1t : (1 : ℝ) < |t| := ht
        dsimp only [cuspG1]
        rw [cuspYBump_eq_zero_of_le_abs (by linarith), zero_mul]
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hM_pos.le
  have hproj1_norm : ‖proj1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [Real.norm_eq_abs, proj1_apply, one_mul]
    exact PiLp.norm_apply_le w 1
  have hderiv_G : ∀ z : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ cuspG z‖ ≤ M := fun z ↦ by
    have hfd_eq : fderiv ℝ cuspG z = (fderiv ℝ cuspG1 (proj1 z)).comp proj1 :=
      ((cuspG1_contDiff.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp z
        proj1.hasFDerivAt).fderiv
    have hfd_g1_norm : ‖fderiv ℝ cuspG1 (proj1 z)‖ ≤ |deriv cuspG1 (proj1 z)| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun t ↦ ?_
      rw [fderiv_eq_smul_deriv, Real.norm_eq_abs, smul_eq_mul, abs_mul, Real.norm_eq_abs, mul_comm]
    rw [hfd_eq]
    calc ‖(fderiv ℝ cuspG1 (proj1 z)).comp proj1‖
        ≤ ‖fderiv ℝ cuspG1 (proj1 z)‖ * ‖proj1‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ |deriv cuspG1 (proj1 z)| * 1 := mul_le_mul hfd_g1_norm hproj1_norm (norm_nonneg _)
            (abs_nonneg _)
      _ ≤ M * 1 := mul_le_mul_of_nonneg_right (hderiv_g1 (proj1 z)) zero_le_one
      _ = M := mul_one M
  have hderiv_bound : ∀ z : EuclideanSpace ℝ (Fin 2), ‖cuspFunDeriv z‖ ≤ M := fun z ↦ by
    dsimp only [cuspFunDeriv]; split_ifs
    · exact hderiv_G z
    · rw [norm_zero]; exact hM_pos.le
  refine ⟨hcd_K.mono closure_cuspDomain_subset_cuspK, cuspFun_contDiffOn_domain,
    M, hM_pos, fun z hz k ↦ ?_, fun z hz ↦ ?_⟩
  · have hfd :=
      (cuspFun_hasFDerivAt_on_K z (closure_cuspDomain_subset_cuspK (subset_closure hz))).1.fderiv
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfd]
    have hle := ContinuousLinearMap.le_opNorm (cuspFunDeriv z) (EuclideanSpace.single k (1 : ℝ))
    have hsn : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
      rw [PiLp.norm_single, norm_one]
    rw [Real.norm_eq_abs, hsn, mul_one] at hle
    exact hle.trans (hderiv_bound z)
  · have hfd_within : fderivWithin ℝ cuspFun (closure cuspDomain) z = cuspFunDeriv z :=
      (cuspFun_hasFDerivAt_on_K z (closure_cuspDomain_subset_cuspK hz)).1.hasFDerivWithinAt
        |>.fderivWithin (cuspDomain_closure_uniqueDiffOn z hz)
    rw [hfd_within]
    exact hderiv_bound z

/-! ### 4. Lattice Approximation on the Cusp Domain -/

private noncomputable def lat2 (s : ℝ) (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℝ) * s, (p.2 : ℝ) * s]

private lemma round_open_interval {s t : ℝ} (hs : 0 < s) {A B : ℤ} (hAB : A + 2 ≤ B)
    (htA : (A : ℝ) * s < t) (htB : t < (B : ℝ) * s) :
    ∃ m : ℤ, (A : ℝ) * s < (m : ℝ) * s ∧ (m : ℝ) * s < (B : ℝ) * s ∧
      |t - (m : ℝ) * s| ≤ s := by
  by_cases hlt : t < ((B - 1 : ℤ) : ℝ) * s
  · let m : ℤ := ⌊t / s⌋ + 1
    have hAm : A < m := by
      have hlt_div : (A : ℝ) < t / s := (lt_div_iff₀ hs).mpr htA
      have hle_fl : A ≤ ⌊t / s⌋ := Int.le_floor.mpr hlt_div.le
      omega
    have hmB : m < B := by
      have h1 : (⌊t / s⌋ : ℝ) ≤ t / s := Int.floor_le _
      have h2 : t / s < ((B - 1 : ℤ) : ℝ) := (div_lt_iff₀ hs).mpr hlt
      rw [Int.cast_sub, Int.cast_one] at h2
      have h3 : (m : ℝ) < B := by push_cast [m]; linarith
      exact_mod_cast h3
    have hm_gt : t < (m : ℝ) * s := by
      have hfl := Int.lt_floor_add_one (t / s)
      have hdiv : t / s < (m : ℝ) := by push_cast [m]; exact hfl
      exact (div_lt_iff₀ hs).mp hdiv
    have hm_le : (m : ℝ) * s ≤ t + s := by
      have hfl : (⌊t / s⌋ : ℝ) ≤ t / s := Int.floor_le _
      have hm_div : (m : ℝ) ≤ t / s + 1 := by push_cast [m]; linarith
      calc (m : ℝ) * s ≤ (t / s + 1) * s := mul_le_mul_of_nonneg_right hm_div hs.le
        _ = t + s := by field_simp
    refine ⟨m, mul_lt_mul_of_pos_right (by exact_mod_cast hAm) hs,
      mul_lt_mul_of_pos_right (by exact_mod_cast hmB) hs,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · push Not at hlt
    refine ⟨B - 1, mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : A < B - 1)) hs,
      mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : B - 1 < B)) hs, ?_⟩
    have hB_eq : (B : ℝ) * s - ((B - 1 : ℤ) : ℝ) * s = s := by push_cast; ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma round_cuspR {k : ℕ} (hk : 1 ≤ k) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ cuspR) :
    let s : ℝ := 1 / (16 * (k : ℝ) ^ 3)
    ∃ a b : ℤ, lat2 s (a, b) ∈ cuspR ∧ dist z (lat2 s (a, b)) ≤ 3 * s := by
  intro s
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 / 16 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h32 : ((32 * (k : ℤ) ^ 3 : ℤ) : ℝ) * s = 2 := by
    simp only [s, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
    field_simp; norm_num
  rcases hz with ⟨⟨hz1_pos, hz1_lt1⟩, hz_cube, _⟩
  obtain ⟨b, hy'_pos, hy'_lt1, hy'_dist, hy'_prop⟩ :
      ∃ b : ℤ, 0 < (b : ℝ) * s ∧ (b : ℝ) * s < 1 ∧ |z 1 - (b : ℝ) * s| ≤ 2 * s ∧
        ((z 1 ≤ 2 * s ∧ (b : ℝ) * s = s) ∨ (2 * s < z 1 ∧ (b : ℝ) * s < z 1)) := by
    rcases le_or_gt (z 1) (2 * s) with hy_le | hy_gt
    · refine ⟨1, by simpa using hs_pos, by simpa using (by linarith : s < 1),
        abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩, Or.inl ⟨hy_le, by simp⟩⟩
    · let b : ℤ := ⌊z 1 / s⌋ - 1
      have h2_div : (2 : ℝ) < z 1 / s := (lt_div_iff₀ hs_pos).mpr hy_gt
      have h2_fl : (2 : ℤ) ≤ ⌊z 1 / s⌋ := Int.le_floor.mpr (by exact_mod_cast h2_div.le)
      have hb_pos : 0 < (b : ℝ) * s := mul_pos (by exact_mod_cast (by omega : 0 < b)) hs_pos
      have hb_le_sub : (b : ℝ) ≤ z 1 / s - 1 := by
        have hfl := Int.floor_le (z 1 / s); push_cast [b]; linarith
      have hy'_le : (b : ℝ) * s ≤ z 1 - s := by
        calc (b : ℝ) * s ≤ (z 1 / s - 1) * s := mul_le_mul_of_nonneg_right hb_le_sub hs_pos.le
          _ = z 1 - s := by field_simp
      have hy'_lt : (b : ℝ) * s < z 1 := by linarith
      have hb_gt_sub : z 1 / s - 2 < (b : ℝ) := by
        have hfl := Int.lt_floor_add_one (z 1 / s); push_cast [b]; linarith
      have hy'_gt : z 1 - 2 * s < (b : ℝ) * s := by
        calc z 1 - 2 * s = (z 1 / s - 2) * s := by field_simp
          _ < (b : ℝ) * s := mul_lt_mul_of_pos_right hb_gt_sub hs_pos
      exact ⟨b, hb_pos, hy'_lt.trans hz1_lt1, abs_le.mpr ⟨by linarith, by linarith⟩,
        Or.inr ⟨hy_gt, hy'_lt⟩⟩
  obtain ⟨a, ha_cube, ha_lt2, hx'_dist⟩ :
      ∃ a : ℤ, ((b : ℝ) * s) ^ 3 < (a : ℝ) * s ∧ (a : ℝ) * s < 2 ∧ |z 0 - (a : ℝ) * s| ≤ s := by
    by_cases hx_lt : z 0 < 2 - s
    · let a : ℤ := ⌊z 0 / s⌋ + 1
      have hz0_pos : 0 < z 0 := lt_trans (pow_pos hz1_pos 3) hz_cube
      have h0_fl : 0 ≤ ⌊z 0 / s⌋ := Int.floor_nonneg.mpr (div_nonneg hz0_pos.le hs_pos.le)
      have hs_le_x' : s ≤ (a : ℝ) * s := by
        simpa using mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : 1 ≤ a) : (1 : ℝ) ≤ a) hs_pos.le
      have hx_lt_x' : z 0 < (a : ℝ) * s := by
        have hfl := Int.lt_floor_add_one (z 0 / s)
        exact (div_lt_iff₀ hs_pos).mp (by push_cast [a]; exact hfl)
      have hx'_le : (a : ℝ) * s ≤ z 0 + s := by
        have hfl := Int.floor_le (z 0 / s)
        have hdiv : (a : ℝ) ≤ z 0 / s + 1 := by push_cast [a]; linarith
        calc (a : ℝ) * s ≤ (z 0 / s + 1) * s := mul_le_mul_of_nonneg_right hdiv hs_pos.le
          _ = z 0 + s := by field_simp
      have hx'_cube : ((b : ℝ) * s) ^ 3 < (a : ℝ) * s := by
        rcases hy'_prop with ⟨_, hy'_eq⟩ | ⟨_, hy'_lt_z1⟩
        · rw [hy'_eq]
          have hs2 : s ^ 2 < 1 := by nlinarith
          have hs3 : s ^ 3 < s := by nlinarith
          exact hs3.trans_le hs_le_x'
        · exact (pow_lt_pow_left₀ hy'_lt_z1 hy'_pos.le (by norm_num)).trans
            (hz_cube.trans hx_lt_x')
      exact ⟨a, hx'_cube, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · push Not at hx_lt
      let a : ℤ := 32 * (k : ℤ) ^ 3 - 1
      have ha_eq : (a : ℝ) * s = 2 - s := by
        simp only [a, Int.cast_sub, Int.cast_one]; rw [sub_mul, h32, one_mul]
      have hy3_lt1 : ((b : ℝ) * s) ^ 3 < 1 := pow_lt_one₀ hy'_pos.le hy'_lt1 (by norm_num)
      exact ⟨a, by rw [ha_eq]; linarith, by rw [ha_eq]; linarith,
        abs_le.mpr ⟨by rw [ha_eq]; linarith, by rw [ha_eq]; linarith⟩⟩
  refine ⟨a, b, ⟨⟨hy'_pos, hy'_lt1⟩, ha_cube, ha_lt2⟩, ?_⟩
  rw [dist_fin_two, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq0 : (z 0 - (a : ℝ) * s) ^ 2 ≤ s ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx'_dist 2
  have hsq1 : (z 1 - (b : ℝ) * s) ^ 2 ≤ (2 * s) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy'_dist 2
  calc (z 0 - (lat2 s (a, b)) 0) ^ 2 + (z 1 - (lat2 s (a, b)) 1) ^ 2
      = (z 0 - (a : ℝ) * s) ^ 2 + (z 1 - (b : ℝ) * s) ^ 2 := by simp [lat2]
    _ ≤ s ^ 2 + (2 * s) ^ 2 := add_le_add hsq0 hsq1
    _ ≤ (3 * s) ^ 2 := by nlinarith [sq_nonneg s]

private lemma round_cuspDomain {k : ℕ} (hk : 1 ≤ k) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ cuspDomain) :
    let s : ℝ := 1 / (16 * (k : ℝ) ^ 3)
    ∃ a b : ℤ, lat2 s (a, b) ∈ cuspDomain ∧ dist z (lat2 s (a, b)) ≤ 3 * s := by
  intro s
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs_pos : 0 < s := by positivity
  rcases hz with (hzL | hzR) | hzT
  · let w : EuclideanSpace ℝ (Fin 2) := !₂[-z 0, z 1]
    have hwR : w ∈ cuspR := by
      refine ⟨hzL.1, ?_, ?_⟩
      · change (z 1) ^ 3 < -z 0; linarith [hzL.2.2]
      · change -z 0 < 2; linarith [hzL.2.1]
    obtain ⟨a, b, habR, hdist⟩ := round_cuspR hk hwR
    have habL : lat2 s (-a, b) ∈ cuspL := by
      refine ⟨habR.1, ?_, ?_⟩
      · change -2 < ((-a : ℤ) : ℝ) * s
        have : (a : ℝ) * s < 2 := habR.2.2
        push_cast; linarith
      · change ((-a : ℤ) : ℝ) * s < -((b : ℝ) * s) ^ 3
        have : ((b : ℝ) * s) ^ 3 < (a : ℝ) * s := habR.2.1
        push_cast; linarith
    have hdist_eq : dist z (lat2 s (-a, b)) = dist w (lat2 s (a, b)) := by
      rw [dist_fin_two, dist_fin_two]
      congr 1
      have h0 : z 0 - (lat2 s (-a, b)) 0 = -(w 0 - (lat2 s (a, b)) 0) := by
        simp [w, lat2]; ring
      have h1 : z 1 - (lat2 s (-a, b)) 1 = w 1 - (lat2 s (a, b)) 1 := by
        simp [w, lat2]
      rw [h0, h1, neg_sq]
    exact ⟨-a, b, Or.inl (Or.inl habL), hdist_eq.symm ▸ hdist⟩
  · obtain ⟨a, b, habR, hdist⟩ := round_cuspR hk hzR
    exact ⟨a, b, Or.inl (Or.inr habR), hdist⟩
  · have h32_pos : ((32 * (k : ℤ) ^ 3 : ℤ) : ℝ) * s = 2 := by
      simp only [s, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
      field_simp; norm_num
    have h32_neg : ((-32 * (k : ℤ) ^ 3 : ℤ) : ℝ) * s = -2 := by
      simp only [s, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
      field_simp; norm_num
    have h8 : ((8 * (k : ℤ) ^ 3 : ℤ) : ℝ) * s = 1 / 2 := by
      simp only [s, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
      field_simp; norm_num
    have h16 : ((16 * (k : ℤ) ^ 3 : ℤ) : ℝ) * s = 1 := by
      simp only [s, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
      field_simp
    have hk3_ge1 : (1 : ℤ) ≤ (k : ℤ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
    obtain ⟨a, ha_gt, ha_lt, ha_dist⟩ := round_open_interval hs_pos
      (A := -32 * (k : ℤ) ^ 3) (B := 32 * (k : ℤ) ^ 3) (by omega)
      (by rw [h32_neg]; exact hzT.2.1) (by rw [h32_pos]; exact hzT.2.2)
    obtain ⟨b, hb_gt, hb_lt, hb_dist⟩ := round_open_interval hs_pos
      (A := 8 * (k : ℤ) ^ 3) (B := 16 * (k : ℤ) ^ 3) (by omega)
      (by rw [h8]; exact hzT.1.1) (by rw [h16]; exact hzT.1.2)
    have habT : lat2 s (a, b) ∈ cuspT := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · change 1 / 2 < (b : ℝ) * s; linarith
      · change (b : ℝ) * s < 1; linarith
      · change -2 < (a : ℝ) * s; linarith
      · change (a : ℝ) * s < 2; linarith
    refine ⟨a, b, Or.inr habT, ?_⟩
    rw [dist_fin_two, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq0 : (z 0 - (a : ℝ) * s) ^ 2 ≤ s ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha_dist 2
    have hsq1 : (z 1 - (b : ℝ) * s) ^ 2 ≤ s ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb_dist 2
    calc (z 0 - (lat2 s (a, b)) 0) ^ 2 + (z 1 - (lat2 s (a, b)) 1) ^ 2
        = (z 0 - (a : ℝ) * s) ^ 2 + (z 1 - (b : ℝ) * s) ^ 2 := by simp [lat2]
      _ ≤ s ^ 2 + s ^ 2 := add_le_add hsq0 hsq1
      _ ≤ (3 * s) ^ 2 := by nlinarith [sq_nonneg s]

private lemma cuspGrid_fillDistance_ge {k N : ℕ} (hk : 1 ≤ k)
    {Sidx : Finset (ℤ × ℤ)} (e : Fin N ≃ Sidx)
    (nodes : Fin N → EuclideanSpace ℝ (Fin 2))
    (hnodes : ∀ j, nodes j = lat2 (1 / (16 * (k : ℝ) ^ 3)) (e j).1)
    (hne : (Set.range nodes).Nonempty) :
    let s : ℝ := 1 / (16 * (k : ℝ) ^ 3)
    (7 / 10 : ℝ) * s ≤ Metric.fillDistance (Set.range nodes) cuspDomain := by
  intro s
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 / 16 := by
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1R
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let qMid : EuclideanSpace ℝ (Fin 2) := !₂[1 + s / 2, 1 / 2 + s / 2]
  have hqMid_mem : qMid ∈ cuspDomain := by
    refine Or.inr ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [qMid] <;> linarith
  have h1_eq : (1 : ℝ) = ((16 * (k : ℤ) ^ 3 : ℤ) : ℝ) * s := by
    simp only [s, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]; field_simp
  have hhalf_eq : (1 / 2 : ℝ) = ((8 * (k : ℤ) ^ 3 : ℤ) : ℝ) * s := by
    simp only [s, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
    field_simp; norm_num
  have hinf_ge : (7 / 10 : ℝ) * s ≤ Metric.infDist qMid (Set.range nodes) := by
    refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [dist_fin_two, Real.le_sqrt' (by positivity)]
    have hq0 : qMid 0 - (nodes j) 0 =
        ((((16 * (k : ℤ) ^ 3 - (e j).1.1 : ℤ) : ℝ) + 1 / 2) * s) := by
      rw [show qMid 0 = 1 + s / 2 by rfl,
        show (nodes j) 0 = ((e j).1.1 : ℝ) * s by rw [hnodes j]; rfl]
      nth_rw 1 [h1_eq]
      simp only [Int.cast_sub]; ring
    have hq1 : qMid 1 - (nodes j) 1 =
        ((((8 * (k : ℤ) ^ 3 - (e j).1.2 : ℤ) : ℝ) + 1 / 2) * s) := by
      rw [show qMid 1 = 1 / 2 + s / 2 by simp [qMid],
        show (nodes j) 1 = ((e j).1.2 : ℝ) * s by rw [hnodes j]; rfl]
      nth_rw 1 [hhalf_eq]
      simp only [Int.cast_sub]; ring
    have hb0 := quarter_le_int_add_half_sq (16 * (k : ℤ) ^ 3 - (e j).1.1)
    have hb1 := quarter_le_int_add_half_sq (8 * (k : ℤ) ^ 3 - (e j).1.2)
    rw [hq0, hq1]
    nlinarith [sq_nonneg s]
  exact hinf_ge.trans (Metric.le_fillDistance_of_mem cuspDomain_bounded hqMid_mem)

private lemma cuspGrid_invariants {k : ℕ} (hk : 1 ≤ k) :
    let s : ℝ := 1 / (16 * (k : ℝ) ^ 3)
    ∃ (N : ℕ) (nodes : Fin N → EuclideanSpace ℝ (Fin 2)) (kNeg kPos : Fin N),
      Function.Injective nodes ∧ (∀ j, nodes j ∈ cuspDomain) ∧
      nodes kNeg = lat2 s (-1, 2 * (k : ℤ) ^ 2) ∧
      nodes kPos = lat2 s (1, 2 * (k : ℤ) ^ 2) ∧
      (7 / 10 : ℝ) * s ≤ Metric.fillDistance (Set.range nodes) cuspDomain ∧
      Metric.fillDistance (Set.range nodes) cuspDomain ≤ 3 * s ∧
      0 < Metric.separationRadius (Set.range nodes) ∧
      s / 2 ≤ Metric.separationRadius (Set.range nodes) := by
  classical
  intro s
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 / 16 := by
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1R
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlat_inj : Function.Injective (lat2 s) := fun p q hpq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    simp only [lat2, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext (Int.cast_injective (mul_right_cancel₀ hs_pos.ne' h0))
      (Int.cast_injective (mul_right_cancel₀ hs_pos.ne' h1))
  let boxX : ℤ := 32 * (k : ℤ) ^ 3
  let boxY : ℤ := 16 * (k : ℤ) ^ 3
  let Sidx : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-boxX) boxX) ×ˢ (Finset.Icc 1 boxY)).filter fun p ↦ lat2 s p ∈ cuspDomain
  have hmem_Sidx : ∀ p : ℤ × ℤ, lat2 s p ∈ cuspDomain → p ∈ Sidx := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,
      Finset.mem_Icc.mpr ?_⟩, hp⟩
    · obtain ⟨hp0, _⟩ := cuspDomain_coord_bounds hp
      have hp0_eq : (lat2 s p) 0 = (p.1 : ℝ) * s := rfl
      rw [hp0_eq] at hp0
      have h32 : (boxX : ℝ) * s = 2 := by
        simp only [boxX, s, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
        field_simp; norm_num
      have h32n : ((-boxX : ℤ) : ℝ) * s = -2 := by rw [Int.cast_neg, neg_mul, h32]
      have hlo : -boxX ≤ p.1 := by
        exact_mod_cast (lt_of_mul_lt_mul_right (h32n.symm ▸ hp0.1) hs_pos.le).le
      have hhi : p.1 ≤ boxX := by
        exact_mod_cast (lt_of_mul_lt_mul_right (h32.symm ▸ hp0.2) hs_pos.le).le
      exact ⟨hlo, hhi⟩
    · obtain ⟨_, hp1⟩ := cuspDomain_coord_bounds hp
      have hp1_eq : (lat2 s p) 1 = (p.2 : ℝ) * s := by simp [lat2]
      rw [hp1_eq] at hp1
      have h16 : (boxY : ℝ) * s = 1 := by
        simp only [boxY, s, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
        field_simp
      have h0s : ((0 : ℤ) : ℝ) * s = 0 := by simp
      have hlo : (0 : ℤ) < p.2 := by
        exact_mod_cast lt_of_mul_lt_mul_right (h0s.symm ▸ hp1.1) hs_pos.le
      have hhi : p.2 ≤ boxY := by
        exact_mod_cast (lt_of_mul_lt_mul_right (h16.symm ▸ hp1.2) hs_pos.le).le
      exact ⟨by omega, hhi⟩
  obtain ⟨N, ⟨e⟩⟩ : ∃ N : ℕ, Nonempty (Fin N ≃ Sidx) :=
    ⟨Fintype.card Sidx, ⟨(Fintype.equivFin Sidx).symm⟩⟩
  let nodes : Fin N → EuclideanSpace ℝ (Fin 2) := fun j ↦ lat2 s (e j).1
  have hnodes_inj : Function.Injective nodes :=
    hlat_inj.comp (Subtype.coe_injective.comp e.injective)
  have hnodes_mem : ∀ j, nodes j ∈ cuspDomain := fun j ↦ (Finset.mem_filter.mp (e j).2).2
  let yStarIdx : ℤ := 2 * (k : ℤ) ^ 2
  have hyStar_eq : (yStarIdx : ℝ) * s = 1 / (8 * (k : ℝ)) := by
    simp only [yStarIdx, s, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
    field_simp; norm_num
  have hyStar_pos : 0 < (yStarIdx : ℝ) * s := by rw [hyStar_eq]; positivity
  have hyStar_lt1 : (yStarIdx : ℝ) * s < 1 := by
    rw [hyStar_eq]
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_lt_one (by positivity)]; linarith
  have hyStar_cube_lt_s : ((yStarIdx : ℝ) * s) ^ 3 < s := by
    rw [hyStar_eq]
    have hs_eq : s = 1 / (16 * (k : ℝ) ^ 3) := rfl
    rw [hs_eq]
    have hcube : (1 / (8 * (k : ℝ))) ^ 3 = 1 / (512 * (k : ℝ) ^ 3) := by ring
    rw [hcube, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hk_pos 3]
  have hpNeg_mem : lat2 s (-1, yStarIdx) ∈ cuspDomain := by
    refine Or.inl (Or.inl ⟨⟨hyStar_pos, hyStar_lt1⟩, ?_, ?_⟩)
    · change -2 < ((-1 : ℤ) : ℝ) * s; push_cast; linarith
    · change ((-1 : ℤ) : ℝ) * s < -((yStarIdx : ℝ) * s) ^ 3; push_cast; linarith
  have hpPos_mem : lat2 s (1, yStarIdx) ∈ cuspDomain := by
    refine Or.inl (Or.inr ⟨⟨hyStar_pos, hyStar_lt1⟩, ?_, ?_⟩)
    · change ((yStarIdx : ℝ) * s) ^ 3 < ((1 : ℤ) : ℝ) * s; push_cast; linarith
    · change ((1 : ℤ) : ℝ) * s < 2; push_cast; linarith
  let kNeg : Fin N := e.symm ⟨(-1, yStarIdx), hmem_Sidx _ hpNeg_mem⟩
  let kPos : Fin N := e.symm ⟨(1, yStarIdx), hmem_Sidx _ hpPos_mem⟩
  have hkNeg_eq : nodes kNeg = lat2 s (-1, yStarIdx) := by simp [nodes, kNeg]
  have hkPos_eq : nodes kPos = lat2 s (1, yStarIdx) := by simp [nodes, kPos]
  have hne_np : nodes kNeg ≠ nodes kPos := fun heq ↦ by
    have : (-1 : ℤ) = 1 := congrArg Prod.fst (hlat_inj (hkNeg_eq.symm.trans (heq.trans hkPos_eq)))
    omega
  have hsep_pos : 0 < Metric.separationRadius (Set.range nodes) :=
    Metric.separationRadius_pos (Set.finite_range nodes)
      ⟨nodes kNeg, ⟨kNeg, rfl⟩, nodes kPos, ⟨kPos, rfl⟩, hne_np⟩
  have hsep_ge : s / 2 ≤ Metric.separationRadius (Set.range nodes) := by
    rw [Metric.separationRadius_def]
    have hle_sInf : s ≤ sInf ((fun p : Set.range nodes × Set.range nodes ↦
        dist p.1.1 p.2.1) '' {p : Set.range nodes × Set.range nodes | p.1 ≠ p.2}) := by
      refine le_csInf ⟨dist (nodes kNeg) (nodes kPos),
        ⟨(⟨nodes kNeg, ⟨kNeg, rfl⟩⟩, ⟨nodes kPos, ⟨kPos, rfl⟩⟩),
          fun heq ↦ hne_np (Subtype.ext_iff.mp heq), rfl⟩⟩ ?_
      rintro _ ⟨⟨p₁, p₂⟩, hj, rfl⟩
      obtain ⟨j₁, hj₁⟩ := p₁.2
      obtain ⟨j₂, hj₂⟩ := p₂.2
      have hne12 : (e j₁).1 ≠ (e j₂).1 := fun heq ↦
        hj (Subtype.ext (hj₁.symm.trans ((congrArg (lat2 s) heq).trans hj₂)))
      have hz : 1 ≤ ((e j₁).1.1 - (e j₂).1.1) ^ 2 + ((e j₁).1.2 - (e j₂).1.2) ^ 2 := by
        by_contra hlt; exact hne12 (Prod.ext (by nlinarith) (by nlinarith))
      have h1 : (1 : ℝ) ≤ ((e j₁).1.1 - (e j₂).1.1 : ℝ) ^ 2 +
          ((e j₁).1.2 - (e j₂).1.2 : ℝ) ^ 2 := by exact_mod_cast hz
      change s ≤ dist p₁.1 p₂.1
      rw [← hj₁, ← hj₂, dist_fin_two,
        show (nodes j₁) 0 - (nodes j₂) 0 =
          (((e j₁).1.1 : ℝ) - ((e j₂).1.1 : ℝ)) * s by simp [nodes, lat2]; ring,
        show (nodes j₁) 1 - (nodes j₂) 1 =
          (((e j₁).1.2 : ℝ) - ((e j₂).1.2 : ℝ)) * s by simp [nodes, lat2]; ring]
      exact (Real.sqrt_sq hs_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s]))
    linarith
  have hfill_le : Metric.fillDistance (Set.range nodes) cuspDomain ≤ 3 * s := by
    refine (Metric.fillDistance_le_iff cuspDomain_connected.nonempty
      cuspDomain_bounded).mpr fun z hz ↦ ?_
    obtain ⟨a, b, hab_mem, hdist⟩ := round_cuspDomain hk hz
    have hmem_range : lat2 s (a, b) ∈ Set.range nodes :=
      ⟨e.symm ⟨(a, b), hmem_Sidx (a, b) hab_mem⟩, by simp [nodes]⟩
    exact (Metric.infDist_le_dist_of_mem hmem_range).trans hdist
  have hfill_ge : (7 / 10 : ℝ) * s ≤ Metric.fillDistance (Set.range nodes) cuspDomain :=
    cuspGrid_fillDistance_ge hk e nodes (fun _ ↦ rfl) ⟨nodes kNeg, kNeg, rfl⟩
  exact ⟨N, nodes, kNeg, kPos, hnodes_inj, hnodes_mem, hkNeg_eq, hkPos_eq,
    hfill_ge, hfill_le, hsep_pos, hsep_ge⟩

/-! ### 5. Main Connected Non-Convex Counterexample -/

private lemma cuspGrid_wenoWeight_kPos_ge {k N : ℕ} (hk : 1 ≤ k)
    {nodes : Fin N → EuclideanSpace ℝ (Fin 2)} {kNeg kPos : Fin N}
    (hnodes_inj : Function.Injective nodes)
    (hnodes_mem : ∀ j, nodes j ∈ cuspDomain)
    (hkNeg_eq : nodes kNeg = lat2 (1 / (16 * (k : ℝ) ^ 3)) (-1, 2 * (k : ℤ) ^ 2))
    (hkPos_eq : nodes kPos = lat2 (1 / (16 * (k : ℝ) ^ 3)) (1, 2 * (k : ℤ) ^ 2))
    {h eps : ℝ} (hh_pos : 0 < h) (heps : 0 < eps)
    (hh_ge : (7 / 10 : ℝ) * (1 / (16 * (k : ℝ) ^ 3)) ≤ h)
    (hfill_le : h ≤ 3 * (1 / (16 * (k : ℝ) ^ 3)))
    (hsep_ge : (1 / (16 * (k : ℝ) ^ 3)) / 2 ≤ Metric.separationRadius (Set.range nodes))
    (hsum_pos : ∀ z ∈ cuspDomain,
      0 < ∑ j : Fin N, shiftedWeight (wendlandW2 (1 / 4)) h (nodes j) z) :
    let ω := wendlandW2 (1 / 4)
    let ind := smoothnessIndicator nodes (4 * h) cuspFun
    eps ^ (4 : ℝ) / (64 * 625 * (eps + 1) ^ (4 : ℝ)) ≤
      wenoWeight ω h nodes ind eps 4 kPos (nodes kNeg) := by
  intro ω ind
  let s : ℝ := 1 / (16 * (k : ℝ) ^ 3)
  have hs_pos : 0 < s := by positivity
  let x : EuclideanSpace ℝ (Fin 2) := nodes kNeg
  have hω_nonneg : ∀ r ≥ 0, 0 ≤ ω r := fun r hr ↦ wendlandW2_nonneg (by norm_num) hr
  have hω_supp : ∀ r ≥ 4, ω r = 0 := fun r hr ↦ wendlandW2_of_one_le (by linarith)
  have hind_le_one : ∀ j : Fin N, ind j ≤ 1 :=
    ind_le_one_of_zero_one nodes (by positivity) (fun j ↦ cuspFun_range (nodes j))
  have hw_nonneg_x : ∀ j : Fin N, 0 ≤ shiftedWeight ω h (nodes j) x := fun j ↦
    hω_nonneg _ (div_nonneg (norm_nonneg _) hh_pos.le)
  have hden_le : ∑ j : Fin N,
      shiftedWeight ω h (nodes j) x / (eps + ind j) ^ (4 : ℝ) ≤ 625 / eps ^ (4 : ℝ) := by
    let F : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ ‖nodes j - x‖ < 4 * h
    have hsum_eq : ∑ j : Fin N, shiftedWeight ω h (nodes j) x / (eps + ind j) ^ (4 : ℝ) =
        ∑ j ∈ F, shiftedWeight ω h (nodes j) x / (eps + ind j) ^ (4 : ℝ) := by
      symm; refine Finset.sum_filter_of_ne fun j _ hne ↦ ?_
      by_contra hlt
      have hw0 : shiftedWeight ω h (nodes j) x = 0 := by
        rw [shiftedWeight_def]; exact hω_supp _ ((le_div_iff₀ hh_pos).mpr (not_lt.mp hlt))
      exact hne (by rw [hw0, zero_div])
    have hterm_le : ∀ j ∈ F,
        shiftedWeight ω h (nodes j) x / (eps + ind j) ^ (4 : ℝ) ≤ 1 / eps ^ (4 : ℝ) := fun j _ ↦ by
      have hw_le1 : shiftedWeight ω h (nodes j) x ≤ 1 := by
        rw [shiftedWeight_def]
        exact wendlandW2_le_one (by norm_num) (div_nonneg (norm_nonneg _) hh_pos.le)
      exact div_le_div₀ (by positivity : (0 : ℝ) ≤ 1) hw_le1 (Real.rpow_pos_of_pos heps 4)
        (Real.rpow_le_rpow heps.le
          (by linarith [smoothnessIndicator_nonneg nodes (4 * h) cuspFun j]) (by norm_num))
    have hF_card : (F.card : ℝ) ≤ 625 := by
      have himg : F.image nodes = stencil nodes (4 * h) kNeg := by ext y; simp [F, stencil_def, x]
      have hpack := card_stencil_le nodes hnodes_inj (by positivity : 0 ≤ 4 * h)
        (by positivity : 0 < s / 2) hsep_ge kNeg
      rw [← himg, Finset.card_image_of_injOn hnodes_inj.injOn] at hpack
      have hratio : 1 + 4 * h / (s / 2) ≤ 25 := by
        have hle : 4 * h / (s / 2) ≤ 24 := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      calc (F.card : ℝ) ≤ (1 + 4 * h / (s / 2)) ^ 2 := hpack
        _ ≤ 25 ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
        _ = 625 := by norm_num
    rw [hsum_eq]
    calc ∑ j ∈ F, shiftedWeight ω h (nodes j) x / (eps + ind j) ^ (4 : ℝ)
        ≤ ∑ _j ∈ F, 1 / eps ^ (4 : ℝ) := Finset.sum_le_sum hterm_le
      _ = (F.card : ℝ) * (1 / eps ^ (4 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 625 * (1 / eps ^ (4 : ℝ)) := mul_le_mul_of_nonneg_right hF_card (by positivity)
      _ = 625 / eps ^ (4 : ℝ) := by ring
  have hw_pos_node : 1 / 64 ≤ shiftedWeight ω h (nodes kPos) x := by
    rw [shiftedWeight_def]
    have hnorm_eq : ‖nodes kPos - x‖ = 2 * s := by
      have hk0 : (nodes kPos) 0 = s := by
        rw [hkPos_eq]; simp only [lat2, Matrix.cons_val_zero, Int.cast_one, one_mul]; rfl
      have hk1' : (nodes kPos) 1 = ((2 * (k : ℤ) ^ 2 : ℤ) : ℝ) * s := by
        rw [hkPos_eq]; simp only [lat2, Matrix.cons_val_one]; rfl
      have hx0 : x 0 = -s := by
        rw [show x = nodes kNeg from rfl, hkNeg_eq]
        simp only [lat2, Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul]; rfl
      have hx1 : x 1 = ((2 * (k : ℤ) ^ 2 : ℤ) : ℝ) * s := by
        rw [show x = nodes kNeg from rfl, hkNeg_eq]; simp only [lat2, Matrix.cons_val_one]; rfl
      rw [← dist_eq_norm, dist_fin_two, hk0, hk1', hx0, hx1,
        sub_self, zero_pow (by norm_num), add_zero, sub_neg_eq_add,
        show s + s = 2 * s by ring, Real.sqrt_sq (by positivity)]
    have hratio_le3 : ‖nodes kPos - x‖ / h ≤ 3 := by
      rw [hnorm_eq, div_le_iff₀ hh_pos]; linarith
    have hanti := wendlandW2_antitoneOn (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (Set.mem_Ici.mpr (div_nonneg (norm_nonneg _) hh_pos.le))
      (Set.mem_Ici.mpr (by norm_num)) hratio_le3
    have hval3 : wendlandW2 (1 / 4) 3 = 1 / 64 := by rw [wendlandW2_def]; norm_num
    dsimp only [ω]; linarith
  have hind_pos_all : ∀ j : Fin N, 0 < eps + ind j := fun j ↦
    lt_of_lt_of_le heps
      (le_add_of_nonneg_right (smoothnessIndicator_nonneg nodes (4 * h) cuspFun j))
  rw [wenoWeight_eq_shiftedWeight_div ω h nodes ind eps 4 kPos x
    (hsum_pos x (hnodes_mem kNeg)) hind_pos_all]
  have hnum_ge : (1 / 64 : ℝ) / (eps + 1) ^ (4 : ℝ) ≤
      shiftedWeight ω h (nodes kPos) x / (eps + ind kPos) ^ (4 : ℝ) :=
    div_le_div₀ (hw_nonneg_x kPos) hw_pos_node (Real.rpow_pos_of_pos (hind_pos_all kPos) 4)
      (Real.rpow_le_rpow (hind_pos_all kPos).le (by linarith [hind_le_one kPos]) (by norm_num))
  have hden_pos : 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x / (eps + ind j) ^ (4 : ℝ) :=
    lt_of_lt_of_le (div_pos (by linarith : 0 < shiftedWeight ω h (nodes kPos) x)
        (Real.rpow_pos_of_pos (hind_pos_all kPos) 4))
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (hw_nonneg_x j)
        (Real.rpow_nonneg (hind_pos_all j).le 4)) (Finset.mem_univ kPos))
  calc eps ^ (4 : ℝ) / (64 * 625 * (eps + 1) ^ (4 : ℝ))
      = ((1 / 64 : ℝ) / (eps + 1) ^ (4 : ℝ)) / (625 / eps ^ (4 : ℝ)) := by
          simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
    _ ≤ (shiftedWeight ω h (nodes kPos) x / (eps + ind kPos) ^ (4 : ℝ)) /
          ∑ j : Fin N, shiftedWeight ω h (nodes j) x / (eps + ind j) ^ (4 : ℝ) :=
        div_le_div₀ (div_nonneg (hw_nonneg_x kPos) (Real.rpow_nonneg (hind_pos_all kPos).le 4))
          hnum_ge hden_pos hden_le

/-- Even on a fixed **connected** bounded open 2D cubic-cusp domain $\Omega \subset \mathbb{R}^2$
and a fixed function $f \in C^1(\overline{\Omega}) \cap C^\infty(\Omega)$ with uniformly bounded
derivatives on $\Omega$ and $\overline{\Omega}$, refining quasi-uniform point sets
$\chi_N \subset \Omega$ ($h_{X,\Omega} \le 8 q_X$) with $h \to 0^+$ fails to converge at rate
$O(h \|\nabla f\|_\infty)$ because Euclidean balls of radius $4h$ bridge across the cusp slit
between the two lobes of $\Omega$. -/
theorem counterexample_teo2_connected_nonconvex_domain :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ),
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ ¬ Convex ℝ Ω ∧
      ContDiffOn ℝ 1 f (closure Ω) ∧ ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧
      (∀ z ∈ Ω, ∀ k : Fin 2, |TauCeti.coordinateDeriv [k] f z| ≤ M) ∧
      (∀ z ∈ closure Ω, ‖fderivWithin ℝ f (closure Ω) z‖ ≤ M) ∧ 0 < M ∧
      ∀ {eps : ℝ}, 0 < eps → ∀ (C : ℝ) {h₀ : ℝ}, 0 < h₀ →
        ∃ (N : ℕ) (nodes : Fin N → EuclideanSpace ℝ (Fin 2))
          (x : EuclideanSpace ℝ (Fin 2)),
          let h := Metric.fillDistance (Set.range nodes) Ω
          let ω := wendlandW2 (1 / 4)
          let ind := smoothnessIndicator nodes (4 * h) f
          Function.Injective nodes ∧ (∀ j, nodes j ∈ Ω) ∧
            0 < h ∧ h < h₀ ∧
            0 < Metric.separationRadius (Set.range nodes) ∧
            h ≤ 8 * Metric.separationRadius (Set.range nodes) ∧
            (∀ r ≥ 0, 0 ≤ ω r) ∧ (∀ r ≥ 4, ω r = 0) ∧
            (∀ z ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) z) ∧
            x ∈ Ω ∧
            C * h * M < |f x - wenoShepardInterp ω h nodes ind eps 4 f x| := by
  obtain ⟨hcd_closure, hcd_domain, M, hM_pos, hderiv_domain, hderiv_closure⟩ :=
    cuspFun_regularity_props
  refine ⟨cuspDomain, cuspFun, M, cuspDomain_open, cuspDomain_bounded, cuspDomain_connected,
    cuspDomain_not_convex, hcd_closure, hcd_domain, hderiv_domain, hderiv_closure, hM_pos, ?_⟩
  intro eps heps C h₀ hh₀
  let E₀ : ℝ := eps ^ (4 : ℝ) / (2560000 * (eps + 1) ^ (4 : ℝ))
  have hE₀_pos : 0 < E₀ := by positivity
  obtain ⟨k, hk_gt⟩ := exists_nat_gt
    (max (1 : ℝ) (max ((3 : ℝ) / (16 * h₀)) (max C 0 * (3 / 16) * M / E₀)))
  have hk1 : 1 ≤ k := Nat.le_of_lt (by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hk_gt)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_h₀ : 3 / (16 * (k : ℝ)) < h₀ := by
    have hgt : 3 / (16 * h₀) < (k : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk_gt
    rw [div_lt_iff₀ (by positivity)] at hgt ⊢
    linarith
  have hk_err : max C 0 * (3 / 16) * M / (k : ℝ) < E₀ := by
    have hgt : max C 0 * (3 / 16) * M / E₀ < (k : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk_gt
    have hmul : max C 0 * (3 / 16) * M < (k : ℝ) * E₀ := (div_lt_iff₀ hE₀_pos).mp hgt
    exact (div_lt_iff₀ hk_pos).mpr (by linarith)
  let s : ℝ := 1 / (16 * (k : ℝ) ^ 3)
  have hs_pos : 0 < s := by positivity
  obtain ⟨N, nodes, kNeg, kPos, hnodes_inj, hnodes_mem, hkNeg_eq, hkPos_eq,
    hh_ge, hfill_le, hsep_pos, hsep_ge⟩ := cuspGrid_invariants hk1
  let h : ℝ := Metric.fillDistance (Set.range nodes) cuspDomain
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh_ge
  have hh_lt : h < h₀ := by
    have hs_le_inv : 3 * s ≤ 3 / (16 * (k : ℝ)) := by
      have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hle_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := le_self_pow₀ hk1R (by norm_num)
      calc 3 * s = 3 / (16 * (k : ℝ) ^ 3) := by simp only [s]; ring
        _ ≤ 3 / (16 * (k : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    linarith
  have hh_sep : h ≤ 8 * Metric.separationRadius (Set.range nodes) := by linarith
  let ω : ℝ → ℝ := wendlandW2 (1 / 4)
  let ind : Fin N → ℝ := smoothnessIndicator nodes (4 * h) cuspFun
  have hω_nonneg : ∀ r ≥ 0, 0 ≤ ω r := fun r hr ↦ wendlandW2_nonneg (by norm_num) hr
  have hω_supp : ∀ r ≥ 4, ω r = 0 := fun r hr ↦ wendlandW2_of_one_le (by linarith)
  have hsum_pos : ∀ z ∈ cuspDomain, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) z :=
    sum_shiftedWeight_pos_nonneg_on cuspDomain_bounded cuspDomain_connected.nonempty
      rfl hh_pos hω_nonneg fun r hr ↦ wendlandW2_pos (by norm_num) hr.1 (by linarith [hr.2])
  let x : EuclideanSpace ℝ (Fin 2) := nodes kNeg
  have hw_nonneg_x : ∀ j : Fin N, 0 ≤ shiftedWeight ω h (nodes j) x := fun j ↦
    hω_nonneg _ (div_nonneg (norm_nonneg _) hh_pos.le)
  have hind_pos_all : ∀ j : Fin N, 0 < eps + ind j := fun j ↦
    lt_of_lt_of_le heps
      (le_add_of_nonneg_right (smoothnessIndicator_nonneg nodes (4 * h) cuspFun j))
  have hw_kpos_ge : eps ^ (4 : ℝ) / (64 * 625 * (eps + 1) ^ (4 : ℝ)) ≤
      wenoWeight ω h nodes ind eps 4 kPos x :=
    cuspGrid_wenoWeight_kPos_ge hk1 hnodes_inj hnodes_mem hkNeg_eq hkPos_eq hh_pos heps
      hh_ge hfill_le hsep_ge hsum_pos
  have hfx0 : cuspFun x = 0 := by
    have hx0 : x 0 = -s := by
      rw [show x = nodes kNeg from rfl, hkNeg_eq]
      simp only [lat2, Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul]; rfl
    dsimp only [cuspFun]; split_ifs <;> first | rfl | linarith
  have hyStar_eq : ((2 * (k : ℤ) ^ 2 : ℤ) : ℝ) * s = 1 / (8 * (k : ℝ)) := by
    simp only [s, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
    field_simp; norm_num
  have hyStar_le_quarter : ((2 * (k : ℤ) ^ 2 : ℤ) : ℝ) * s ≤ 1 / 4 := by
    rw [hyStar_eq]
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hfkpos : cuspFun (nodes kPos) = 1 / (64 * (k : ℝ) ^ 2) := by
    have hk0 : (nodes kPos) 0 = s := by
      rw [hkPos_eq]; simp only [lat2, Matrix.cons_val_zero, Int.cast_one, one_mul]; rfl
    have hk1' : (nodes kPos) 1 = ((2 * (k : ℤ) ^ 2 : ℤ) : ℝ) * s := by
      rw [hkPos_eq]; simp only [lat2, Matrix.cons_val_one]; rfl
    have hyStar_nonneg : 0 ≤ ((2 * (k : ℤ) ^ 2 : ℤ) : ℝ) * s := by rw [hyStar_eq]; positivity
    dsimp only [cuspFun]; split_ifs
    · rw [cuspG, cuspG1, proj1_apply, hk1',
        cuspYBump_eq_one_of_abs_le (abs_le.mpr ⟨by linarith, hyStar_le_quarter⟩),
        one_mul, hyStar_eq]
      ring
    · linarith
  have hweno_nonneg_x : ∀ j : Fin N, 0 ≤ wenoWeight ω h nodes ind eps 4 j x := fun j ↦ by
    rw [wenoWeight_eq_shiftedWeight_div ω h nodes ind eps 4 j x
      (hsum_pos x (hnodes_mem kNeg)) hind_pos_all]
    exact div_nonneg (div_nonneg (hw_nonneg_x j) (Real.rpow_nonneg (hind_pos_all j).le 4))
      (Finset.sum_nonneg fun m _ ↦
        div_nonneg (hw_nonneg_x m) (Real.rpow_nonneg (hind_pos_all m).le 4))
  have hinterp_ge : E₀ / (k : ℝ) ^ 2 ≤ wenoShepardInterp ω h nodes ind eps 4 cuspFun x := by
    rw [wenoShepardInterp_def]
    have hsingle := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦
      mul_nonneg (hweno_nonneg_x j) (cuspFun_range (nodes j)).1) (Finset.mem_univ kPos)
    have hprod_ge : E₀ / (k : ℝ) ^ 2 ≤
        wenoWeight ω h nodes ind eps 4 kPos x * cuspFun (nodes kPos) := by
      rw [hfkpos]
      calc E₀ / (k : ℝ) ^ 2
          = (eps ^ (4 : ℝ) / (64 * 625 * (eps + 1) ^ (4 : ℝ))) * (1 / (64 * (k : ℝ) ^ 2)) := by
              simp only [E₀]; ring
        _ ≤ wenoWeight ω h nodes ind eps 4 kPos x * (1 / (64 * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hw_kpos_ge (by positivity)
    exact hprod_ge.trans hsingle
  have herr_ge : E₀ / (k : ℝ) ^ 2 ≤
      |cuspFun x - wenoShepardInterp ω h nodes ind eps 4 cuspFun x| := by
    have hE_pos : 0 < E₀ / (k : ℝ) ^ 2 := by positivity
    rw [hfx0, zero_sub, abs_neg, abs_of_nonneg (hE_pos.le.trans hinterp_ge)]
    exact hinterp_ge
  have hC_lt : C * h * M < E₀ / (k : ℝ) ^ 2 := by
    calc C * h * M ≤ max C 0 * h * M := by gcongr; exact le_max_left C 0
      _ ≤ max C 0 * (3 * s) * M := by gcongr
      _ = (max C 0 * (3 / 16) * M / (k : ℝ)) / (k : ℝ) ^ 2 := by
          simp only [s]; field_simp
      _ < E₀ / (k : ℝ) ^ 2 := by gcongr
  exact ⟨N, nodes, x, hnodes_inj, hnodes_mem, hh_pos, hh_lt, hsep_pos, hh_sep,
    hω_nonneg, hω_supp, hsum_pos, hnodes_mem kNeg, hC_lt.trans_le herr_ge⟩

end Papers.arxiv_2412_02286
