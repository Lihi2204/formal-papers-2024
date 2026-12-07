module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.Defs
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
public import CslibFrontier.Computability.QueryComplexity.Quantum.Adversary
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2407_08385.DualityAndErrorReduction

/-!
# Spectral Sensitivity Composition and Lower Bounds (Section 3.1)

This module proves exact composition of spectral sensitivity (`λ(f ∘ g) = λ(f) · λ(g)`), exact
values for `Maj_3`, `AND_2`, `OR_2`, `AND_2 ∘ OR_2`, **Lemma 3.3** (`λ(Maj_3^d) = 2^d`), and
**Lemma 3.5** (`λ((AND_2 ∘ OR_2)^d) = 2^d`).

It also provides the unconditional quantum query lower bounds `2^d ≤ 36 * T` via the true
[Aaronson–Ben-David–Kothari–Rao–Tal 2021] theorem
(`Cslib.Quantum.spectralSensitivity_le_thirty_six_mul`), the unconditional
`2^d ≤ adeg_{1/3}((AND_2 ∘ OR_2)^d)` lower bound (`corollary_3_6_andOr_adeg_lb`), Huang degree
upper bounds, and conditional approximate-degree lower bounds under the explicit open conjecture
`SpectralSensitivityLinearInApproxDegree` (documenting the source paper's misattribution in
Theorem 3.2).
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Function Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal Matrix

/-! ### Part 1: Bilinear form and exact composition of spectral sensitivity -/

/-- Symmetry of the sensitivity bilinear form in `u` and `w`. -/
private theorem sum_sensitiveCoords_comm {n : ℕ} (f : BooleanFunction n)
    (u w : BitString n → ℝ) :
    ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (update x i (!x i)) =
      ∑ x, ∑ i ∈ sensitiveCoords f x, w x * u (update x i (!x i)) := by
  have h := sum_sum_sensitiveCoords_update f (fun i x => w x * u (update x i (!x i)))
  rw [← h]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  simp only [update_self, Bool.not_not, update_idem, update_eq_self, mul_comm]

/-- Maximum of the nonnegative Rayleigh quotient `Q(v) = ∑_x ∑_{i ∈ sens(f, x)} v(x) v(x ⊕ e_i)`
on the nonnegative unit sphere is bounded above by `spectralSensitivity f` via the variational
Perron–Frobenius criterion (`le_spectralSensitivity_of_le_sum`). -/
private theorem exists_max_quad_le_spectralSensitivity {n : ℕ} (f : BooleanFunction n) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ spectralSensitivity f ∧
      ∀ v : BitString n → ℝ, (∀ x, 0 ≤ v x) → ∑ x, v x ^ 2 = 1 →
        ∑ x, ∑ i ∈ sensitiveCoords f x, v x * v (update x i (!x i)) ≤ μ := by
  let S : Set (BitString n → ℝ) := {v | (∀ x, 0 ≤ v x) ∧ ∑ x, v x ^ 2 = 1}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {v : BitString n → ℝ | ∀ x, 0 ≤ v x} := by
      have : {v : BitString n → ℝ | ∀ x, 0 ≤ v x} = ⋂ x, {v | 0 ≤ v x} := by ext v; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {v : BitString n → ℝ | ∑ x, v x ^ 2 = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    have hxsq : v x ^ 2 ≤ 1 := by
      calc v x ^ 2 ≤ ∑ y, v y ^ 2 :=
            single_le_sum (f := fun y => v y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
        _ = 1 := hv.2
    rw [Real.norm_eq_abs, abs_of_nonneg (hv.1 x)]
    nlinarith [hv.1 x]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_ne : S.Nonempty := by
    let x₀ : BitString n := fun _ => false
    refine ⟨fun x => if x = x₀ then 1 else 0,
      fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [sum_eq_single x₀]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  let Q : (BitString n → ℝ) → ℝ := fun v =>
    ∑ x, ∑ i ∈ sensitiveCoords f x, v x * v (update x i (!x i))
  have hQ_cont : Continuous Q := by fun_prop
  obtain ⟨v, hvS, hvmax⟩ := hS_compact.exists_isMaxOn hS_ne hQ_cont.continuousOn
  set μ : ℝ := Q v
  have hμ_nn : 0 ≤ μ :=
    sum_nonneg fun x _ => sum_nonneg fun i _ => mul_nonneg (hvS.1 x) (hvS.1 _)
  have hv_ne : v ≠ 0 := by
    intro h0; have := hvS.2; simp [h0] at this
  have hμ_le : μ ≤ spectralSensitivity f := by
    refine le_spectralSensitivity_of_le_sum hvS.1 hv_ne fun x₀ => ?_
    set Ax₀ : ℝ := ∑ i ∈ sensitiveCoords f x₀, v (update x₀ i (!x₀ i))
    rcases (hvS.1 x₀).eq_or_lt with hvx0 | hvx0_pos
    · rw [← hvx0, mul_zero]; exact sum_nonneg fun i _ => hvS.1 _
    · by_contra hlt
      push Not at hlt
      set δ : ℝ := μ * v x₀ - Ax₀
      have hδ_pos : 0 < δ := by linarith
      set s : ℝ := min (v x₀ / 2) (δ / (μ + 1))
      have hs_pos : 0 < s := lt_min (by linarith) (div_pos hδ_pos (by linarith))
      have hs_le1 : s ≤ v x₀ / 2 := min_le_left _ _
      have hs_le2 : s ≤ δ / (μ + 1) := min_le_right _ _
      let e : BitString n → ℝ := fun x => if x = x₀ then 1 else 0
      let v' : BitString n → ℝ := fun x => v x - s * e x
      have hv'_nn : ∀ x, 0 ≤ v' x := fun x => by
        dsimp only [v', e]; split_ifs with hx
        · subst hx; linarith [hvS.1 x]
        · rw [mul_zero, sub_zero]; exact hvS.1 x
      have hv'_norm_sq : ∑ x, v' x ^ 2 = 1 - 2 * s * v x₀ + s ^ 2 := by
        have hdiff : ∑ x, (v' x ^ 2 - v x ^ 2) = -2 * s * v x₀ + s ^ 2 := by
          rw [sum_eq_single x₀]
          · simp only [v', e, ↓reduceIte, mul_one]; ring
          · intro x _ hx; simp only [v', e, hx, ↓reduceIte, mul_zero, sub_zero, sub_self]
          · simp
        rw [sum_sub_distrib, hvS.2] at hdiff
        linarith
      have hv'_sq_pos : 0 < ∑ x, v' x ^ 2 := by
        have hsingle : v' x₀ ^ 2 ≤ ∑ x, v' x ^ 2 :=
          single_le_sum (f := fun x => v' x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x₀)
        have hv'x0 : 0 < v' x₀ := by simp only [v', e, ↓reduceIte, mul_one]; linarith
        nlinarith
      have hQ_e_v : ∑ x, ∑ i ∈ sensitiveCoords f x, e x * v (update x i (!x i)) = Ax₀ := by
        rw [sum_eq_single x₀]
        · simp [e, Ax₀]
        · intro x _ hx; simp [e, hx]
        · simp
      have hQ_v_e : ∑ x, ∑ i ∈ sensitiveCoords f x, v x * e (update x i (!x i)) = Ax₀ := by
        rw [sum_sensitiveCoords_comm, hQ_e_v]
      have hQ_e_e : ∑ x, ∑ i ∈ sensitiveCoords f x, e x * e (update x i (!x i)) = 0 := by
        refine sum_eq_zero fun x _ => sum_eq_zero fun i _ => ?_
        by_cases hx : x = x₀
        · subst hx
          have hne : update x i (!x i) ≠ x := by
            intro heq
            have := congrFun heq i
            simp only [update_self] at this
            cases x i <;> simp at this
          simp [e, hne]
        · simp [e, hx]
      have hQv' : Q v' = μ - 2 * s * Ax₀ := by
        have hexp : Q v' = Q v - s * (∑ x, ∑ i ∈ sensitiveCoords f x, e x * v (update x i (!x i))) -
            s * (∑ x, ∑ i ∈ sensitiveCoords f x, v x * e (update x i (!x i))) +
            s ^ 2 * (∑ x, ∑ i ∈ sensitiveCoords f x, e x * e (update x i (!x i))) := by
          simp only [Q, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => by dsimp only [v']; ring
        rw [hexp, hQ_e_v, hQ_v_e, hQ_e_e]
        ring
      have hstrict : μ * ∑ x, v' x ^ 2 < Q v' := by
        rw [hv'_norm_sq, hQv']
        have hμs : μ * s < δ := by
          have h1 : s * (μ + 1) ≤ δ := (le_div_iff₀ (by linarith)).1 hs_le2
          nlinarith
        nlinarith [sq_nonneg s]
      let r : ℝ := Real.sqrt (∑ x, v' x ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.2 hv'_sq_pos
      let w' : BitString n → ℝ := fun x => v' x / r
      have hw'_mem : w' ∈ S := by
        refine ⟨fun x => div_nonneg (hv'_nn x) hr_pos.le, ?_⟩
        simp only [w', div_pow, ← sum_div, r, Real.sq_sqrt hv'_sq_pos.le]
        exact div_self hv'_sq_pos.ne'
      have hQw' : Q w' = Q v' / ∑ x, v' x ^ 2 := by
        simp only [Q, w', div_mul_div_comm, ← sum_div, ← sq, r, Real.sq_sqrt hv'_sq_pos.le]
      have hle_max : Q w' ≤ μ := hvmax hw'_mem
      rw [hQw', div_le_iff₀ hv'_sq_pos] at hle_max
      linarith
  exact ⟨μ, hμ_nn, hμ_le, fun w hw hw1 => hvmax ⟨hw, hw1⟩⟩

/-- The sensitivity bilinear form `∑_x ∑_{i ∈ sens(f, x)} u(x) w(x ⊕ e_i)` is bounded by
`λ(f) * √(∑ u^2) * √(∑ w^2)` for all vectors `u, w`. -/
private theorem sum_sensitiveCoords_le_mul_spectralSensitivity {n : ℕ} (f : BooleanFunction n)
    (u w : BitString n → ℝ) :
    ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (update x i (!x i)) ≤
      spectralSensitivity f * Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, w x ^ 2) := by
  obtain ⟨μ, hμ_nn, hμ_le, hμ_max⟩ := exists_max_quad_le_spectralSensitivity f
  -- Bipartite bound: for `a ≥ 0` supported on `f⁻¹(false)` and `b ≥ 0` on `f⁻¹(true)`,
  -- `⟨a, A_f b⟩ ≤ μ * √(∑ a^2) * √(∑ b^2)`.
  have hbip (a b : BitString n → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
      (ha_supp : ∀ x, f x = true → a x = 0) (hb_supp : ∀ x, f x = false → b x = 0) :
      ∑ x, ∑ i ∈ sensitiveCoords f x, a x * b (update x i (!x i)) ≤
        μ * Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ x, b x ^ 2) := by
    set α := Real.sqrt (∑ x, a x ^ 2)
    set β := Real.sqrt (∑ x, b x ^ 2)
    rcases (Real.sqrt_nonneg (∑ x, a x ^ 2)).eq_or_lt with hα0 | hα_pos
    · have ha0 : ∀ x, a x = 0 := fun x => by
        have hsum0 : ∑ y : BitString n, a y ^ 2 = 0 := by
          have := Real.sq_sqrt (sum_nonneg (s := (univ : Finset (BitString n))) fun y _ =>
            sq_nonneg (a y))
          rw [← hα0] at this; linarith
        have hle : a x ^ 2 ≤ 0 :=
          (single_le_sum (f := fun y => a y ^ 2) (fun _ _ => sq_nonneg _)
            (mem_univ x)).trans_eq hsum0
        nlinarith [sq_nonneg (a x)]
      have h0 : ∑ x, ∑ i ∈ sensitiveCoords f x, a x * b (update x i (!x i)) = 0 :=
        sum_eq_zero fun x _ => sum_eq_zero fun i _ => by simp [ha0 x]
      rw [h0]; positivity
    rcases (Real.sqrt_nonneg (∑ x, b x ^ 2)).eq_or_lt with hβ0 | hβ_pos
    · have hb0 : ∀ x, b x = 0 := fun x => by
        have hsum0 : ∑ y : BitString n, b y ^ 2 = 0 := by
          have := Real.sq_sqrt (sum_nonneg (s := (univ : Finset (BitString n))) fun y _ =>
            sq_nonneg (b y))
          rw [← hβ0] at this; linarith
        have hle : b x ^ 2 ≤ 0 :=
          (single_le_sum (f := fun y => b y ^ 2) (fun _ _ => sq_nonneg _)
            (mem_univ x)).trans_eq hsum0
        nlinarith [sq_nonneg (b x)]
      have h0 : ∑ x, ∑ i ∈ sensitiveCoords f x, a x * b (update x i (!x i)) = 0 :=
        sum_eq_zero fun x _ => sum_eq_zero fun i _ => by simp [hb0 _]
      rw [h0]; positivity
    let v : BitString n → ℝ := fun x => (a x / α + b x / β) / Real.sqrt 2
    have hv_nn : ∀ x, 0 ≤ v x := fun x =>
      div_nonneg (add_nonneg (div_nonneg (ha x) hα_pos.le) (div_nonneg (hb x) hβ_pos.le))
        (Real.sqrt_nonneg 2)
    have hab_disj (x : BitString n) : a x * b x = 0 := by
      cases hfx : f x
      · rw [hb_supp x hfx, mul_zero]
      · rw [ha_supp x hfx, zero_mul]
    have hv_sq : ∑ x, v x ^ 2 = 1 := by
      have hterm (x : BitString n) : v x ^ 2 = ((a x / α) ^ 2 + (b x / β) ^ 2) / 2 := by
        dsimp only [v]
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        have hcross : (a x / α) * (b x / β) = 0 := by
          rw [div_mul_div_comm, hab_disj x, zero_div]
        nlinarith [sq_nonneg (a x / α), sq_nonneg (b x / β)]
      simp_rw [hterm, ← sum_div, sum_add_distrib, div_pow, ← sum_div]
      have hαsq : ∑ x, a x ^ 2 = α ^ 2 :=
        (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
      have hβsq : ∑ x, b x ^ 2 = β ^ 2 :=
        (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
      rw [hαsq, hβsq, div_self (pow_pos hα_pos 2).ne', div_self (pow_pos hβ_pos 2).ne']
      norm_num
    have hQv : ∑ x, ∑ i ∈ sensitiveCoords f x, v x * v (update x i (!x i)) =
        (∑ x, ∑ i ∈ sensitiveCoords f x, a x * b (update x i (!x i))) / (α * β) := by
      have hsplit : ∑ x, ∑ i ∈ sensitiveCoords f x, v x * v (update x i (!x i)) =
          ((∑ x, ∑ i ∈ sensitiveCoords f x, a x * b (update x i (!x i))) / (α * β) +
           (∑ x, ∑ i ∈ sensitiveCoords f x, b x * a (update x i (!x i))) / (α * β)) / 2 := by
        simp only [sum_div, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun i hi => ?_
        have hsens : f (update x i (!x i)) ≠ f x := mem_sensitiveCoords.1 hi
        have haa : a x * a (update x i (!x i)) = 0 := by
          cases hfx : f x <;> cases hfy : f (update x i (!x i))
          · exact (hsens (hfy.trans hfx.symm)).elim
          · rw [ha_supp _ hfy, mul_zero]
          · rw [ha_supp _ hfx, zero_mul]
          · exact (hsens (hfy.trans hfx.symm)).elim
        have hbb : b x * b (update x i (!x i)) = 0 := by
          cases hfx : f x <;> cases hfy : f (update x i (!x i))
          · exact (hsens (hfy.trans hfx.symm)).elim
          · rw [hb_supp _ hfx, zero_mul]
          · rw [hb_supp _ hfy, mul_zero]
          · exact (hsens (hfy.trans hfx.symm)).elim
        dsimp only [v]
        have hrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have h1 : (a x / α) * (a (update x i (!x i)) / α) = 0 := by
          rw [div_mul_div_comm, haa, zero_div]
        have h2 : (b x / β) * (b (update x i (!x i)) / β) = 0 := by
          rw [div_mul_div_comm, hbb, zero_div]
        have h3 : (a x / α + b x / β) * (a (update x i (!x i)) / α + b (update x i (!x i)) / β) =
            (a x * b (update x i (!x i)) + b x * a (update x i (!x i))) / (α * β) := by
          have : (a x / α + b x / β) * (a (update x i (!x i)) / α + b (update x i (!x i)) / β) =
              (a x / α) * (a (update x i (!x i)) / α) +
              (b x / β) * (b (update x i (!x i)) / β) +
              (a x / α) * (b (update x i (!x i)) / β) +
              (b x / β) * (a (update x i (!x i)) / α) := by
            ring
          rw [this, h1, h2]
          field_simp [hα_pos.ne', hβ_pos.ne']
          ring
        rw [div_mul_div_comm, hrt2, h3]
        ring
      rw [hsplit, sum_sensitiveCoords_comm f b a]
      ring
    have hle := hμ_max v hv_nn hv_sq
    rw [hQv, div_le_iff₀ (mul_pos hα_pos hβ_pos)] at hle
    linarith
  let u₀ : BitString n → ℝ := fun x => if f x = false then |u x| else 0
  let u₁ : BitString n → ℝ := fun x => if f x = true then |u x| else 0
  let w₀ : BitString n → ℝ := fun x => if f x = false then |w x| else 0
  let w₁ : BitString n → ℝ := fun x => if f x = true then |w x| else 0
  have hle_abs : ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (update x i (!x i)) ≤
      (∑ x, ∑ i ∈ sensitiveCoords f x, u₀ x * w₁ (update x i (!x i))) +
      (∑ x, ∑ i ∈ sensitiveCoords f x, w₀ x * u₁ (update x i (!x i))) := by
    rw [sum_sensitiveCoords_comm f w₀ u₁, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hsens : f (update x i (!x i)) ≠ f x := mem_sensitiveCoords.1 hi
    have habs : u x * w (update x i (!x i)) ≤ |u x| * |w (update x i (!x i))| := by
      rw [← abs_mul]; exact le_abs_self _
    cases hfx : f x <;> cases hfy : f (update x i (!x i)) <;>
      simp_all [u₀, u₁, w₀, w₁]
  have h1 := hbip u₀ w₁ (fun x => by dsimp only [u₀]; split_ifs <;> positivity)
    (fun x => by dsimp only [w₁]; split_ifs <;> positivity)
    (fun x hx => by simp [u₀, hx]) (fun x hx => by simp [w₁, hx])
  have h2 := hbip w₀ u₁ (fun x => by dsimp only [w₀]; split_ifs <;> positivity)
    (fun x => by dsimp only [u₁]; split_ifs <;> positivity)
    (fun x hx => by simp [w₀, hx]) (fun x hx => by simp [u₁, hx])
  set α₀ := Real.sqrt (∑ x, u₀ x ^ 2)
  set α₁ := Real.sqrt (∑ x, u₁ x ^ 2)
  set β₀ := Real.sqrt (∑ x, w₀ x ^ 2)
  set β₁ := Real.sqrt (∑ x, w₁ x ^ 2)
  have hu_sq : α₀ ^ 2 + α₁ ^ 2 = ∑ x, u x ^ 2 := by
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← sum_add_distrib]
    refine sum_congr rfl fun x _ => by cases hfx : f x <;> simp [u₀, u₁, hfx]
  have hw_sq : β₀ ^ 2 + β₁ ^ 2 = ∑ x, w x ^ 2 := by
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← sum_add_distrib]
    refine sum_congr rfl fun x _ => by cases hfx : f x <;> simp [w₀, w₁, hfx]
  have hcs : α₀ * β₁ + β₀ * α₁ ≤ Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, w x ^ 2) := by
    have hnn : 0 ≤ Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, w x ^ 2) := by positivity
    have hsq : (α₀ * β₁ + β₀ * α₁) ^ 2 ≤
        (Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, w x ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← hu_sq, ← hw_sq]
      nlinarith [sq_nonneg (α₀ * β₀ - α₁ * β₁)]
    nlinarith [Real.sqrt_nonneg (∑ x, u₀ x ^ 2), Real.sqrt_nonneg (∑ x, u₁ x ^ 2),
      Real.sqrt_nonneg (∑ x, w₀ x ^ 2), Real.sqrt_nonneg (∑ x, w₁ x ^ 2)]
  calc ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (update x i (!x i))
      ≤ μ * α₀ * β₁ + μ * β₀ * α₁ := by linarith
    _ = μ * (α₀ * β₁ + β₀ * α₁) := by ring
    _ ≤ μ * (Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, w x ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hμ_nn
    _ ≤ spectralSensitivity f * (Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, w x ^ 2)) :=
        mul_le_mul_of_nonneg_right hμ_le (by positivity)
    _ = spectralSensitivity f * Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, w x ^ 2) := by ring

/-- Spectral sensitivity is invariant under permuting input coordinates. -/
theorem spectralSensitivity_comp_equiv {n m : ℕ} (e : Fin n ≃ Fin m) (f : BooleanFunction n) :
    spectralSensitivity (fun x : BitString m => f (x ∘ e)) = spectralSensitivity f := by
  let g : BooleanFunction m := fun x => f (x ∘ e)
  have hle : ∀ {a b : ℕ} (e' : Fin a ≃ Fin b) (h : BooleanFunction a),
      spectralSensitivity (fun x : BitString b => h (x ∘ e')) ≤ spectralSensitivity h := by
    intro a b e' h
    refine spectralSensitivity_le_of_forall_sum_le (spectralSensitivity_nonneg h)
      fun u w hu hw hu1 hw1 => ?_
    let E : BitString b ≃ BitString a := Equiv.arrowCongr e'.symm (Equiv.refl Bool)
    have hE_apply (x : BitString b) : E x = x ∘ e' := by funext i; simp [E]
    have hsens (x : BitString b) (j : Fin b) :
        IsSensitiveCoord (fun y => h (y ∘ e')) x j ↔ IsSensitiveCoord h (E x) (e'.symm j) := by
      simp only [IsSensitiveCoord, hE_apply]
      have hupd : update x j (!x j) ∘ e' = update (x ∘ e') (e'.symm j) (!(x ∘ e') (e'.symm j)) := by
        funext i
        by_cases hi : i = e'.symm j
        · subst hi; simp
        · have hj : e' i ≠ j := fun h' => hi (e'.symm_apply_eq.2 h'.symm).symm
          simp [Function.comp, update_of_ne hi, update_of_ne hj]
      rw [hupd]
    have hsum : ∑ x : BitString b, ∑ j ∈ sensitiveCoords (fun y => h (y ∘ e')) x,
          u x * w (update x j (!x j)) =
        ∑ y : BitString a, ∑ i ∈ sensitiveCoords h y,
          u (E.symm y) * w (E.symm (update y i (!y i))) := by
      rw [← Fintype.sum_equiv E]
      intro x
      refine sum_nbij (fun j => e'.symm j) (fun j hj => ?_)
        (fun _ _ _ _ hij => e'.symm.injective hij) (fun i hi => ?_) (fun j _ => ?_)
      · rw [sensitiveCoords, mem_filter] at hj ⊢
        exact ⟨mem_univ _, (hsens x j).1 hj.2⟩
      · simp only [Finset.mem_coe, sensitiveCoords, mem_filter, mem_univ, true_and] at hi
        refine ⟨e' i, ?_, e'.symm_apply_apply i⟩
        simp only [Finset.mem_coe, sensitiveCoords, mem_filter, mem_univ, true_and, hsens,
          e'.symm_apply_apply]
        exact hi
      · rw [E.symm_apply_apply]
        congr 2
        apply E.injective
        rw [E.apply_symm_apply]
        funext i
        simp only [hE_apply, Function.comp]
        by_cases hi : i = e'.symm j
        · subst hi; simp
        · have hj : e' i ≠ j := fun h' => hi (e'.symm_apply_eq.2 h'.symm).symm
          simp [update_of_ne hi, update_of_ne hj]
    rw [hsum]
    have h1 : ∑ y : BitString a, u (E.symm y) ^ 2 = 1 := by
      rw [Fintype.sum_equiv E.symm _ (fun x => u x ^ 2) (fun _ => rfl), hu1]
    have h2 : ∑ y : BitString a, w (E.symm y) ^ 2 = 1 := by
      rw [Fintype.sum_equiv E.symm _ (fun x => w x ^ 2) (fun _ => rfl), hw1]
    have hb := sum_sensitiveCoords_le_mul_spectralSensitivity h (fun y => u (E.symm y))
      (fun y => w (E.symm y))
    rw [h1, h2, Real.sqrt_one, mul_one, mul_one] at hb
    exact hb
  apply le_antisymm (hle e f)
  have hrev := hle e.symm g
  have hfg : (fun x : BitString n => g (x ∘ e.symm)) = f := by
    funext x; dsimp only [g]; congr 1; funext i; simp
  rwa [hfg] at hrev

/-- Spectral sensitivity is invariant under negating the output bit. -/
theorem spectralSensitivity_not {n : ℕ} (f : BooleanFunction n) :
    spectralSensitivity (fun x => !f x) = spectralSensitivity f := by
  have hsens (x : BitString n) : sensitiveCoords (fun y => !f y) x = sensitiveCoords f x := by
    ext i; simp [sensitiveCoords, IsSensitiveCoord]
  have hle : ∀ h : BooleanFunction n,
      spectralSensitivity (fun x => !h x) ≤ spectralSensitivity h := fun h => by
    refine spectralSensitivity_le_of_forall_sum_le (spectralSensitivity_nonneg h)
      fun u w _ _ hu1 hw1 => ?_
    have hsame : ∑ x, ∑ i ∈ sensitiveCoords (fun y => !h y) x, u x * w (update x i (!x i)) =
        ∑ x, ∑ i ∈ sensitiveCoords h x, u x * w (update x i (!x i)) := by
      refine sum_congr rfl fun x _ => ?_
      have : sensitiveCoords (fun y => !h y) x = sensitiveCoords h x := by
        ext i; simp [sensitiveCoords, IsSensitiveCoord]
      rw [this]
    rw [hsame]
    have hb := sum_sensitiveCoords_le_mul_spectralSensitivity h u w
    rwa [hu1, hw1, Real.sqrt_one, mul_one, mul_one] at hb
  apply le_antisymm (hle f)
  have h2 := hle (fun x => !f x)
  simpa using h2

/-- Attainment of `spectralSensitivity f` on the compact set of nonnegative unit vector pairs. -/
private theorem exists_nonneg_unit_attaining_spectralSensitivity {n : ℕ} (f : BooleanFunction n) :
    ∃ u w : BitString n → ℝ,
      (∀ x, 0 ≤ u x) ∧ (∀ x, 0 ≤ w x) ∧
      ∑ x, u x ^ 2 = 1 ∧ ∑ x, w x ^ 2 = 1 ∧
      ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (update x i (!x i)) = spectralSensitivity f := by
  let S : Set (BitString n → ℝ) := {v | (∀ x, 0 ≤ v x) ∧ ∑ x, v x ^ 2 = 1}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {v : BitString n → ℝ | ∀ x, 0 ≤ v x} := by
      have : {v : BitString n → ℝ | ∀ x, 0 ≤ v x} = ⋂ x, {v | 0 ≤ v x} := by ext v; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {v : BitString n → ℝ | ∑ x, v x ^ 2 = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    have hxsq : v x ^ 2 ≤ 1 := by
      calc v x ^ 2 ≤ ∑ y, v y ^ 2 :=
            single_le_sum (f := fun y => v y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
        _ = 1 := hv.2
    rw [Real.norm_eq_abs, abs_of_nonneg (hv.1 x)]
    nlinarith [hv.1 x]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_ne : S.Nonempty := by
    let x₀ : BitString n := fun _ => false
    refine ⟨fun x => if x = x₀ then 1 else 0,
      fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [sum_eq_single x₀]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  let B : (BitString n → ℝ) × (BitString n → ℝ) → ℝ := fun p =>
    ∑ x, ∑ i ∈ sensitiveCoords f x, p.1 x * p.2 (update x i (!x i))
  have hB_cont : Continuous B := by fun_prop
  obtain ⟨⟨u, w⟩, ⟨hu, hw⟩, hmax⟩ :=
    (hS_compact.prod hS_compact).exists_isMaxOn (hS_ne.prod hS_ne) hB_cont.continuousOn
  refine ⟨u, w, hu.1, hw.1, hu.2, hw.2, le_antisymm ?_ ?_⟩
  · have hb := sum_sensitiveCoords_le_mul_spectralSensitivity f u w
    rwa [hu.2, hw.2, Real.sqrt_one, mul_one, mul_one] at hb
  · refine spectralSensitivity_le_of_forall_sum_le ?_ fun u' w' hu' hw' hu1' hw1' =>
      hmax (show (u', w') ∈ S ×ˢ S from ⟨⟨hu', hu1'⟩, ⟨hw', hw1'⟩⟩)
    exact sum_nonneg fun x _ => sum_nonneg fun i _ => mul_nonneg (hu.1 x) (hw.1 _)

/-- Bipartite decomposition: whenever `λ(f) > 0`, there exist nonnegative unit vectors `a₀`
supported on `f⁻¹(false)` and `a₁` supported on `f⁻¹(true)` achieving
`∑ x, ∑ i ∈ sens(f, x), a₀ x * a₁ (update x i (!x i)) = λ(f)`. -/
private theorem exists_bipartite_unit_attaining_spectralSensitivity {n : ℕ}
    (f : BooleanFunction n) (hpos : 0 < spectralSensitivity f) :
    ∃ a₀ a₁ : BitString n → ℝ,
      (∀ x, 0 ≤ a₀ x) ∧ (∀ x, 0 ≤ a₁ x) ∧
      (∀ x, f x = true → a₀ x = 0) ∧ (∀ x, f x = false → a₁ x = 0) ∧
      ∑ x, a₀ x ^ 2 = 1 ∧ ∑ x, a₁ x ^ 2 = 1 ∧
      ∑ x, ∑ i ∈ sensitiveCoords f x, a₀ x * a₁ (update x i (!x i)) = spectralSensitivity f := by
  obtain ⟨u, w, hu, hw, hu1, hw1, hatt⟩ := exists_nonneg_unit_attaining_spectralSensitivity f
  let u₀ : BitString n → ℝ := fun x => if f x = false then u x else 0
  let u₁ : BitString n → ℝ := fun x => if f x = true then u x else 0
  let w₀ : BitString n → ℝ := fun x => if f x = false then w x else 0
  let w₁ : BitString n → ℝ := fun x => if f x = true then w x else 0
  have hsplit : ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (update x i (!x i)) =
      (∑ x, ∑ i ∈ sensitiveCoords f x, u₀ x * w₁ (update x i (!x i))) +
      (∑ x, ∑ i ∈ sensitiveCoords f x, u₁ x * w₀ (update x i (!x i))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hsens : f (update x i (!x i)) ≠ f x := mem_sensitiveCoords.1 hi
    cases hfx : f x <;> cases hfy : f (update x i (!x i)) <;>
      simp_all [u₀, u₁, w₀, w₁]
  set α₀ := Real.sqrt (∑ x, u₀ x ^ 2)
  set α₁ := Real.sqrt (∑ x, u₁ x ^ 2)
  set β₀ := Real.sqrt (∑ x, w₀ x ^ 2)
  set β₁ := Real.sqrt (∑ x, w₁ x ^ 2)
  have hα_sq : α₀ ^ 2 + α₁ ^ 2 = 1 := by
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← sum_add_distrib]
    rw [← hu1]
    exact sum_congr rfl fun x _ => by cases hfx : f x <;> simp [u₀, u₁, hfx]
  have hβ_sq : β₀ ^ 2 + β₁ ^ 2 = 1 := by
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← sum_add_distrib]
    rw [← hw1]
    exact sum_congr rfl fun x _ => by cases hfx : f x <;> simp [w₀, w₁, hfx]
  have hB1 : ∑ x, ∑ i ∈ sensitiveCoords f x, u₀ x * w₁ (update x i (!x i)) ≤
      spectralSensitivity f * α₀ * β₁ :=
    sum_sensitiveCoords_le_mul_spectralSensitivity f u₀ w₁
  have hB2 : ∑ x, ∑ i ∈ sensitiveCoords f x, u₁ x * w₀ (update x i (!x i)) ≤
      spectralSensitivity f * α₁ * β₀ :=
    sum_sensitiveCoords_le_mul_spectralSensitivity f u₁ w₀
  have hcs : α₀ * β₁ + α₁ * β₀ ≤ 1 := by
    nlinarith [sq_nonneg (α₀ - β₁), sq_nonneg (α₁ - β₀)]
  have hα0_nn : 0 ≤ α₀ := Real.sqrt_nonneg _
  have hα1_nn : 0 ≤ α₁ := Real.sqrt_nonneg _
  have hβ0_nn : 0 ≤ β₀ := Real.sqrt_nonneg _
  have hβ1_nn : 0 ≤ β₁ := Real.sqrt_nonneg _
  have heq_sum : α₀ * β₁ + α₁ * β₀ = 1 := by nlinarith
  have heq1 : ∑ x, ∑ i ∈ sensitiveCoords f x, u₀ x * w₁ (update x i (!x i)) =
      spectralSensitivity f * α₀ * β₁ := by nlinarith
  have heq2 : ∑ x, ∑ i ∈ sensitiveCoords f x, u₁ x * w₀ (update x i (!x i)) =
      spectralSensitivity f * α₁ * β₀ := by nlinarith
  by_cases h1 : 0 < α₀ * β₁
  · have hα0_pos : 0 < α₀ := by nlinarith
    have hβ1_pos : 0 < β₁ := by nlinarith
    refine ⟨fun x => u₀ x / α₀, fun x => w₁ x / β₁,
      fun x => div_nonneg (by dsimp only [u₀]; split_ifs <;> simp [hu x]) hα0_pos.le,
      fun x => div_nonneg (by dsimp only [w₁]; split_ifs <;> simp [hw x]) hβ1_pos.le,
      fun x hx => by simp [u₀, hx], fun x hx => by simp [w₁, hx], ?_, ?_, ?_⟩
    · simp only [div_pow, ← sum_div]
      rw [← Real.sq_sqrt (sum_nonneg fun x _ => sq_nonneg (u₀ x))]
      exact div_self (pow_pos hα0_pos 2).ne'
    · simp only [div_pow, ← sum_div]
      rw [← Real.sq_sqrt (sum_nonneg fun x _ => sq_nonneg (w₁ x))]
      exact div_self (pow_pos hβ1_pos 2).ne'
    · simp only [div_mul_div_comm, ← sum_div, heq1]
      field_simp [hα0_pos.ne', hβ1_pos.ne']
  · have h2 : 0 < α₁ * β₀ := by nlinarith
    have hα1_pos : 0 < α₁ := by nlinarith
    have hβ0_pos : 0 < β₀ := by nlinarith
    refine ⟨fun x => w₀ x / β₀, fun x => u₁ x / α₁,
      fun x => div_nonneg (by dsimp only [w₀]; split_ifs <;> simp [hw x]) hβ0_pos.le,
      fun x => div_nonneg (by dsimp only [u₁]; split_ifs <;> simp [hu x]) hα1_pos.le,
      fun x hx => by simp [w₀, hx], fun x hx => by simp [u₁, hx], ?_, ?_, ?_⟩
    · simp only [div_pow, ← sum_div]
      rw [← Real.sq_sqrt (sum_nonneg fun x _ => sq_nonneg (w₀ x))]
      exact div_self (pow_pos hβ0_pos 2).ne'
    · simp only [div_pow, ← sum_div]
      rw [← Real.sq_sqrt (sum_nonneg fun x _ => sq_nonneg (u₁ x))]
      exact div_self (pow_pos hα1_pos 2).ne'
    · simp only [div_mul_div_comm, ← sum_div]
      rw [sum_sensitiveCoords_comm f w₀ u₁, heq2]
      field_simp [hα1_pos.ne', hβ0_pos.ne']

/-- Exact composition theorem for spectral sensitivity: for all Boolean functions
`f : {0,1}^n → {0,1}` and `g : {0,1}^m → {0,1}`, `λ(f ∘ g) = λ(f) * λ(g)`. -/
theorem spectralSensitivity_boolComp {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    spectralSensitivity (boolComp f g) = spectralSensitivity f * spectralSensitivity g := by
  classical
  -- Helper: flipping coordinate `(i, j)` in `joinBlock xs` flips `j` inside block `i`.
  have hflip_join (xs : Fin n → BitString m) (i : Fin n) (j : Fin m) :
      update (joinBlock xs) (finProdFinEquiv (i, j)) (!joinBlock xs (finProdFinEquiv (i, j))) =
        joinBlock (update xs i (update (xs i) j (!(xs i j)))) := by
    funext k
    rcases hp : finProdFinEquiv.symm k with ⟨i', j'⟩
    have hk : k = finProdFinEquiv (i', j') := by
      calc k = finProdFinEquiv (finProdFinEquiv.symm k) := (finProdFinEquiv.apply_symm_apply k).symm
        _ = finProdFinEquiv (i', j') := by rw [hp]
    rw [hk]
    by_cases hi : i' = i
    · subst hi
      by_cases hj : j' = j
      · subst hj; simp [joinBlock_apply]
      · have hne : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i', j) :=
          fun h => hj (congrArg Prod.snd (finProdFinEquiv.injective h))
        simp [joinBlock_apply, update_of_ne hne, update_of_ne hj]
    · have hne : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i, j) :=
        fun h => hi (congrArg Prod.fst (finProdFinEquiv.injective h))
      simp [joinBlock_apply, update_of_ne hne, update_of_ne hi]
  -- Helper: sensitivity of `boolComp f g` at `joinBlock xs` in direction `(i, j)`.
  have hsens_comp (xs : Fin n → BitString m) (i : Fin n) (j : Fin m) :
      IsSensitiveCoord (boolComp f g) (joinBlock xs) (finProdFinEquiv (i, j)) ↔
        IsSensitiveCoord f (fun r => g (xs r)) i ∧ IsSensitiveCoord g (xs i) j := by
    simp only [IsSensitiveCoord, hflip_join, boolComp_apply, splitBlock_joinBlock]
    by_cases hgj : g (xs i) = g (update (xs i) j (!(xs i j)))
    · have hfun : (fun r => g (update xs i (update (xs i) j (!(xs i j))) r)) =
          fun r => g (xs r) := by
        funext r
        by_cases hr : r = i
        · subst hr; simp [hgj]
        · simp [update_of_ne hr]
      simp [hgj, hfun]
    · have hnot : g (update (xs i) j (!(xs i j))) = !(g (xs i)) := by
        cases h1 : g (xs i) <;> cases h2 : g (update (xs i) j (!(xs i j))) <;> simp_all
      have hfun : (fun r => g (update xs i (update (xs i) j (!(xs i j))) r)) =
          update (fun r => g (xs r)) i (!(g (xs i))) := by
        funext r
        by_cases hr : r = i
        · subst hr; simp [hnot]
        · simp [update_of_ne hr]
      rw [hfun]
      exact ⟨fun h => ⟨h, Ne.symm hgj⟩, fun h => h.1⟩
  -- Reindex `∑ x, ∑ k ∈ sens(f ∘ g, x), ...` into `∑ xs, ∑ i ∈ sens(f, g∘xs), ∑ j ∈ sens(g, xs i)`.
  have hsum_comp (U W : BitString (n * m) → ℝ) :
      ∑ x : BitString (n * m), ∑ k ∈ sensitiveCoords (boolComp f g) x,
        U x * W (update x k (!x k)) =
      ∑ xs : Fin n → BitString m,
        ∑ i ∈ sensitiveCoords f (fun r => g (xs r)),
          ∑ j ∈ sensitiveCoords g (xs i),
            U (joinBlock xs) * W (joinBlock (update xs i (update (xs i) j (!(xs i j))))) := by
    symm
    refine Fintype.sum_equiv (bitStringMulEquiv n m).symm _ _ fun xs => ?_
    symm
    have hbij : ∑ k ∈ sensitiveCoords (boolComp f g) (joinBlock xs),
          U (joinBlock xs) * W (update (joinBlock xs) k (!joinBlock xs k)) =
        ∑ p ∈ (sensitiveCoords f (fun r => g (xs r))).sigma (fun i => sensitiveCoords g (xs i)),
          U (joinBlock xs) *
            W (joinBlock (update xs p.1 (update (xs p.1) p.2 (!(xs p.1 p.2))))) := by
      refine sum_nbij (fun k => ⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2⟩)
        (fun k hk => ?_) (fun a _ b _ hab => ?_) (fun p hp => ?_) (fun k _ => ?_)
      · rcases hpair : finProdFinEquiv.symm k with ⟨i, j⟩
        have hk' : k = finProdFinEquiv (i, j) := by
          calc k = finProdFinEquiv (finProdFinEquiv.symm k) :=
                (finProdFinEquiv.apply_symm_apply k).symm
            _ = finProdFinEquiv (i, j) := by rw [hpair]
        rw [hk', sensitiveCoords, mem_filter] at hk
        have ⟨hf, hg⟩ := (hsens_comp xs i j).1 hk.2
        simp [Finset.mem_sigma, sensitiveCoords, hf, hg]
      · have h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 :=
          congrArg Sigma.fst hab
        have h2 : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 := by
          have := eq_of_heq (Sigma.mk.inj_iff.1 hab).2
          exact this
        exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
      · simp only [Finset.mem_coe, Finset.mem_sigma, sensitiveCoords, mem_filter, mem_univ,
          true_and] at hp
        refine ⟨finProdFinEquiv (p.1, p.2), ?_, by simp⟩
        simp only [Finset.mem_coe, sensitiveCoords, mem_filter, mem_univ, true_and, hsens_comp]
        exact hp
      · rcases hpair : finProdFinEquiv.symm k with ⟨i, j⟩
        have hk' : k = finProdFinEquiv (i, j) := by
          calc k = finProdFinEquiv (finProdFinEquiv.symm k) :=
                (finProdFinEquiv.apply_symm_apply k).symm
            _ = finProdFinEquiv (i, j) := by rw [hpair]
        rw [hk']
        simp only [hflip_join]
    change ∑ k ∈ sensitiveCoords (boolComp f g) (joinBlock xs),
        U (joinBlock xs) * W (update (joinBlock xs) k (!joinBlock xs k)) = _
    rw [hbij, Finset.sum_sigma]
  apply le_antisymm
  · -- Upper bound: `λ(f ∘ g) ≤ λ(f) * λ(g)`.
    refine spectralSensitivity_le_of_forall_sum_le
      (mul_nonneg (spectralSensitivity_nonneg f) (spectralSensitivity_nonneg g))
      fun U W hU hW hU1 hW1 => ?_
    rw [hsum_comp U W]
    -- Define block-collapsed vectors `Ũ(z) = √(∑_{g∘xs = z} U(xs)^2)` and `W̃(z)`.
    let Utilde (z : BitString n) : ℝ :=
      Real.sqrt (∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
        U (joinBlock xs) ^ 2)
    let Wtilde (z : BitString n) : ℝ :=
      Real.sqrt (∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
        W (joinBlock xs) ^ 2)
    have hUt_sq : ∑ z : BitString n, Utilde z ^ 2 = 1 := by
      simp only [Utilde, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)
        (g := fun xs : Fin n → BitString m => fun r => g (xs r))]
      exact (Fintype.sum_equiv (bitStringMulEquiv n m).symm _ (fun x => U x ^ 2)
        (fun _ => rfl)).trans hU1
    have hWt_sq : ∑ z : BitString n, Wtilde z ^ 2 = 1 := by
      simp only [Wtilde, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)
        (g := fun xs : Fin n → BitString m => fun r => g (xs r))]
      exact (Fintype.sum_equiv (bitStringMulEquiv n m).symm _ (fun x => W x ^ 2)
        (fun _ => rfl)).trans hW1
    -- Group `∑ xs` by `z = g ∘ xs`, then swap `∑ z` and `∑ i ∈ sens(f, z)`.
    have hgroup :
        ∑ xs : Fin n → BitString m,
          ∑ i ∈ sensitiveCoords f (fun r => g (xs r)),
            ∑ j ∈ sensitiveCoords g (xs i),
              U (joinBlock xs) * W (joinBlock (update xs i (update (xs i) j (!(xs i j))))) =
        ∑ z : BitString n, ∑ i ∈ sensitiveCoords f z,
          ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
            ∑ j ∈ sensitiveCoords g (xs i),
              U (joinBlock xs) * W (joinBlock (update xs i (update (xs i) j (!(xs i j))))) := by
      rw [← sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)
        (g := fun xs : Fin n → BitString m => fun r => g (xs r))]
      refine sum_congr rfl fun z _ => ?_
      refine (sum_congr rfl fun xs hxs => by rw [(mem_filter.1 hxs).2]).trans sum_comm
    rw [hgroup]
    -- Bound each `(z, i)` inner sum by `λ(g) * Utilde z * Wtilde (update z i (!z i))`.
    have hstep (z : BitString n) (i : Fin n) :
        ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
          ∑ j ∈ sensitiveCoords g (xs i),
            U (joinBlock xs) * W (joinBlock (update xs i (update (xs i) j (!(xs i j))))) ≤
          spectralSensitivity g * Utilde z * Wtilde (update z i (!z i)) := by
      -- Decompose `xs : Fin n → BitString m` into `(fun r : {r // r ≠ i} => xs r.1, xs i)`.
      let restEquiv : (Fin n → BitString m) ≃ ({r : Fin n // r ≠ i} → BitString m) × BitString m :=
        { toFun := fun xs => (fun r => xs r.1, xs i)
          invFun := fun p r => if hr : r = i then p.2 else p.1 ⟨r, hr⟩
          left_inv := fun xs => by funext r; by_cases hr : r = i <;> simp [hr]
          right_inv := fun ⟨rs, y⟩ => Prod.ext (by funext ⟨r, hr⟩; simp [hr]) (by simp) }
      let Rz : Finset ({r : Fin n // r ≠ i} → BitString m) :=
        univ.filter fun rs => ∀ r : {r : Fin n // r ≠ i}, g (rs r) = z r.1
      have hfib_sum (F : (Fin n → BitString m) → ℝ) :
          ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z), F xs =
          ∑ rs ∈ Rz, ∑ y ∈ univ.filter (fun y : BitString m => g y = z i),
            F (restEquiv.symm (rs, y)) := by
        rw [← sum_product']
        refine sum_nbij restEquiv (fun xs hxs => ?_)
          (fun _ _ _ _ h => restEquiv.injective h) (fun p hp => ?_) (fun xs _ => by simp)
        · rw [mem_filter] at hxs
          dsimp only [Rz]
          rw [mem_product, mem_filter, mem_filter]
          refine ⟨⟨mem_univ _, fun r => congrFun hxs.2 r.1⟩, mem_univ _, congrFun hxs.2 i⟩
        · simp only [Finset.mem_coe, Rz, mem_product, mem_filter, mem_univ, true_and] at hp
          refine ⟨restEquiv.symm p, ?_, restEquiv.apply_symm_apply p⟩
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
          funext r
          by_cases hr : r = i
          · subst hr; simpa [restEquiv] using hp.2
          · simpa [restEquiv, hr] using hp.1 ⟨r, hr⟩
      -- For each fixed `rs ∈ Rz`, apply `sum_sensitiveCoords_le_mul_spectralSensitivity g`.
      have hslice (rs : {r : Fin n // r ≠ i} → BitString m) :
          ∑ y ∈ univ.filter (fun y : BitString m => g y = z i),
            ∑ j ∈ sensitiveCoords g y,
              U (joinBlock (restEquiv.symm (rs, y))) *
                W (joinBlock (update (restEquiv.symm (rs, y)) i (update y j (!y j)))) ≤
          spectralSensitivity g *
            Real.sqrt (∑ y ∈ univ.filter (fun y : BitString m => g y = z i),
              U (joinBlock (restEquiv.symm (rs, y))) ^ 2) *
            Real.sqrt (∑ y ∈ univ.filter (fun y : BitString m => g y = !(z i)),
              W (joinBlock (restEquiv.symm (rs, y))) ^ 2) := by
        let u' : BitString m → ℝ := fun y =>
          if g y = z i then U (joinBlock (restEquiv.symm (rs, y))) else 0
        let w' : BitString m → ℝ := fun y =>
          if g y = !(z i) then W (joinBlock (restEquiv.symm (rs, y))) else 0
        have hlhs :
            ∑ y ∈ univ.filter (fun y : BitString m => g y = z i),
              ∑ j ∈ sensitiveCoords g y,
                U (joinBlock (restEquiv.symm (rs, y))) *
                  W (joinBlock (update (restEquiv.symm (rs, y)) i (update y j (!y j)))) =
            ∑ y : BitString m, ∑ j ∈ sensitiveCoords g y, u' y * w' (update y j (!y j)) := by
          rw [sum_filter]
          refine sum_congr rfl fun y _ => ?_
          by_cases hgy : g y = z i
          · simp only [hgy, ↓reduceIte]
            refine sum_congr rfl fun j hj => ?_
            have hsens : g (update y j (!y j)) ≠ g y := mem_sensitiveCoords.1 hj
            have hnot : g (update y j (!y j)) = !(z i) := by
              rw [hgy] at hsens
              cases h1 : z i <;> cases h2 : g (update y j (!y j)) <;> simp_all
            have hupd : update (restEquiv.symm (rs, y)) i (update y j (!y j)) =
                restEquiv.symm (rs, update y j (!y j)) := by
              funext r; by_cases hr : r = i <;> simp [restEquiv, hr]
            simp [u', w', hgy, hnot, hupd]
          · simp [u', hgy]
        have hu'_sq : ∑ y : BitString m, u' y ^ 2 =
            ∑ y ∈ univ.filter (fun y : BitString m => g y = z i),
              U (joinBlock (restEquiv.symm (rs, y))) ^ 2 := by
          rw [sum_filter]; refine sum_congr rfl fun y _ => by dsimp only [u']; split_ifs <;> simp
        have hw'_sq : ∑ y : BitString m, w' y ^ 2 =
            ∑ y ∈ univ.filter (fun y : BitString m => g y = !(z i)),
              W (joinBlock (restEquiv.symm (rs, y))) ^ 2 := by
          rw [sum_filter]; refine sum_congr rfl fun y _ => by dsimp only [w']; split_ifs <;> simp
        rw [hlhs, ← hu'_sq, ← hw'_sq]
        exact sum_sensitiveCoords_le_mul_spectralSensitivity g u' w'
      rw [hfib_sum]
      have hterm_eq (rs : {r : Fin n // r ≠ i} → BitString m)
          (y : BitString m) :
          (restEquiv.symm (rs, y)) i = y := by simp [restEquiv]
      simp_rw [hterm_eq]
      let A (rs : {r : Fin n // r ≠ i} → BitString m) : ℝ :=
        Real.sqrt (∑ y ∈ univ.filter (fun y : BitString m => g y = z i),
          U (joinBlock (restEquiv.symm (rs, y))) ^ 2)
      let B (rs : {r : Fin n // r ≠ i} → BitString m) : ℝ :=
        Real.sqrt (∑ y ∈ univ.filter (fun y : BitString m => g y = !(z i)),
          W (joinBlock (restEquiv.symm (rs, y))) ^ 2)
      have hsum_A : ∑ rs ∈ Rz, A rs ^ 2 = Utilde z ^ 2 := by
        simp only [A, Utilde, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        exact (hfib_sum fun xs => U (joinBlock xs) ^ 2).symm
      have hsum_B : ∑ rs ∈ Rz, B rs ^ 2 = Wtilde (update z i (!z i)) ^ 2 := by
        simp only [B, Wtilde, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        have hfib' :
            ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m =>
                (fun r => g (xs r)) = update z i (!z i)), W (joinBlock xs) ^ 2 =
            ∑ rs ∈ Rz, ∑ y ∈ univ.filter (fun y : BitString m => g y = !(z i)),
              W (joinBlock (restEquiv.symm (rs, y))) ^ 2 := by
          rw [← sum_product']
          refine sum_nbij restEquiv (fun xs hxs => ?_)
            (fun _ _ _ _ h => restEquiv.injective h) (fun p hp => ?_) (fun xs _ => by simp)
          · rw [mem_filter] at hxs
            dsimp only [Rz]
            rw [mem_product, mem_filter, mem_filter]
            refine ⟨⟨mem_univ _, fun r => by
              have := congrFun hxs.2 r.1
              simpa [restEquiv, update_of_ne r.2] using this⟩,
              mem_univ _, by have := congrFun hxs.2 i; simpa [restEquiv] using this⟩
          · simp only [Finset.mem_coe, Rz, mem_product, mem_filter, mem_univ, true_and] at hp
            refine ⟨restEquiv.symm p, ?_, restEquiv.apply_symm_apply p⟩
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
            funext r
            by_cases hr : r = i
            · subst hr; simpa [restEquiv] using hp.2
            · simpa [restEquiv, hr, update_of_ne hr] using hp.1 ⟨r, hr⟩
        exact hfib'.symm
      calc ∑ rs ∈ Rz, ∑ y ∈ univ.filter (fun y : BitString m => g y = z i),
            ∑ j ∈ sensitiveCoords g y,
              U (joinBlock (restEquiv.symm (rs, y))) *
                W (joinBlock (update (restEquiv.symm (rs, y)) i (update y j (!y j))))
          ≤ ∑ rs ∈ Rz, spectralSensitivity g * A rs * B rs :=
            sum_le_sum fun rs _ => hslice rs
        _ = spectralSensitivity g * ∑ rs ∈ Rz, A rs * B rs := by
            rw [mul_sum]; refine sum_congr rfl fun rs _ => by ring
        _ ≤ spectralSensitivity g * (Utilde z * Wtilde (update z i (!z i))) := by
            refine mul_le_mul_of_nonneg_left ?_ (spectralSensitivity_nonneg g)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Rz A B
            rw [hsum_A, hsum_B] at hcs
            have hnn : 0 ≤ Utilde z * Wtilde (update z i (!z i)) :=
              mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            have hsum_nn : 0 ≤ ∑ rs ∈ Rz, A rs * B rs :=
              sum_nonneg fun rs _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            nlinarith [sq_nonneg ((∑ rs ∈ Rz, A rs * B rs) - Utilde z * Wtilde (update z i (!z i)))]
        _ = spectralSensitivity g * Utilde z * Wtilde (update z i (!z i)) := by ring
    calc ∑ z : BitString n, ∑ i ∈ sensitiveCoords f z,
          ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
            ∑ j ∈ sensitiveCoords g (xs i),
              U (joinBlock xs) * W (joinBlock (update xs i (update (xs i) j (!(xs i j)))))
        ≤ ∑ z : BitString n, ∑ i ∈ sensitiveCoords f z,
            spectralSensitivity g * Utilde z * Wtilde (update z i (!z i)) :=
          sum_le_sum fun z _ => sum_le_sum fun i _ => hstep z i
      _ = spectralSensitivity g *
            ∑ z : BitString n, ∑ i ∈ sensitiveCoords f z,
              Utilde z * Wtilde (update z i (!z i)) := by
          rw [mul_sum]; refine sum_congr rfl fun z _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
      _ ≤ spectralSensitivity g * spectralSensitivity f := by
          refine mul_le_mul_of_nonneg_left ?_ (spectralSensitivity_nonneg g)
          have hb := sum_sensitiveCoords_le_mul_spectralSensitivity f Utilde Wtilde
          rwa [hUt_sq, hWt_sq, Real.sqrt_one, mul_one, mul_one] at hb
      _ = spectralSensitivity f * spectralSensitivity g := mul_comm _ _
  · -- Lower bound: `λ(f) * λ(g) ≤ λ(f ∘ g)`.
    rcases (spectralSensitivity_nonneg f).eq_or_lt with hf0 | hfpos
    · rw [← hf0, zero_mul]; exact spectralSensitivity_nonneg _
    rcases (spectralSensitivity_nonneg g).eq_or_lt with hg0 | hgpos
    · rw [← hg0, mul_zero]; exact spectralSensitivity_nonneg _
    obtain ⟨uf, wf, huf, hwf, huf1, hwf1, hfatt⟩ :=
      exists_nonneg_unit_attaining_spectralSensitivity f
    obtain ⟨a₀, a₁, ha0, ha1, ha0_supp, ha1_supp, ha0_sq, ha1_sq, hgatt⟩ :=
      exists_bipartite_unit_attaining_spectralSensitivity g hgpos
    let a (b : Bool) : BitString m → ℝ := if b then a₁ else a₀
    have ha_supp (b : Bool) (y : BitString m) (hne : g y ≠ b) : a b y = 0 := by
      cases b
      · have : g y = true := by cases hgy : g y <;> simp_all
        exact ha0_supp y this
      · have : g y = false := by cases hgy : g y <;> simp_all
        exact ha1_supp y this
    have ha_sq (b : Bool) : ∑ y ∈ univ.filter (fun y : BitString m => g y = b), a b y ^ 2 = 1 := by
      have htot : ∑ y : BitString m, a b y ^ 2 = 1 := by cases b <;> simp [a, ha0_sq, ha1_sq]
      rw [← htot, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases hgy : g y = b
      · simp [hgy]
      · simp [hgy, ha_supp b y hgy]
    have ha_edge (b : Bool) :
        ∑ y ∈ univ.filter (fun y : BitString m => g y = b),
          ∑ j ∈ sensitiveCoords g y, a b y * a (!b) (update y j (!y j)) =
        spectralSensitivity g := by
      have hfull :
          ∑ y ∈ univ.filter (fun y : BitString m => g y = b),
            ∑ j ∈ sensitiveCoords g y, a b y * a (!b) (update y j (!y j)) =
          ∑ y : BitString m, ∑ j ∈ sensitiveCoords g y, a b y * a (!b) (update y j (!y j)) := by
        rw [sum_filter]
        refine sum_congr rfl fun y _ => ?_
        by_cases hgy : g y = b
        · simp [hgy]
        · simp [hgy, ha_supp b y hgy]
      rw [hfull]
      cases b
      · simpa [a] using hgatt
      · simpa [a] using (sum_sensitiveCoords_comm g a₁ a₀).trans hgatt
    let U (x : BitString (n * m)) : ℝ :=
      uf (fun r => g (splitBlock x r)) * ∏ r : Fin n, a (g (splitBlock x r)) (splitBlock x r)
    let W (x : BitString (n * m)) : ℝ :=
      wf (fun r => g (splitBlock x r)) * ∏ r : Fin n, a (g (splitBlock x r)) (splitBlock x r)
    have hU_sq : ∑ x : BitString (n * m), U x ^ 2 = 1 := by
      rw [← Fintype.sum_equiv (bitStringMulEquiv n m).symm
        (fun xs => U (joinBlock xs) ^ 2) (fun x => U x ^ 2) (fun _ => rfl)]
      rw [← sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)
        (g := fun xs : Fin n → BitString m => fun r => g (xs r))]
      have hfib (z : BitString n) :
          ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
            U (joinBlock xs) ^ 2 = uf z ^ 2 := by
        have hrew :
            ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
              U (joinBlock xs) ^ 2 =
            uf z ^ 2 * ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m =>
              (fun r => g (xs r)) = z), ∏ r : Fin n, a (z r) (xs r) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun xs hxs => ?_
          have hz : (fun r => g (xs r)) = z := (mem_filter.1 hxs).2
          simp only [U, splitBlock_joinBlock, hz, mul_pow, Finset.prod_pow]
          congr 2; exact prod_congr rfl fun r _ => by rw [congrFun hz r]
        rw [hrew]
        have hpi : (univ.filter fun xs : Fin n → BitString m => (fun r => g (xs r)) = z) =
            Fintype.piFinset (fun r : Fin n => univ.filter fun y : BitString m => g y = z r) := by
          ext xs; simp [Fintype.mem_piFinset, funext_iff]
        rw [hpi, ← Finset.prod_univ_sum (f := fun (r : Fin n) (y : BitString m) => a (z r) y ^ 2)]
        simp [ha_sq]
      simp_rw [hfib]
      exact huf1
    have hW_sq : ∑ x : BitString (n * m), W x ^ 2 = 1 := by
      rw [← Fintype.sum_equiv (bitStringMulEquiv n m).symm
        (fun xs => W (joinBlock xs) ^ 2) (fun x => W x ^ 2) (fun _ => rfl)]
      rw [← sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)
        (g := fun xs : Fin n → BitString m => fun r => g (xs r))]
      have hfib (z : BitString n) :
          ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
            W (joinBlock xs) ^ 2 = wf z ^ 2 := by
        have hrew :
            ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
              W (joinBlock xs) ^ 2 =
            wf z ^ 2 * ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m =>
              (fun r => g (xs r)) = z), ∏ r : Fin n, a (z r) (xs r) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun xs hxs => ?_
          have hz : (fun r => g (xs r)) = z := (mem_filter.1 hxs).2
          simp only [W, splitBlock_joinBlock, hz, mul_pow, Finset.prod_pow]
          congr 2; exact prod_congr rfl fun r _ => by rw [congrFun hz r]
        rw [hrew]
        have hpi : (univ.filter fun xs : Fin n → BitString m => (fun r => g (xs r)) = z) =
            Fintype.piFinset (fun r : Fin n => univ.filter fun y : BitString m => g y = z r) := by
          ext xs; simp [Fintype.mem_piFinset, funext_iff]
        rw [hpi, ← Finset.prod_univ_sum (f := fun (r : Fin n) (y : BitString m) => a (z r) y ^ 2)]
        simp [ha_sq]
      simp_rw [hfib]
      exact hwf1
    have heval :
        ∑ x : BitString (n * m), ∑ k ∈ sensitiveCoords (boolComp f g) x,
          U x * W (update x k (!x k)) = spectralSensitivity f * spectralSensitivity g := by
      rw [hsum_comp U W]
      rw [← sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)
        (g := fun xs : Fin n → BitString m => fun r => g (xs r))]
      have hfib (z : BitString n) :
          ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
            ∑ i ∈ sensitiveCoords f (fun r => g (xs r)),
              ∑ j ∈ sensitiveCoords g (xs i),
                U (joinBlock xs) * W (joinBlock (update xs i (update (xs i) j (!(xs i j))))) =
          (∑ i ∈ sensitiveCoords f z, uf z * wf (update z i (!z i))) * spectralSensitivity g := by
        have hswap :
            ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
              ∑ i ∈ sensitiveCoords f (fun r => g (xs r)),
                ∑ j ∈ sensitiveCoords g (xs i),
                  U (joinBlock xs) * W (joinBlock (update xs i (update (xs i) j (!(xs i j))))) =
            ∑ i ∈ sensitiveCoords f z,
              ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
                ∑ j ∈ sensitiveCoords g (xs i),
                  U (joinBlock xs) * W (joinBlock (update xs i (update (xs i) j (!(xs i j))))) := by
          rw [sum_comm]
          refine sum_congr rfl fun xs hxs => ?_
          rw [(mem_filter.1 hxs).2]
        rw [hswap, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        have hpi : (univ.filter fun xs : Fin n → BitString m => (fun r => g (xs r)) = z) =
            Fintype.piFinset (fun r : Fin n => univ.filter fun y : BitString m => g y = z r) := by
          ext xs; simp [Fintype.mem_piFinset, funext_iff]
        have hfactor (xs : Fin n → BitString m) (hxs : (fun r => g (xs r)) = z) :
            ∑ j ∈ sensitiveCoords g (xs i),
              U (joinBlock xs) * W (joinBlock (update xs i (update (xs i) j (!(xs i j))))) =
            uf z * wf (update z i (!z i)) *
              ∏ r : Fin n, if r = i then
                ∑ j ∈ sensitiveCoords g (xs i),
                  a (z i) (xs i) * a (!(z i)) (update (xs i) j (!(xs i j)))
              else a (z r) (xs r) ^ 2 := by
          have hprod_split :
              ∏ r : Fin n, (if r = i then
                ∑ j ∈ sensitiveCoords g (xs i),
                  a (z i) (xs i) * a (!(z i)) (update (xs i) j (!(xs i j)))
              else a (z r) (xs r) ^ 2) =
              (∑ j ∈ sensitiveCoords g (xs i),
                a (z i) (xs i) * a (!(z i)) (update (xs i) j (!(xs i j)))) *
              ∏ r ∈ univ.erase i, a (z r) (xs r) ^ 2 := by
            rw [← mul_prod_erase univ _ (mem_univ i)]
            simp only [↓reduceIte]
            congr 1
            refine prod_congr rfl fun r hr => by simp [(mem_erase.1 hr).1]
          rw [hprod_split, mul_comm (∑ j ∈ sensitiveCoords g (xs i), _), ← mul_assoc, mul_sum]
          refine sum_congr rfl fun j hj => ?_
          have hsens_g : g (update (xs i) j (!(xs i j))) ≠ g (xs i) := mem_sensitiveCoords.1 hj
          have hgi : g (xs i) = z i := congrFun hxs i
          have hnot_g : g (update (xs i) j (!(xs i j))) = !(z i) := by
            rw [hgi] at hsens_g
            cases h1 : z i <;> cases h2 : g (update (xs i) j (!(xs i j))) <;> simp_all
          have hupd_g : (fun r => g (update xs i (update (xs i) j (!(xs i j))) r)) =
              update z i (!z i) := by
            funext r
            by_cases hr : r = i
            · subst hr; simp [hnot_g]
            · simp [update_of_ne hr, ← congrFun hxs r]
          simp only [U, W, splitBlock_joinBlock, hxs, hupd_g]
          have hprodU : ∏ r : Fin n, a (g (xs r)) (xs r) =
              a (z i) (xs i) * ∏ r ∈ univ.erase i, a (z r) (xs r) := by
            rw [← mul_prod_erase univ _ (mem_univ i), hgi]
            congr 1; exact prod_congr rfl fun r _ => by rw [congrFun hxs r]
          have hprodW : ∏ r : Fin n,
                a (g (update xs i (update (xs i) j (!(xs i j))) r))
                  (update xs i (update (xs i) j (!(xs i j))) r) =
              a (!(z i)) (update (xs i) j (!(xs i j))) * ∏ r ∈ univ.erase i, a (z r) (xs r) := by
            rw [← mul_prod_erase univ _ (mem_univ i)]
            simp only [update_self, hnot_g]
            congr 1
            refine prod_congr rfl fun r hr => by
              simp [update_of_ne (mem_erase.1 hr).1, congrFun hxs r]
          rw [hprodU, hprodW, Finset.prod_pow]
          ring
        have hsum_eq :
            ∑ xs ∈ univ.filter (fun xs : Fin n → BitString m => (fun r => g (xs r)) = z),
              ∑ j ∈ sensitiveCoords g (xs i),
                U (joinBlock xs) * W (joinBlock (update xs i (update (xs i) j (!(xs i j))))) =
            uf z * wf (update z i (!z i)) *
              ∑ xs ∈ Fintype.piFinset (fun r : Fin n =>
                  univ.filter fun y : BitString m => g y = z r),
                ∏ r : Fin n, if r = i then
                  ∑ j ∈ sensitiveCoords g (xs r),
                    a (z r) (xs r) * a (!(z r)) (update (xs r) j (!(xs r j)))
                else a (z r) (xs r) ^ 2 := by
          rw [mul_sum, ← hpi]
          refine sum_congr rfl fun xs hxs => ?_
          rw [hfactor xs (mem_filter.1 hxs).2]
          congr 1; exact prod_congr rfl fun r _ => by by_cases hr : r = i <;> simp [hr]
        rw [hsum_eq, ← Finset.prod_univ_sum (f := fun (r : Fin n) (y : BitString m) =>
          if r = i then
            ∑ j ∈ sensitiveCoords g y, a (z r) y * a (!(z r)) (update y j (!y j))
          else a (z r) y ^ 2)]
        have hprod_eval :
            ∏ r : Fin n, ∑ y ∈ univ.filter (fun y : BitString m => g y = z r),
              (if r = i then
                ∑ j ∈ sensitiveCoords g y, a (z r) y * a (!(z r)) (update y j (!y j))
              else a (z r) y ^ 2) = spectralSensitivity g := by
          rw [← mul_prod_erase univ _ (mem_univ i)]
          have hrest : ∏ r ∈ univ.erase i,
              ∑ y ∈ univ.filter (fun y : BitString m => g y = z r),
                (if r = i then
                  ∑ j ∈ sensitiveCoords g y, a (z r) y * a (!(z r)) (update y j (!y j))
                else a (z r) y ^ 2) = 1 := by
            refine prod_eq_one fun r hr => ?_
            have hne : r ≠ i := (mem_erase.1 hr).1
            simp only [hne, ↓reduceIte]
            exact ha_sq (z r)
          rw [hrest, mul_one]
          simp only [↓reduceIte]
          exact ha_edge (z i)
        rw [hprod_eval]
      simp_rw [hfib]
      rw [← sum_mul, hfatt]
    have hb := sum_sensitiveCoords_le_mul_spectralSensitivity (boolComp f g) U W
    rw [heval, hU_sq, hW_sq, Real.sqrt_one, mul_one, mul_one] at hb
    exact hb

/-- Spectral sensitivity of a recursive function: `λ(h^d) = λ(h)^d`. -/
theorem spectralSensitivity_recBool {t : ℕ} (h : BooleanFunction t) (d : ℕ) :
    spectralSensitivity (recBool h d) = spectralSensitivity h ^ d := by
  induction d with
  | zero =>
    rw [pow_zero (spectralSensitivity h)]
    apply le_antisymm
    · refine (spectralSensitivity_le_sensitivity _).trans ?_
      have hs : sensitivity (recBool h 0) ≤ 1 := by
        unfold sensitivity
        refine Finset.sup_le fun x _ => ?_
        calc sensitivityAt (recBool h 0) x
            ≤ Fintype.card (Fin (t ^ 0)) := card_le_univ _
          _ = 1 := by simp
      exact_mod_cast hs
    · refine le_spectralSensitivity_of_le_sum (v := fun _ : BitString (t ^ 0) => (1 : ℝ))
        (fun _ => zero_le_one) (fun h0 => by simpa using congrFun h0 (fun _ => false)) fun x => ?_
      let i0 : Fin (t ^ 0) := ⟨0, Nat.one_pos⟩
      have hmem : i0 ∈ sensitiveCoords (recBool h 0) x := by
        rw [mem_sensitiveCoords]
        change recBool h 0 (update x i0 (!x i0)) ≠ recBool h 0 x
        simp only [recBool_zero, i0, update_self]
        cases x ⟨0, Nat.one_pos⟩ <;> decide
      have hcard : 1 ≤ #(sensitiveCoords (recBool h 0) x) := card_pos.2 ⟨i0, hmem⟩
      simpa using (Nat.cast_le (α := ℝ)).2 hcard
  | succ d ih =>
    change spectralSensitivity (boolComp (recBool h d) h) = spectralSensitivity h ^ (d + 1)
    rw [spectralSensitivity_boolComp, ih, pow_succ]

/-! ### Part 2: Base cases, Lemma 3.3, and Lemma 3.5 -/

/-- `λ(Maj_3) = 2`. -/
theorem spectralSensitivity_maj3 : spectralSensitivity maj3 = 2 := by
  apply le_antisymm
  · refine (spectralSensitivity_le_sensitivity maj3).trans ?_
    have hs : sensitivity maj3 ≤ 2 := by
      unfold sensitivity
      refine Finset.sup_le fun x _ => ?_
      have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
      rw [hx]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
    exact_mod_cast hs
  · let v : BitString 3 → ℝ := fun x =>
      if x 0 = x 1 ∧ x 1 = x 2 then 0 else 1
    refine le_spectralSensitivity_of_le_sum (v := v)
      (fun x => by dsimp only [v]; split_ifs <;> norm_num)
      (fun h0 => by
        have := congrFun h0 ![true, false, false]
        norm_num [v] at this) fun x => ?_
    have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    rw [hx]
    have hsum_val (b0 b1 b2 : Bool) :
        ∑ i ∈ sensitiveCoords maj3 ![b0, b1, b2],
            v (update ![b0, b1, b2] i (!((![b0, b1, b2] : BitString 3) i))) =
          ((sensitiveCoords maj3 ![b0, b1, b2]).filter (fun i =>
            let y := update ![b0, b1, b2] i (!((![b0, b1, b2] : BitString 3) i))
            ¬(y 0 = y 1 ∧ y 1 = y 2))).card := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [v]; split_ifs <;> simp
    cases x 0 <;> cases x 1 <;> cases x 2
    · rw [hsum_val]; simp [v]
    · rw [hsum_val]
      have hc : #((sensitiveCoords maj3 ![false, false, true]).filter (fun i =>
          let y := update ![false, false, true] i (!((![false, false, true] : BitString 3) i))
          ¬(y 0 = y 1 ∧ y 1 = y 2))) = 2 := by decide
      rw [hc]; norm_num [v]
    · rw [hsum_val]
      have hc : #((sensitiveCoords maj3 ![false, true, false]).filter (fun i =>
          let y := update ![false, true, false] i (!((![false, true, false] : BitString 3) i))
          ¬(y 0 = y 1 ∧ y 1 = y 2))) = 2 := by decide
      rw [hc]; norm_num [v]
    · rw [hsum_val]
      have hc : #((sensitiveCoords maj3 ![false, true, true]).filter (fun i =>
          let y := update ![false, true, true] i (!((![false, true, true] : BitString 3) i))
          ¬(y 0 = y 1 ∧ y 1 = y 2))) = 2 := by decide
      rw [hc]; norm_num [v]
    · rw [hsum_val]
      have hc : #((sensitiveCoords maj3 ![true, false, false]).filter (fun i =>
          let y := update ![true, false, false] i (!((![true, false, false] : BitString 3) i))
          ¬(y 0 = y 1 ∧ y 1 = y 2))) = 2 := by decide
      rw [hc]; norm_num [v]
    · rw [hsum_val]
      have hc : #((sensitiveCoords maj3 ![true, false, true]).filter (fun i =>
          let y := update ![true, false, true] i (!((![true, false, true] : BitString 3) i))
          ¬(y 0 = y 1 ∧ y 1 = y 2))) = 2 := by decide
      rw [hc]; norm_num [v]
    · rw [hsum_val]
      have hc : #((sensitiveCoords maj3 ![true, true, false]).filter (fun i =>
          let y := update ![true, true, false] i (!((![true, true, false] : BitString 3) i))
          ¬(y 0 = y 1 ∧ y 1 = y 2))) = 2 := by decide
      rw [hc]; norm_num [v]
    · rw [hsum_val]; simp [v]

/-- `λ(AND_2) = √2`. -/
theorem spectralSensitivity_and2 : spectralSensitivity and2 = Real.sqrt 2 := by
  apply le_antisymm
  · refine spectralSensitivity_le_of_forall_sum_le (Real.sqrt_nonneg 2) fun u w hu hw hu1 hw1 => ?_
    let x00 : BitString 2 := ![false, false]
    let x01 : BitString 2 := ![false, true]
    let x10 : BitString 2 := ![true, false]
    let x11 : BitString 2 := ![true, true]
    have hsum_all (F : BitString 2 → ℝ) :
        ∑ x : BitString 2, F x = F x00 + F x01 + F x10 + F x11 := by
      have huniv : (univ : Finset (BitString 2)) = {x00, x01, x10, x11} := by
        ext x
        simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
        rw [hx]
        cases x 0 <;> cases x 1 <;> simp [x00, x01, x10, x11]
      rw [huniv]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      ring
    have hu1' := hsum_all (fun x => u x ^ 2) ▸ hu1
    have hw1' := hsum_all (fun x => w x ^ 2) ▸ hw1
    have hB : ∑ x : BitString 2, ∑ i ∈ sensitiveCoords and2 x, u x * w (update x i (!x i)) =
        u x01 * w x11 + u x10 * w x11 + u x11 * (w x01 + w x10) := by
      rw [hsum_all]
      have h00 : sensitiveCoords and2 x00 = ∅ := by decide
      have h01 : sensitiveCoords and2 x01 = {0} := by decide
      have h10 : sensitiveCoords and2 x10 = {1} := by decide
      have h11 : sensitiveCoords and2 x11 = {0, 1} := by decide
      have u01 : update x01 0 (!x01 0) = x11 := by decide
      have u10 : update x10 1 (!x10 1) = x11 := by decide
      have u11_0 : update x11 0 (!x11 0) = x01 := by decide
      have u11_1 : update x11 1 (!x11 1) = x10 := by decide
      rw [h00, h01, h10, h11, sum_empty, sum_singleton, sum_singleton,
        sum_pair (by decide : (0 : Fin 2) ≠ 1), u01, u10, u11_0, u11_1]
      ring
    rw [hB]
    have h1 : (u x01 + u x10) * w x11 ≤
        Real.sqrt 2 * Real.sqrt (u x01 ^ 2 + u x10 ^ 2) * w x11 := by
      have hsq : u x01 + u x10 ≤ Real.sqrt 2 * Real.sqrt (u x01 ^ 2 + u x10 ^ 2) := by
        have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt (u x01 ^ 2 + u x10 ^ 2) := by positivity
        have h2 : (u x01 + u x10) ^ 2 ≤
            (Real.sqrt 2 * Real.sqrt (u x01 ^ 2 + u x10 ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg (u x01 - u x10)]
        nlinarith [hu x01, hu x10]
      exact mul_le_mul_of_nonneg_right hsq (hw x11)
    have h2 : u x11 * (w x01 + w x10) ≤
        Real.sqrt 2 * u x11 * Real.sqrt (w x01 ^ 2 + w x10 ^ 2) := by
      have hsq : w x01 + w x10 ≤ Real.sqrt 2 * Real.sqrt (w x01 ^ 2 + w x10 ^ 2) := by
        have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt (w x01 ^ 2 + w x10 ^ 2) := by positivity
        have h2' : (w x01 + w x10) ^ 2 ≤
            (Real.sqrt 2 * Real.sqrt (w x01 ^ 2 + w x10 ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg (w x01 - w x10)]
        nlinarith [hw x01, hw x10]
      have hmul := mul_le_mul_of_nonneg_left hsq (hu x11)
      linarith
    have hA : Real.sqrt (u x01 ^ 2 + u x10 ^ 2) ^ 2 + u x11 ^ 2 ≤ 1 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (u x00)]
    have hB' : w x11 ^ 2 + Real.sqrt (w x01 ^ 2 + w x10 ^ 2) ^ 2 ≤ 1 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (w x00)]
    have hcs : Real.sqrt (u x01 ^ 2 + u x10 ^ 2) * w x11 +
        u x11 * Real.sqrt (w x01 ^ 2 + w x10 ^ 2) ≤ 1 := by
      nlinarith [sq_nonneg (Real.sqrt (u x01 ^ 2 + u x10 ^ 2) - w x11),
        sq_nonneg (u x11 - Real.sqrt (w x01 ^ 2 + w x10 ^ 2))]
    nlinarith [Real.sqrt_nonneg 2]
  · let v : BitString 2 → ℝ := fun x =>
      if x 0 && x 1 then Real.sqrt 2 else if x 0 || x 1 then 1 else 0
    refine le_spectralSensitivity_of_le_sum (v := v)
      (fun x => by dsimp only [v]; split_ifs <;> positivity)
      (fun h0 => by
        have := congrFun h0 ![true, false]
        norm_num [v] at this) fun x => ?_
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [hx]
    have h00 : sensitiveCoords and2 ![false, false] = ∅ := by decide
    have h01 : sensitiveCoords and2 ![false, true] = {0} := by decide
    have h10 : sensitiveCoords and2 ![true, false] = {1} := by decide
    have h11 : sensitiveCoords and2 ![true, true] = {0, 1} := by decide
    cases x 0 <;> cases x 1
    · rw [h00]; simp [v]
    · rw [h01, sum_singleton]
      have hupd' :
          update ![false, true] 0 (!((![false, true] : BitString 2) 0)) = ![true, true] := by
        decide
      rw [hupd']; simp [v]
    · rw [h10, sum_singleton]
      have hupd' :
          update ![true, false] 1 (!((![true, false] : BitString 2) 1)) = ![true, true] := by
        decide
      rw [hupd']; simp [v]
    · rw [h11, sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      have u0 :
          update ![true, true] 0 (!((![true, true] : BitString 2) 0)) = ![false, true] := by
        decide
      have u1 :
          update ![true, true] 1 (!((![true, true] : BitString 2) 1)) = ![true, false] := by
        decide
      rw [u0, u1]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.and_self, ↓reduceIte,
        Bool.false_and, Bool.false_or, Bool.and_false, Bool.true_or, Bool.false_eq_true]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `λ(OR_2) = √2`. -/
theorem spectralSensitivity_or2 : spectralSensitivity or2 = Real.sqrt 2 := by
  have hflip : ∀ x : BitString 2, or2 x = !and2 (fun i => !x i) := fun x => by
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [hx]; cases x 0 <;> cases x 1 <;> decide
  have heq : spectralSensitivity or2 =
      spectralSensitivity (fun x : BitString 2 => and2 (fun i => !x i)) := by
    rw [← spectralSensitivity_not (fun x : BitString 2 => and2 (fun i => !x i))]
    congr 1; funext x; exact hflip x
  rw [heq]
  -- Input negation is an involution on `BitString 2` preserving `sensitiveCoords`.
  have hinv (f : BooleanFunction 2) :
      spectralSensitivity (fun x : BitString 2 => f (fun i => !x i)) = spectralSensitivity f := by
    let neg : BitString 2 ≃ BitString 2 :=
      { toFun := fun x i => !x i, invFun := fun x i => !x i
        left_inv := fun x => by funext i; simp
        right_inv := fun x => by funext i; simp }
    have hle : ∀ h : BooleanFunction 2,
        spectralSensitivity (fun x => h (neg x)) ≤ spectralSensitivity h := fun h => by
      refine spectralSensitivity_le_of_forall_sum_le (spectralSensitivity_nonneg h)
        fun u w _ _ hu1 hw1 => ?_
      have hrew : ∑ x : BitString 2, ∑ i ∈ sensitiveCoords (fun y => h (neg y)) x,
            u x * w (update x i (!x i)) =
          ∑ y : BitString 2, ∑ i ∈ sensitiveCoords h y,
            u (neg y) * w (neg (update y i (!y i))) := by
        refine Fintype.sum_equiv neg _ _ fun x => ?_
        have hupd (i : Fin 2) : neg (update x i (!x i)) = update (neg x) i (!(neg x i)) := by
          funext j; by_cases hj : j = i <;> simp [neg, hj, update_of_ne]
        have hsens : sensitiveCoords (fun y => h (neg y)) x = sensitiveCoords h (neg x) := by
          ext i; simp [sensitiveCoords, IsSensitiveCoord, hupd]
        rw [hsens]
        refine sum_congr rfl fun i _ => ?_
        have h1 : neg (neg x) = x := by funext j; simp [neg]
        have h2 : neg (update (neg x) i (!(neg x i))) = update x i (!x i) := by
          rw [← hupd]; funext j; simp [neg]
        rw [h1, h2]
      rw [hrew]
      have h1 : ∑ y : BitString 2, u (neg y) ^ 2 = 1 := by
        rw [Fintype.sum_equiv neg _ (fun x => u x ^ 2) (fun _ => rfl), hu1]
      have h2 : ∑ y : BitString 2, w (neg y) ^ 2 = 1 := by
        rw [Fintype.sum_equiv neg _ (fun x => w x ^ 2) (fun _ => rfl), hw1]
      have hb := sum_sensitiveCoords_le_mul_spectralSensitivity h (fun y => u (neg y))
        (fun y => w (neg y))
      rwa [h1, h2, Real.sqrt_one, mul_one, mul_one] at hb
    apply le_antisymm (hle f)
    have h2 := hle (fun x => f (neg x))
    have hff : (fun x => f (neg (neg x))) = f := by funext x; simp [neg]
    rwa [hff] at h2
  rw [hinv, spectralSensitivity_and2]

/-- `λ(AND_2 ∘ OR_2) = 2`. -/
theorem spectralSensitivity_andOr2 : spectralSensitivity andOr2 = 2 := by
  change spectralSensitivity (boolComp and2 or2) = 2
  rw [spectralSensitivity_boolComp, spectralSensitivity_and2, spectralSensitivity_or2,
    Real.mul_self_sqrt (by norm_num)]

/-- Lemma 3.3 (`lem: lambda recMaj`): `λ(Maj_3^d) = 2^d` for every depth `d`. -/
theorem lemma_3_3_lambda_recMaj (d : ℕ) :
    spectralSensitivity (recBool maj3 d) = (2 : ℝ) ^ d := by
  rw [spectralSensitivity_recBool, spectralSensitivity_maj3]

/-- Lemma 3.5 (`lem:lambdaofand-or`): `λ((AND_2 ∘ OR_2)^d) = 2^d` for every depth `d`. -/
theorem lemma_3_5_lambda_andOr (d : ℕ) :
    spectralSensitivity (recBool andOr2 d) = (2 : ℝ) ^ d := by
  rw [spectralSensitivity_recBool, spectralSensitivity_andOr2]


/-! ### Part 5: Quantum query lower bounds, Nisan–Szegedy bounds, and conditional lower bounds -/

/-- Corollary 3.4 quantum query lower bound (true ABKRT21 theorem via
`Cslib.Quantum.spectralSensitivity_le_thirty_six_mul`): any `T`-query quantum algorithm computing
`Maj_3^d` to error `1/3` requires `2^d ≤ 36 * T`. -/
theorem corollary_3_4_recMaj_quantum_lb {W : Type*} [Fintype W] (d : ℕ)
    (U : ℕ → Cslib.Quantum.State (3 ^ d) W →ₗᵢ[ℂ] Cslib.Quantum.State (3 ^ d) W)
    {ψ₀ : Cslib.Quantum.State (3 ^ d) W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (Fin (3 ^ d) × Bool × W))
    (h : ∀ x, |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S -
      bitVal ℝ (recBool maj3 d x)| ≤ 1 / 3) :
    (2 : ℝ) ^ d ≤ 36 * (T : ℝ) := by
  rw [← lemma_3_3_lambda_recMaj d]
  exact Cslib.Quantum.spectralSensitivity_le_thirty_six_mul U hψ₀ T S h

/-- Corollary 3.6 quantum query lower bound (true ABKRT21 theorem via
`Cslib.Quantum.spectralSensitivity_le_thirty_six_mul`): any `T`-query quantum algorithm computing
`(AND_2 ∘ OR_2)^d` to error `1/3` requires `2^d ≤ 36 * T`. -/
theorem corollary_3_6_andOr_quantum_lb {W : Type*} [Fintype W] (d : ℕ)
    (U : ℕ → Cslib.Quantum.State (4 ^ d) W →ₗᵢ[ℂ] Cslib.Quantum.State (4 ^ d) W)
    {ψ₀ : Cslib.Quantum.State (4 ^ d) W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (Fin (4 ^ d) × Bool × W))
    (h : ∀ x, |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S -
      bitVal ℝ (recBool andOr2 d x)| ≤ 1 / 3) :
    (2 : ℝ) ^ d ≤ 36 * (T : ℝ) := by
  rw [← lemma_3_5_lambda_andOr d]
  exact Cslib.Quantum.spectralSensitivity_le_thirty_six_mul U hψ₀ T S h

/-- Unconditional lower bound for Corollary 3.6 (`lem: approximate degree of and-or formula`):
`2^d ≤ adeg_{1/3}((AND_2 ∘ OR_2)^d)` for every depth `d`, proved directly by inductive
composition of a zero-error dual witness without assuming Theorem 3.2. -/
theorem corollary_3_6_andOr_adeg_lb (d : ℕ) :
    2 ^ d ≤ approxDegree (1 / 3) (recBool andOr2 d) :=
  recBool_andOr2_approxDegree_ge d (by norm_num)

/-- Unconditional exact-degree upper bound `deg(Maj_3^d) ≤ 4^d` via Huang's spectral theorem
(`deg(f) ≤ λ(f)^2`). -/
theorem recMaj_degree_le_four_pow (d : ℕ) :
    degree (recBool maj3 d) ≤ 4 ^ d := by
  have h := degree_le_spectralSensitivity_sq (recBool maj3 d)
  rw [lemma_3_3_lambda_recMaj d] at h
  have h4 : ((2 : ℝ) ^ d) ^ 2 = ((4 ^ d : ℕ) : ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4] at h
  exact_mod_cast h

/-- Unconditional exact-degree upper bound `deg((AND_2 ∘ OR_2)^d) ≤ 4^d` via Huang's theorem. -/
theorem andOr_degree_le_four_pow (d : ℕ) :
    degree (recBool andOr2 d) ≤ 4 ^ d := by
  have h := degree_le_spectralSensitivity_sq (recBool andOr2 d)
  rw [lemma_3_5_lambda_andOr d] at h
  have h4 : ((2 : ℝ) ^ d) ^ 2 = ((4 ^ d : ℕ) : ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4] at h
  exact_mod_cast h

/-- Open conjecture misattributed in Theorem 3.2 of `arXiv:2407.08385` (L722) to
[Aaronson–Ben-David–Kothari–Rao–Tal 2021]: spectral sensitivity is linearly bounded by
`1/3`-approximate degree (`λ(f) = O(adeg(f))`). Note that ABKRT21 proved `λ(f) = O(Q(f))`
(`Cslib.Quantum.spectralSensitivity_le_thirty_six_mul`); `λ(f) = O(adeg(f))` remains open since
combining it with `deg(f) ≤ λ(f)^2` would imply `deg(f) = O(adeg(f)^2)`. -/
@[expose] def SpectralSensitivityLinearInApproxDegree : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (f : BooleanFunction n),
    spectralSensitivity f ≤ C * (approxDegree (1 / 3) f : ℝ)

/-- Conditional lower bound for Corollary 3.4 under `SpectralSensitivityLinearInApproxDegree`:
`2^d ≤ C * adeg_{1/3}(Maj_3^d)`. -/
theorem corollary_3_4_recMaj_adeg_lb_of_linear
    (hconj : SpectralSensitivityLinearInApproxDegree) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, (2 : ℝ) ^ d ≤ C * (approxDegree (1 / 3) (recBool maj3 d) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hconj
  exact ⟨C, hC, fun d => by rw [← lemma_3_3_lambda_recMaj d]; exact hbound (recBool maj3 d)⟩

/-- Conditional lower bound for Corollary 3.6 under `SpectralSensitivityLinearInApproxDegree`:
`2^d ≤ C * adeg_{1/3}((AND_2 ∘ OR_2)^d)`. -/
theorem corollary_3_6_andOr_adeg_lb_of_linear
    (hconj : SpectralSensitivityLinearInApproxDegree) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, (2 : ℝ) ^ d ≤ C * (approxDegree (1 / 3) (recBool andOr2 d) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hconj
  exact ⟨C, hC, fun d => by rw [← lemma_3_5_lambda_andOr d]; exact hbound (recBool andOr2 d)⟩

end Papers.arxiv_2407_08385
