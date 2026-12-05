module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyang Xun, David Zuckerman, "Near-Optimal
   Averaging Samplers and Matrix Samplers", arXiv:2411.10870, https://arxiv.org/abs/2411.10870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10870.Composition
public import Papers.arxiv_2411_10870.ScalarConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construction of Near-Optimal Averaging Samplers

This module proves the main averaging-sampler results of `arXiv:2411.10870` (Sections 1.1, 2.1,
and 3):

- `optimal_existing_sampler` (`thm:optimal_existing_sampler`): `(δ, ε)` averaging sampler on
  `BitString m` with `2 ^ d = O((1 / ε²) * log₂(2 / δ))` samples and `n ≤ m + log₂(1 / δ)` random
  bits (proved unconditionally under standard Lean axioms via Hoeffding's inequality and the
  probabilistic method).
- `one_step_reduction` (`lem:one_step_reduction`): domain-reduction lemma composing
  `optimal_existing_sampler` with any base (strong) averaging sampler on
  `BitString d`, `d ≤ C * (log₂(1 / ε) + log₂ log₂(1 / δ))`.
- `general_sampler` (`thm:general_sampler`): strong `(δ, ε)` averaging sampler parameterized by
  `2 ≤ s ≤ 1 / δ` using `m + O(((log(1/ε) + log log(1/δ)) / log s) * log(1/δ)) + (3 + α) log(1/δ)`
  random bits and `O((s / ε²) * log(1/δ))` samples.
- `domain_sampler` (`cor:domain_sampler`, Main Theorem 1): strong `(δ, ε)` averaging sampler using
  `m + O(log(1/δ))` random bits and `O(((1/ε²) * log(1/δ))^(1 + α))` samples.
- `optimal_sample_sampler` (`lem:optimal_sample_sampler`, Main Theorem 2): strong `(δ, ε)`
  averaging sampler using `m + O(log(1/δ) * (log(1/ε) + log log(1/δ)))` random bits and
  `O((1/ε²) * log(1/δ))` samples.
-/

public section

namespace Papers.arxiv_2411_10870

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators

/-! ### Elementary Scalar Hoeffding Inequality on `[0, 1]` -/

/-- Scalar Hoeffding MGF lemma: for `μ ∈ [0, 1]` and `t ∈ ℝ`,
`(1 - μ) * exp (-t * μ) + μ * exp (t * (1 - μ)) ≤ exp (t ^ 2 / 8)`. -/
private lemma hoeffding_mgf_scalar {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (t : ℝ) :
    (1 - μ) * Real.exp (-(t * μ)) + μ * Real.exp (t * (1 - μ)) ≤ Real.exp (t ^ 2 / 8) := by
  rcases eq_or_lt_of_le hμ0 with rfl | hμ_pos
  · simp [Real.one_le_exp (by positivity : (0 : ℝ) ≤ t ^ 2 / 8)]
  rcases eq_or_lt_of_le hμ1 with rfl | hμ_lt1
  · simp [Real.one_le_exp (by positivity : (0 : ℝ) ≤ t ^ 2 / 8)]
  -- Let `φ(s) = log ((1 - μ) + μ * exp s) - μ * s`. Show `φ(0) = φ'(0) = 0` and `φ''(s) ≤ 1 / 4`,
  -- so `φ(t) ≤ t ^ 2 / 8`!
  let denom : ℝ → ℝ := fun s => (1 - μ) + μ * Real.exp s
  have hden_pos (s : ℝ) : 0 < denom s := by dsimp only [denom]; positivity
  let φ : ℝ → ℝ := fun s => Real.log (denom s) - μ * s
  let φ' : ℝ → ℝ := fun s => μ * Real.exp s / denom s - μ
  have hφ_deriv (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have hd : HasDerivAt denom (μ * Real.exp s) s :=
      ((Real.hasDerivAt_exp s).const_mul μ).const_add (1 - μ)
    have hlog := hd.log (hden_pos s).ne'
    have hlin : HasDerivAt (fun x : ℝ => μ * x) μ s := by
      simpa using (hasDerivAt_id s).const_mul μ
    exact hlog.sub hlin
  have hφ'_deriv (s : ℝ) :
      HasDerivAt φ' ((1 - μ) * μ * Real.exp s / denom s ^ 2) s := by
    have hnum : HasDerivAt (fun x : ℝ => μ * Real.exp x) (μ * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul μ
    have hden : HasDerivAt denom (μ * Real.exp s) s :=
      ((Real.hasDerivAt_exp s).const_mul μ).const_add (1 - μ)
    have hdiv := hnum.div hden (hden_pos s).ne'
    have hsub := hdiv.sub_const μ
    convert hsub using 1
    dsimp only [denom]
    field_simp [(hden_pos s).ne']
    ring
  have hφ''_le (s : ℝ) : (1 - μ) * μ * Real.exp s / denom s ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos (hden_pos s))]
    dsimp only [denom]
    nlinarith [sq_nonneg ((1 - μ) - μ * Real.exp s)]
  -- Compare `ψ(s) := s ^ 2 / 8 - φ(s)`: `ψ(0) = 0`, `ψ'(0) = 0`, `ψ''(s) ≥ 0`, hence `ψ(t) ≥ 0`!
  let ψ : ℝ → ℝ := fun s => s ^ 2 / 8 - φ s
  let ψ' : ℝ → ℝ := fun s => s / 4 - φ' s
  have hψ_deriv (s : ℝ) : HasDerivAt ψ (ψ' s) s := by
    have hq : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (s / 4) s := by
      have := (hasDerivAt_pow 2 s).div_const (8 : ℝ)
      convert this using 1; ring
    exact hq.sub (hφ_deriv s)
  have hψ'_deriv (s : ℝ) :
      HasDerivAt ψ' (1 / 4 - (1 - μ) * μ * Real.exp s / denom s ^ 2) s := by
    have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) s := by
      simpa using (hasDerivAt_id s).div_const (4 : ℝ)
    exact h1.sub (hφ'_deriv s)
  have hψ'_mono : Monotone ψ' := by
    refine monotone_of_deriv_nonneg (fun s => (hψ'_deriv s).differentiableAt) fun s => ?_
    rw [(hψ'_deriv s).deriv]
    linarith [hφ''_le s]
  have hψ0 : ψ 0 = 0 := by simp [ψ, φ, denom]
  have hψ'0 : ψ' 0 = 0 := by simp [ψ', φ', denom]
  have hψ_nonneg : 0 ≤ ψ t := by
    rcases le_total 0 t with ht | ht
    · have hmono : MonotoneOn ψ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hψ_deriv s).deriv]
            have : ψ' 0 ≤ ψ' s := hψ'_mono (le_of_lt (by simpa using hs))
            linarith)
      rw [← hψ0]; exact hmono (Set.mem_Ici.mpr le_rfl) ht ht
    · have hanti : AntitoneOn ψ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hψ_deriv s).deriv]
            have : ψ' s ≤ ψ' 0 := hψ'_mono (le_of_lt (by simpa using hs))
            linarith)
      rw [← hψ0]; exact hanti ht (Set.mem_Iic.mpr le_rfl) ht
  have hφ_le : φ t ≤ t ^ 2 / 8 := by dsimp only [ψ] at hψ_nonneg; linarith
  have hexp := Real.exp_le_exp.mpr hφ_le
  rw [show φ t = Real.log (denom t) - t * μ by dsimp only [φ]; ring, Real.exp_sub,
    Real.exp_log (hden_pos t)] at hexp
  refine le_trans ?_ hexp
  rw [le_div_iff₀ (Real.exp_pos _), add_mul, mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add, show t * (1 - μ) + t * μ = t by ring]

/-- Hoeffding's inequality for `D` i.i.d. uniform draws on `BitString m` applied to
`g : BitString m → [0, 1]`. -/
private lemma hoeffding_uniform_bitString {m D : ℕ} (hD : 1 ≤ D)
    (g : BitString m → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ((PMF.uniformOfFintype (Fin D → BitString m)).toOuterMeasure
        {z | ε < |avgReal (fun i => g (z i)) - expectUniform g|}).toReal ≤
      2 * Real.exp (-(2 * (D : ℝ) * ε ^ 2)) := by
  classical
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hmgf (h : BitString m → ℝ) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (t : ℝ) :
      (∑ x : BitString m, Real.exp (t * (h x - expectUniform h))) / (2 : ℝ) ^ m ≤
        Real.exp (t ^ 2 / 8) := by
    set μ := expectUniform h
    have hμ : 0 ≤ μ ∧ μ ≤ 1 := expectUniform_mem_unit hh
    have hconv (x : BitString m) :
        Real.exp (t * (h x - μ)) ≤
          (1 - h x) * Real.exp (-(t * μ)) + h x * Real.exp (t * (1 - μ)) := by
      have hc := convexOn_exp.2 (Set.mem_univ (-(t * μ))) (Set.mem_univ (t * (1 - μ)))
        (show 0 ≤ 1 - h x by linarith [(hh x).2]) (hh x).1 (by ring)
      simp only [smul_eq_mul] at hc
      have harg : (1 - h x) * -(t * μ) + h x * (t * (1 - μ)) = t * (h x - μ) := by ring
      rwa [harg] at hc
    calc (∑ x : BitString m, Real.exp (t * (h x - μ))) / (2 : ℝ) ^ m
        ≤ (∑ x : BitString m,
            ((1 - h x) * Real.exp (-(t * μ)) + h x * Real.exp (t * (1 - μ)))) / (2 : ℝ) ^ m := by
          gcongr with x; exact hconv x
      _ = (1 - μ) * Real.exp (-(t * μ)) + μ * Real.exp (t * (1 - μ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, add_div,
            mul_div_right_comm, mul_div_right_comm]
          have h1 : (∑ x : BitString m, (1 - h x)) / (2 : ℝ) ^ m = 1 - μ := by
            rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ,
              BitString.card, nsmul_eq_mul, mul_one]
            push_cast
            rw [div_self (by positivity)]
            rfl
          rw [h1]; rfl
      _ ≤ Real.exp (t ^ 2 / 8) := hoeffding_mgf_scalar hμ.1 hμ.2 t
  have hone_side (h : BitString m → ℝ) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
      ((PMF.uniformOfFintype (Fin D → BitString m)).toOuterMeasure
          {z | ε < avgReal (fun i => h (z i)) - expectUniform h}).toReal ≤
        Real.exp (-(2 * (D : ℝ) * ε ^ 2)) := by
    rw [toOuterMeasure_uniformOfFintype_toReal]
    have hcard : (Fintype.card (Fin D → BitString m) : ℝ) = ((2 : ℝ) ^ m) ^ D := by
      rw [Fintype.card_fun, Fintype.card_fin, BitString.card]; push_cast; rfl
    rw [hcard]
    set t : ℝ := 4 * ε
    have ht_nn : 0 ≤ t := by positivity
    have hprod_mgf :
        (∑ z : Fin D → BitString m, Real.exp (t * ∑ i : Fin D, (h (z i) - expectUniform h))) /
            ((2 : ℝ) ^ m) ^ D ≤
          Real.exp ((D : ℝ) * t ^ 2 / 8) := by
      have hexp (z : Fin D → BitString m) :
          Real.exp (t * ∑ i : Fin D, (h (z i) - expectUniform h)) =
            ∏ i : Fin D, Real.exp (t * (h (z i) - expectUniform h)) := by
        rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [hexp]
      rw [← Fintype.prod_sum (fun (_ : Fin D) (x : BitString m) =>
          Real.exp (t * (h x - expectUniform h))),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]
      calc ((∑ x : BitString m, Real.exp (t * (h x - expectUniform h))) / (2 : ℝ) ^ m) ^ D
          ≤ (Real.exp (t ^ 2 / 8)) ^ D :=
            pow_le_pow_left₀ (by positivity) (hmgf h hh t) D
        _ = Real.exp ((D : ℝ) * t ^ 2 / 8) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hmarkov :
        (#(univ.filter fun z : Fin D → BitString m =>
            ε < avgReal (fun i => h (z i)) - expectUniform h) : ℝ) *
          Real.exp (t * (D : ℝ) * ε) ≤
        ∑ z : Fin D → BitString m, Real.exp (t * ∑ i : Fin D, (h (z i) - expectUniform h)) := by
      calc (#(univ.filter fun z : Fin D → BitString m =>
              ε < avgReal (fun i => h (z i)) - expectUniform h) : ℝ) *
            Real.exp (t * (D : ℝ) * ε)
          = ∑ _z ∈ univ.filter (fun z : Fin D → BitString m =>
              ε < avgReal (fun i => h (z i)) - expectUniform h),
              Real.exp (t * (D : ℝ) * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ univ.filter (fun z : Fin D → BitString m =>
              ε < avgReal (fun i => h (z i)) - expectUniform h),
              Real.exp (t * ∑ i : Fin D, (h (z i) - expectUniform h)) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hlt : ε < avgReal (fun i => h (z i)) - expectUniform h := (mem_filter.mp hz).2
            have hsum_gt : (D : ℝ) * ε < ∑ i : Fin D, (h (z i) - expectUniform h) := by
              rw [avgReal_eq_sum_div] at hlt
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              have := (lt_div_iff₀ hDpos).mp (by linarith : ε +
                expectUniform h < (∑ i : Fin D, h (z i)) / (D : ℝ))
              linarith
            exact Real.exp_le_exp.mpr (by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_gt.le ht_nn)
        _ ≤ ∑ z : Fin D → BitString m, Real.exp (t * ∑ i : Fin D, (h (z i) - expectUniform h)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun _ _ _ => (Real.exp_pos _).le
    have hdiv :
        (#(univ.filter fun z : Fin D → BitString m =>
            ε < avgReal (fun i => h (z i)) - expectUniform h) : ℝ) / ((2 : ℝ) ^ m) ^ D ≤
        Real.exp ((D : ℝ) * t ^ 2 / 8) / Real.exp (t * (D : ℝ) * ε) := by
      rw [le_div_iff₀ (Real.exp_pos _), div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right hmarkov (by positivity)).trans hprod_mgf
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]; congr 1; dsimp only [t]; ring
  have hsub :
      {z : Fin D → BitString m | ε < |avgReal (fun i => g (z i)) - expectUniform g|} ⊆
        {z | ε < avgReal (fun i => g (z i)) - expectUniform g} ∪
          {z | ε < avgReal (fun i => (1 - g (z i))) - expectUniform (fun x => 1 - g x)} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
    rcases lt_abs.mp hz with hpos | hneg
    · exact Or.inl hpos
    · right
      have h1 : avgReal (fun i => 1 - g (z i)) = 1 - avgReal (fun i => g (z i)) := by
        rw [avgReal_sub, avgReal_const (by omega)]
      have h2 : expectUniform (fun x => 1 - g x) = 1 - expectUniform g := by
        have : (fun x => 1 - g x) = fun x => 1 + (-1) * g x := by ext x; ring
        rw [this, expectUniform_add, expectUniform_const, expectUniform_const_mul]; ring
      linarith
  have h1 := hone_side g hg
  have h2 := hone_side (fun x => 1 - g x)
    (fun x => ⟨by linarith [(hg x).2], by linarith [(hg x).1]⟩)
  rw [toOuterMeasure_uniformOfFintype_toReal] at h1 h2 ⊢
  have hcard_le :
      (#(univ.filter fun z : Fin D → BitString m =>
          z ∈ {z | ε < |avgReal (fun i => g (z i)) - expectUniform g|}) : ℝ) ≤
        (#(univ.filter fun z : Fin D → BitString m =>
            z ∈ {z | ε < avgReal (fun i => g (z i)) - expectUniform g}) : ℝ) +
        (#(univ.filter fun z : Fin D → BitString m =>
            z ∈ {z | ε < avgReal (fun i => 1 - g (z i)) -
              expectUniform (fun x => 1 - g x)}) : ℝ) := by
    have hfilt :
        (univ.filter fun z : Fin D → BitString m =>
            z ∈ {z | ε < |avgReal (fun i => g (z i)) - expectUniform g|}) ⊆
          (univ.filter fun z : Fin D → BitString m =>
              z ∈ {z | ε < avgReal (fun i => g (z i)) - expectUniform g}) ∪
          (univ.filter fun z : Fin D → BitString m =>
              z ∈ {z | ε < avgReal (fun i => 1 - g (z i)) -
                expectUniform (fun x => 1 - g x)}) := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and, mem_union] at hz ⊢
      exact hsub hz
    exact_mod_cast (Finset.card_le_card hfilt).trans (Finset.card_union_le _ _)
  have hdiv := div_le_div_of_nonneg_right hcard_le
    (Nat.cast_nonneg (Fintype.card (Fin D → BitString m)))
  rw [add_div] at hdiv
  linarith

/-- Binomial tail bound for `N` i.i.d. Bernoulli events of probability `p`:
the fraction of tuples `S : α → β` with at least `k` bad coordinates is at most
`(N.choose k : ℝ) * p ^ k`, hence `≤ (e * N * p / k) ^ k` for `1 ≤ k`. -/
private lemma i_i_d_bad_count_prob_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [Nonempty β] (bad : β → Prop) [DecidablePred bad] {p : ℝ}
    (hp : (#(univ.filter bad) : ℝ) / (Fintype.card β : ℝ) ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    (#(univ.filter fun S : α → β => k ≤ #(univ.filter fun x : α => bad (S x))) : ℝ) /
        ((Fintype.card β : ℝ) ^ Fintype.card α) ≤
      (Real.exp 1 * (Fintype.card α : ℝ) * p / (k : ℝ)) ^ k := by
  classical
  set N := Fintype.card α
  set M := Fintype.card β
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Fintype.card_pos (α := β)
  have hp_nn : 0 ≤ p := le_trans (by positivity) hp
  have hsub :
      (univ.filter fun S : α → β => k ≤ #(univ.filter fun x : α => bad (S x))) ⊆
        (univ.powersetCard k).biUnion fun A =>
          univ.filter fun S : α → β => ∀ x ∈ A, bad (S x) := by
    intro S hS
    have hle : k ≤ #(univ.filter fun x : α => bad (S x)) := (mem_filter.mp hS).2
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hle
    refine mem_biUnion.mpr ⟨A, mem_powersetCard.mpr ⟨subset_univ _, hAcard⟩, ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    intro x hx
    exact (mem_filter.mp (hAsub hx)).2
  have hA_card (A : Finset α) (hA : #A = k) :
      (#(univ.filter fun S : α → β => ∀ x ∈ A, bad (S x)) : ℝ) / (M : ℝ) ^ N ≤ p ^ k := by
    let B : Finset β := univ.filter bad
    have hcard_eq :
        #(univ.filter fun S : α → β => ∀ x ∈ A, bad (S x)) = #B ^ k * M ^ (N - k) := by
      let e : (α → β) ≃ ({x : α // x ∈ A} → β) × ({x : α // x ∉ A} → β) :=
        { toFun := fun S => (fun x => S x.val, fun x => S x.val)
          invFun := fun q x => if hx : x ∈ A then q.1 ⟨x, hx⟩ else q.2 ⟨x, hx⟩
          left_inv := fun S => by funext x; by_cases hx : x ∈ A <;> simp [hx]
          right_inv := fun ⟨q₁, q₂⟩ => by
            ext ⟨x, hx⟩
            · simp [hx]
            · simp [hx] }
      have hbij :
          #(univ.filter fun S : α → β => ∀ x ∈ A, bad (S x)) =
            #(univ.filter fun q : ({x : α // x ∈ A} → β) × ({x : α // x ∉ A} → β) =>
              ∀ x : {x : α // x ∈ A}, q.1 x ∈ B) := by
        refine Finset.card_bij (fun S _ => e S) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro S hS
          simp only [mem_filter, mem_univ, true_and, e, B] at hS ⊢
          intro ⟨x, hx⟩; exact hS x hx
        · intro q hq
          refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
          simp only [mem_filter, mem_univ, true_and, e, B] at hq ⊢
          intro x hx; simpa [hx] using hq ⟨x, hx⟩
      rw [hbij]
      have hprod :
          (univ.filter fun q : ({x : α // x ∈ A} → β) × ({x : α // x ∉ A} → β) =>
              ∀ x : {x : α // x ∈ A}, q.1 x ∈ B) =
            (univ.filter fun q₁ : {x : α // x ∈ A} → β =>
              ∀ x : {x : α // x ∈ A}, q₁ x ∈ B) ×ˢ (univ : Finset ({x : α // x ∉ A} → β)) := by
        ext ⟨q₁, q₂⟩; simp
      have hcard_not : Fintype.card {x : α // x ∉ A} = N - k := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hA]
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, hcard_not]
      congr 1
      have hpi : #(univ.filter fun q₁ : {x : α // x ∈ A} → β =>
          ∀ x : {x : α // x ∈ A}, q₁ x ∈ B) = #B ^ k := by
        have h1 : (univ.filter fun q₁ : {x : α // x ∈ A} → β =>
              ∀ x : {x : α // x ∈ A}, q₁ x ∈ B) =
            Fintype.piFinset fun _ : {x : α // x ∈ A} => B := by
          ext q₁; simp [Fintype.mem_piFinset]
        rw [h1, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hA]
      exact hpi
    have hk_le_N : k ≤ N := by rw [← hA]; exact Finset.card_le_univ A
    rw [hcard_eq]
    push_cast
    have hpow : (M : ℝ) ^ N = (M : ℝ) ^ k * (M : ℝ) ^ (N - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le_N]
    rw [hpow, mul_div_mul_right _ _ (by positivity), ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hp k
  have hchoose_le : (N.choose k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
    have h1 : (N.choose k : ℝ) * (k.factorial : ℝ) ≤ (N : ℝ) ^ k := by
      have hdesc := Nat.descFactorial_le_pow N k
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at hdesc
      exact_mod_cast hdesc
    have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
      have hterm := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
      have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ => (k : ℝ) ^ i / (i.factorial : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact hsingle.trans hterm
    have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h3 : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) :=
      (le_div_iff₀ hkfac_pos).mpr h1
    have h4 : (N : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) * ((N : ℝ) / (k : ℝ)) ^ k := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      calc (N : ℝ) ^ k / (k.factorial : ℝ) * (k : ℝ) ^ k
          = (N : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by ring
        _ ≤ (N : ℝ) ^ k * Real.exp (k : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp (k : ℝ) * (N : ℝ) ^ k := by ring
    refine (h3.trans h4).trans_eq ?_
    rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one],
      ← mul_pow, mul_div_assoc']
  calc (#(univ.filter fun S : α → β => k ≤ #(univ.filter fun x : α => bad (S x))) : ℝ) / (M : ℝ) ^ N
      ≤ (#((univ.powersetCard k).biUnion fun A =>
          univ.filter fun S : α → β => ∀ x ∈ A, bad (S x)) : ℝ) / (M : ℝ) ^ N :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    _ ≤ (∑ A ∈ univ.powersetCard k,
          (#(univ.filter fun S : α → β => ∀ x ∈ A, bad (S x)) : ℝ)) / (M : ℝ) ^ N := by
        gcongr; exact_mod_cast Finset.card_biUnion_le
    _ = ∑ A ∈ univ.powersetCard k,
          (#(univ.filter fun S : α → β => ∀ x ∈ A, bad (S x)) : ℝ) / (M : ℝ) ^ N :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _A ∈ univ.powersetCard k, p ^ k :=
        Finset.sum_le_sum fun A hA => hA_card A (mem_powersetCard.mp hA).2
    _ = (N.choose k : ℝ) * p ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k * p ^ k :=
        mul_le_mul_of_nonneg_right hchoose_le (by positivity)
    _ = (Real.exp 1 * (N : ℝ) * p / (k : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring

/-! ### Optimal Existing Sampler (`thm:optimal_existing_sampler`) -/

/-- **Optimal Existing Averaging Sampler (`thm:optimal_existing_sampler`)**:
for all `m : ℕ` and `0 < δ ≤ ε < 1`, there exists a `(δ, ε)` averaging sampler for domain
`BitString m` with `2 ^ d` samples (`2 ^ d ≤ 128 * (1 / ε²) * (3 * log₂(1 / δ) + 12)`) using
`n = m + ⌊log₂(1 / δ)⌋₊ ≤ m + log₂(1 / δ)` random bits.
In particular, for every `α > 0`, `n ≤ m + (1 + α) * log₂(1 / δ)` and
`2 ^ d = O((1 / ε²) * log₂(2 / δ)) = poly(1 / ε, log(1 / δ))`. -/
theorem optimal_existing_sampler {m : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hε1 : ε < 1) :
    ∃ (n d : ℕ) (samp : BitString n → Fin (2 ^ d) → BitString m),
      (n : ℝ) ≤ (m : ℝ) + Real.logb 2 (1 / δ) ∧
      ((2 ^ d : ℕ) : ℝ) ≤ 128 * (1 / ε ^ 2) * (3 * Real.logb 2 (1 / δ) + 12) ∧
      IsAveragingSampler samp δ ε := by
  classical
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  have hδ1 : δ < 1 := lt_of_le_of_lt hδε hε1
  have h1δ_gt1 : 1 < 1 / δ := (one_lt_div hδ).mpr hδ1
  have hlog_δ_pos : 0 < Real.logb 2 (1 / δ) := Real.logb_pos (by norm_num) h1δ_gt1
  set n : ℕ := m + ⌊Real.logb 2 (1 / δ)⌋₊
  have hn_le : (n : ℝ) ≤ (m : ℝ) + Real.logb 2 (1 / δ) := by
    push_cast [n]
    linarith [Nat.floor_le hlog_δ_pos.le]
  -- Key property of `n = m + ⌊log₂(1 / δ)⌋₊`: `2 ^ m < 2 * δ * 2 ^ n`!
  have h2m_lt : (2 : ℝ) ^ m < 2 * δ * (2 : ℝ) ^ n := by
    have hfl : Real.logb 2 (1 / δ) - 1 < (⌊Real.logb 2 (1 / δ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.logb 2 (1 / δ))]
    have hrpow : (2 : ℝ) ^ (Real.logb 2 (1 / δ) - 1) < (2 : ℝ) ^ (⌊Real.logb 2 (1 / δ)⌋₊ : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hfl
    rw [Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) (by positivity),
      Real.rpow_one, Real.rpow_natCast] at hrpow
    have hpow_n : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ ⌊Real.logb 2 (1 / δ)⌋₊ := by
      rw [pow_add]
    rw [hpow_n]
    have h2 : (1 : ℝ) < 2 * δ * (2 : ℝ) ^ ⌊Real.logb 2 (1 / δ)⌋₊ := by
      have hdiv : (1 : ℝ) / (2 * δ) < (2 : ℝ) ^ ⌊Real.logb 2 (1 / δ)⌋₊ := by
        rwa [div_div, mul_comm δ 2] at hrpow
      rwa [div_lt_iff₀ (by positivity), mul_comm] at hdiv
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
  -- Discretize `[0, 1]` to `L + 1` points with `L = max 1 ⌈4 / ε⌉₊`, so grid error is `≤ ε / 4`.
  set L : ℕ := max 1 ⌈4 / ε⌉₊
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_ge : 4 / ε ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hL_le : (L : ℝ) ≤ 4 / ε + 1 := by
    dsimp only [L]; rw [Nat.cast_max]
    have h4 : (4 : ℝ) < 4 / ε := by rw [lt_div_iff₀ hε]; linarith
    exact max_le (by linarith) (Nat.ceil_lt_add_one (by positivity)).le
  have hL1_le : (L + 1 : ℝ) ≤ 6 / ε := by
    have h2 : (2 : ℝ) < 2 / ε := by rw [lt_div_iff₀ hε]; linarith
    have h6 : 4 / ε + 2 / ε = 6 / ε := by ring
    linarith
  set B : ℝ := (6 / ε) ^ 2
  have hB_gt1 : 1 < B := by
    have : (6 : ℝ) < 6 / ε := by rw [lt_div_iff₀ hε]; linarith
    dsimp only [B]; nlinarith
  -- Choose `d` so `D = 2 ^ d` satisfies `2 * exp(- D * ε² / 2) ≤ δ / (2 * e * B)`.
  set req : ℝ := 2 / ε ^ 2 * Real.log (4 * Real.exp 1 * B / δ)
  have hreq_pos : 0 < req := by
    have h1 : 1 < 4 * Real.exp 1 * B / δ := by
      rw [one_lt_div hδ]
      have he : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have hlog_pos : 0 < Real.log (4 * Real.exp 1 * B / δ) := Real.log_pos h1
    positivity
  set d : ℕ := Nat.clog 2 (max 1 ⌈req⌉₊)
  set D : ℕ := 2 ^ d
  have hD_ge : req ≤ (D : ℝ) := by
    have h1 : req ≤ (max 1 ⌈req⌉₊ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 : max 1 ⌈req⌉₊ ≤ D := Nat.le_pow_clog (by omega) _
    exact h1.trans (by exact_mod_cast h2)
  have hD_le : (D : ℝ) ≤ 128 * (1 / ε ^ 2) * (3 * Real.logb 2 (1 / δ) + 12) := by
    have hD_lt : (D : ℝ) ≤ 2 * (max 1 ⌈req⌉₊ : ℝ) := by
      by_cases hle1 : max 1 ⌈req⌉₊ ≤ 1
      · have h0 : d = 0 := by
          have : max 1 ⌈req⌉₊ = 1 := by omega
          simp [d, this]
        dsimp only [D]; rw [h0, pow_zero, Nat.cast_one]
        exact_mod_cast (by omega : 1 ≤ 2 * max 1 ⌈req⌉₊)
      · push Not at hle1
        have hlt : 2 ^ (d - 1) < max 1 ⌈req⌉₊ := Nat.pow_pred_clog_lt_self 2 hle1
        have hd_pos : 1 ≤ d := by
          by_contra h0
          have hd0 : d = 0 := by omega
          have hle := Nat.le_pow_clog (by omega : 1 < 2) (max 1 ⌈req⌉₊)
          change max 1 ⌈req⌉₊ ≤ 2 ^ d at hle
          rw [hd0] at hle; omega
        have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hd_pos]
        have hnat : D ≤ 2 * max 1 ⌈req⌉₊ := by
          dsimp only [D]; rw [hpow]; omega
        exact_mod_cast hnat
    have hceil_le : (max 1 ⌈req⌉₊ : ℝ) ≤ req + 1 :=
      max_le (by linarith) (Nat.ceil_lt_add_one hreq_pos.le).le
    have hlog_req : Real.log (4 * Real.exp 1 * B / δ) ≤ 3 * Real.logb 2 (1 / δ) + 8 := by
      have hB_le : B ≤ 36 / δ ^ 2 := by
        dsimp only [B]
        have h1 : 1 / ε ≤ 1 / δ := one_div_le_one_div_of_le hδ hδε
        have h2 : (1 / ε) ^ 2 ≤ (1 / δ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [show (6 / ε) ^ 2 = 36 * (1 / ε) ^ 2 by ring,
          show 36 / δ ^ 2 = 36 * (1 / δ) ^ 2 by ring]
        gcongr
      have harg_le : 4 * Real.exp 1 * B / δ ≤ 144 * Real.exp 1 * (1 / δ) ^ 3 := by
        calc 4 * Real.exp 1 * B / δ ≤ 4 * Real.exp 1 * (36 / δ ^ 2) / δ := by gcongr
          _ = 144 * Real.exp 1 * (1 / δ) ^ 3 := by ring
      have hlog1 : Real.log (4 * Real.exp 1 * B / δ) ≤
          Real.log (144 * Real.exp 1 * (1 / δ) ^ 3) :=
        Real.log_le_log (by positivity) harg_le
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
        Real.log_exp, Real.log_pow] at hlog1
      have hlog144 : Real.log 144 ≤ 6 := by
        have h1 : (144 : ℝ) ≤ Real.exp 6 := by
          have he : (5 : ℝ) / 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hpow : ((5 : ℝ) / 2) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he 6
          rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; linarith
        exact (Real.log_le_log (by norm_num) h1).trans (by rw [Real.log_exp])
      have hln_le_logb : Real.log (1 / δ) ≤ Real.logb 2 (1 / δ) := by
        rw [Real.logb]
        have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        exact le_div_iff₀ hlog2_pos |>.mpr
          (mul_le_of_le_one_right (Real.log_nonneg h1δ_gt1.le) hlog2_le)
      push_cast at hlog1
      linarith
    have hreq_le : req ≤ 2 * (1 / ε ^ 2) * (3 * Real.logb 2 (1 / δ) + 8) := by
      dsimp only [req]
      rw [show (2 : ℝ) / ε ^ 2 = 2 * (1 / ε ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left hlog_req (by positivity)
    have hone_le : (1 : ℝ) ≤ 1 / ε ^ 2 := by
      have : ε ^ 2 ≤ 1 := by nlinarith
      exact (one_le_div (by positivity)).mpr this
    nlinarith
  -- Probabilistic method over all maps `S : BitString n → (Fin D → BitString m)`.
  set N : ℕ := 2 ^ n
  set M : ℕ := Fintype.card (Fin D → BitString m)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Fintype.card_pos (α := Fin D → BitString m)
  -- For each grid function `g : BitString m → Fin (L + 1)`, bound the fraction of bad `S`.
  let evalG (g : BitString m → Fin (L + 1)) : BitString m → ℝ := fun x => (g x : ℝ) / (L : ℝ)
  let badSeed (g : BitString m → Fin (L + 1)) (z : Fin D → BitString m) : Prop :=
    ε / 2 < |avgReal (fun i => evalG g (z i)) - expectUniform (evalG g)|
  let badSamp (g : BitString m → Fin (L + 1)) (S : BitString n → Fin D → BitString m) : Prop :=
    δ * (N : ℝ) < (#(univ.filter fun x : BitString n => badSeed g (S x)) : ℝ)
  have hprob_g (g : BitString m → Fin (L + 1)) :
      (#(univ.filter fun S : BitString n → Fin D → BitString m => badSamp g S) : ℝ) /
          (M : ℝ) ^ N ≤
        (1 / (2 * B)) ^ (⌊δ * (N : ℝ)⌋₊ + 1) := by
    have hhoeff := hoeffding_uniform_bitString (m := m) (D := D) Nat.one_le_two_pow
      (evalG g) (fun x => ⟨by positivity, by
        dsimp only [evalG]; rw [div_le_one (by exact_mod_cast hL1)]
        exact_mod_cast Nat.le_of_lt_succ (g x).isLt⟩) (by positivity : 0 ≤ ε / 2)
    rw [toOuterMeasure_uniformOfFintype_toReal] at hhoeff
    have hp_le : 2 * Real.exp (-(2 * (D : ℝ) * (ε / 2) ^ 2)) ≤ δ / (2 * Real.exp 1 * B) := by
      have hexp_arg : Real.log (4 * Real.exp 1 * B / δ) ≤ 2 * (D : ℝ) * (ε / 2) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hD_ge (show 0 ≤ ε ^ 2 / 2 by positivity)
        dsimp only [req] at h1
        have h2 : ε ^ 2 / 2 * (2 / ε ^ 2 * Real.log (4 * Real.exp 1 * B / δ)) =
            Real.log (4 * Real.exp 1 * B / δ) := by field_simp [hε.ne']
        linarith
      have h1 : Real.exp (-(2 * (D : ℝ) * (ε / 2) ^ 2)) ≤ (4 * Real.exp 1 * B / δ)⁻¹ := by
        rw [Real.exp_neg, ← Real.exp_log (by positivity : 0 < 4 * Real.exp 1 * B / δ)]
        exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hexp_arg)
      have hB_pos : 0 < B := by linarith
      calc 2 * Real.exp (-(2 * (D : ℝ) * (ε / 2) ^ 2))
          ≤ 2 * (4 * Real.exp 1 * B / δ)⁻¹ := mul_le_mul_of_nonneg_left h1 zero_le_two
        _ = δ / (2 * Real.exp 1 * B) := by
            field_simp [hδ.ne', (Real.exp_pos 1).ne', hB_pos.ne']
            ring
    have hbad_p :
        (#(univ.filter (badSeed g)) : ℝ) / (M : ℝ) ≤ δ / (2 * Real.exp 1 * B) := by
      have hcard_eq :
          #(univ.filter (badSeed g)) =
            #(univ.filter fun z : Fin D → BitString m =>
              z ∈ {z | ε / 2 < |avgReal (fun i => evalG g (z i)) - expectUniform (evalG g)|}) := by
        congr 1
      rw [hcard_eq]
      exact hhoeff.trans hp_le
    set k : ℕ := ⌊δ * (N : ℝ)⌋₊ + 1
    have hk_gt : δ * (N : ℝ) < (k : ℝ) := by
      push_cast [k]; exact Nat.lt_floor_add_one _
    have hsub :
        (univ.filter fun S : BitString n → Fin D → BitString m => badSamp g S) ⊆
          (univ.filter fun S : BitString n → Fin D → BitString m =>
            k ≤ #(univ.filter fun x : BitString n => badSeed g (S x))) := by
      intro S hS
      simp only [mem_filter, mem_univ, true_and, badSamp] at hS ⊢
      have hfl : ⌊δ * (N : ℝ)⌋₊ < #(univ.filter fun x : BitString n => badSeed g (S x)) :=
        (Nat.floor_lt (by positivity)).mpr hS
      omega
    have hbin := i_i_d_bad_count_prob_le (α := BitString n) (β := Fin D → BitString m)
      (badSeed g) hbad_p (k := k) (by omega)
    have hcard_alpha : Fintype.card (BitString n) = N := BitString.card
    rw [hcard_alpha] at hbin
    have hbase : Real.exp 1 * (N : ℝ) * (δ / (2 * Real.exp 1 * B)) / (k : ℝ) ≤ 1 / (2 * B) := by
      rw [div_le_iff₀ (by positivity)]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have h1 : Real.exp 1 * (N : ℝ) * (δ / (2 * Real.exp 1 * B)) = (δ * (N : ℝ)) / (2 * B) := by
        field_simp [he]
      rw [h1]
      have : (1 / (2 * B)) * (k : ℝ) = (k : ℝ) / (2 * B) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hk_gt.le (by positivity)
    calc (#(univ.filter fun S : BitString n → Fin D → BitString m => badSamp g S) : ℝ) / (M : ℝ) ^ N
        ≤ (#(univ.filter fun S : BitString n → Fin D → BitString m =>
            k ≤ #(univ.filter fun x : BitString n => badSeed g (S x))) : ℝ) / (M : ℝ) ^ N :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ ≤ (Real.exp 1 * (N : ℝ) * (δ / (2 * Real.exp 1 * B)) / (k : ℝ)) ^ k := hbin
      _ ≤ (1 / (2 * B)) ^ k := pow_le_pow_left₀ (by positivity) hbase k
  -- Sum over all grid functions `g : BitString m → Fin (L + 1)`: total failure fraction `< 1`!
  have hunion_lt_one :
      (#(univ.filter fun S : BitString n → Fin D → BitString m =>
          ∃ g : BitString m → Fin (L + 1), badSamp g S) : ℝ) / (M : ℝ) ^ N < 1 := by
    have hsub :
        (univ.filter fun S : BitString n → Fin D → BitString m =>
            ∃ g : BitString m → Fin (L + 1), badSamp g S) ⊆
          (univ : Finset (BitString m → Fin (L + 1))).biUnion fun g =>
            univ.filter fun S => badSamp g S := by
      intro S hS
      obtain ⟨g, hg⟩ := (mem_filter.mp hS).2
      exact mem_biUnion.mpr ⟨g, mem_univ g, mem_filter.mpr ⟨mem_univ S, hg⟩⟩
    have hcard_G : (Fintype.card (BitString m → Fin (L + 1)) : ℝ) ≤ (6 / ε) ^ (2 ^ m) := by
      rw [Fintype.card_fun, Fintype.card_fin, BitString.card]
      push_cast
      exact pow_le_pow_left₀ (by positivity) hL1_le _
    set k : ℕ := ⌊δ * (N : ℝ)⌋₊ + 1
    have hk_gt : δ * (N : ℝ) < (k : ℝ) := by push_cast [k]; exact Nat.lt_floor_add_one _
    have hterm_lt : (6 / ε) ^ (2 ^ m) * (1 / (2 * B)) ^ k < 1 := by
      have h1 : (1 / (2 * B)) ^ k < (1 / B) ^ (δ * (N : ℝ)) := by
        have hlt1 : (1 / (2 * B)) ^ k < (1 / B) ^ k :=
          pow_lt_pow_left₀ (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
            (by positivity) (by omega)
        have hle2 : (1 / B) ^ k ≤ (1 / B) ^ (δ * (N : ℝ)) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
            ((div_le_one (by positivity)).mpr hB_gt1.le) hk_gt.le
        exact lt_of_lt_of_le hlt1 hle2
      have h2 : (6 / ε) ^ (2 ^ m) * (1 / B) ^ (δ * (N : ℝ)) ≤ 1 := by
        rw [← Real.rpow_natCast (6 / ε), show 1 / B = (6 / ε) ^ (-(2 : ℝ)) by
          dsimp only [B]; rw [Real.rpow_neg (by positivity), show (2 : ℝ) =
            ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, one_div],
          ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
        refine Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_
        · have : (6 : ℝ) < 6 / ε := by rw [lt_div_iff₀ hε]; linarith
          linarith
        · push_cast [N]
          linarith
      calc (6 / ε) ^ (2 ^ m) * (1 / (2 * B)) ^ k
          < (6 / ε) ^ (2 ^ m) * (1 / B) ^ (δ * (N : ℝ)) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ ≤ 1 := h2
    calc (#(univ.filter fun S : BitString n → Fin D → BitString m =>
            ∃ g : BitString m → Fin (L + 1), badSamp g S) : ℝ) / (M : ℝ) ^ N
        ≤ (#((univ : Finset (BitString m → Fin (L + 1))).biUnion fun g =>
            univ.filter fun S => badSamp g S) : ℝ) / (M : ℝ) ^ N :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ ≤ (∑ g : BitString m → Fin (L + 1),
            (#(univ.filter fun S => badSamp g S) : ℝ)) / (M : ℝ) ^ N := by
          gcongr; exact_mod_cast Finset.card_biUnion_le
      _ = ∑ g : BitString m → Fin (L + 1),
            (#(univ.filter fun S => badSamp g S) : ℝ) / (M : ℝ) ^ N :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _g : BitString m → Fin (L + 1), (1 / (2 * B)) ^ k :=
          Finset.sum_le_sum fun g _ => hprob_g g
      _ = (Fintype.card (BitString m → Fin (L + 1)) : ℝ) * (1 / (2 * B)) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (6 / ε) ^ (2 ^ m) * (1 / (2 * B)) ^ k :=
          mul_le_mul_of_nonneg_right hcard_G (by positivity)
      _ < 1 := hterm_lt
  -- Therefore there exists a good sampler `samp` failing at most `δ * N` seeds for every grid `g`!
  have hexists : ∃ samp : BitString n → Fin D → BitString m,
      ∀ g : BitString m → Fin (L + 1), ¬ badSamp g samp := by
    by_contra hall
    push Not at hall
    have hfilt : (univ.filter fun S : BitString n → Fin D → BitString m =>
        ∃ g : BitString m → Fin (L + 1), badSamp g S) = univ := by
      ext S; simp [hall S]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, BitString.card] at hunion_lt_one
    push_cast [N, M] at hunion_lt_one
    rw [div_self (by positivity)] at hunion_lt_one
    exact lt_irrefl (1 : ℝ) hunion_lt_one
  obtain ⟨samp, hsamp⟩ := hexists
  refine ⟨n, d, samp, hn_le, hD_le, ?_⟩
  -- Deduce `IsAveragingSampler samp δ ε` by rounding any `f : BitString m → [0, 1]` to `evalG g`.
  intro f hf
  let g : BitString m → Fin (L + 1) := fun x =>
    ⟨min L ⌊(L : ℝ) * f x⌋₊, by omega⟩
  have happrox (x : BitString m) : |f x - evalG g x| ≤ ε / 4 := by
    dsimp only [evalG, g]
    have hLx_nn : 0 ≤ (L : ℝ) * f x := mul_nonneg (Nat.cast_nonneg L) (hf x).1
    have hLx_le : (L : ℝ) * f x ≤ (L : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg L) (hf x).2
    have hfl_le : ⌊(L : ℝ) * f x⌋₊ ≤ L := Nat.floor_le_of_le hLx_le
    rw [Nat.min_eq_right hfl_le]
    have h1 : (⌊(L : ℝ) * f x⌋₊ : ℝ) ≤ (L : ℝ) * f x := Nat.floor_le hLx_nn
    have h2 : (L : ℝ) * f x < (⌊(L : ℝ) * f x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hdiff : |f x - (⌊(L : ℝ) * f x⌋₊ : ℝ) / (L : ℝ)| ≤ 1 / (L : ℝ) := by
      rw [abs_le]
      constructor
      · have : (⌊(L : ℝ) * f x⌋₊ : ℝ) / (L : ℝ) ≤ f x := (div_le_iff₀ hLpos).mpr (by linarith)
        linarith [show (0 : ℝ) ≤ 1 / (L : ℝ) by positivity]
      · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hLpos]
        linarith
    have hinv : 1 / (L : ℝ) ≤ ε / 4 := by
      rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 4)]
      have := (div_le_iff₀ hε).mp hL_ge
      linarith
    exact hdiff.trans hinv
  have hexp_diff : |expectUniform f - expectUniform (evalG g)| ≤ ε / 4 := by
    have hrew : expectUniform f - expectUniform (evalG g) =
        (∑ x : BitString m, (f x - evalG g x)) / (2 : ℝ) ^ m := by
      simp [expectUniform_eq_sum_div, Finset.sum_sub_distrib, sub_div]
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m),
      div_le_iff₀ (by positivity)]
    calc |∑ x : BitString m, (f x - evalG g x)|
        ≤ ∑ x : BitString m, |f x - evalG g x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : BitString m, (ε / 4) := Finset.sum_le_sum fun x _ => happrox x
      _ = ε / 4 * (2 : ℝ) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul,
            mul_comm]; push_cast; rfl
  have havg_diff (x : BitString n) :
      |avgReal (fun i => f (samp x i)) - avgReal (fun i => evalG g (samp x i))| ≤ ε / 4 := by
    have hrew : avgReal (fun i => f (samp x i)) - avgReal (fun i => evalG g (samp x i)) =
        (∑ i : Fin D, (f (samp x i) - evalG g (samp x i))) / (D : ℝ) := by
      simp [avgReal_eq_sum_div, Finset.sum_sub_distrib, sub_div]
    have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
    rw [hrew, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
    calc |∑ i : Fin D, (f (samp x i) - evalG g (samp x i))|
        ≤ ∑ i : Fin D, |f (samp x i) - evalG g (samp x i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin D, (ε / 4) := Finset.sum_le_sum fun i _ => happrox _
      _ = ε / 4 * (D : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [one_sub_le_uniformProb_iff, uniformProb_eq_card_div]
  have hbad_sub :
      (univ.filter fun x : BitString n =>
        x ∈ {x | |avgReal (fun i => f (samp x i)) - expectUniform f| ≤ ε}ᶜ) ⊆
      (univ.filter fun x : BitString n => badSeed g (samp x)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
      badSeed] at hx ⊢
    have htri :
        |avgReal (fun i => f (samp x i)) - expectUniform f| ≤
          |avgReal (fun i => f (samp x i)) - avgReal (fun i => evalG g (samp x i))| +
          |avgReal (fun i => evalG g (samp x i)) - expectUniform (evalG g)| +
          |expectUniform (evalG g) - expectUniform f| := by
      have h1 : avgReal (fun i => f (samp x i)) - expectUniform f =
          (avgReal (fun i => f (samp x i)) - avgReal (fun i => evalG g (samp x i))) +
          ((avgReal (fun i => evalG g (samp x i)) - expectUniform (evalG g)) +
            (expectUniform (evalG g) - expectUniform f)) := by ring
      rw [h1]
      have ha1 := abs_add_le
        (avgReal (fun i => f (samp x i)) - avgReal (fun i => evalG g (samp x i)))
        ((avgReal (fun i => evalG g (samp x i)) - expectUniform (evalG g)) +
          (expectUniform (evalG g) - expectUniform f))
      have ha2 := abs_add_le
        (avgReal (fun i => evalG g (samp x i)) - expectUniform (evalG g))
        (expectUniform (evalG g) - expectUniform f)
      linarith only [ha1, ha2]
    rw [abs_sub_comm (expectUniform (evalG g))] at htri
    linarith [havg_diff x, hexp_diff]
  have hnot_bad : (#(univ.filter fun x : BitString n => badSeed g (samp x)) : ℝ) ≤ δ * (N : ℝ) :=
    not_lt.mp (hsamp g)
  rw [div_le_iff₀ (by positivity)]
  calc (#(univ.filter fun x : BitString n =>
          x ∈ {x | |avgReal (fun i => f (samp x i)) - expectUniform f| ≤ ε}ᶜ) : ℝ)
      ≤ (#(univ.filter fun x : BitString n => badSeed g (samp x)) : ℝ) := by
        exact_mod_cast Finset.card_le_card hbad_sub
    _ ≤ δ * (N : ℝ) := hnot_bad
    _ = δ * (2 : ℝ) ^ n := by push_cast [N]; rfl

/-! ### Reduction Lemma (`lem:one_step_reduction`) and Main Averaging Samplers -/

/-- **Reduction Lemma (`lem:one_step_reduction`)**: for any `α > 0`, there is a constant `C > 0`
such that for all `m ≥ 1`, `0 < δ ≤ ε < 1`, if there exists a `(δ', ε')` (resp. strong) averaging
sampler `sampBase` for domain `BitString d` with `d ≤ C * (log₂(1 / ε) + log₂(log₂(1 / δ) + 2) + 1)`
using `n` random bits and `t ≥ 1` samples, then composing `optimal_existing_sampler` with
`sampBase` produces a `(δ + δ', ε + ε')` (resp. strong) averaging sampler for domain `BitString m`
with `t` samples using at most `m + (1 + α) * log₂(1 / δ) + n` random bits. -/
theorem one_step_reduction {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {δ ε : ℝ}, 0 < δ → δ ≤ ε → ε < 1 →
        ∃ d : ℕ, 1 ≤ d ∧
          (d : ℝ) ≤ C * (Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1) ∧
          ∀ {n t : ℕ} {δ' ε' : ℝ}, 1 ≤ t →
            ∀ (sampBase : BitString n → Fin t → BitString d),
            (IsAveragingSampler sampBase δ' ε' →
              ∃ (nOut : ℕ) (samp : BitString (nOut + n) → Fin t → BitString m),
                ((nOut + n : ℕ) : ℝ) ≤ (m : ℝ) + (1 + α) * Real.logb 2 (1 / δ) + (n : ℝ) ∧
                IsAveragingSampler samp (δ + δ') (ε + ε')) ∧
            (IsStrongAveragingSampler sampBase δ' ε' →
              ∃ (nOut : ℕ) (samp : BitString (nOut + n) → Fin t → BitString m),
                ((nOut + n : ℕ) : ℝ) ≤ (m : ℝ) + (1 + α) * Real.logb 2 (1 / δ) + (n : ℝ) ∧
                IsStrongAveragingSampler samp (δ + δ') (ε + ε')) := by
  refine ⟨16, by norm_num, ?_⟩
  intro m hm δ ε hδ hδε hε1
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  have hδ1 : δ < 1 := lt_of_le_of_lt hδε hε1
  obtain ⟨nOut, d0, sampOut0, hnOut, hD0, hsampOut0⟩ := optimal_existing_sampler hδ hδε hε1
  -- Ensure `d ≥ 1` by taking `d = max 1 d0` (if `d0 = 0`, duplicate the single sample twice!).
  set d : ℕ := max 1 d0
  let sampOut : BitString nOut → Fin (2 ^ d) → BitString m :=
    fun x j => sampOut0 x ⟨j.val % (2 ^ d0), Nat.mod_lt _ (by positivity)⟩
  have hsampOut : IsAveragingSampler sampOut δ ε := by
    by_cases hd0 : d0 = 0
    · intro f hf
      refine (hsampOut0 f hf).trans_eq (congrArg uniformProb ?_)
      ext x
      have hLHS : avgReal (fun j : Fin (2 ^ d0) => f (sampOut0 x j)) =
          f (sampOut0 x ⟨0, by positivity⟩) := by
        rw [avgReal_eq_sum_div]
        have hcard : 2 ^ d0 = 1 := by simp [hd0]
        let e : Fin (2 ^ d0) ≃ Fin 1 := finCongr hcard
        have hsum0 : ∑ j : Fin (2 ^ d0), f (sampOut0 x j) =
            f (sampOut0 x ⟨0, by positivity⟩) := by
          rw [← Equiv.sum_comp e.symm, Fin.sum_univ_one]
          exact congrArg (fun k => f (sampOut0 x k)) (Fin.ext rfl)
        have hcast : ((2 ^ d0 : ℕ) : ℝ) = 1 := by rw [hcard]; norm_num
        rw [hsum0, hcast, div_one]
      have hRHS : avgReal (fun j : Fin (2 ^ d) => f (sampOut x j)) =
          f (sampOut0 x ⟨0, by positivity⟩) := by
        rw [avgReal_eq_sum_div]
        dsimp only [sampOut]
        have hconst : ∀ j : Fin (2 ^ d),
            f (sampOut0 x ⟨j.val % (2 ^ d0), Nat.mod_lt _ (by positivity)⟩) =
              f (sampOut0 x ⟨0, by positivity⟩) := fun j =>
          congrArg (fun k => f (sampOut0 x k)) (Fin.ext (by simp [hd0, Nat.mod_one]))
        rw [Finset.sum_congr rfl (fun j _ => hconst j), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]
      simp only [Set.mem_ofPred_eq, hLHS, hRHS]
    · have hd_eq : d = d0 := max_eq_right (by omega)
      intro f hf
      refine (hsampOut0 f hf).trans_eq (congrArg uniformProb ?_)
      ext x
      have hEq : avgReal (fun j : Fin (2 ^ d) => f (sampOut x j)) =
          avgReal (fun j : Fin (2 ^ d0) => f (sampOut0 x j)) := by
        rw [avgReal_eq_sum_div, avgReal_eq_sum_div]
        dsimp only [sampOut]
        let e : Fin (2 ^ d) ≃ Fin (2 ^ d0) := finCongr (congrArg (2 ^ ·) hd_eq)
        have hsum_eq : ∑ j : Fin (2 ^ d),
            f (sampOut0 x ⟨j.val % (2 ^ d0), Nat.mod_lt _ (by positivity)⟩) =
            ∑ j : Fin (2 ^ d0), f (sampOut0 x j) := by
          rw [← Equiv.sum_comp e.symm]
          refine Finset.sum_congr rfl fun j _ =>
            congrArg (fun k => f (sampOut0 x k)) (Fin.ext (Nat.mod_eq_of_lt j.isLt))
        rw [hsum_eq, hd_eq]
      simp only [Set.mem_ofPred_eq, hEq]
  have hd_bound :
      (d : ℝ) ≤ 16 * (Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1) := by
    have hlog_ε_nn : 0 ≤ Real.logb 2 (1 / ε) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hε).mpr hε1.le)
    have hlog_δ_nn : 0 ≤ Real.logb 2 (1 / δ) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hδ).mpr hδ1.le)
    have hlog_log_nn : 0 ≤ Real.logb 2 (Real.logb 2 (1 / δ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have hd0_le : (d0 : ℝ) ≤ 2 * Real.logb 2 (1 / ε) +
        Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 10 := by
      have h1 : (2 : ℝ) ^ d0 ≤ 128 * (1 / ε ^ 2) * (6 * (Real.logb 2 (1 / δ) + 2)) := by
        have hcast : ((2 ^ d0 : ℕ) : ℝ) = (2 : ℝ) ^ d0 := by push_cast; rfl
        rw [← hcast]
        refine hD0.trans ?_
        have hlin : 3 * Real.logb 2 (1 / δ) + 12 ≤ 6 * (Real.logb 2 (1 / δ) + 2) := by linarith
        gcongr
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ d0) h1
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by norm_num) (by positivity),
        Real.logb_mul (by norm_num) (by positivity),
        ← one_div_pow, Real.logb_pow] at hlog
      have h128 : Real.logb 2 (128 : ℝ) = 7 := by
        rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      have h6 : Real.logb 2 (6 : ℝ) ≤ 3 := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
          (by norm_num : (6 : ℝ) ≤ 2 ^ (3 : ℕ))
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
        norm_num at this; exact this
      rw [h128] at hlog
      push_cast at hlog
      linarith
    dsimp only [d]; rw [Nat.cast_max]
    exact max_le (by linarith) (by linarith)
  refine ⟨d, le_max_left _ _, hd_bound, fun {n t δ' ε'} ht sampBase => ⟨?_, ?_⟩⟩
  · intro hbase
    refine ⟨nOut, strongCompose sampOut sampBase, ?_, sampler_concatenation hsampOut hbase⟩
    push_cast
    have hlog_δ_nn : 0 ≤ Real.logb 2 (1 / δ) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hδ).mpr hδ1.le)
    nlinarith
  · intro hbase
    refine ⟨nOut, strongCompose sampOut sampBase, ?_,
      strong_composition (by omega) hsampOut hbase⟩
    push_cast
    have hlog_δ_nn : 0 ≤ Real.logb 2 (1 / δ) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hδ).mpr hδ1.le)
    nlinarith

/-- Halving the argument of `1 / x` adds `1` to `log₂(1 / x)`. -/
private lemma logb_two_one_div_half {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (1 / (x / 2)) = Real.logb 2 (1 / x) + 1 := by
  rw [show 1 / (x / 2) = 2 * (1 / x) by ring, Real.logb_mul two_ne_zero (by positivity),
    Real.logb_self_eq_one (by norm_num), add_comm]

/-- **General Strong Averaging Sampler (`thm:general_sampler`)**: for every constant `α > 0`,
there exist constants `C_r, C_t, C_0 > 0` such that for all `m ≥ 1`, `0 < δ ≤ ε < 1`, and
`2 ≤ s ≤ 1 / δ`, there exists a strong `(δ, ε)` averaging sampler for domain `BitString m` using
`n ≤ m + C_r * ((log₂(1 / ε) + log₂(log₂(1 / δ) + 2) + 1) / log₂ s) * log₂(1 / δ) +`
`(3 + α) * log₂(1 / δ) + C_0` random bits and `t ≤ C_t * (s / ε²) * log₂(1 / δ)` samples. -/
theorem general_sampler {α : ℝ} (hα : 0 < α) :
    ∃ (C_r C_t C_0 : ℝ), 0 < C_r ∧ 0 < C_t ∧ 0 < C_0 ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {δ ε s : ℝ}, 0 < δ → δ ≤ ε → ε < 1 → 2 ≤ s → s ≤ 1 / δ →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
          1 ≤ t ∧
          (t : ℝ) ≤ C_t * (s / ε ^ 2) * Real.logb 2 (1 / δ) ∧
          (n : ℝ) ≤ (m : ℝ) +
            C_r * ((Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1) /
              Real.logb 2 s) * Real.logb 2 (1 / δ) +
            (3 + α) * Real.logb 2 (1 / δ) + C_0 ∧
          IsStrongAveragingSampler samp δ ε := by
  obtain ⟨C, hC, hred⟩ := one_step_reduction (α := α / 2) (by positivity)
  obtain ⟨Ct₀, Cn₀, hCt₀, hCn₀, hell⟩ := general_ell_wise_sampler (η := α / 2) (by positivity)
  refine ⟨84 * (C + 2), 8 * Ct₀, Cn₀ + 10 + 4 * α, by positivity, by positivity, by positivity, ?_⟩
  intro m hm δ ε s hδ hδε hε1 hs2 hsδ
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  have hδ1 : δ < 1 := lt_of_le_of_lt hδε hε1
  have hlog_δ_ge1 : 1 ≤ Real.logb 2 (1 / δ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact hs2.trans hsδ
  have hlog_s_ge1 : 1 ≤ Real.logb 2 s := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hs2
  have hlog_ε_nn : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε).mpr hε1.le)
  have hlog_log_nn : 0 ≤ Real.logb 2 (Real.logb 2 (1 / δ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  -- Apply `one_step_reduction` at `(δ / 2, ε / 2)` and `general_ell_wise_sampler` at `(δ/2, ε/2,
  -- s)`.
  -- Note `s ≤ 1 / δ < 2 / δ = 1 / (δ / 2)` ALWAYS holds strictly!
  have hs_lt : s < 1 / (δ / 2) := by
    have : 1 / (δ / 2) = 2 * (1 / δ) := by ring
    linarith
  obtain ⟨d, hd1, hd_le, hcomp⟩ :=
    hred hm (δ := δ / 2) (ε := ε / 2) (by positivity) (by linarith) (by linarith)
  obtain ⟨nIn, t, sampIn, ht1, ht_le, hnIn_le, hsampIn⟩ :=
    hell hd1 (δ := δ / 2) (ε := ε / 2) (by positivity) (by linarith) (by linarith) hs2 hs_lt
  obtain ⟨nOut, samp, hn_tot, hsamp⟩ := (hcomp ht1 sampIn).2 hsampIn
  have hlog_half_δ : Real.logb 2 (1 / (δ / 2)) = Real.logb 2 (1 / δ) + 1 :=
    logb_two_one_div_half hδ
  have hlog_half_ε : Real.logb 2 (1 / (ε / 2)) = Real.logb 2 (1 / ε) + 1 :=
    logb_two_one_div_half hε
  have hlog_log_half :
      Real.logb 2 (Real.logb 2 (1 / (δ / 2)) + 2) ≤
        Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1 := by
    rw [hlog_half_δ]
    have h1 : Real.logb 2 (1 / δ) + 1 + 2 ≤ 2 * (Real.logb 2 (1 / δ) + 2) := by linarith
    calc Real.logb 2 (Real.logb 2 (1 / δ) + 1 + 2)
        ≤ Real.logb 2 (2 * (Real.logb 2 (1 / δ) + 2)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) h1
      _ = 1 + Real.logb 2 (Real.logb 2 (1 / δ) + 2) := by
          rw [Real.logb_mul two_ne_zero (by linarith), Real.logb_self_eq_one (by norm_num)]
      _ = Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1 := add_comm _ _
  refine ⟨nOut + nIn, t, samp, ht1, ?_, ?_, ?_⟩
  · -- Sample bound: `t ≤ 8 * Ct₀ * (s / ε²) * log₂(1 / δ)`.
    rw [hlog_half_δ] at ht_le
    have h1 : s / (ε / 2) ^ 2 = 4 * (s / ε ^ 2) := by ring
    rw [h1] at ht_le
    have h2 : Real.logb 2 (1 / δ) + 1 ≤ 2 * Real.logb 2 (1 / δ) := by linarith
    have h3 : 0 ≤ Ct₀ * (4 * (s / ε ^ 2)) := by positivity
    nlinarith
  · -- Randomness bound!
    rw [hlog_half_δ] at hn_tot hnIn_le
    rw [hlog_half_ε] at hd_le hnIn_le
    have hd_plus : (d : ℝ) + (Real.logb 2 (1 / ε) + 1) ≤
        3 * (C + 2) * (Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1) := by
      have h1 : (d : ℝ) ≤ C * ((Real.logb 2 (1 / ε) + 1) +
          (Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1) + 1) :=
        hd_le.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
      nlinarith
    have hdiv_le :
        14 * (((d : ℝ) + (Real.logb 2 (1 / ε) + 1)) / Real.logb 2 s) *
            (Real.logb 2 (1 / δ) + 1) ≤
          84 * (C + 2) * ((Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1) /
            Real.logb 2 s) * Real.logb 2 (1 / δ) := by
      have hlog_δ2 : Real.logb 2 (1 / δ) + 1 ≤ 2 * Real.logb 2 (1 / δ) := by linarith
      have hfrac : ((d : ℝ) + (Real.logb 2 (1 / ε) + 1)) / Real.logb 2 s ≤
          3 * (C + 2) * ((Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1) /
            Real.logb 2 s) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hd_plus (by linarith)
      have hmul := mul_le_mul hfrac hlog_δ2 (by linarith) (by positivity)
      linarith
    linarith
  · simpa [add_halves] using hsamp

/-- **Main Theorem 1 (`cor:domain_sampler`)**: for every constant `α > 0`, there exist constants
`C_r, C_t > 0` such that for all `m ≥ 1` and `0 < δ ≤ ε < 1`, there exists a strong `(δ, ε)`
averaging sampler for domain `BitString m` using `n ≤ m + C_r * (log₂(1 / δ) + 1)` random bits
and `t ≤ C_t * ((1 / ε²) * (log₂(1 / δ) + 1)) ^ (1 + α)` samples.
(For `δ ≤ 1 / 2`, `log₂(1 / δ) ≥ 1`, so this reads `m + O(log(1 / δ))` random bits and
`O(((1 / ε²) * log(1 / δ)) ^ (1 + α))` samples.) -/
theorem domain_sampler {α : ℝ} (hα : 0 < α) :
    ∃ (C_r C_t : ℝ), 0 < C_r ∧ 0 < C_t ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {δ ε : ℝ}, 0 < δ → δ ≤ ε → ε < 1 →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
          1 ≤ t ∧
          (t : ℝ) ≤ C_t * ((1 / ε ^ 2) * max 1 (Real.logb 2 (1 / δ))) ^ (1 + α) ∧
          (n : ℝ) ≤ (m : ℝ) + C_r * max 1 (Real.logb 2 (1 / δ)) ∧
          IsStrongAveragingSampler samp δ ε := by
  -- Use `α' = min α (1 / 2)` so `(1 + α') ≤ 1 + α`.
  set α' : ℝ := min α (1 / 2)
  have hα'_pos : 0 < α' := by positivity
  have hα'_le : α' ≤ α := min_le_left _ _
  obtain ⟨Cr₀, Ct₀, C₀, hCr₀, hCt₀, hC₀, hgen⟩ := general_sampler (α := 1) zero_lt_one
  obtain ⟨C, hC, hred⟩ := one_step_reduction (α := 1) zero_lt_one
  refine ⟨max (4 / α' * Cr₀ + 4 + C₀ + 12) (14 * C + 20), max (4 * Ct₀) (16 + 4 / α'),
    by positivity, by positivity, ?_⟩
  intro m hm δ ε hδ hδε hε1
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  have hδ1 : δ < 1 := lt_of_le_of_lt hδε hε1
  set L : ℝ := max 1 (Real.logb 2 (1 / δ))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_ge : Real.logb 2 (1 / δ) ≤ L := le_max_right _ _
  have hε_inv_gt1 : 1 < 1 / ε := (one_lt_div hε).mpr hε1
  have hbase_gt1 : 1 < (1 / ε ^ 2) * L := by
    have h1 : 1 < 1 / ε ^ 2 := by rw [one_lt_div (by positivity)]; nlinarith
    nlinarith
  set s₀ : ℝ := ((1 / ε ^ 2) * L) ^ α'
  have hs₀_gt1 : 1 < s₀ := Real.one_lt_rpow hbase_gt1 hα'_pos
  set s : ℝ := max 2 s₀
  by_cases hsmall : s ≤ 1 / δ
  · -- Main regime: `2 ≤ s ≤ 1 / δ`, apply `general_sampler`!
    have hlog_δ_ge1 : 1 ≤ Real.logb 2 (1 / δ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
      exact (le_max_left 2 s₀).trans hsmall
    have hL_eq : L = Real.logb 2 (1 / δ) := max_eq_right hlog_δ_ge1
    obtain ⟨n, t, samp, ht1, ht_le, hn_le, hsamp⟩ :=
      hgen hm hδ hδε hε1 (le_max_left 2 s₀) hsmall
    refine ⟨n, t, samp, ht1, ?_, ?_, hsamp⟩
    · -- Sample complexity: `t ≤ 4 * Ct₀ * ((1/ε²) * L)^(1 + α)`!
      have hs_le : s ≤ 2 * ((1 / ε ^ 2) * L) ^ α := by
        dsimp only [s, s₀]
        refine max_le ?_ ?_
        · have : (1 : ℝ) ≤ ((1 / ε ^ 2) * L) ^ α := Real.one_le_rpow hbase_gt1.le hα.le
          linarith
        · have h1 := Real.rpow_le_rpow_of_exponent_le hbase_gt1.le hα'_le
          linarith [Real.rpow_pos_of_pos (by linarith : 0 < (1 / ε ^ 2) * L) α]
      have hpow_add : ((1 / ε ^ 2) * L) ^ (1 + α) = ((1 / ε ^ 2) * L) * ((1 / ε ^ 2) * L) ^ α := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]
      rw [hpow_add]
      calc (t : ℝ) ≤ Ct₀ * (s / ε ^ 2) * Real.logb 2 (1 / δ) := ht_le
        _ = Ct₀ * s * ((1 / ε ^ 2) * L) := by rw [← hL_eq]; ring
        _ ≤ Ct₀ * (2 * ((1 / ε ^ 2) * L) ^ α) * ((1 / ε ^ 2) * L) := by gcongr
        _ ≤ max (4 * Ct₀) (16 + 4 / α') * (((1 / ε ^ 2) * L) * ((1 / ε ^ 2) * L) ^ α) := by
            have hmax := le_max_left (4 * Ct₀) (16 + 4 / α')
            have hnn : 0 ≤ ((1 / ε ^ 2) * L) * ((1 / ε ^ 2) * L) ^ α := by positivity
            nlinarith
    · -- Randomness complexity: show `(log₂(1/ε) + log₂(log₂(1/δ) + 2) + 1) / log₂ s ≤ 4 / α'`!
      have hlog_s_ge : max 1 (α' * (2 * Real.logb 2 (1 / ε) + Real.logb 2 L)) ≤ Real.logb 2 s := by
        refine max_le ?_ ?_
        · rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith [le_max_left 2 s₀]),
            Real.rpow_one]
          exact le_max_left 2 s₀
        · have hs_ge : s₀ ≤ s := le_max_right 2 s₀
          have h1 := Real.logb_le_logb_of_le (b :=
            2) (by norm_num) (by linarith only [hs₀_gt1]) hs_ge
          refine le_trans ?_ h1
          dsimp only [s₀]
          rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith only [hbase_gt1]),
            Real.logb_mul (by positivity) (by positivity), ← one_div_pow, Real.logb_pow]
          push_cast; exact le_rfl
      have hlog_L2 : Real.logb 2 (Real.logb 2 (1 / δ) + 2) ≤ Real.logb 2 L + 2 := by
        rw [← hL_eq]
        have h1 : L + 2 ≤ 4 * L := by linarith
        calc Real.logb 2 (L + 2) ≤ Real.logb 2 (4 * L) :=
              Real.logb_le_logb_of_le (by norm_num) (by linarith) h1
          _ = 2 + Real.logb 2 L := by
              rw [Real.logb_mul (by norm_num) (by positivity),
                show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
                Real.logb_self_eq_one (by norm_num)]; norm_num
          _ = Real.logb 2 L + 2 := add_comm _ _
      have hnum_le :
          Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1 ≤
            (4 / α') * Real.logb 2 s := by
        have h1 : 1 ≤ Real.logb 2 s := (le_max_left _ _).trans hlog_s_ge
        have h2 : α' * (2 * Real.logb 2 (1 / ε) + Real.logb 2 L) ≤ Real.logb 2 s :=
          (le_max_right _ _).trans hlog_s_ge
        have h3 : 2 * Real.logb 2 (1 / ε) + Real.logb 2 L ≤ (1 / α') * Real.logb 2 s := by
          rw [show (1 / α') * Real.logb 2 s = Real.logb 2 s / α' by ring,
            le_div_iff₀ hα'_pos]
          linarith
        have hα'_le1 : α' ≤ 1 := (min_le_right α (1 / 2)).trans (by norm_num)
        have h3_le : 3 ≤ (3 / α') * Real.logb 2 s := by
          have : 3 ≤ 3 / α' := by rw [le_div_iff₀ hα'_pos]; linarith
          nlinarith
        have hlog_ε_nn : 0 ≤ Real.logb 2 (1 / ε) :=
          Real.logb_nonneg (by norm_num) hε_inv_gt1.le
        have hsum_α : (1 / α') * Real.logb 2 s + (3 / α') * Real.logb 2 s =
            (4 / α') * Real.logb 2 s := by ring
        linarith only [hlog_L2, h3, h3_le, hlog_ε_nn, hsum_α]
      have hfrac_le :
          (Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1) / Real.logb 2 s ≤
            4 / α' := by
        have hlog_s_pos : 0 < Real.logb 2 s :=
          lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlog_s_ge)
        exact (div_le_iff₀ hlog_s_pos).mpr hnum_le
      have hmax := le_max_left (4 / α' * Cr₀ + 4 + C₀ + 12) (14 * C + 20)
      have hterm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfrac_le hCr₀.le) (by linarith only [hlog_δ_ge1])
      rw [← hL_eq] at hn_le hterm
      nlinarith only [hn_le, hterm, hmax, hL1, hC₀]
  · -- Boundary regime: `1 / δ < s = max 2 s₀`!
    push Not at hsmall
    obtain ⟨d, hd1, hd_le, hcomp⟩ :=
      hred hm (δ := δ / 2) (ε := ε / 2) (by positivity) (by linarith) (by linarith)
    obtain ⟨nIn, t, sampIn, ht1, ht_le, hnIn_le, hsampIn⟩ :=
      pairwise_independence_sampler hd1 (show 0 < δ / 2 by positivity)
        (show 0 < ε / 2 by positivity)
    obtain ⟨nOut, samp, hn_tot, hsamp⟩ := (hcomp ht1 sampIn).2 hsampIn
    refine ⟨nOut + nIn, t, samp, ht1, ?_, ?_, ?_⟩
    · have h1δ_le : 1 / δ ≤ 2 * ((1 / ε ^ 2) * L) ^ α := by
        refine hsmall.le.trans ?_
        dsimp only [s, s₀]
        refine max_le ?_ ?_
        · have : (1 : ℝ) ≤ ((1 / ε ^ 2) * L) ^ α := Real.one_le_rpow hbase_gt1.le hα.le
          linarith only [this]
        · have hle := Real.rpow_le_rpow_of_exponent_le hbase_gt1.le hα'_le
          have hpos := Real.rpow_pos_of_pos (x := (1 / ε ^ 2) * L) (by linarith only [hbase_gt1]) α
          linarith only [hle, hpos]
      have hpow_add : ((1 / ε ^ 2) * L) ^ (1 + α) = ((1 / ε ^ 2) * L) * ((1 / ε ^ 2) * L) ^ α := by
        rw [Real.rpow_add (by linarith only [hbase_gt1]), Real.rpow_one]
      have h1 : 1 / (4 * (δ / 2) * (ε / 2) ^ 2) = 2 * (1 / δ) * (1 / ε ^ 2) := by ring
      rw [h1] at ht_le
      have h2 : 2 * (1 / δ) * (1 / ε ^ 2) ≤ 4 * (((1 / ε ^ 2) * L) * ((1 / ε ^ 2) * L) ^ α) := by
        have h3 : (1 / δ) * (1 / ε ^ 2) ≤ (2 * ((1 / ε ^ 2) * L) ^ α) * ((1 / ε ^ 2) * L) :=
          mul_le_mul h1δ_le (by nlinarith only [hL1, show (0 : ℝ) ≤ 1 / ε ^ 2 by positivity])
            (by positivity) (by positivity)
        linarith only [h3]
      have h4 : (1 : ℝ) ≤ ((1 / ε ^ 2) * L) ^ (1 + α) :=
        Real.one_le_rpow hbase_gt1.le (by positivity)
      have hmax := le_max_right (4 * Ct₀) (16 + 4 / α')
      rw [hpow_add] at h4 ⊢
      have hdiv_pos : (0 : ℝ) < 4 / α' := by positivity
      have h16 : (16 : ℝ) ≤ max (4 * Ct₀) (16 + 4 / α') := by linarith only [hmax, hdiv_pos]
      nlinarith only [ht_le, h2, h4, h16]
    · have hlog_ε_le : Real.logb 2 (1 / ε) ≤ L :=
        (Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (one_div_le_one_div_of_le hδ hδε)).trans hL_ge
      have hlog_half_δ : Real.logb 2 (1 / (δ / 2)) = Real.logb 2 (1 / δ) + 1 :=
        logb_two_one_div_half hδ
      have hlog_half_ε : Real.logb 2 (1 / (ε / 2)) = Real.logb 2 (1 / ε) + 1 :=
        logb_two_one_div_half hε
      have hlog_le_id (u : ℝ) (hu : 1 ≤ u) : Real.logb 2 u ≤ u := by
        have hln := Real.log_le_sub_one_of_pos (show 0 < u / 2 by positivity)
        have hrew : Real.log u = Real.log 2 + Real.log (u / 2) := by
          rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; ring
        have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        rw [Real.logb, div_le_iff₀ (by linarith), hrew]; nlinarith
      have hlog_log_le : Real.logb 2 (Real.logb 2 (1 / (δ / 2)) + 2) ≤ L + 3 := by
        rw [hlog_half_δ]
        have hge1 : 1 ≤ Real.logb 2 (1 / δ) + 1 + 2 := by
          have : 0 ≤ Real.logb 2 (1 / δ) :=
            Real.logb_nonneg (by norm_num) ((one_le_div hδ).mpr hδ1.le)
          linarith
        exact (hlog_le_id _ hge1).trans (by linarith)
      have hd_le_L : (d : ℝ) ≤ C * (2 * L + 5) := by
        rw [hlog_half_ε] at hd_le
        exact hd_le.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
      have hlog_pi : max 0 (Real.logb 2 (1 / (4 * (δ / 2) * (ε / 2) ^ 2) + 1)) ≤ 3 * L + 2 := by
        have h1 : 1 / (4 * (δ / 2) * (ε / 2) ^ 2) + 1 ≤ 4 * (1 / δ) ^ 3 := by
          have hrew : 1 / (4 * (δ / 2) * (ε / 2) ^ 2) = 2 * (1 / δ) * (1 / ε) ^ 2 := by ring
          rw [hrew]
          have hinv : 1 / ε ≤ 1 / δ := one_div_le_one_div_of_le hδ hδε
          have hsq : (1 / ε) ^ 2 ≤ (1 / δ) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
          have h1δ_ge1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1.le
          have hcube : 1 ≤ (1 / δ) ^ 3 := one_le_pow₀ h1δ_ge1
          nlinarith [show (0 : ℝ) < 1 / δ by positivity]
        refine max_le (by linarith) ?_
        calc Real.logb 2 (1 / (4 * (δ / 2) * (ε / 2) ^ 2) + 1)
            ≤ Real.logb 2 (4 * (1 / δ) ^ 3) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
          _ = 2 + 3 * Real.logb 2 (1 / δ) := by
              rw [Real.logb_mul (by norm_num) (by positivity),
                show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
                Real.logb_self_eq_one (by norm_num), Real.logb_pow]
              norm_num
          _ ≤ 3 * L + 2 := by linarith
      rw [hlog_half_δ] at hn_tot
      have hmax := le_max_right (4 / α' * Cr₀ + 4 + C₀ + 12) (14 * C + 20)
      nlinarith only [hn_tot, hnIn_le, hd_le_L, hlog_pi, hL_ge, hL1, hC, hmax]
    · simpa [add_halves] using hsamp

/-- **Main Theorem 2 (`lem:optimal_sample_sampler`)**: there exist universal constants
`C_r, C_t > 0` such that for all `m ≥ 1` and `0 < δ ≤ ε < 1`, there exists a strong `(δ, ε)`
averaging sampler for domain `BitString m` using
`n ≤ m + C_r * max 1 (log₂(1 / δ)) * (log₂(1 / ε) + log₂(log₂(1 / δ) + 2) + 1)` random bits and
`t ≤ C_t * (1 / ε²) * max 1 (log₂(1 / δ))` samples. -/
theorem optimal_sample_sampler :
    ∃ (C_r C_t : ℝ), 0 < C_r ∧ 0 < C_t ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {δ ε : ℝ}, 0 < δ → δ ≤ ε → ε < 1 →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
          1 ≤ t ∧
          (t : ℝ) ≤ C_t * (1 / ε ^ 2) * max 1 (Real.logb 2 (1 / δ)) ∧
          (n : ℝ) ≤ (m : ℝ) + C_r * max 1 (Real.logb 2 (1 / δ)) *
            (Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1) ∧
          IsStrongAveragingSampler samp δ ε := by
  obtain ⟨Cr₀, Ct₀, C₀, hCr₀, hCt₀, hC₀, hgen⟩ := general_sampler (α := 1) zero_lt_one
  obtain ⟨C, hC, hred⟩ := one_step_reduction (α := 1) zero_lt_one
  refine ⟨max (Cr₀ + 4 + C₀) (14 * C + 24), max (2 * Ct₀) 6, by positivity, by positivity, ?_⟩
  intro m hm δ ε hδ hδε hε1
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  have hδ1 : δ < 1 := lt_of_le_of_lt hδε hε1
  set L : ℝ := max 1 (Real.logb 2 (1 / δ))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_ge : Real.logb 2 (1 / δ) ≤ L := le_max_right _ _
  have hlog_ε_nn : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε).mpr hε1.le)
  have hlog_δ_nn : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hδ).mpr hδ1.le)
  have hlog_log_nn : 0 ≤ Real.logb 2 (Real.logb 2 (1 / δ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith only [hlog_δ_nn])
  by_cases hδ2 : (2 : ℝ) ≤ 1 / δ
  · -- Main regime: `δ ≤ 1 / 2`, set `s = 2` in `general_sampler`!
    obtain ⟨n, t, samp, ht1, ht_le, hn_le, hsamp⟩ :=
      hgen hm hδ hδε hε1 le_rfl hδ2
    have hlog2_eq : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    have hL_eq : L = Real.logb 2 (1 / δ) := by
      refine max_eq_right ?_
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]; exact hδ2
    refine ⟨n, t, samp, ht1, ?_, ?_, hsamp⟩
    · calc (t : ℝ) ≤ Ct₀ * (2 / ε ^ 2) * Real.logb 2 (1 / δ) := ht_le
        _ = (2 * Ct₀) * (1 / ε ^ 2) * L := by rw [← hL_eq]; ring
        _ ≤ max (2 * Ct₀) 6 * (1 / ε ^ 2) * L := by
            have := le_max_left (2 * Ct₀) 6; gcongr
    · rw [hlog2_eq, div_one, ← hL_eq] at hn_le
      set F : ℝ := Real.logb 2 (1 / ε) + Real.logb 2 (L + 2) + 1
      have hF_eq : Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1 = F := by
        rw [← hL_eq]
      rw [hF_eq]
      have hF1 : 1 ≤ F := by
        dsimp only [F]; rw [hL_eq]; linarith only [hlog_ε_nn, hlog_log_nn]
      have hLF : L ≤ L * F := by nlinarith only [hL1, hF1]
      have h1LF : 1 ≤ L * F := by nlinarith only [hL1, hF1]
      have hmax := le_max_left (Cr₀ + 4 + C₀) (14 * C + 24)
      have h4 : (3 + 1) * L + C₀ ≤ (4 + C₀) * (L * F) := by nlinarith only [hLF, h1LF, hC₀]
      have hcomb : Cr₀ * F * L + (4 + C₀) * (L * F) = (Cr₀ + 4 + C₀) * L * F := by ring
      have hfin : (Cr₀ + 4 + C₀) * L * F ≤ max (Cr₀ + 4 + C₀) (14 * C + 24) * L * F := by
        nlinarith only [hmax, h1LF]
      linarith only [hn_le, h4, hcomb, hfin]
  · -- Boundary regime `1 / δ < 2`: compose `optimal_existing_sampler` (at `δ/2, ε/2`)
    -- with `pairwise_independence_sampler` (at `δ/2, ε/2`)!
    push Not at hδ2
    obtain ⟨d, hd1, hd_le, hcomp⟩ :=
      hred hm (δ := δ / 2) (ε := ε / 2) (by positivity) (by linarith) (by linarith)
    obtain ⟨nIn, t, sampIn, ht1, ht_le, hnIn_le, hsampIn⟩ :=
      pairwise_independence_sampler hd1 (show 0 < δ / 2 by positivity)
        (show 0 < ε / 2 by positivity)
    obtain ⟨nOut, samp, hn_tot, hsamp⟩ := (hcomp ht1 sampIn).2 hsampIn
    refine ⟨nOut + nIn, t, samp, ht1, ?_, ?_, ?_⟩
    · have h1 : 1 / (4 * (δ / 2) * (ε / 2) ^ 2) = 2 * (1 / δ) * (1 / ε ^ 2) := by ring
      rw [h1] at ht_le
      have hε2 : 1 ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
      have hmax := le_max_right (2 * Ct₀) 6
      have hprod : 2 * (1 / δ) * (1 / ε ^ 2) ≤ 4 * (1 / ε ^ 2) := by
        nlinarith only [hδ2, hε2]
      have hle6 : 4 * (1 / ε ^ 2) + 1 ≤ 6 * (1 / ε ^ 2) * L := by
        have h6 : 6 * (1 / ε ^ 2) ≤ 6 * (1 / ε ^ 2) * L := by nlinarith only [hε2, hL1]
        linarith only [hε2, h6]
      have h6m : 6 * (1 / ε ^ 2) * L ≤ max (2 * Ct₀) 6 * (1 / ε ^ 2) * L := by
        have hpos : 0 ≤ (1 / ε ^ 2) * L := by positivity
        nlinarith only [hmax, hpos]
      linarith only [ht_le, hprod, hle6, h6m]
    · have hlog_half_δ : Real.logb 2 (1 / (δ / 2)) = Real.logb 2 (1 / δ) + 1 :=
        logb_two_one_div_half hδ
      have hlog_half_ε : Real.logb 2 (1 / (ε / 2)) = Real.logb 2 (1 / ε) + 1 :=
        logb_two_one_div_half hε
      have hlog_δ_lt1 : Real.logb 2 (1 / δ) < 1 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_one]; exact hδ2
      have hlog_ε_lt1 : Real.logb 2 (1 / ε) < 1 :=
        (Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (one_div_le_one_div_of_le hδ hδε)).trans_lt hlog_δ_lt1
      have hlog_log_half : Real.logb 2 (Real.logb 2 (1 / (δ / 2)) + 2) ≤ 2 := by
        rw [hlog_half_δ]
        have h1 : Real.logb 2 (1 / δ) + 1 + 2 ≤ (2 : ℝ) ^ (2 : ℕ) := by
          have h22 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
          linarith only [hlog_δ_lt1, h22]
        exact (Real.logb_le_logb_of_le (by norm_num) (by linarith only [hlog_δ_nn]) h1).trans
          (by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num)
      have hd_bd : (d : ℝ) ≤ 5 * C := by
        rw [hlog_half_ε] at hd_le
        calc (d : ℝ) ≤ C * 5 :=
              hd_le.trans (mul_le_mul_of_nonneg_left
                (by linarith only [hlog_ε_lt1, hlog_log_half]) hC.le)
          _ = 5 * C := mul_comm C 5
      have hlog_pi : max 0 (Real.logb 2 (1 / (4 * (δ / 2) * (ε / 2) ^ 2) + 1)) ≤ 5 := by
        have h1 : 1 / (4 * (δ / 2) * (ε / 2) ^ 2) + 1 ≤ 2 ^ (5 : ℕ) := by
          have hδ_gt : (1 / 2 : ℝ) < δ := by rw [div_lt_iff₀ hδ] at hδ2; linarith
          have hε_gt : (1 / 2 : ℝ) < ε := by linarith only [hδ_gt, hδε]
          have hrew : 1 / (4 * (δ / 2) * (ε / 2) ^ 2) = 2 / (δ * ε ^ 2) := by ring
          rw [hrew]
          have hden : (1 / 8 : ℝ) < δ * ε ^ 2 := by nlinarith only [hδ_gt, hε_gt]
          have h2 : 2 / (δ * ε ^ 2) < 16 := by
            rw [div_lt_iff₀ (by positivity)]
            linarith only [hden]
          norm_num; linarith only [h2]
        refine max_le (by norm_num) ?_
        exact (Real.logb_le_logb_of_le (by norm_num) (by positivity) h1).trans
          (by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num)
      rw [hlog_half_δ] at hn_tot
      have hmax := le_max_right (Cr₀ + 4 + C₀) (14 * C + 24)
      have hfact : 1 ≤ L * (Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / δ) + 2) + 1) := by
        nlinarith only [hL1, hlog_ε_nn, hlog_log_nn]
      nlinarith only [hn_tot, hnIn_le, hd_bd, hlog_pi, hlog_δ_lt1, hC, hmax, hfact]
    · simpa [add_halves] using hsamp

end Papers.arxiv_2411_10870
