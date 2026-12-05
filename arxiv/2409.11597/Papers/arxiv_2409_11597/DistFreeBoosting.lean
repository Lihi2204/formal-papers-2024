module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Alexandre Hayderi, Caleb Koch,
   Li-Yang Tan, "The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore
   Theorem", arXiv:2409.11597, https://arxiv.org/abs/2409.11597. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.VCUpperBound
public import Papers.arxiv_2409_11597.Concentration
public import Papers.arxiv_2409_11597.Defs
public import Papers.arxiv_2409_11597.Juntas

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Complexity of Distribution-Independent Boosting (Appendix A & Section 1)

Formalization of Appendix A (`Boosting.tex`) and `fact:dist-free upper bound` (`intro.tex`) of
`arXiv:2409.11597`:
* `claim_simple_gap_smooth_part1_counterexample`: compiling counterexample showing that the literal
  "with high probability" (`δ < 1/2`) reading of Claim A.1 Part 1 fails for small `m` when
  `l ≤ C₀ γ m`, since at `γ = 1 / (C₀ m)` (even `m ≥ 4`) no randomized learner using `l ≤ 1`
  samples can succeed with probability `> 1 / 2`.
* `claim_simple_gap_smooth_part1_const_prob`: repaired Part 1 for all `m ≥ 1` and `γ ∈ (0, 1/8]`
  at constant confidence `(1 / 2) * (1 - (7/8)^(l/2))` (via sequential dominance, fixing the
  distinct-samples gap in `Boosting.tex:50`).
* `claim_simple_gap_smooth_part1_high_prob`: repaired Part 1 with arbitrary confidence `1 - δ`
  using `l = ⌈96 γ m⌉ = O(γ m)` samples once `m ≥ Ω((1 / γ³) log(4 / δ) log(1 / (γ δ)))`.
* `claim_simple_gap_smooth_part2`: Part 2 (`Ω(m)` samples required on `Unif(Fin m)` for
  accuracy `0.99`).
* `weak_sample_ge_gamma_mul_vcDim`: 10-line symmetry proof that any randomized distribution-free
  `γ`-weak learner with success probability `> 1 / 2` uses at least `γ * d` samples.
* `claim_ub_sample_cxty_strong` / `fact_dist_free_upper_bound`: combining `m ≥ γ d` with
  `CslibFrontier.MachineLearning.PACLearning.VCUpperBound` yields strong-learning sample
  complexity `O(m / γ)`.

## Main results

* `claim_simple_gap_smooth_part1_counterexample`
* `claim_simple_gap_smooth_part1_const_prob`, `claim_simple_gap_smooth_part1_high_prob`
* `claim_simple_gap_smooth_part2`
* `weak_sample_ge_gamma_mul_vcDim`
* `claim_ub_sample_cxty_strong`
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Cslib.MachineLearning.PACLearning
open scoped BigOperators ENNReal NNReal

/-! ### Memorization weak learner and sequential dominance (`claim:simple-gap-smooth`) -/

/-- The randomized memorization learner of Appendix A (`Boosting.tex`): given a labeled sample
`S : Fin l → α × Bool` and a random table `ω : α → Bool`, outputs the observed label on any seen
point and `ω x` on unseen points. -/
@[expose] noncomputable def memLearner {α : Type*} [DecidableEq α] {l : ℕ}
    (ω : α → Bool) (S : Fin l → α × Bool) (x : α) : Bool :=
  if h : ∃ j : Fin l, (S j).1 = x then (S (Classical.choose h)).2 else ω x

/-- On any seen point of a realizable sample, `memLearner` matches the target concept `f`. -/
theorem memLearner_eq_of_mem {α : Type*} [DecidableEq α] {l : ℕ}
    (ω : α → Bool) (f : α → Bool) (S : Fin l → α) {x : α} (hx : ∃ j : Fin l, S j = x) :
    memLearner ω (fun j => (S j, f (S j))) x = f x := by
  unfold memLearner
  simp only [hx, ↓reduceDIte]
  exact congrArg f (Classical.choose_spec hx)

/-- Shared Fubini upper bound: if `pmfProb Uf (p ω S) ≤ c` for every `(ω, S)`, then averaging over
`f ~ Uf` and `(ω, S) ~ Q × Dl` is at most `c`. -/
private theorem sum_pmfProb_le_of_avg {α β Ω : Type*} [Fintype α] [Fintype β] [Fintype Ω]
    (Uf : PMF α) (Q : PMF Ω) (Dl : PMF β) (p : Ω → β → α → Prop)
    [∀ ω S f, Decidable (p ω S f)]
    {c : ℝ} (havg : ∀ ω S, pmfProb Uf (p ω S) ≤ c) :
    ∑ f : α, (Uf f).toReal * (∑ ω : Ω, (Q ω).toReal * pmfProb Dl (fun S => p ω S f)) ≤ c := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ ω : Ω, ∑ f : α, (Uf f).toReal * ((Q ω).toReal * pmfProb Dl (fun S => p ω S f))
      = ∑ ω : Ω, (Q ω).toReal * ∑ S : β, (Dl S).toReal * pmfProb Uf (p ω S) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp_rw [pmfProb_eq_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        refine Finset.sum_congr rfl fun f _ => by ring
    _ ≤ ∑ ω : Ω, (Q ω).toReal * ∑ S : β, (Dl S).toReal * c :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_left (havg ω S) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
    _ = c := by
        simp_rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- **Counterexample to the literal high-probability small-`m` reading of Claim A.1 Part 1
(`claim:simple-gap-smooth`)**: for every `C₀ ≥ 1` and every even `m ≥ 4`, setting
`γ = 1 / (C₀ * m)`, no randomized learner using `l ≤ C₀ * γ * m` samples can `γ`-weak learn all
Boolean functions on `Fin m` over the uniform distribution with success probability `> 1 / 2`
(let alone `0.99`). -/
theorem claim_simple_gap_smooth_part1_counterexample (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (m : ℕ) (hm4 : 4 ≤ m) (hmeven : Even m) :
    let γ : ℝ := 1 / (C₀ * (m : ℝ))
    0 < γ ∧ γ ≤ 1 / 4 ∧
    ∀ {Ω : Type*} [Fintype Ω] (Q : PMF Ω) (l : ℕ)
      (A : Ω → (Fin l → Fin m × Bool) → (Fin m → Bool)),
      (l : ℝ) ≤ C₀ * γ * (m : ℝ) →
      ¬ IsDistWeakLearner (@PMF.uniformOfFintype (Fin m) _ ⟨⟨0, by omega⟩⟩)
          Q Set.univ l γ (1 / 4 : ℝ) A := by
  intro γ
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hγpos : 0 < γ := by dsimp [γ]; positivity
  have hγ4 : γ ≤ 1 / 4 := by
    dsimp [γ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    nlinarith
  refine ⟨hγpos, hγ4, fun {Ω} _ Q l A hl hlearn => ?_⟩
  -- Since `C₀ * γ * m = 1`, we have `l ≤ 1`.
  have hl1 : l ≤ 1 := by
    have h1 : C₀ * γ * (m : ℝ) = 1 := by dsimp [γ]; field_simp
    rw [h1] at hl
    exact_mod_cast hl
  -- Average success probability over uniform random `f : Fin m → Bool`.
  let Uf : PMF (Fin m → Bool) := PMF.uniformOfFintype (Fin m → Bool)
  let D : PMF (Fin m) := PMF.uniformOfFintype (Fin m)
  let Dl : PMF (Fin l → Fin m) := Cslib.Probability.PMF.pi (fun _ : Fin l => D)
  -- For every fixed `ω : Ω` and `S : Fin l → Fin m`, averaging over `f` gives success prob `≤ 1/2`.
  have havg_f (ω : Ω) (S : Fin l → Fin m) :
      pmfProb Uf (fun f => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ) ≤ 1 / 2 := by
    -- Let `T = range S` (`|T| ≤ l ≤ 1`). Flipping `f` outside `T` preserves the sample `(S j, f (S
    -- j))`.
    let T : Finset (Fin m) := Finset.univ.image S
    have hTcard : T.card ≤ 1 := (Finset.card_image_le).trans (by simpa using hl1)
    let flip (f : Fin m → Bool) : Fin m → Bool := fun x => if x ∈ T then f x else !f x
    have hflip_invol : Function.Involutive flip := fun f => by
      funext x; dsimp [flip]; split_ifs <;> simp
    let eFlip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := flip, invFun := flip, left_inv := hflip_invol, right_inv := hflip_invol }
    have heFlip (f : Fin m → Bool) (x : Fin m) : eFlip f x = flip f x := rfl
    have hsame_sample (f : Fin m → Bool) :
        (fun j : Fin l => (S j, (eFlip f) (S j))) = fun j => (S j, f (S j)) := by
      funext j
      have hj : S j ∈ T := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      simp [heFlip, flip, hj]
    -- Show that for every `f`, at most one of `f` and `eFlip f` has `distPMF ≤ 1/2 - γ`
    -- (i.e. `advantage ≥ 2 * γ`).
    have hdisj (f : Fin m → Bool) :
        ¬ (distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ ∧
          distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤ 1 / 2 - γ) := by
      rintro ⟨h1, h2⟩
      rw [hsame_sample] at h2
      set h := A ω (fun j => (S j, f (S j)))
      have ha1 : 2 * γ ≤ advantage D f h := by
        rw [distPMF_eq_half_mul_one_sub_advantage] at h1; linarith
      have ha2 : 2 * γ ≤ advantage D (eFlip f) h := by
        rw [distPMF_eq_half_mul_one_sub_advantage] at h2; linarith
      -- Compute `advantage D f h + advantage D (eFlip f) h = (2 / m) * ∑_{x ∈ T} h(x) f(x) ≤ 2 *
      -- |T| / m`.
      have hsum_adv : advantage D f h + advantage D (eFlip f) h ≤ 2 * (T.card : ℝ) / (m : ℝ) := by
        unfold D; simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
        rw [← Finset.sum_add_distrib]
        have hpt (x : Fin m) :
            (PMF.uniformOfFintype (Fin m) x).toReal * (signVal (h x) * signVal (f x)) +
              (PMF.uniformOfFintype (Fin m) x).toReal * (signVal (h x) * signVal (eFlip f x)) ≤
              if x ∈ T then 2 / (m : ℝ) else 0 := by
          simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Fintype.card_fin]
          by_cases hx : x ∈ T
          · simp only [hx, ↓reduceIte, heFlip, flip]
            have hle1 : signVal (h x) * signVal (f x) ≤ 1 := by
              cases h x <;> cases f x <;> norm_num [signVal]
            rw [inv_eq_one_div]
            have h1 : 1 / (m : ℝ) * (signVal (h x) * signVal (f x)) ≤ 1 / (m : ℝ) := by
              nlinarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
            linarith [show 1 / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) by ring]
          · simp only [hx, ↓reduceIte, heFlip, flip, signVal_not]
            ring_nf; exact le_rfl
        refine (Finset.sum_le_sum fun x _ => hpt x).trans_eq ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring
      -- If `T.card = 0`, `2 * γ + 2 * γ ≤ 0`, impossible.
      -- If `T.card = 1`, `advantage D f h = (a_T + W) / m` with `W` an odd integer (`m - 1` is
      -- odd!),
      -- so `W + (-W) = 0` and BOTH `a_T + W > 0` and `a_T - W > 0` forces `|W| < 1`, impossible
      -- since `W` is odd!
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hTcard with hT0 | hT1
      · rw [hT0, Nat.cast_zero] at hsum_adv
        simp only [mul_zero, zero_div] at hsum_adv
        linarith
      · -- `T.card = 1` and `m` is even, so `∑_{x ∉ T} signVal(h x) * signVal(f x)` is odd.
        obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hT1
        set W : ℝ := ∑ x ∈ Finset.univ.erase x₀, signVal (h x) * signVal (f x)
        have hW_odd : ∃ z : ℤ, W = 2 * (z : ℝ) + 1 := by
          -- Count `x ∈ univ.erase x₀` where `h x = f x`.
          let k_eq := (Finset.univ.erase x₀).filter (fun x => h x = f x)
          have hW_eq : W = 2 * (k_eq.card : ℝ) - ((m - 1 : ℕ) : ℝ) := by
            have hpt (x : Fin m) : signVal (h x) * signVal (f x) =
                (if h x = f x then (2 : ℝ) else 0) - 1 := by
              cases h x <;> cases f x <;> norm_num [signVal]
            dsimp [W]
            simp_rw [hpt]
            rw [Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ x₀),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
              mul_zero, add_zero]
            ring
          obtain ⟨r, hr⟩ := hmeven
          have hm1 : ((m - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
            have : m - 1 + 1 = r + r := by omega
            have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (r : ℝ) + (r : ℝ) := by exact_mod_cast this
            linarith
          refine ⟨(k_eq.card : ℤ) - (r : ℤ), ?_⟩
          rw [hW_eq, hm1]
          push_cast; ring
        have ha1_eq : advantage D f h = (signVal (h x₀) * signVal (f x₀) + W) / (m : ℝ) := by
          unfold D; simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
          simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Fintype.card_fin, inv_mul_eq_div]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), ← Finset.sum_div, ← add_div]
        have ha2_eq : advantage D (eFlip f) h =
          (signVal (h x₀) * signVal (f x₀) - W) / (m : ℝ) := by
          unfold D; simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
          simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Fintype.card_fin, inv_mul_eq_div]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), ← Finset.sum_div, ← add_div]
          congr 1
          have hx0_in : x₀ ∈ T := by rw [hx₀]; simp
          have h0 : eFlip f x₀ = f x₀ := by simp [heFlip, flip, hx0_in]
          rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun x hx => ?_
          have hnot : x ∉ T := by rw [hx₀]; simpa using (Finset.mem_erase.mp hx).1
          simp [heFlip, flip, hnot, signVal_not]
        rw [ha1_eq] at ha1
        rw [ha2_eq] at ha2
        have hpos1 : 0 < signVal (h x₀) * signVal (f x₀) + W := by
          have : 0 < 2 * γ * (m : ℝ) := by positivity
          have := (le_div_iff₀ hmpos).mp ha1
          linarith
        have hpos2 : 0 < signVal (h x₀) * signVal (f x₀) - W := by
          have : 0 < 2 * γ * (m : ℝ) := by positivity
          have := (le_div_iff₀ hmpos).mp ha2
          linarith
        have habs_s : signVal (h x₀) * signVal (f x₀) ≤ 1 := by
          cases h x₀ <;> cases f x₀ <;> norm_num [signVal]
        obtain ⟨z, hz⟩ := hW_odd
        have hlt1 : |W| < 1 := by rw [abs_lt]; constructor <;> linarith
        rw [hz] at hlt1
        have hlt_int : -1 < 2 * z + 1 ∧ 2 * z + 1 < 1 := by
          rw [abs_lt] at hlt1
          exact ⟨by exact_mod_cast hlt1.1, by exact_mod_cast hlt1.2⟩
        omega
    -- Summing indicator over `f` and `eFlip f` gives `2 * prob ≤ 1`.
    have hpair :
        pmfProb Uf (fun f => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ) +
          pmfProb Uf (fun f => distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤
            1 / 2 - γ) ≤ 1 := by
      simp only [pmfProb_eq_sum]
      rw [← Finset.sum_add_distrib]
      calc ∑ f : Fin m → Bool,
            ((Uf f).toReal * (if distPMF D f (A ω (fun j => (S j, f (S j)))) ≤
              1 / 2 - γ then 1 else 0) +
              (Uf f).toReal * (if distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤
                1 / 2 - γ then 1 else 0))
          ≤ ∑ f : Fin m → Bool, (Uf f).toReal := by
            refine Finset.sum_le_sum fun f _ => ?_
            have := hdisj f
            by_cases h1 : distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ
            · have h2 : ¬ distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤ 1 / 2 - γ :=
                fun h2 => this ⟨h1, h2⟩
              simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, add_zero, le_refl]
            · by_cases h2 : distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤ 1 / 2 - γ
              · simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, zero_add, le_refl]
              · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, ENNReal.toReal_nonneg]
        _ = 1 := Cslib.Probability.PMF.sum_toReal Uf
    have hsym :
        pmfProb Uf (fun f => distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤
          1 / 2 - γ) =
          pmfProb Uf (fun f => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ) := by
      unfold Uf; simp only [pmfProb_eq_sum]
      simp only [PMF.uniformOfFintype_apply]
      exact Fintype.sum_equiv eFlip _ _ fun _ => rfl
    linarith
  -- Now average the learner's guarantee over `f ~ Uf`.
  have hge :
      3 / 4 ≤ ∑ f : Fin m → Bool, (Uf f).toReal *
        (∑ ω : Ω, (Q ω).toReal *
          pmfProb Dl (fun S => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ)) := by
    have h1 : ∀ f : Fin m → Bool,
        (3 / 4 : ℝ) ≤ ∑ ω : Ω, (Q ω).toReal *
          pmfProb Dl (fun S => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ) := by
      intro f
      have hf := hlearn f (Set.mem_univ f)
      linarith
    calc (3 / 4 : ℝ) = ∑ f : Fin m → Bool, (Uf f).toReal * (3 / 4 : ℝ) := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (h1 f) ENNReal.toReal_nonneg
  have hle :
      ∑ f : Fin m → Bool, (Uf f).toReal *
        (∑ ω : Ω, (Q ω).toReal *
          pmfProb Dl (fun S => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ)) ≤
            1 / 2 :=
    sum_pmfProb_le_of_avg Uf Q Dl
      (fun ω S f => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ) havg_f
  linarith

/-- Sequential hit counter used in the sequential-dominance proof of `mem_sample_mass_tail`. -/
private noncomputable def memHits {m : ℕ} (G : Finset (Fin m)) (D : PMF (Fin m)) (γ : ℝ) :
    ∀ {t : ℕ}, (Fin t → Fin m) → ℕ
  | 0, _ => 0
  | t + 1, S =>
    let S₀ : Fin t → Fin m := fun j => S j.castSucc
    let T₀ : Finset (Fin m) := Finset.univ.image S₀
    memHits G D γ S₀ +
      if 2 * γ ≤ (∑ x ∈ T₀, (D x).toReal) ∨ (S (Fin.last t) ∈ G ∧ S (Fin.last t) ∉ T₀)
      then 1 else 0

/-- **Sequential-dominance mass bound for Appendix A**: drawing `l` i.i.d. points from *any*
distribution `D` on `Fin m` (`m ≥ 1`), for `γ ∈ (0, 1 / 8]`, the probability that the observed
sample covers `D`-mass less than `2 * γ` is at most `2^(4 γ m) * (7 / 8)^l`. -/
theorem mem_sample_mass_tail {m l : ℕ} (hm : 1 ≤ m) (D : PMF (Fin m)) {γ : ℝ}
    (hγ8 : γ ≤ 1 / 8) :
    let massOf (T : Finset (Fin m)) : ℝ := ∑ x ∈ T, (D x).toReal
    pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin l => D))
      (fun S => massOf (Finset.univ.image S) < 2 * γ) ≤
      (2 : ℝ) ^ (4 * γ * (m : ℝ)) * (7 / 8 : ℝ) ^ l := by
  intro massOf
  let G : Finset (Fin m) := Finset.univ.filter fun x => 1 / (2 * (m : ℝ)) ≤ (D x).toReal
  -- First, `D(G) ≥ 1 / 2` because `D(Gᶜ) < m * (1 / (2 m)) = 1 / 2`.
  have hDG : 1 / 2 ≤ massOf G := by
    have hcomp : massOf (Finset.univ \ G) ≤ 1 / 2 := by
      calc ∑ x ∈ Finset.univ \ G, (D x).toReal
          ≤ ∑ _x ∈ Finset.univ \ G, (1 / (2 * (m : ℝ))) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hnot : x ∉ G := (Finset.mem_sdiff.mp hx).2
            have := mt (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩) hnot
            exact le_of_not_ge this
        _ = ((Finset.univ \ G).card : ℝ) * (1 / (2 * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (1 / (2 * (m : ℝ))) := by
            gcongr
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
        _ = 1 / 2 := by
            have hmne : (m : ℝ) ≠ 0 := by positivity
            field_simp
    have htot : massOf G + massOf (Finset.univ \ G) = 1 := by
      dsimp [massOf]
      rw [← Finset.sum_union Finset.sdiff_disjoint.symm]
      have hu : G ∪ (Finset.univ \ G) = Finset.univ := by ext x; simp
      rw [hu, Cslib.Probability.PMF.sum_toReal]
    linarith
  -- Define sequential hit count `memHits G D γ`: number of steps `t < l` where
  -- `massOf (image (S |_{<t})) ≥ 2 * γ` OR `S t ∈ G \ image (S |_{<t})`.
  let prefixImg : ∀ {t : ℕ}, (Fin t → Fin m) → Finset (Fin m) := fun S => Finset.univ.image S
  -- Key MGF induction: `𝔼_{S ~ D^t}[2^(-memHits G D γ S)] ≤ (7 / 8)^t`.
  have hmgf : ∀ t : ℕ,
      pmfExpect (Cslib.Probability.PMF.pi (fun _ : Fin t => D))
        (fun S => (2 : ℝ)⁻¹ ^ memHits G D γ S) ≤ (7 / 8 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
      simp [pmfExpect_eq_sum, memHits]
    | succ t ih =>
      -- Factor `D^{t+1}` into `D^t` (prefix `S₀`) and `D` (last coordinate `x`).
      let eSnoc : (Fin (t + 1) → Fin m) ≃ (Fin t → Fin m) × Fin m :=
        { toFun := fun S => (fun j => S j.castSucc, S (Fin.last t))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun S => by
            funext j
            refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
          right_inv := fun ⟨S₀,
            x⟩ => Prod.ext (funext fun j => by simp [Fin.snoc_castSucc]) (by simp) }
      have heSnoc (S₀ : Fin t → Fin m) (x : Fin m) : eSnoc.symm (S₀, x) = Fin.snoc S₀ x := rfl
      have hfactor :
          pmfExpect (Cslib.Probability.PMF.pi (fun _ : Fin (t + 1) => D))
            (fun S => (2 : ℝ)⁻¹ ^ memHits G D γ S) =
          ∑ S₀ : Fin t → Fin m, (Cslib.Probability.PMF.pi (fun _ : Fin t => D) S₀).toReal *
            ((2 : ℝ)⁻¹ ^ memHits G D γ S₀ *
              ∑ x : Fin m, (D x).toReal *
                (if (2 * γ ≤ massOf (prefixImg S₀) ∨ (x ∈ G ∧
                  x ∉ prefixImg S₀)) then (2 : ℝ)⁻¹ else 1)) := by
        simp only [pmfExpect_eq_sum]
        rw [← eSnoc.symm.sum_comp]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun S₀ _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hpi :
            (Cslib.Probability.PMF.pi (fun _ : Fin (t + 1) => D) (Fin.snoc S₀ x)).toReal =
              (Cslib.Probability.PMF.pi (fun _ : Fin t => D) S₀).toReal * (D x).toReal := by
          rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Cslib.Probability.PMF.pi_apply,
            ENNReal.toReal_prod, Fin.prod_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        have hhit : memHits G D γ (Fin.snoc S₀ x) =
            memHits G D γ S₀ + if (2 * γ ≤ massOf (prefixImg S₀) ∨ (x ∈ G ∧
              x ∉ prefixImg S₀)) then 1 else 0 := by
          simp only [memHits, Fin.snoc_castSucc, Fin.snoc_last]
          rfl
        rw [heSnoc, hpi, hhit, pow_add]
        split_ifs <;> simp <;> ring
      rw [hfactor]
      -- For every `S₀`, the inner sum over `x` is at most `7 / 8`.
      have hstep (S₀ : Fin t → Fin m) :
          ∑ x : Fin m, (D x).toReal *
            (if (2 * γ ≤ massOf (prefixImg S₀) ∨ (x ∈ G ∧
              x ∉ prefixImg S₀)) then (2 : ℝ)⁻¹ else 1) ≤
          7 / 8 := by
        by_cases hM : 2 * γ ≤ massOf (prefixImg S₀)
        · simp only [hM, true_or, ↓reduceIte, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
            one_mul]
          norm_num
        · have hMlt : massOf (prefixImg S₀) < 2 * γ := not_le.mp hM
          have hGrem : 1 / 4 ≤ massOf (G \ prefixImg S₀) := by
            have hsub : massOf G ≤ massOf (G \ prefixImg S₀) + massOf (prefixImg S₀) := by
              dsimp [massOf]
              have h1 : G ⊆ (G \ prefixImg S₀) ∪ prefixImg S₀ := fun x hx => by
                by_cases h : x ∈ prefixImg S₀
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
              calc ∑ x ∈ G, (D x).toReal
                  ≤ ∑ x ∈ (G \ prefixImg S₀) ∪ prefixImg S₀, (D x).toReal :=
                    Finset.sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => ENNReal.toReal_nonneg
                _ = (∑ x ∈ G \ prefixImg S₀, (D x).toReal) + ∑ x ∈ prefixImg S₀, (D x).toReal :=
                    Finset.sum_union Finset.sdiff_disjoint
            linarith
          have heq :
              (∑ x : Fin m, (D x).toReal *
                (if (2 * γ ≤ massOf (prefixImg S₀) ∨ (x ∈ G ∧
                  x ∉ prefixImg S₀)) then (2 : ℝ)⁻¹ else 1)) =
              1 - (1 / 2 : ℝ) * massOf (G \ prefixImg S₀) := by
            have hpt (x : Fin m) :
                (D x).toReal * (if (2 * γ ≤ massOf (prefixImg S₀) ∨ (x ∈ G ∧
                  x ∉ prefixImg S₀)) then (2 : ℝ)⁻¹ else 1) =
                  (D x).toReal -
                    (1 / 2 : ℝ) * (if x ∈ G \ prefixImg S₀ then (D x).toReal else 0) := by
              simp only [hM, false_or, Finset.mem_sdiff]
              split_ifs <;> ring
            simp_rw [hpt, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal,
              ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
            rfl
          rw [heq]
          linarith
      calc ∑ S₀ : Fin t → Fin m, (Cslib.Probability.PMF.pi (fun _ : Fin t => D) S₀).toReal *
              ((2 : ℝ)⁻¹ ^ memHits G D γ S₀ *
                ∑ x : Fin m, (D x).toReal *
                  (if (2 * γ ≤ massOf (prefixImg S₀) ∨ (x ∈ G ∧
                    x ∉ prefixImg S₀)) then (2 : ℝ)⁻¹ else 1))
          ≤ ∑ S₀ : Fin t → Fin m, (Cslib.Probability.PMF.pi (fun _ : Fin t => D) S₀).toReal *
              ((2 : ℝ)⁻¹ ^ memHits G D γ S₀ * (7 / 8)) := by
            refine Finset.sum_le_sum fun S₀ _ =>
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hstep S₀) (by positivity)) ENNReal.toReal_nonneg
        _ = (7 / 8 : ℝ) * pmfExpect (Cslib.Probability.PMF.pi (fun _ : Fin t => D))
              (fun S₀ => (2 : ℝ)⁻¹ ^ memHits G D γ S₀) := by
            simp only [pmfExpect_eq_sum]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S₀ _ => by ring
        _ ≤ (7 / 8 : ℝ) * (7 / 8 : ℝ) ^ t := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (7 / 8 : ℝ) ^ (t + 1) := by rw [pow_succ']
  -- Deterministic growth lemma: if `massOf (prefixImg S) < 2 * γ`, then
  -- `memHits G D γ S < 4 * γ * m`.
  have hdet : ∀ (t : ℕ) (S : Fin t → Fin m),
      massOf (prefixImg S) < 2 * γ →
        ((memHits G D γ S : ℝ) / (2 * (m : ℝ)) ≤ massOf (prefixImg S)) := by
    intro t
    induction t with
    | zero =>
      intro S _; simp [memHits, massOf, prefixImg]
    | succ t ih =>
      intro S hlt
      let S₀ : Fin t → Fin m := fun j => S j.castSucc
      have hsub : prefixImg S₀ ⊆ prefixImg S := by
        intro y hy
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, rfl⟩
      have hmono : massOf (prefixImg S₀) ≤ massOf (prefixImg S) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg
      have hlt₀ : massOf (prefixImg S₀) < 2 * γ := lt_of_le_of_lt hmono hlt
      have ih₀ := ih S₀ hlt₀
      dsimp only [memHits]
      have hnot_ge :
          ¬ (2 * γ ≤ ∑ x ∈ Finset.univ.image (fun j : Fin t => S j.castSucc), (D x).toReal) :=
        not_le.mpr hlt₀
      simp only [hnot_ge, false_or]
      split_ifs with hnew
      · -- `S (Fin.last t) ∈ G` and `∉ prefixImg S₀`, so mass increases by `≥ 1 / (2 * m)`!
        have hmem_last : S (Fin.last t) ∈ prefixImg S :=
          Finset.mem_image.mpr ⟨Fin.last t, Finset.mem_univ _, rfl⟩
        have hdisj : Disjoint (prefixImg S₀) {S (Fin.last t)} := by
          rw [Finset.disjoint_singleton_right]; exact hnew.2
        have hsub2 : prefixImg S₀ ∪ {S (Fin.last t)} ⊆ prefixImg S :=
          Finset.union_subset hsub (Finset.singleton_subset_iff.mpr hmem_last)
        have hinc : massOf (prefixImg S₀) + (D (S (Fin.last t))).toReal ≤ massOf (prefixImg S) := by
          dsimp [massOf]
          calc (∑ x ∈ prefixImg S₀, (D x).toReal) + (D (S (Fin.last t))).toReal
              = ∑ x ∈ prefixImg S₀ ∪ {S (Fin.last t)}, (D x).toReal := by
                rw [Finset.sum_union hdisj, Finset.sum_singleton]
            _ ≤ ∑ x ∈ prefixImg S, (D x).toReal :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => ENNReal.toReal_nonneg
        have hGval : 1 / (2 * (m : ℝ)) ≤ (D (S (Fin.last t))).toReal :=
          (Finset.mem_filter.mp hnew.1).2
        push_cast
        rw [add_div]
        linarith
      · exact ih₀.trans hmono
  -- Markov's inequality on `2^(-memHits G D γ S)`.
  have hmarkov :
      (2 : ℝ) ^ (-(4 * γ * (m : ℝ))) *
        pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin l => D))
          (fun S => massOf (Finset.univ.image S) < 2 * γ) ≤
      pmfExpect (Cslib.Probability.PMF.pi (fun _ : Fin l => D))
        (fun S => (2 : ℝ)⁻¹ ^ memHits G D γ S) := by
    simp only [pmfProb_eq_sum, pmfExpect_eq_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with hlt
    · rw [mul_one]
      have hhits : (memHits G D γ S : ℝ) ≤ 4 * γ * (m : ℝ) := by
        have h := hdet l S hlt
        have hm2 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
        have hle := (div_le_iff₀ hm2).mp h
        dsimp only [prefixImg] at hle
        nlinarith
      rw [show (2 : ℝ)⁻¹ ^ memHits G D γ S = (2 : ℝ) ^ (-(memHits G D γ S : ℝ)) by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · rw [mul_zero]; positivity
  have h1 := hmarkov.trans (hmgf l)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(4 * γ * (m : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 := (le_div_iff₀' hpos).mpr h1
  refine h2.trans_eq ?_
  rw [Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]

/-- **Claim A.1 Part 1 (repaired, all `m ≥ 1`, constant confidence)**: for every `m ≥ 1`,
`γ ∈ (0, 1 / 8]`, `l ≥ ⌈48 γ m⌉`, and *any* distribution `D` on `Fin m`, the memorization learner
`memLearner` achieves accuracy `1 / 2 + γ` with probability at least
`(1 / 2) * (1 - (7 / 8) ^ (l / 2))`. -/
theorem claim_simple_gap_smooth_part1_const_prob {m l : ℕ} (hm : 1 ≤ m) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hl : (48 : ℝ) * γ * (m : ℝ) ≤ (l : ℝ)) (D : PMF (Fin m)) :
    let Q : PMF (Fin m → Bool) := PMF.uniformOfFintype (Fin m → Bool)
    ∀ f : Fin m → Bool,
      (1 / 2 : ℝ) * (1 - (7 / 8 : ℝ) ^ (l / 2)) ≤
        ∑ ω : Fin m → Bool, (Q ω).toReal *
          pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin l => D))
            (fun S => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ) := by
  intro Q f
  -- First bound the mass tail by `(7 / 8)^(l / 2)`.
  have htail :
      pmfProb (Cslib.Probability.PMF.pi (fun _ : Fin l => D))
        (fun S => (∑ x ∈ Finset.univ.image S, (D x).toReal) < 2 * γ) ≤
        (7 / 8 : ℝ) ^ (l / 2) := by
    refine (mem_sample_mass_tail hm D hγ8).trans ?_
    have h26 : (2 : ℝ) * (7 / 8 : ℝ) ^ 6 ≤ 1 := by norm_num
    -- `4 * γ * m ≤ l / 12` and `l / 2 + 6 * (4 * γ * m) ≤ l`.
    have hexp : (2 : ℝ) ^ (4 * γ * (m : ℝ)) ≤ (8 / 7 : ℝ) ^ (6 * (4 * γ * (m : ℝ))) := by
      have hbase : (2 : ℝ) ≤ (8 / 7 : ℝ) ^ (6 : ℝ) := by norm_num
      calc (2 : ℝ) ^ (4 * γ * (m : ℝ))
          ≤ ((8 / 7 : ℝ) ^ (6 : ℝ)) ^ (4 * γ * (m : ℝ)) :=
            Real.rpow_le_rpow (by norm_num) hbase (by positivity)
        _ = (8 / 7 : ℝ) ^ (6 * (4 * γ * (m : ℝ))) := by rw [← Real.rpow_mul (by norm_num)]
    have hrem : (6 : ℝ) * (4 * γ * (m : ℝ)) + ((l / 2 : ℕ) : ℝ) ≤ (l : ℝ) := by
      have hdiv : ((l / 2 : ℕ) : ℝ) ≤ (l : ℝ) / 2 := by
        have : 2 * (l / 2) ≤ l := Nat.mul_div_le l 2
        have h' : (2 : ℝ) * ((l / 2 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast this
        linarith
      linarith
    have hpow : (7 / 8 : ℝ) ^ l = (7 / 8 : ℝ) ^ (l : ℝ) := (Real.rpow_natCast _ _).symm
    have hpow2 : (7 / 8 : ℝ) ^ (l / 2) = (7 / 8 : ℝ) ^ ((l / 2 : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    rw [hpow, hpow2]
    calc (2 : ℝ) ^ (4 * γ * (m : ℝ)) * (7 / 8 : ℝ) ^ (l : ℝ)
        ≤ (8 / 7 : ℝ) ^ (6 * (4 * γ * (m : ℝ))) * (7 / 8 : ℝ) ^ (l : ℝ) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = (7 / 8 : ℝ) ^ ((l : ℝ) - 6 * (4 * γ * (m : ℝ))) := by
          rw [show (8 / 7 : ℝ) = (7 / 8 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ ≤ (7 / 8 : ℝ) ^ ((l / 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  -- For every fixed sample `S` with `massOf(image S) ≥ 2 * γ`, averaging over `ω ~ Q` succeeds with
  -- prob `≥ 1/2`.
  have hsym_ω (S : Fin l → Fin m)
      (hS : 2 * γ ≤ ∑ x ∈ Finset.univ.image S, (D x).toReal) :
      (1 / 2 : ℝ) ≤ pmfProb Q (fun ω => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤
        1 / 2 - γ) := by
    let T := Finset.univ.image S
    let flip (ω : Fin m → Bool) : Fin m → Bool := fun x => !ω x
    have hflip_invol : Function.Involutive flip := fun ω => by funext x; simp [flip]
    let eFlip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := flip, invFun := flip, left_inv := hflip_invol, right_inv := hflip_invol }
    have heFlip (ω : Fin m → Bool) (x : Fin m) : eFlip ω x = flip ω x := rfl
    have hgood (ω : Fin m → Bool) :
        distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ ∨
          distPMF D f (memLearner (eFlip ω) (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ := by
      -- Sum of advantages of `ω` and `eFlip ω` is `2 * massOf T ≥ 4 * γ`!
      have hsum :
          advantage D f (memLearner ω (fun j => (S j, f (S j)))) +
            advantage D f (memLearner (eFlip ω) (fun j => (S j, f (S j)))) =
          2 * ∑ x ∈ T, (D x).toReal := by
        simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        have hsplit (x : Fin m) :
            (D x).toReal * (signVal (memLearner ω (fun j => (S j, f (S j))) x) * signVal (f x)) +
              (D x).toReal * (signVal (memLearner (eFlip ω) (fun j => (S j,
                f (S j))) x) * signVal (f x)) =
            if x ∈ T then 2 * (D x).toReal else 0 := by
          by_cases hx : x ∈ T
          · have hex : ∃ j : Fin l, S j = x := by
              obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨j, rfl⟩
            simp only [hx, ↓reduceIte, memLearner_eq_of_mem ω f S hex,
              memLearner_eq_of_mem (eFlip ω) f S hex, signVal_mul_self]
            ring
          · have hno : ¬ ∃ j : Fin l, S j = x := by
              rintro ⟨j, rfl⟩; exact hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
            simp only [hx, ↓reduceIte, memLearner, hno, ↓reduceDIte, heFlip, flip, signVal_not]
            ring
        simp_rw [hsplit, Finset.sum_ite_mem, Finset.univ_inter]
      rw [distPMF_eq_half_mul_one_sub_advantage, distPMF_eq_half_mul_one_sub_advantage]
      by_contra hboth
      push Not at hboth
      linarith
    have hpair :
        pmfProb Q (fun ω => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ) +
          pmfProb Q (fun ω => distPMF D f (memLearner (eFlip ω) (fun j => (S j, f (S j)))) ≤
            1 / 2 - γ) ≥ 1 := by
      simp only [pmfProb_eq_sum]
      rw [← Finset.sum_add_distrib]
      calc (1 : ℝ) = ∑ ω : Fin m → Bool, (Q ω).toReal := (Cslib.Probability.PMF.sum_toReal Q).symm
        _ ≤ ∑ ω : Fin m → Bool,
            ((Q ω).toReal * (if distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤
              1 / 2 - γ then 1 else 0) +
              (Q ω).toReal * (if distPMF D f (memLearner (eFlip ω) (fun j => (S j, f (S j)))) ≤
                1 / 2 - γ then 1 else 0)) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rcases hgood ω with h1 | h2
          · simp only [h1, ↓reduceIte, mul_one]
            have : (0 : ℝ) ≤ (Q ω).toReal *
                (if distPMF D f (memLearner (eFlip ω) (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ
                  then 1 else 0) := by split_ifs <;> positivity
            linarith
          · simp only [h2, ↓reduceIte, mul_one]
            have : (0 : ℝ) ≤ (Q ω).toReal *
                (if distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ
                  then 1 else 0) := by split_ifs <;> positivity
            linarith
    have hsym :
        pmfProb Q (fun ω => distPMF D f (memLearner (eFlip ω) (fun j => (S j, f (S j)))) ≤
          1 / 2 - γ) =
          pmfProb Q (fun ω => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤
            1 / 2 - γ) := by
      unfold Q; simp only [pmfProb_eq_sum]
      simp only [PMF.uniformOfFintype_apply]
      exact Fintype.sum_equiv eFlip _ _ fun _ => rfl
    linarith
  -- Average `hsym_ω` over samples `S ~ D^l`.
  set Dl := Cslib.Probability.PMF.pi (fun _ : Fin l => D)
  have hswap :
      (∑ ω : Fin m → Bool, (Q ω).toReal *
        pmfProb Dl (fun S => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ)) =
      ∑ S : Fin l → Fin m, (Dl S).toReal *
        pmfProb Q (fun ω => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ) := by
    simp only [pmfProb_eq_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun ω _ => by ring
  rw [hswap]
  have hgood_prob :
      1 - (7 / 8 : ℝ) ^ (l / 2) ≤
        pmfProb Dl (fun S => 2 * γ ≤ ∑ x ∈ Finset.univ.image S, (D x).toReal) := by
    have htot :
        pmfProb Dl (fun S => (∑ x ∈ Finset.univ.image S, (D x).toReal) < 2 * γ) +
          pmfProb Dl (fun S => 2 * γ ≤ ∑ x ∈ Finset.univ.image S, (D x).toReal) = 1 := by
      simp only [pmfProb_eq_sum]
      rw [← Finset.sum_add_distrib]
      have hpt (S : Fin l → Fin m) :
          (Dl S).toReal * (if (∑ x ∈ Finset.univ.image S,
            (D x).toReal) < 2 * γ then (1 : ℝ) else 0) +
            (Dl S).toReal * (if 2 * γ ≤ ∑ x ∈ Finset.univ.image S, (D x).toReal then 1 else 0) =
          (Dl S).toReal := by
        by_cases h : (∑ x ∈ Finset.univ.image S, (D x).toReal) < 2 * γ
        · simp [h, not_le.mpr h]
        · simp [h, not_lt.mp h]
      simp_rw [hpt, Cslib.Probability.PMF.sum_toReal]
    linarith
  calc (1 / 2 : ℝ) * (1 - (7 / 8 : ℝ) ^ (l / 2))
      ≤ (1 / 2 : ℝ) * pmfProb Dl (fun S => 2 * γ ≤ ∑ x ∈ Finset.univ.image S, (D x).toReal) :=
        mul_le_mul_of_nonneg_left hgood_prob (by norm_num)
    _ = ∑ S : Fin l → Fin m, (Dl S).toReal *
          (if 2 * γ ≤ ∑ x ∈ Finset.univ.image S, (D x).toReal then (1 / 2 : ℝ) else 0) := by
        simp only [pmfProb_eq_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    _ ≤ ∑ S : Fin l → Fin m, (Dl S).toReal *
          pmfProb Q (fun ω => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤
            1 / 2 - γ) := by
        refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with hS
        · exact hsym_ω S hS
        · exact Finset.sum_nonneg fun ω _ => by split_ifs <;> positivity

/-- **Claim A.1 Part 1 (repaired, large `m`, arbitrary high probability `1 - δ`)**: for every
`γ ∈ (0, 1 / 16]`, `δ ∈ (0, 1)`, and `D : PMF (Fin m)` (`m ≥ 1`), taking `l ≥ ⌈96 γ m⌉` and
threshold `τ = γ² / (2 log(4 / δ))`, if `(7 / 8)^(l / 2) ≤ δ / 3` and `(1 / τ) * exp(-τ l) ≤ δ / 3`,
then `memLearner` achieves accuracy `≥ 1 / 2 + γ` with probability at least `1 - δ`. -/
theorem claim_simple_gap_smooth_part1_high_prob {m l : ℕ} (hm : 1 ≤ m) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ16 : γ ≤ 1 / 16) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hl : (96 : ℝ) * γ * (m : ℝ) ≤ (l : ℝ))
    (hl_mass : (7 / 8 : ℝ) ^ (l / 2) ≤ δ / 3)
    (hl_heavy : (2 * Real.log (4 / δ) / γ ^ 2) *
      Real.exp (-(γ ^ 2 / (2 * Real.log (4 / δ))) * (l : ℝ)) ≤ δ / 3)
    (D : PMF (Fin m)) :
    let Q : PMF (Fin m → Bool) := PMF.uniformOfFintype (Fin m → Bool)
    IsDistWeakLearner D Q Set.univ l γ δ (fun ω => memLearner ω) := by
  intro Q f _
  classical
  set τ : ℝ := γ ^ 2 / (2 * Real.log (4 / δ))
  have hlog : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hτpos : 0 < τ := by dsimp [τ]; positivity
  let Dl := Cslib.Probability.PMF.pi (fun _ : Fin l => D)
  let heavy : Finset (Fin m) := Finset.univ.filter fun x => τ ≤ (D x).toReal
  -- Event 1: `massOf (image S) < 4 * γ` has probability `≤ (7 / 8)^(l / 2) ≤ δ / 3`.
  have hE1 : pmfProb Dl (fun S => (∑ x ∈ Finset.univ.image S, (D x).toReal) < 4 * γ) ≤ δ / 3 := by
    have h2γ := mem_sample_mass_tail (l := l) hm D (show 2 * γ ≤ 1 / 8 by linarith)
    -- `4 * (2 * γ) * m = 8 * γ * m`, and `6 * 8 = 48 ≤ l / 2`.
    have htail : (2 : ℝ) ^ (4 * (2 * γ) * (m : ℝ)) * (7 / 8 : ℝ) ^ l ≤ (7 / 8 : ℝ) ^ (l / 2) := by
      have hexp : (2 : ℝ) ^ (8 * γ * (m : ℝ)) ≤ (8 / 7 : ℝ) ^ (6 * (8 * γ * (m : ℝ))) := by
        have hbase : (2 : ℝ) ≤ (8 / 7 : ℝ) ^ (6 : ℝ) := by norm_num
        calc (2 : ℝ) ^ (8 * γ * (m : ℝ))
            ≤ ((8 / 7 : ℝ) ^ (6 : ℝ)) ^ (8 * γ * (m : ℝ)) :=
              Real.rpow_le_rpow (by norm_num) hbase (by positivity)
          _ = (8 / 7 : ℝ) ^ (6 * (8 * γ * (m : ℝ))) := by rw [← Real.rpow_mul (by norm_num)]
      have hrem : (6 : ℝ) * (8 * γ * (m : ℝ)) + ((l / 2 : ℕ) : ℝ) ≤ (l : ℝ) := by
        have hdiv : ((l / 2 : ℕ) : ℝ) ≤ (l : ℝ) / 2 := by
          have : 2 * (l / 2) ≤ l := Nat.mul_div_le l 2
          have h' : (2 : ℝ) * ((l / 2 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast this
          linarith
        linarith
      rw [show (4 : ℝ) * (2 * γ) * (m : ℝ) = 8 * γ * (m : ℝ) by ring,
        ← Real.rpow_natCast (7 / 8 : ℝ) l, ← Real.rpow_natCast (7 / 8 : ℝ) (l / 2)]
      calc (2 : ℝ) ^ (8 * γ * (m : ℝ)) * (7 / 8 : ℝ) ^ (l : ℝ)
          ≤ (8 / 7 : ℝ) ^ (6 * (8 * γ * (m : ℝ))) * (7 / 8 : ℝ) ^ (l : ℝ) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = (7 / 8 : ℝ) ^ ((l : ℝ) - 6 * (8 * γ * (m : ℝ))) := by
            rw [show (8 / 7 : ℝ) = (7 / 8 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
        _ ≤ (7 / 8 : ℝ) ^ ((l / 2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h2γ' : pmfProb Dl (fun S => (∑ x ∈ Finset.univ.image S, (D x).toReal) < 4 * γ) ≤
        (2 : ℝ) ^ (4 * (2 * γ) * (m : ℝ)) * (7 / 8 : ℝ) ^ l := by
      simpa [show 2 * (2 * γ) = 4 * γ by ring] using h2γ
    exact (h2γ'.trans htail).trans hl_mass
  -- Event 2: some heavy point `x ∈ heavy` is missed has probability `≤ (1 / τ) * exp(-τ l) ≤ δ /
  -- 3`.
  have hE2 : pmfProb Dl (fun S => ∃ x ∈ heavy, x ∉ Finset.univ.image S) ≤ δ / 3 := by
    have hcard : (heavy.card : ℝ) ≤ 1 / τ := by
      have h1 : (heavy.card : ℝ) * τ ≤ ∑ x ∈ heavy, (D x).toReal := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      have h2 : ∑ x ∈ heavy, (D x).toReal ≤ 1 := by
        calc ∑ x ∈ heavy, (D x).toReal
            ≤ ∑ x : Fin m, (D x).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => ENNReal.toReal_nonneg
          _ = 1 := Cslib.Probability.PMF.sum_toReal D
      exact (le_div_iff₀ hτpos).mpr (h1.trans h2)
    have hmiss (x : Fin m) (hx : x ∈ heavy) :
        pmfProb Dl (fun S => x ∉ Finset.univ.image S) ≤ Real.exp (-τ * (l : ℝ)) := by
      have hprod :
          pmfProb Dl (fun S => x ∉ Finset.univ.image S) = (1 - (D x).toReal) ^ l := by
        unfold Dl; simp only [pmfProb_eq_sum]
        have hpt (S : Fin l → Fin m) :
            (Cslib.Probability.PMF.pi (fun _ : Fin l => D) S).toReal *
              (if x ∉ Finset.univ.image S then (1 : ℝ) else 0) =
            ∏ j : Fin l, (D (S j)).toReal * (if S j ≠ x then 1 else 0) := by
          rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
          congr 1
          by_cases h : x ∉ Finset.univ.image S
          · simp only [h]
            exact (Finset.prod_eq_one fun j _ => by
              have hne : S j ≠ x := fun heq => h (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)
              simp [hne]).symm
          · simp only [h]
            push Not at h
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
            exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp)).symm
        simp_rw [hpt]
        rw [← Fintype.prod_sum (fun (_ : Fin l) (a : Fin m) =>
            (D a).toReal * (if a ≠ x then (1 : ℝ) else 0)),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        have hsplit : (∑ a : Fin m, (D a).toReal * (if a ≠ x then (1 : ℝ) else 0)) + (D x).toReal =
          1 := by
          have hrest : (∑ a : Fin m, (D a).toReal * (if a ≠ x then (1 : ℝ) else 0)) =
              ∑ a ∈ Finset.univ.erase x, (D a).toReal := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
            refine Finset.sum_congr rfl fun a ha => by
              simp only [(Finset.mem_erase.mp ha).1, not_false_eq_true, ↓reduceIte, mul_one]
          calc (∑ a : Fin m, (D a).toReal * (if a ≠ x then (1 : ℝ) else 0)) + (D x).toReal
              = (D x).toReal + ∑ a ∈ Finset.univ.erase x, (D a).toReal := by rw [hrest, add_comm]
            _ = ∑ a : Fin m, (D a).toReal :=
                Finset.add_sum_erase Finset.univ (fun a => (D a).toReal) (Finset.mem_univ x)
            _ = 1 := Cslib.Probability.PMF.sum_toReal D
        linarith
      rw [hprod]
      have hDx : τ ≤ (D x).toReal := (Finset.mem_filter.mp hx).2
      have hD1 : (D x).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one D x)
      calc (1 - (D x).toReal) ^ l
          ≤ (1 - τ) ^ l := pow_le_pow_left₀ (by linarith) (by linarith) l
        _ ≤ (Real.exp (-τ)) ^ l := pow_le_pow_left₀ (by
            -- `1 - τ ≥ 0` since `τ ≤ (D x).toReal ≤ 1`.
            linarith) (by linarith [Real.add_one_le_exp (-τ)]) l
        _ = Real.exp (-τ * (l : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hunion :
        pmfProb Dl (fun S => ∃ x ∈ heavy, x ∉ Finset.univ.image S) ≤
          ∑ x ∈ heavy, pmfProb Dl (fun S => x ∉ Finset.univ.image S) := by
      simp only [pmfProb_eq_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases h : ∃ x ∈ heavy, x ∉ Finset.univ.image S
      · simp only [h, ↓reduceIte]
        obtain ⟨x, hx, hnot⟩ := h
        calc (1 : ℝ) = (if x ∉ Finset.univ.image S then 1 else 0) := by simp [hnot]
          _ ≤ ∑ y ∈ heavy, if y ∉ Finset.univ.image S then 1 else 0 :=
              Finset.single_le_sum (f := fun y => if y ∉ Finset.univ.image S then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hx
      · simp only [h, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc pmfProb Dl (fun S => ∃ x ∈ heavy, x ∉ Finset.univ.image S)
        ≤ ∑ x ∈ heavy, Real.exp (-τ * (l : ℝ)) := hunion.trans (Finset.sum_le_sum hmiss)
      _ = (heavy.card : ℝ) * Real.exp (-τ * (l : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / τ) * Real.exp (-τ * (l : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ ≤ δ / 3 := by
          have h1τ : 1 / τ = 2 * Real.log (4 / δ) / γ ^ 2 := by dsimp [τ]; field_simp
          rw [h1τ]
          exact hl_heavy
  -- For any `S` avoiding Events 1 and 2, Hoeffding on random bits `ω` outside `image S` gives
  -- failure prob `≤ δ / 3`.
  have hE3 (S : Fin l → Fin m)
      (hS1 : 4 * γ ≤ ∑ x ∈ Finset.univ.image S, (D x).toReal)
      (hS2 : ∀ x ∈ heavy, x ∈ Finset.univ.image S) :
      pmfProb Q (fun ω => 1 / 2 - γ < distPMF D f (memLearner ω (fun j => (S j, f (S j))))) ≤
        δ / 3 := by
    let T := Finset.univ.image S
    -- Express `advantage D f (memLearner ω ...)` as `massOf T + ∑_{x ∉ T} D(x) * signVal (ω x) *
    -- signVal (f x)`.
    let score (x : Fin m) (b : Bool) : ℝ :=
      if x ∈ T then 0 else (D x).toReal * signVal b * signVal (f x)
    have hmean (x : Fin m) : pmfExpect (PMF.uniformOfFintype Bool) (score x) = 0 := by
      unfold score; simp only [pmfExpect_eq_sum]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.sum_bool,
        signVal_true, signVal_false]
      split_ifs <;> ring
    have hadv (ω : Fin m → Bool) :
        advantage D f (memLearner ω (fun j => (S j, f (S j)))) =
          (∑ x ∈ T, (D x).toReal) + ∑ x : Fin m, score x (ω x) := by
      simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
      have hsplit (x : Fin m) :
          (D x).toReal * (signVal (memLearner ω (fun j => (S j, f (S j))) x) * signVal (f x)) =
            (if x ∈ T then (D x).toReal else 0) + score x (ω x) := by
        dsimp [score]
        by_cases hx : x ∈ T
        · have hex : ∃ j : Fin l, S j = x := by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨j, rfl⟩
          simp only [hx, ↓reduceIte, memLearner_eq_of_mem ω f S hex, signVal_mul_self]
          ring
        · have hno : ¬ ∃ j : Fin l, S j = x := by
            rintro ⟨j, rfl⟩; exact hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
          simp only [hx, ↓reduceIte, memLearner, hno, ↓reduceDIte]
          ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    have hsub :
        {ω : Fin m → Bool | 1 / 2 - γ < distPMF D f (memLearner ω (fun j => (S j, f (S j))))} ⊆
          {ω : Fin m → Bool | 2 * γ ≤
            |∑ x : Fin m, score x (ω x) -
              ∑ x : Fin m, pmfExpect (PMF.uniformOfFintype Bool) (score x)|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const_zero, sub_zero] at hω ⊢
      rw [distPMF_eq_half_mul_one_sub_advantage, hadv] at hω
      have hneg : ∑ x : Fin m, score x (ω x) < -2 * γ := by linarith
      have habs : 2 * γ < |∑ x : Fin m, score x (ω x)| := by
        rw [abs_of_neg (by linarith)]; linarith
      exact habs.le
    -- Apply `fact_hoeffding` with `a x = -D x`, `b x = D x` on `x ∉ T` (and `0` on `x ∈ T`).
    have hsum_sq : (∑ x : Fin m, ((if x ∈ T then (0 : ℝ) else (D x).toReal) -
        (if x ∈ T then 0 else -(D x).toReal)) ^ 2) ≤ 4 * τ := by
      have hterm (x : Fin m) :
          ((if x ∈ T then (0 : ℝ) else (D x).toReal) - (if x ∈ T then 0 else -(D x).toReal)) ^ 2 ≤
            4 * τ * (D x).toReal := by
        by_cases hx : x ∈ T
        · simp only [hx, ↓reduceIte, sub_self, zero_pow two_ne_zero]; positivity
        · simp only [hx, ↓reduceIte, sub_neg_eq_add]
          have hlight : (D x).toReal < τ := by
            by_contra hge
            exact hx (hS2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, not_lt.mp hge⟩))
          have hnn : 0 ≤ (D x).toReal := ENNReal.toReal_nonneg
          nlinarith
      calc ∑ x : Fin m, ((if x ∈ T then (0 : ℝ) else (D x).toReal) -
              (if x ∈ T then 0 else -(D x).toReal)) ^ 2
          ≤ ∑ x : Fin m, 4 * τ * (D x).toReal := Finset.sum_le_sum fun x _ => hterm x
        _ = 4 * τ := by rw [← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal, mul_one]
    -- Handle `S_denom = 0` separately (all unseen points have `D x = 0`, so `massOf T = 1`, failure
    -- prob is `0`).
    set S_denom : ℝ := ∑ x : Fin m, ((if x ∈ T then (0 : ℝ) else (D x).toReal) -
        (if x ∈ T then 0 else -(D x).toReal)) ^ 2
    by_cases hS0 : S_denom = 0
    · -- All `x ∉ T` have `(D x).toReal = 0`, so `advantage ≥ massOf T ≥ 4 * γ > 2 * γ`.
      have hzero_out : ∀ x : Fin m, x ∉ T → (D x).toReal = 0 := by
        intro x hx
        have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg _)
          |>.mp hS0 x (Finset.mem_univ x)
        simp only [hx, ↓reduceIte, sub_neg_eq_add, sq_eq_zero_iff] at hterm
        linarith
      have hprob0 :
          pmfProb Q (fun ω => 1 / 2 - γ < distPMF D f (memLearner ω (fun j => (S j, f (S j))))) =
            0 := by
        simp only [pmfProb_eq_sum]
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hno : ¬ (1 / 2 - γ < distPMF D f (memLearner ω (fun j => (S j, f (S j))))) := by
          rw [distPMF_eq_half_mul_one_sub_advantage, hadv]
          have hsc0 : ∑ x : Fin m, score x (ω x) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            dsimp [score]
            split_ifs with hx
            · rfl
            · rw [hzero_out x hx, zero_mul, zero_mul]
          rw [hsc0, add_zero]
          linarith
        simp only [hno, ↓reduceIte, mul_zero]
      rw [hprob0]
      positivity
    · have hSpos : 0 < S_denom :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS0)
      have hhoeff := fact_hoeffding (fun _ : Fin m => PMF.uniformOfFintype Bool) score
        (fun x => if x ∈ T then 0 else -(D x).toReal) (fun x => if x ∈ T then 0 else (D x).toReal)
        (fun x => by split_ifs <;> linarith [ENNReal.toReal_nonneg (a := D x)])
        (fun x b _ => by
          dsimp [score]
          split_ifs
          · exact ⟨le_rfl, le_rfl⟩
          · cases b <;> cases f x <;>
              simp only [signVal_true, signVal_false, mul_one, mul_neg, neg_neg, Set.mem_Icc] <;>
              exact ⟨by linarith [ENNReal.toReal_nonneg (a := D x)],
                by linarith [ENNReal.toReal_nonneg (a := D x)]⟩)
        (show 0 ≤ 2 * γ by linarith)
      have hQeq : Q = Cslib.Probability.PMF.pi (fun _ : Fin m => PMF.uniformOfFintype Bool) := by
        ext ω
        rw [PMF.uniformOfFintype_apply, Cslib.Probability.PMF.pi_apply]
        simp [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin, ENNReal.inv_pow]
      have hprob_eq :
          pmfProb Q (fun ω => 1 / 2 - γ <
              distPMF D f (memLearner ω (fun j => (S j, f (S j))))) =
            (Q.toOuterMeasure {ω | 1 / 2 - γ <
              distPMF D f (memLearner ω (fun j => (S j, f (S j))))}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        simp only [pmfProb_eq_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> ring
      rw [hprob_eq]
      have hmono :
          (Q.toOuterMeasure {ω | 1 / 2 -
            γ < distPMF D f (memLearner ω (fun j => (S j, f (S j))))}).toReal ≤
            ((Cslib.Probability.PMF.pi (fun _ : Fin m => PMF.uniformOfFintype Bool)).toOuterMeasure
              {ω | 2 * γ ≤ |∑ x : Fin m, score x (ω x) -
                ∑ x : Fin m, pmfExpect (PMF.uniformOfFintype Bool) (score x)|}).toReal := by
        rw [← hQeq]
        exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (Q.toOuterMeasure.mono hsub)
      refine (hmono.trans hhoeff).trans ?_
      have hexp_le : 2 * Real.exp (-2 * (2 * γ) ^ 2 / S_denom) ≤ 2 * Real.exp (-2 * γ ^ 2 / τ) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        rw [show -2 * (2 * γ) ^ 2 = -(8 * γ ^ 2) by ring, neg_div, show -2 * γ ^ 2 =
          -(2 * γ ^ 2) by ring, neg_div, neg_le_neg_iff, div_le_div_iff₀ hτpos hSpos]
        nlinarith
      have hval : 2 * Real.exp (-2 * γ ^ 2 / τ) ≤ δ / 3 := by
        have harg : -2 * γ ^ 2 / τ = -4 * Real.log (4 / δ) := by dsimp [τ]; field_simp; ring
        rw [harg, show -4 * Real.log (4 / δ) = Real.log ((δ / 4) ^ 4) by
          rw [Real.log_pow, Real.log_div hδ0.ne' (by norm_num),
            Real.log_div (by norm_num) hδ0.ne']; ring]
        rw [Real.exp_log (by positivity)]
        have hδ4 : (δ / 4) ^ 3 ≤ 1 / 64 := by
          have : δ / 4 ≤ 1 / 4 := by linarith
          calc (δ / 4) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
            _ = 1 / 64 := by norm_num
        have h4 : 2 * ((δ / 4) ^ 4) = (δ / 2) * (δ / 4) ^ 3 := by ring
        rw [h4]
        nlinarith
      exact hexp_le.trans hval
  -- Combine `hE1`, `hE2`, `hE3` by union bound: failure probability is `≤ δ / 3 + δ / 3 + δ / 3 =
  -- δ`.
  have hswap :
      (∑ ω : Fin m → Bool, (Q ω).toReal *
        pmfProb Dl (fun S => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ)) =
      ∑ S : Fin l → Fin m, (Dl S).toReal *
        pmfProb Q (fun ω => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ) := by
    simp only [pmfProb_eq_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun ω _ => by ring
  rw [hswap]
  have hfail_le :
      (∑ S : Fin l → Fin m, (Dl S).toReal *
        pmfProb Q (fun ω => 1 / 2 - γ < distPMF D f (memLearner ω (fun j => (S j, f (S j)))))) ≤
          δ := by
    have hpt (S : Fin l → Fin m) :
        pmfProb Q (fun ω => 1 / 2 - γ < distPMF D f (memLearner ω (fun j => (S j, f (S j))))) ≤
          (if (∑ x ∈ Finset.univ.image S, (D x).toReal) < 4 * γ then (1 : ℝ) else 0) +
          (if ∃ x ∈ heavy, x ∉ Finset.univ.image S then 1 else 0) + δ / 3 := by
      by_cases h1 : (∑ x ∈ Finset.univ.image S, (D x).toReal) < 4 * γ
      · have hle1 : pmfProb Q (fun ω => 1 / 2 -
        γ < distPMF D f (memLearner ω (fun j => (S j, f (S j))))) ≤ 1 := by
          simp only [pmfProb_eq_sum]
          calc ∑ ω : Fin m → Bool, (Q ω).toReal * _ ≤ ∑ ω : Fin m → Bool, (Q ω).toReal :=
                Finset.sum_le_sum fun ω _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]
            _ = 1 := Cslib.Probability.PMF.sum_toReal Q
        have hnn : (0 : ℝ) ≤ if ∃ x ∈ heavy, x ∉ Finset.univ.image S then 1 else 0 := by
          split_ifs <;> norm_num
        simp only [h1, ↓reduceIte]
        linarith
      · by_cases h2 : ∃ x ∈ heavy, x ∉ Finset.univ.image S
        · have hle1 : pmfProb Q (fun ω => 1 / 2 -
          γ < distPMF D f (memLearner ω (fun j => (S j, f (S j))))) ≤ 1 := by
            simp only [pmfProb_eq_sum]
            calc ∑ ω : Fin m → Bool, (Q ω).toReal * _ ≤ ∑ ω : Fin m → Bool, (Q ω).toReal :=
                  Finset.sum_le_sum fun ω _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]
              _ = 1 := Cslib.Probability.PMF.sum_toReal Q
          simp only [h1, h2, ↓reduceIte]
          linarith
        · simp only [h1, h2, ↓reduceIte, zero_add]
          push Not at h2
          exact hE3 S (not_lt.mp h1) h2
    calc ∑ S : Fin l → Fin m, (Dl S).toReal *
            pmfProb Q (fun ω => 1 / 2 - γ < distPMF D f (memLearner ω (fun j => (S j, f (S j)))))
        ≤ ∑ S : Fin l → Fin m, (Dl S).toReal *
            ((if (∑ x ∈ Finset.univ.image S, (D x).toReal) < 4 * γ then (1 : ℝ) else 0) +
             (if ∃ x ∈ heavy, x ∉ Finset.univ.image S then 1 else 0) + δ / 3) :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hpt S) ENNReal.toReal_nonneg
      _ = pmfProb Dl (fun S => (∑ x ∈ Finset.univ.image S, (D x).toReal) < 4 * γ) +
          pmfProb Dl (fun S => ∃ x ∈ heavy, x ∉ Finset.univ.image S) + δ / 3 := by
          simp only [pmfProb_eq_sum]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal,
            one_mul]
      _ ≤ δ / 3 + δ / 3 + δ / 3 := by linarith
      _ = δ := by ring
  have hcomp :
      (∑ S : Fin l → Fin m, (Dl S).toReal *
        pmfProb Q (fun ω => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ)) +
      (∑ S : Fin l → Fin m, (Dl S).toReal *
        pmfProb Q (fun ω => 1 / 2 - γ < distPMF D f (memLearner ω (fun j => (S j, f (S j)))))) =
          1 := by
    rw [← Finset.sum_add_distrib]
    have hpt (S : Fin l → Fin m) :
        (Dl S).toReal * pmfProb Q (fun ω => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤
          1 / 2 - γ) +
          (Dl S).toReal * pmfProb Q (fun ω => 1 / 2 -
            γ < distPMF D f (memLearner ω (fun j => (S j, f (S j))))) =
        (Dl S).toReal := by
      rw [← mul_add]
      have hq : pmfProb Q (fun ω => distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤
        1 / 2 - γ) +
          pmfProb Q (fun ω => 1 / 2 - γ < distPMF D f (memLearner ω (fun j => (S j, f (S j))))) =
            1 := by
        simp only [pmfProb_eq_sum]; rw [← Finset.sum_add_distrib]
        have h1 (ω : Fin m → Bool) :
            (Q ω).toReal * (if distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤
              1 / 2 - γ then (1 : ℝ) else 0) +
              (Q ω).toReal * (if 1 / 2 -
                γ < distPMF D f (memLearner ω (fun j => (S j, f (S j)))) then 1 else 0) =
            (Q ω).toReal := by
          by_cases h : distPMF D f (memLearner ω (fun j => (S j, f (S j)))) ≤ 1 / 2 - γ
          · simp only [h, not_lt.mpr h, ↓reduceIte, mul_one, mul_zero, add_zero]
          · simp only [h, not_le.mp h, ↓reduceIte, mul_one, mul_zero, zero_add]
        simp_rw [h1, Cslib.Probability.PMF.sum_toReal]
      rw [hq, mul_one]
    simp_rw [hpt, Cslib.Probability.PMF.sum_toReal]
  linarith

/-! ### Part 2 of Claim A.1 (`claim:simple-gap-smooth`) -/

/-- **Claim A.1 Part 2 (`claim:simple-gap-smooth`)**: learning the class of all Boolean functions on
`Fin m` to accuracy `0.99` with confidence `≥ 3 / 4` over the uniform distribution requires at
least `m / 2` samples (for every `m ≥ 20`). -/
theorem claim_simple_gap_smooth_part2 {m l : ℕ} (hm : 20 ≤ m) {Ω : Type*} [Fintype Ω]
    (Q : PMF Ω) (A : Ω → (Fin l → Fin m × Bool) → (Fin m → Bool))
    (hlearn : IsDistPACLearner (@PMF.uniformOfFintype (Fin m) _ ⟨⟨0, by omega⟩⟩) Q Set.univ l
      (1 / 100 : ℝ) (1 / 4 : ℝ) A) :
    m / 2 ≤ l := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  by_contra hlt
  push Not at hlt
  have hl : l < m / 2 := hlt
  let D : PMF (Fin m) := PMF.uniformOfFintype (Fin m)
  let Uf : PMF (Fin m → Bool) := PMF.uniformOfFintype (Fin m → Bool)
  let Dl : PMF (Fin l → Fin m) := Cslib.Probability.PMF.pi (fun _ : Fin l => D)
  have havg_f (ω : Ω) (S : Fin l → Fin m) :
      pmfProb Uf (fun f => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 100) ≤ 1 / 2 := by
    let T := Finset.univ.image S
    have hTcard : T.card < m / 2 := lt_of_le_of_lt Finset.card_image_le (by simpa using hl)
    let flip (f : Fin m → Bool) : Fin m → Bool := fun x => if x ∈ T then f x else !f x
    have hflip_invol : Function.Involutive flip := fun f => by
      funext x; dsimp [flip]; split_ifs <;> simp
    let eFlip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := flip, invFun := flip, left_inv := hflip_invol, right_inv := hflip_invol }
    have heFlip (f : Fin m → Bool) (x : Fin m) : eFlip f x = flip f x := rfl
    have hsame (f : Fin m → Bool) :
        (fun j : Fin l => (S j, (eFlip f) (S j))) = fun j => (S j, f (S j)) := by
      funext j
      have hj : S j ∈ T := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      simp [heFlip, flip, hj]
    have hdisj (f : Fin m → Bool) :
        ¬ (distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 100 ∧
          distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤ 1 / 100) := by
      rintro ⟨h1, h2⟩
      rw [hsame] at h2
      set h := A ω (fun j => (S j, f (S j)))
      have hsum : distPMF D f h + distPMF D (eFlip f) h ≥ ((m - T.card : ℕ) : ℝ) / (m : ℝ) := by
        unfold D; simp only [distPMF_eq_pmfProb, pmfProb_eq_sum]
        rw [← Finset.sum_add_distrib]
        have hpt (x : Fin m) :
            (PMF.uniformOfFintype (Fin m) x).toReal * (if h x ≠ f x then (1 : ℝ) else 0) +
              (PMF.uniformOfFintype (Fin m) x).toReal * (if h x ≠ eFlip f x then 1 else 0) ≥
            if x ∉ T then 1 / (m : ℝ) else 0 := by
          simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Fintype.card_fin]
          rw [inv_eq_one_div]
          by_cases hx : x ∈ T
          · simp only [hx, not_true_eq_false, ↓reduceIte]; positivity
          · simp only [hx, not_false_eq_true, ↓reduceIte, heFlip, flip]
            cases h x <;> cases f x <;> simp
        refine le_trans ?_ (Finset.sum_le_sum fun x _ => hpt x)
        have hfilt : (∑ x : Fin m, if x ∉ T then (1 / (m : ℝ)) else 0) =
            ((Finset.univ \ T).card : ℝ) / (m : ℝ) := by
          have : (∑ x : Fin m, if x ∉ T then (1 / (m : ℝ)) else 0) =
              ∑ x ∈ Finset.univ \ T, (1 / (m : ℝ)) := by
            rw [← Finset.sum_filter]
            congr 1; ext x; simp
          rw [this, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
          Fintype.card_fin]
      have hhalf : (1 / 2 : ℝ) ≤ ((m - T.card : ℕ) : ℝ) / (m : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        rw [div_le_div_iff₀ (by norm_num) hmpos, one_mul]
        have : m ≤ (m - T.card) * 2 := by omega
        exact_mod_cast this
      linarith
    have hpair :
        pmfProb Uf (fun f => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 100) +
          pmfProb Uf (fun f => distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤
            1 / 100) ≤ 1 := by
      simp only [pmfProb_eq_sum]
      rw [← Finset.sum_add_distrib]
      calc ∑ f : Fin m → Bool,
            ((Uf f).toReal * (if distPMF D f (A ω (fun j => (S j, f (S j)))) ≤
              1 / 100 then 1 else 0) +
              (Uf f).toReal * (if distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤
                1 / 100 then 1 else 0))
          ≤ ∑ f : Fin m → Bool, (Uf f).toReal := by
            refine Finset.sum_le_sum fun f _ => ?_
            have := hdisj f
            by_cases h1 : distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 100
            · have h2 : ¬ distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤ 1 / 100 :=
                fun h2 => this ⟨h1, h2⟩
              simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, add_zero, le_refl]
            · by_cases h2 : distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤ 1 / 100
              · simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, zero_add, le_refl]
              · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, ENNReal.toReal_nonneg]
        _ = 1 := Cslib.Probability.PMF.sum_toReal Uf
    have hsym :
        pmfProb Uf (fun f => distPMF D (eFlip f) (A ω (fun j => (S j, (eFlip f) (S j)))) ≤
          1 / 100) =
          pmfProb Uf (fun f => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 100) := by
      unfold Uf; simp only [pmfProb_eq_sum]
      simp only [PMF.uniformOfFintype_apply]
      exact Fintype.sum_equiv eFlip _ _ fun _ => rfl
    linarith
  have hge :
      3 / 4 ≤ ∑ f : Fin m → Bool, (Uf f).toReal *
        (∑ ω : Ω, (Q ω).toReal *
          pmfProb Dl (fun S => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 100)) := by
    calc (3 / 4 : ℝ) = ∑ f : Fin m → Bool, (Uf f).toReal * (3 / 4 : ℝ) := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun f _ =>
          mul_le_mul_of_nonneg_left (by linarith [hlearn f (Set.mem_univ f)]) ENNReal.toReal_nonneg
  have hle :
      ∑ f : Fin m → Bool, (Uf f).toReal *
        (∑ ω : Ω, (Q ω).toReal *
          pmfProb Dl (fun S => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 100)) ≤ 1 / 2 :=
    sum_pmfProb_le_of_avg Uf Q Dl
      (fun ω S f => distPMF D f (A ω (fun j => (S j, f (S j)))) ≤ 1 / 100) havg_f
  linarith

/-! ### Upper bound on strong learning from weak learning (`claim:ub-sample-cxty-strong`) -/

/-- **Key VC lower bound for weak learning (Claim A.2 proof step)**: if a randomized
distribution-independent learner `A` learns `C` to accuracy `1 / 2 + γ` with success probability
strictly greater than `1 / 2` (confidence `δ < 1 / 2`) over all uniform distributions on finite
sets using `m` samples, then every finite set `H` shattered by `C` satisfies `γ * |H| ≤ m`. -/
theorem weak_sample_ge_gamma_mul_shattered {α Ω : Type*} [Fintype Ω]
    (C : ConceptClass α Bool) (Q : PMF Ω) {m : ℕ} {γ δ : ℝ}
    (hδ : δ < 1 / 2)
    (A : Ω → (Fin m → α × Bool) → (α → Bool))
    (hlearn : ∀ (H : Finset α) (hH : H.Nonempty) (f : α → Bool), f ∈ C →
      let _ : Nonempty H := hH.to_subtype
      IsDistWeakLearner (PMF.uniformOfFintype H) Q {fun x : H => f x.val} m γ δ
        (fun ω S x => A ω (fun j => ((S j).1.val, (S j).2)) x.val)) :
    ∀ H : Finset α, SetShatters C (H : Set α) → γ * (H.card : ℝ) ≤ (m : ℝ) := by
  classical
  intro H hshat
  by_contra hlt
  push Not at hlt
  -- Since `m < γ * |H|` and `γ > 0`, `H` is nonempty (`|H| ≥ 1`).
  have hHne : H.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hlt
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have : Nonempty H := hHne.to_subtype
  let D : PMF H := PMF.uniformOfFintype H
  let AH : Ω → (Fin m → H × Bool) → (H → Bool) :=
    fun ω S x => A ω (fun j => ((S j).1.val, (S j).2)) x.val
  -- Choose for each labeling `u : H → Bool` a witnessing concept `c u ∈ C`.
  have hex : ∀ u : H → Bool, ∃ f ∈ C, ∀ x : H, f x.1 = u x := by
    intro u
    let S : Set α := {x : α | ∃ hx : x ∈ H, u ⟨x, hx⟩ = true}
    have hS : S ⊆ (H : Set α) := by rintro x ⟨hx, -⟩; exact hx
    obtain ⟨f, hfC, hfS⟩ := hshat S hS
    refine ⟨f, hfC, fun ⟨x, hx⟩ => ?_⟩
    have hmem : f x = true ↔ x ∈ S := by
      have := Set.ext_iff.mp hfS x
      simpa [Set.mem_inter_iff, hx] using this
    cases hu : u ⟨x, hx⟩
    · have hnot : x ∉ S := by rintro ⟨_, h⟩; simp [hu] at h
      exact Bool.eq_false_iff.mpr fun ht => hnot (hmem.mp ht)
    · exact hmem.mpr ⟨hx, hu⟩
  choose c hcC hc_eq using hex
  let Uu : PMF (H → Bool) := PMF.uniformOfFintype (H → Bool)
  let Dm : PMF (Fin m → H) := Cslib.Probability.PMF.pi (fun _ : Fin m => D)
  -- For fixed `ω` and `S : Fin m → H`, flipping `u` outside `T = image S`
  -- preserves all sample labels and negates the unseen sum.
  have havg_u (ω : Ω) (S : Fin m → H) :
      pmfProb Uu (fun u => distPMF D u (AH ω (fun j => (S j, u (S j)))) ≤ 1 / 2 - γ) ≤
        1 / 2 := by
    let T : Finset H := Finset.univ.image S
    have hTcard : (T.card : ℝ) ≤ (m : ℝ) := by
      have : T.card ≤ m := Finset.card_image_le.trans (by simp)
      exact_mod_cast this
    let flip (u : H → Bool) : H → Bool := fun x => if x ∈ T then u x else !u x
    have hflip_invol : Function.Involutive flip := fun u => by
      funext x; dsimp [flip]; split_ifs <;> simp
    let eFlip : (H → Bool) ≃ (H → Bool) :=
      { toFun := flip, invFun := flip, left_inv := hflip_invol, right_inv := hflip_invol }
    have heFlip (u : H → Bool) (x : H) : eFlip u x = flip u x := rfl
    have hsame (u : H → Bool) :
        (fun j : Fin m => (S j, (eFlip u) (S j))) = fun j => (S j, u (S j)) := by
      funext j
      have hj : S j ∈ T := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      simp [heFlip, flip, hj]
    have hdisj (u : H → Bool) :
        ¬ (distPMF D u (AH ω (fun j => (S j, u (S j)))) ≤ 1 / 2 - γ ∧
          distPMF D (eFlip u) (AH ω (fun j => (S j, (eFlip u) (S j)))) ≤ 1 / 2 - γ) := by
      rintro ⟨h1, h2⟩
      rw [hsame] at h2
      set h := AH ω (fun j => (S j, u (S j)))
      have ha1 : 2 * γ ≤ advantage D u h := by
        rw [distPMF_eq_half_mul_one_sub_advantage] at h1; linarith
      have ha2 : 2 * γ ≤ advantage D (eFlip u) h := by
        rw [distPMF_eq_half_mul_one_sub_advantage] at h2; linarith
      have hsum_adv : advantage D u h + advantage D (eFlip u) h ≤
          2 * (T.card : ℝ) / (H.card : ℝ) := by
        unfold D; simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
        rw [← Finset.sum_add_distrib]
        have hsupp (x : H) :
            (PMF.uniformOfFintype H x).toReal * (signVal (h x) * signVal (u x)) +
              (PMF.uniformOfFintype H x).toReal * (signVal (h x) * signVal (eFlip u x)) ≤
            if x ∈ T then 2 / (H.card : ℝ) else 0 := by
          simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Fintype.card_coe]
          rw [inv_eq_one_div]
          by_cases hxT : x ∈ T
          · simp only [hxT, ↓reduceIte, heFlip, flip]
            have hle1 : signVal (h x) * signVal (u x) ≤ 1 := by
              cases h x <;> cases u x <;> norm_num [signVal]
            have h1 : 1 / (H.card : ℝ) * (signVal (h x) * signVal (u x)) ≤ 1 / (H.card : ℝ) := by
              nlinarith [show (0 : ℝ) < 1 / (H.card : ℝ) by positivity]
            linarith [show 1 / (H.card : ℝ) + 1 / (H.card : ℝ) = 2 / (H.card : ℝ) by ring]
          · simp only [hxT, ↓reduceIte, heFlip, flip, signVal_not]
            ring_nf; exact le_rfl
        refine (Finset.sum_le_sum fun x _ => hsupp x).trans_eq ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring
      have hHpos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hHne
      have h4 : 4 * γ ≤ 2 * (m : ℝ) / (H.card : ℝ) := by
        have h2 : 2 * (T.card : ℝ) / (H.card : ℝ) ≤ 2 * (m : ℝ) / (H.card : ℝ) := by gcongr
        linarith
      have h5 : 2 * γ * (H.card : ℝ) ≤ (m : ℝ) := by
        have h2γ : 2 * γ ≤ (m : ℝ) / (H.card : ℝ) := by
          rw [show (2 : ℝ) * (m : ℝ) / (H.card : ℝ) = 2 * ((m : ℝ) / (H.card : ℝ)) by ring] at h4
          linarith
        have := (le_div_iff₀ hHpos).mp h2γ
        linarith
      linarith
    have hpair :
        pmfProb Uu (fun u => distPMF D u (AH ω (fun j => (S j, u (S j)))) ≤ 1 / 2 - γ) +
          pmfProb Uu (fun u => distPMF D (eFlip u) (AH ω (fun j => (S j, (eFlip u) (S j)))) ≤
            1 / 2 - γ) ≤ 1 := by
      simp only [pmfProb_eq_sum]
      rw [← Finset.sum_add_distrib]
      calc ∑ u : H → Bool,
            ((Uu u).toReal * (if distPMF D u (AH ω (fun j => (S j, u (S j)))) ≤
              1 / 2 - γ then 1 else 0) +
              (Uu u).toReal * (if distPMF D (eFlip u) (AH ω (fun j => (S j,
                (eFlip u) (S j)))) ≤ 1 / 2 - γ then 1 else 0))
          ≤ ∑ u : H → Bool, (Uu u).toReal := by
            refine Finset.sum_le_sum fun u _ => ?_
            have := hdisj u
            by_cases h1 : distPMF D u (AH ω (fun j => (S j, u (S j)))) ≤ 1 / 2 - γ
            · have h2 : ¬ distPMF D (eFlip u) (AH ω (fun j => (S j, (eFlip u) (S j)))) ≤
                1 / 2 - γ :=
                fun h2 => this ⟨h1, h2⟩
              simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, add_zero, le_refl]
            · by_cases h2 : distPMF D (eFlip u) (AH ω (fun j => (S j, (eFlip u) (S j)))) ≤
                1 / 2 - γ
              · simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, zero_add, le_refl]
              · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, ENNReal.toReal_nonneg]
        _ = 1 := Cslib.Probability.PMF.sum_toReal Uu
    have hsym :
        pmfProb Uu (fun u => distPMF D (eFlip u) (AH ω (fun j => (S j, (eFlip u) (S j)))) ≤
          1 / 2 - γ) =
          pmfProb Uu (fun u => distPMF D u (AH ω (fun j => (S j, u (S j)))) ≤ 1 / 2 - γ) := by
      unfold Uu; simp only [pmfProb_eq_sum]
      simp only [PMF.uniformOfFintype_apply]
      exact Fintype.sum_equiv eFlip _ _ fun _ => rfl
    linarith
  -- Average over `u ~ Uu` to contradict `1 - δ > 1 / 2`.
  have hge :
      1 - δ ≤ ∑ u : H → Bool, (Uu u).toReal *
        (∑ ω : Ω, (Q ω).toReal *
          pmfProb Dm (fun S => distPMF D u (AH ω (fun j => (S j, u (S j)))) ≤ 1 / 2 - γ)) := by
    calc 1 - δ = ∑ u : H → Bool, (Uu u).toReal * (1 - δ) := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun u _ => by
          have hu_eq : (fun x : H => c u x.val) = u := funext (hc_eq u)
          have hlu := hlearn H hHne (c u) (hcC u) (fun x : H => c u x.val) rfl
          simp_rw [hu_eq, hc_eq u] at hlu
          exact mul_le_mul_of_nonneg_left hlu ENNReal.toReal_nonneg
  have hle :
      ∑ u : H → Bool, (Uu u).toReal *
        (∑ ω : Ω, (Q ω).toReal *
          pmfProb Dm (fun S => distPMF D u (AH ω (fun j => (S j, u (S j)))) ≤ 1 / 2 - γ)) ≤
            1 / 2 :=
    sum_pmfProb_le_of_avg Uu Q Dm
      (fun ω S u => distPMF D u (AH ω (fun j => (S j, u (S j)))) ≤ 1 / 2 - γ) havg_u
  linarith

/-- **Claim A.2 (`claim:ub-sample-cxty-strong`) & Fact 1.1 (`fact:dist-free upper bound`)**:
if a concept class `C` on a countable domain `α` admits a distribution-independent `γ`-weak
learner with sample complexity `m` (at confidence `δ < 1 / 2`), then `C` has finite VC dimension
`d ≤ ⌊m / γ⌋₊`, and its realizable distribution-independent strong PAC sample complexity at
accuracy `1 - ε` and confidence `1 - δ'` is at most `⌈vcSampleSize ⌊m / γ⌋₊ ε δ'⌉₊ = O(m / γ)`. -/
theorem claim_ub_sample_cxty_strong {α Ω : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype Ω]
    (C : ConceptClass α Bool) (Q : PMF Ω) {m : ℕ} {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : δ < 1 / 2)
    (A : Ω → (Fin m → α × Bool) → (α → Bool))
    (hlearn : ∀ (H : Finset α) (hH : H.Nonempty) (f : α → Bool), f ∈ C →
      let _ : Nonempty H := hH.to_subtype
      IsDistWeakLearner (PMF.uniformOfFintype H) Q {fun x : H => f x.val} m γ δ
        (fun ω S x => A ω (fun j => ((S j).1.val, (S j).2)) x.val))
    (ε δ' : Set.Ioo (0 : ℝ≥0) 1) :
    HasFiniteVCDim C ∧
    vcDim C ≤ ⌊(m : ℝ) / γ⌋₊ ∧
    sampleComplexity IsPACLearnerFor C ε δ' (realizableDistributions C) ≤
      ⌈vcSampleSize ⌊(m : ℝ) / γ⌋₊ ε.val δ'.val⌉₊ := by
  have hshat : ∀ W : Finset α, SetShatters C (W : Set α) → W.card ≤ ⌊(m : ℝ) / γ⌋₊ := by
    intro W hW
    have hle := weak_sample_ge_gamma_mul_shattered C Q hδ A hlearn W hW
    exact Nat.le_floor ((le_div_iff₀' hγ).mpr hle)
  have hfin : HasFiniteVCDim C := hasFiniteVCDim_iff.mpr ⟨⌊(m : ℝ) / γ⌋₊, hshat⟩
  refine ⟨hfin, ?_, ?_⟩
  · -- `vcDim C ≤ ⌊m / γ⌋₊`.
    exact Nat.cast_le.mp (by
      rw [natCast_vcDim hfin, evcDim_le_iff]
      intro W hW
      exact Nat.cast_le.mpr (hshat W hW))
  · -- Apply `CslibFrontier.MachineLearning.PACLearning.VCUpperBound`.
    exact Nat.sInf_le
      (isPACLearnerFor_realizableDistributions_of_vcSampleSize_le hshat (Nat.le_ceil _))

end Papers.arxiv_2409_11597
