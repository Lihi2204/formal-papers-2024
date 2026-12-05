module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A Pavan, "Improved
   Evolutionary Algorithms for Submodular Maximization with Cost Constraints", arXiv:2405.05942,
   https://arxiv.org/abs/2405.05942, DOI: https://doi.org/10.24963/ijcai.2024/783. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutation Distributions and Adaptive Coupling Primitives

This module defines the bit-flip mutation distribution `Mutate(S)` used by both `evo-SMC`
(Algorithm 1) and `st-evo-SMC` (Algorithm 2) in `arXiv:2405.05942` (`main.tex:767`), together
with reusable discrete-probability primitives on finite product `PMF`s:

## Main definitions

* `Papers.arxiv_2405_05942.flipMaskPMF`: independent `Bernoulli(1 / |V|)` flip mask over `V`
  built via `Cslib.Probability.PMF.coin` and `Cslib.Probability.PMF.pi`.
* `Papers.arxiv_2405_05942.applyFlip`, `Papers.arxiv_2405_05942.mutatePMF`: applying a flip
  mask to a subset `S ⊆ V` and the resulting mutation distribution `Mutate(S)`.
* `Papers.arxiv_2405_05942.singleFlip`: single-element flip mask flipping only `e : V`.
* `Papers.arxiv_2405_05942.prefixOf`, `Papers.arxiv_2405_05942.triangularMap`: prefix
  projection and adaptive coordinatewise relabeling on `Fin T → α`.

## Main results

* `Papers.arxiv_2405_05942.one_sub_inv_pow_ge_inv_exp`: `(1 - 1 / n)^(n - 1) ≥ e⁻¹` for `n ≥ 1`.
* `Papers.arxiv_2405_05942.flipMaskPMF_singleFlip_toReal_ge`: single-element flip probability is
  at least `1 / (e * n)`.
* `Papers.arxiv_2405_05942.pi_map_triangularMap`: any adaptive sequence of law-preserving
  coordinate equivalences preserves the i.i.d. product law `Cslib.Probability.PMF.pi`.
* `Papers.arxiv_2405_05942.pi_toOuterMeasure_all_le_pow`: sequential step-bound product
  inequality over `T` independent draws.
-/

public section

namespace Papers.arxiv_2405_05942

open scoped unitInterval ENNReal

/-! ## Elementary Exponential and Power Inequalities -/

/-- For every `n ≥ 1`, `(1 - 1 / n) ^ (n - 1) ≥ e⁻¹` (`main.tex:997`). -/
theorem one_sub_inv_pow_ge_inv_exp {n : ℕ} (hn : 1 ≤ n) :
    (Real.exp 1)⁻¹ ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp only [Nat.cast_one, div_one, sub_self, tsub_self, pow_zero]
    rw [inv_le_one_iff₀]
    exact Or.inr (Real.one_le_exp zero_le_one)
  · set m : ℕ := n - 1
    have hm_pos : 0 < m := Nat.sub_pos_of_lt hlt
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hn_eq : (n : ℝ) = (m : ℝ) + 1 := by
      have hmn : m + 1 = n := Nat.sub_add_cancel hn
      exact_mod_cast hmn.symm
    have hbase : 1 - 1 / (n : ℝ) = (1 + 1 / (m : ℝ))⁻¹ := by
      rw [hn_eq]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      field_simp
      ring
    rw [hbase, inv_pow]
    have hpow_le : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      calc
        (1 + 1 / (m : ℝ)) ^ m
            ≤ (Real.exp (1 / (m : ℝ))) ^ m := by
              refine pow_le_pow_left₀ (by positivity) ?_ m
              linarith [Real.add_one_le_exp (1 / (m : ℝ))]
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by
              congr 1
              exact mul_one_div_cancel hmR.ne'
    exact inv_anti₀ (by positivity) hpow_le

/-- If `x ≥ log (1 / δ)` with `0 < δ`, then `exp (-x) ≤ δ`. -/
theorem exp_neg_le_of_log_inv_le {x δ : ℝ} (hδ : 0 < δ) (hx : Real.log (1 / δ) ≤ x) :
    Real.exp (-x) ≤ δ := by
  calc
    Real.exp (-x) ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (neg_le_neg hx)
    _ = (1 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ)]
    _ = δ := by rw [one_div, inv_inv]

/-- Failure bound across `H` trials with per-trial success probability at least `1 / (e * n)`:
when `H ≥ e * n * log (1 / δ)`, `(1 - 1 / (e * n)) ^ H ≤ δ`. -/
theorem one_sub_inv_exp_mul_pow_le {n H : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hH : Real.exp 1 * (n : ℝ) * Real.log (1 / δ) ≤ (H : ℝ)) :
    (1 - 1 / (Real.exp 1 * (n : ℝ))) ^ H ≤ δ := by
  have hen_pos : 0 < Real.exp 1 * (n : ℝ) := by positivity
  have hp1 : 1 / (Real.exp 1 * (n : ℝ)) ≤ 1 := by
    rw [div_le_one hen_pos]
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  have hc : Real.log (1 / δ) ≤ (H : ℝ) * (1 / (Real.exp 1 * (n : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ hen_pos, mul_comm]
    exact hH
  exact (Real.one_sub_pow_le_exp hp1 hc).trans (exp_neg_le_of_log_inv_le hδ le_rfl)

/-! ## Bit-Flip Mutation Distribution (`Mutate`) -/

/-- Per-element flip probability `1 / |V|` in the unit interval `I = [0, 1]`. -/
noncomputable def flipProb (V : Type*) [Fintype V] (hn : 0 < Fintype.card V) : I :=
  ⟨1 / (Fintype.card V : ℝ), by positivity, by
    rw [div_le_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast hn⟩

/-- Distribution over flip masks `V → Bool` flipping each element independently with probability
`1 / |V|` (`main.tex:767`). -/
noncomputable def flipMaskPMF (V : Type*) [Fintype V] (hn : 0 < Fintype.card V) :
    PMF (V → Bool) :=
  Cslib.Probability.PMF.pi fun _ : V ↦ Cslib.Probability.PMF.coin (flipProb V hn)

/-- Apply a Boolean flip mask to a subset `S ⊆ V`: each element `x` has its membership in `S`
toggled iff `mask x = true`. -/
def applyFlip {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (mask : V → Bool) :
    Finset V :=
  Finset.univ.filter fun x ↦ xor (decide (x ∈ S)) (mask x)

/-- Membership in `applyFlip S mask`. -/
theorem mem_applyFlip_iff {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (mask : V → Bool) (x : V) :
    x ∈ applyFlip S mask ↔ xor (decide (x ∈ S)) (mask x) = true := by
  simp [applyFlip]

/-- The `Mutate(S)` distribution (`main.tex:767`): flip each element of `V` independently with
probability `1 / |V|`. -/
noncomputable def mutatePMF {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (S : Finset V) : PMF (Finset V) :=
  (flipMaskPMF V hn).map (applyFlip S)

/-- The single-element flip mask flipping only `e : V` and no other element. -/
def singleFlip {V : Type*} [DecidableEq V] (e : V) : V → Bool :=
  fun x ↦ decide (x = e)

/-- Flipping only `e ∉ S` inserts `e` into `S`. -/
theorem applyFlip_singleFlip_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} {e : V} (he : e ∉ S) :
    applyFlip S (singleFlip e) = insert e S := by
  ext x
  rw [mem_applyFlip_iff, Finset.mem_insert]
  unfold singleFlip
  by_cases hxe : x = e
  · subst hxe
    simp [he]
  · simp [hxe]

/-- Flipping only `e ∈ S` erases `e` from `S`. -/
theorem applyFlip_singleFlip_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} {e : V} (he : e ∈ S) :
    applyFlip S (singleFlip e) = S.erase e := by
  ext x
  rw [mem_applyFlip_iff, Finset.mem_erase]
  unfold singleFlip
  by_cases hxe : x = e
  · subst hxe
    simp [he]
  · simp [hxe]

/-- Precomposing `singleFlip e` with `Equiv.swap e v₀` yields `singleFlip v₀`. -/
theorem singleFlip_comp_swap {V : Type*} [DecidableEq V] (e v₀ : V) :
    (fun x ↦ singleFlip e (Equiv.swap e v₀ x)) = singleFlip v₀ := by
  funext x
  unfold singleFlip
  by_cases hx : x = v₀
  · subst hx
    simp
  · have hne : Equiv.swap e v₀ x ≠ e := by
      intro h
      have h' := congrArg (Equiv.swap e v₀) h
      simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
      exact hx h'
    simp [hx, hne]

/-- Exact point mass of an arbitrary flip mask `m : V → Bool` under `flipMaskPMF`. -/
theorem flipMaskPMF_apply_toReal {V : Type*} [Fintype V]
    (hn : 0 < Fintype.card V) (m : V → Bool) :
    (flipMaskPMF V hn m).toReal =
      (1 / (Fintype.card V : ℝ)) ^ (Finset.univ.filter fun x : V ↦ m x = true).card *
        (1 - 1 / (Fintype.card V : ℝ)) ^ (Finset.univ.filter fun x : V ↦ m x = false).card := by
  unfold flipMaskPMF
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : V ↦ m x = true)]
  congr 1
  · trans ∏ _x ∈ Finset.univ.filter (fun x : V ↦ m x = true), (1 / (Fintype.card V : ℝ))
    · refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx' : m x = true := (Finset.mem_filter.mp hx).2
      simp [hx', Cslib.Probability.PMF.coin_apply_toReal, flipProb]
    · rw [Finset.prod_const]
  · trans ∏ _x ∈ Finset.univ.filter (fun x : V ↦ m x = false), (1 - 1 / (Fintype.card V : ℝ))
    · refine Finset.prod_congr ?_ fun x hx ↦ ?_
      · ext x; simp
      · have hx' : m x = false := (Finset.mem_filter.mp hx).2
        simp [hx', Cslib.Probability.PMF.coin_apply_toReal, flipProb]
    · rw [Finset.prod_const]

/-- Probability under `flipMaskPMF` that every element of a subset `A : Finset V` is flipped. -/
theorem flipMaskPMF_subset_true_toReal {V : Type*} [Fintype V]
    (hn : 0 < Fintype.card V) (A : Finset V) :
    ((flipMaskPMF V hn).toOuterMeasure {m | ∀ x ∈ A, m x = true}).toReal =
      (1 / (Fintype.card V : ℝ)) ^ A.card := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  trans (∑ m : V → Bool, ∏ x : V,
    if x ∈ A ∧ m x = false then (0 : ℝ)
    else (Cslib.Probability.PMF.coin (flipProb V hn) (m x)).toReal)
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m ∈ {m : V → Bool | ∀ x ∈ A, m x = true}
    · rw [ite_eq_left hm]
      simp only [Set.mem_ofPred_eq] at hm
      unfold flipMaskPMF
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ A
      · simp [hx, hm x hx]
      · simp [hx]
    · rw [ite_eq_right hm]
      simp only [Set.mem_ofPred_eq] at hm
      push Not at hm
      obtain ⟨x, hxA, hxf⟩ := hm
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hxA, Bool.eq_false_iff.mpr hxf])
  rw [← Fintype.prod_sum (fun (x : V) (b : Bool) ↦
    if x ∈ A ∧ b = false then (0 : ℝ)
    else (Cslib.Probability.PMF.coin (flipProb V hn) b).toReal)]
  have hcoord : ∀ x : V,
      (∑ b : Bool, if x ∈ A ∧ b = false then (0 : ℝ)
        else (Cslib.Probability.PMF.coin (flipProb V hn) b).toReal) =
      if x ∈ A then (1 / (Fintype.card V : ℝ)) else 1 := by
    intro x
    rw [Fintype.sum_bool]
    by_cases hx : x ∈ A
    · simp [hx, Cslib.Probability.PMF.coin_apply_toReal, flipProb]
    · simp [hx, Cslib.Probability.PMF.coin_apply_toReal]
  simp_rw [hcoord]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  congr 1
  ext x; simp

/-- Exact point mass of `singleFlip e` under `flipMaskPMF`:
`(1 / n) * (1 - 1 / n) ^ (n - 1)` (`main.tex:996`). -/
theorem flipMaskPMF_singleFlip_toReal {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (e : V) :
    (flipMaskPMF V hn (singleFlip e)).toReal =
      (1 / (Fintype.card V : ℝ)) * (1 - 1 / (Fintype.card V : ℝ)) ^ (Fintype.card V - 1) := by
  unfold flipMaskPMF
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  have hhead : (Cslib.Probability.PMF.coin (flipProb V hn) (singleFlip e e)).toReal =
      1 / (Fintype.card V : ℝ) := by
    simp [singleFlip, Cslib.Probability.PMF.coin_apply_toReal, flipProb]
  have htail : ∀ x ∈ Finset.univ.erase e,
      (Cslib.Probability.PMF.coin (flipProb V hn) (singleFlip e x)).toReal =
        1 - 1 / (Fintype.card V : ℝ) := by
    intro x hx
    have hne : x ≠ e := (Finset.mem_erase.mp hx).1
    simp [singleFlip, hne, Cslib.Probability.PMF.coin_apply_toReal, flipProb]
  rw [hhead, Finset.prod_congr rfl htail, Finset.prod_const, Finset.card_erase_of_mem
    (Finset.mem_univ e), Finset.card_univ]

/-- Lower bound `(1 / (e * n)) ≤ Pr[mask = singleFlip e]` (`main.tex:997`). -/
theorem flipMaskPMF_singleFlip_toReal_ge {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (e : V) :
    1 / (Real.exp 1 * (Fintype.card V : ℝ)) ≤ (flipMaskPMF V hn (singleFlip e)).toReal := by
  rw [flipMaskPMF_singleFlip_toReal hn e]
  have hpow := one_sub_inv_pow_ge_inv_exp hn
  have h1n : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := by positivity
  calc
    1 / (Real.exp 1 * (Fintype.card V : ℝ))
        = (1 / (Fintype.card V : ℝ)) * (Real.exp 1)⁻¹ := by ring
    _ ≤ (1 / (Fintype.card V : ℝ)) * (1 - 1 / (Fintype.card V : ℝ)) ^ (Fintype.card V - 1) :=
          mul_le_mul_of_nonneg_left hpow h1n

/-- `flipMaskPMF` is invariant under every permutation of the ground set `V`. -/
theorem flipMaskPMF_comp_equiv {V : Type*} [Fintype V] (hn : 0 < Fintype.card V)
    (π : Equiv.Perm V) (mask : V → Bool) :
    flipMaskPMF V hn (fun x ↦ mask (π x)) = flipMaskPMF V hn mask := by
  unfold flipMaskPMF
  simp only [Cslib.Probability.PMF.pi_apply]
  exact Equiv.prod_comp π fun x ↦ Cslib.Probability.PMF.coin (flipProb V hn) (mask x)

/-- The permutation-induced equivalence `(V → Bool) ≃ (V → Bool)` given by precomposition with
`π : Equiv.Perm V`. -/
def maskPermEquiv {V : Type*} (π : Equiv.Perm V) : (V → Bool) ≃ (V → Bool) where
  toFun mask x := mask (π x)
  invFun mask x := mask (π.symm x)
  left_inv mask := by funext x; simp
  right_inv mask := by funext x; simp

/-- Applying `maskPermEquiv π` to `mask` evaluates `mask` at `π x`. -/
@[simp]
theorem maskPermEquiv_apply {V : Type*} (π : Equiv.Perm V) (mask : V → Bool) (x : V) :
    maskPermEquiv π mask x = mask (π x) := by
  rfl

/-- `maskPermEquiv π` preserves `flipMaskPMF` pointwise. -/
theorem flipMaskPMF_maskPermEquiv {V : Type*} [Fintype V] (hn : 0 < Fintype.card V)
    (π : Equiv.Perm V) (mask : V → Bool) :
    flipMaskPMF V hn (maskPermEquiv π mask) = flipMaskPMF V hn mask :=
  flipMaskPMF_comp_equiv hn π mask

/-- Event probability under `p.map f` equals the preimage probability under `p`. -/
theorem toOuterMeasure_map_eq_preimage {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → β) (E : Set β) :
    (p.map f).toOuterMeasure E = p.toOuterMeasure (f ⁻¹' E) := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
  have hsum1 :
      ∑ b : β, E.indicator (p.map f) b =
      ∑ b : β, ∑ a : α, if b = f a ∧ b ∈ E then p a else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ E
    · rw [Set.indicator_of_mem hb, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hEq : b = f a
      · subst hEq; simp [hb]
      · simp [hEq]
    · rw [Set.indicator_of_notMem hb]
      symm
      exact Finset.sum_eq_zero fun a _ ↦ by simp [hb]
  rw [hsum1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : f a ∈ E
  · have ha' : a ∈ f ⁻¹' E := ha
    rw [Set.indicator_of_mem ha', Finset.sum_eq_single (f a)]
    · simp [ha]
    · intro b _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have ha' : a ∉ f ⁻¹' E := ha
    rw [Set.indicator_of_notMem ha']
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hEq : b = f a
    · subst hEq; simp [ha]
    · simp [hEq]

/-! ## Adaptive Triangular Relabeling on Finite Product PMFs -/

/-- Strict prefix of `r : Fin T → α` before coordinate `t : Fin T`. -/
def prefixOf {α : Type*} {T : ℕ} (r : Fin T → α) (t : Fin T) : Fin t.1 → α :=
  fun i ↦ r ⟨i.1, Nat.lt_trans i.2 t.2⟩

/-- Pointwise evaluation of `prefixOf`. -/
@[simp]
theorem prefixOf_apply {α : Type*} {T : ℕ} (r : Fin T → α) (t : Fin T) (i : Fin t.1) :
    prefixOf r t i = r ⟨i.1, Nat.lt_trans i.2 t.2⟩ := by
  rfl

/-- Coordinatewise adaptive map applying `τ t (prefixOf r t)` at coordinate `t`. -/
def triangularMap {α : Type*} {T : ℕ}
    (τ : ∀ t : Fin T, (Fin t.1 → α) → (α ≃ α)) (r : Fin T → α) : Fin T → α :=
  fun t ↦ τ t (prefixOf r t) (r t)

/-- Pointwise evaluation of `triangularMap`. -/
@[simp]
theorem triangularMap_apply {α : Type*} {T : ℕ}
    (τ : ∀ t : Fin T, (Fin t.1 → α) → (α ≃ α)) (r : Fin T → α) (t : Fin T) :
    triangularMap τ r t = τ t (prefixOf r t) (r t) := by
  rfl

/-- `triangularMap τ` is injective because each coordinate's equivalence depends only on strictly
earlier coordinates. -/
theorem triangularMap_injective {α : Type*} {T : ℕ}
    (τ : ∀ t : Fin T, (Fin t.1 → α) → (α ≃ α)) :
    Function.Injective (triangularMap τ) := by
  intro r₁ r₂ h
  have haux : ∀ k (hk : k < T), r₁ ⟨k, hk⟩ = r₂ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hpref : prefixOf r₁ ⟨k, hk⟩ = prefixOf r₂ ⟨k, hk⟩ := by
        funext i
        exact ih i.1 i.2 (Nat.lt_trans i.2 hk)
      have hval := congrFun h ⟨k, hk⟩
      simp only [triangularMap, hpref] at hval
      exact (τ ⟨k, hk⟩ (prefixOf r₂ ⟨k, hk⟩)).injective hval
  funext t
  exact haux t.1 t.2

/-- On a finite alphabet `α`, `triangularMap τ` is bijective. -/
theorem triangularMap_bijective {α : Type*} [Finite α] {T : ℕ}
    (τ : ∀ t : Fin T, (Fin t.1 → α) → (α ≃ α)) :
    Function.Bijective (triangularMap τ) :=
  ⟨triangularMap_injective τ, Finite.injective_iff_surjective.mp (triangularMap_injective τ)⟩

/-- Any adaptive family of `p`-preserving coordinate equivalences preserves the i.i.d. product
distribution `Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)`. -/
theorem pi_map_triangularMap {α : Type*} [Finite α] {T : ℕ} (p : PMF α)
    (τ : ∀ t : Fin T, (Fin t.1 → α) → (α ≃ α))
    (hτ : ∀ (t : Fin T) (pref : Fin t.1 → α) (a : α), p (τ t pref a) = p a) :
    (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)).map (triangularMap τ) =
      Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p) := by
  let e : (Fin T → α) ≃ (Fin T → α) :=
    Equiv.ofBijective (triangularMap τ) (triangularMap_bijective τ)
  ext u
  have h1 : (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)).map e u =
      Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p) (e.symm u) :=
    Cslib.Probability.PMF.map_equiv_apply _ e u
  change (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)).map e u = _
  rw [h1]
  have hpres : ∀ r : Fin T → α,
      Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p) (e r) =
        Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p) r := by
    intro r
    simp only [Cslib.Probability.PMF.pi_apply]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    exact hτ t (prefixOf r t) (r t)
  rw [← hpres (e.symm u), e.apply_symm_apply]

/-- Event probabilities are preserved under preimage by any `p`-preserving `triangularMap`. -/
theorem pi_toOuterMeasure_preimage_triangularMap {α : Type*} [Finite α] {T : ℕ} (p : PMF α)
    (τ : ∀ t : Fin T, (Fin t.1 → α) → (α ≃ α))
    (hτ : ∀ (t : Fin T) (pref : Fin t.1 → α) (a : α), p (τ t pref a) = p a)
    (E : Set (Fin T → α)) :
    (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)).toOuterMeasure (triangularMap τ ⁻¹' E) =
      (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)).toOuterMeasure E := by
  classical
  let _ := Fintype.ofFinite α
  let e : (Fin T → α) ≃ (Fin T → α) :=
    Equiv.ofBijective (triangularMap τ) (triangularMap_bijective τ)
  have hpres : ∀ r : Fin T → α,
      Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p) (e r) =
        Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p) r := by
    intro r
    simp only [Cslib.Probability.PMF.pi_apply]
    refine Finset.prod_congr rfl fun t _ ↦ hτ t (prefixOf r t) (r t)
  rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
  have hsum := Equiv.sum_comp e fun u ↦ E.indicator (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)) u
  rw [← hsum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : e r ∈ E
  · have hr' : r ∈ triangularMap τ ⁻¹' E := hr
    simp [Set.indicator_of_mem hr, Set.indicator_of_mem hr', hpres r]
  · have hr' : r ∉ triangularMap τ ⁻¹' E := hr
    simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr']

/-! ## Sequential Product Bound on `Fin T → α` -/

/-- If at every step `t < T`, conditioned on any history `pref : Fin t.1 → α`, the event
`bad t pref` has probability at most `q`, then the event that all `T` coordinates fall in `bad`
has probability at most `q ^ T`. -/
theorem pi_toOuterMeasure_all_le_pow {α : Type*} [Finite α] (p : PMF α) {q : ℝ} (hq : 0 ≤ q) :
    ∀ (T : ℕ) (bad : ∀ t : Fin T, (Fin t.1 → α) → Set α),
      (∀ (t : Fin T) (pref : Fin t.1 → α), (p.toOuterMeasure (bad t pref)).toReal ≤ q) →
      ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)).toOuterMeasure
        {r | ∀ t : Fin T, r t ∈ bad t (prefixOf r t)}).toReal ≤ q ^ T := by
  let _ := Fintype.ofFinite α
  intro T
  induction T with
  | zero =>
    intro bad _
    rw [pow_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa only [ENNReal.ofReal_one] using Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
  | succ m ih =>
    intro bad hbad
    classical
    let E : Set (Fin (m + 1) → α) := {r | ∀ t : Fin (m + 1), r t ∈ bad t (prefixOf r t)}
    have hE_eq :
        ((Cslib.Probability.PMF.pi (fun _ : Fin (m + 1) ↦ p)).toOuterMeasure E).toReal =
        ∑ r : Fin (m + 1) → α,
          E.indicator (fun x ↦
            (Cslib.Probability.PMF.pi (fun _ : Fin (m + 1) ↦ p) x).toReal) r := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r ∈ E <;> simp [hr]
    rw [hE_eq]
    let splitEquiv : (Fin (m + 1) → α) ≃ α × (Fin m → α) :=
      { toFun := fun r ↦ (r 0, Fin.tail r)
        invFun := fun pair ↦ Fin.cons (α := fun _ ↦ α) pair.1 pair.2
        left_inv := fun r ↦ Fin.cons_self_tail r
        right_inv := fun ⟨a, tail⟩ ↦ by simp }
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
    let E0 : Set α := bad 0 Fin.elim0
    have hstep : ∀ a : α,
        (∑ tail : Fin m → α,
          E.indicator (fun x ↦ (Cslib.Probability.PMF.pi (fun _ : Fin (m + 1) ↦ p) x).toReal)
            (Fin.cons (α := fun _ ↦ α) a tail)) ≤
        E0.indicator (fun x ↦ (p x).toReal) a * q ^ m := by
      intro a
      let bad' : ∀ t : Fin m, (Fin t.1 → α) → Set α := fun t pref ↦
        bad t.succ (fun i : Fin t.succ.1 ↦
          if hi : i.1 = 0 then a
          else pref ⟨i.1 - 1, by have h := i.2; simp only [Fin.val_succ] at h; omega⟩)
      let E' : Set (Fin m → α) := {r | ∀ t : Fin m, r t ∈ bad' t (prefixOf r t)}
      have hih := ih bad' (fun t pref ↦ hbad t.succ _)
      have hE'_eq :
          ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)).toOuterMeasure E').toReal =
          ∑ tail : Fin m → α,
            E'.indicator (fun x ↦
              (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p) x).toReal) tail := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun tail _ ↦ ?_
        by_cases ht : tail ∈ E' <;> simp [ht]
      rw [hE'_eq] at hih
      by_cases ha : a ∈ E0
      · rw [Set.indicator_of_mem ha]
        have hterm : ∀ tail : Fin m → α,
            E.indicator (fun x ↦ (Cslib.Probability.PMF.pi (fun _ : Fin (m + 1) ↦ p) x).toReal)
              (Fin.cons (α := fun _ ↦ α) a tail) =
            (p a).toReal *
              E'.indicator (fun x ↦ (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p) x).toReal)
                tail := by
          intro tail
          have hpi : (Cslib.Probability.PMF.pi (fun _ : Fin (m + 1) ↦ p)
              (Fin.cons (α := fun _ ↦ α) a tail)).toReal =
              (p a).toReal * (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p) tail).toReal := by
            simp only [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ, Fin.cons_zero,
              Fin.cons_succ, ENNReal.toReal_mul]
          have hmem : Fin.cons (α := fun _ ↦ α) a tail ∈ E ↔ tail ∈ E' := by
            constructor
            · intro hall t
              have hts := hall t.succ
              have hprefEq : prefixOf (Fin.cons (α := fun _ ↦ α) a tail) t.succ =
                  (fun i : Fin t.succ.1 ↦
                    if hi : i.1 = 0 then a
                    else prefixOf tail t
                      ⟨i.1 - 1, by have h := i.2; simp only [Fin.val_succ] at h; omega⟩) := by
                funext i
                rcases i with ⟨iv, hiv⟩
                cases iv with
                | zero => simp [prefixOf]
                | succ j =>
                  simp only [prefixOf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                    Nat.add_sub_cancel]
                  exact Fin.cons_succ (α := fun _ ↦ α) a tail
                    ⟨j, by have := t.2; simp only [Fin.val_succ] at hiv; omega⟩
              simpa only [Fin.cons_succ, bad', hprefEq] using hts
            · intro hall t
              refine Fin.cases ?_ (fun s ↦ ?_) t
              · have h0 : prefixOf (Fin.cons (α := fun _ ↦ α) a tail) 0 = Fin.elim0 := by
                  funext i
                  exact Fin.elim0 i
                simpa only [Fin.cons_zero, h0] using ha
              · have hprefEq : prefixOf (Fin.cons (α := fun _ ↦ α) a tail) s.succ =
                    (fun i : Fin s.succ.1 ↦
                      if hi : i.1 = 0 then a
                      else prefixOf tail s
                        ⟨i.1 - 1, by have h := i.2; simp only [Fin.val_succ] at h; omega⟩) := by
                  funext i
                  rcases i with ⟨iv, hiv⟩
                  cases iv with
                  | zero => simp [prefixOf]
                  | succ j =>
                    simp only [prefixOf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                      Nat.add_sub_cancel]
                    exact Fin.cons_succ (α := fun _ ↦ α) a tail
                      ⟨j, by have := s.2; simp only [Fin.val_succ] at hiv; omega⟩
                simpa only [Fin.cons_succ, bad', hprefEq] using hall s
          by_cases hcond : tail ∈ E'
          · rw [Set.indicator_of_mem hcond, Set.indicator_of_mem (hmem.mpr hcond), hpi]
          · rw [Set.indicator_of_notMem hcond, Set.indicator_of_notMem (fun h ↦ hcond (hmem.mp h)),
              mul_zero]
        simp_rw [hterm, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hih ENNReal.toReal_nonneg
      · rw [Set.indicator_of_notMem ha, zero_mul]
        refine le_of_eq (Finset.sum_eq_zero fun tail _ ↦ ?_)
        have hnot : Fin.cons (α := fun _ ↦ α) a tail ∉ E := by
          intro h
          have h0 := h 0
          have hpref0 : prefixOf (Fin.cons (α := fun _ ↦ α) a tail) 0 = Fin.elim0 := by
            funext i
            exact Fin.elim0 i
          rw [Fin.cons_zero, hpref0] at h0
          exact ha h0
        exact Set.indicator_of_notMem hnot _
    have hsum_le :
        (∑ a : α, ∑ tail : Fin m → α,
          E.indicator (fun x ↦ (Cslib.Probability.PMF.pi (fun _ : Fin (m + 1) ↦ p) x).toReal)
            (splitEquiv.symm (a, tail))) ≤
        (∑ a : α, E0.indicator (fun x ↦ (p x).toReal) a) * q ^ m := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ ↦ hstep a
    refine hsum_le.trans ?_
    have hbad0 : (∑ a : α, E0.indicator (fun x ↦ (p x).toReal) a) ≤ q := by
      have hb := hbad 0 Fin.elim0
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hb
      refine le_trans (le_of_eq ?_) hb
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ E0 <;> simp [ha, E0]
    calc
      (∑ a : α, E0.indicator (fun x ↦ (p x).toReal) a) * q ^ m
          ≤ q * q ^ m := mul_le_mul_of_nonneg_right hbad0 (pow_nonneg hq m)
      _ = q ^ (m + 1) := by rw [pow_succ']

end Papers.arxiv_2405_05942
