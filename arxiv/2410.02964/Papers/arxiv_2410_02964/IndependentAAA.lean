module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingbo Hua, "A Simple Method for Secret-Key
   Generation Between Mobile Users Across Networks", arXiv:2410.02964,
   https://arxiv.org/abs/2410.02964, DOI: https://doi.org/10.1016/j.sigpro.2024.109744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02964.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Performance of the AAA Method: Theorems 1 and 2

Formalizes Section 2.1 (`main.tex:57–168`) of Yingbo Hua, *A Simple Method for Secret-Key
Generation Between Mobile Users Across Networks* (`arXiv:2410.02964`):

* **Theorem 1** (`\label{Theorem}`, eqs. `(eq:def_new)`, `(eq:Ej)`, `(eq:E1)`, `(eq:Hkjzj2)`):
  additivity across bit positions `ε_j^{(L)} = ∑_l ε_{l,j}`, the closed-form per-bit equivocation
  `ε_{l,j} = 1 - ∏_i (1 - μ_{l,i})`, the recursive formula `ε_{j+1} = (1 - μ_{j+1}) ε_j + μ_{j+1}`,
  the alternative-proof probability identity `ε_j = P(∃ i, E_i = †)`, and Properties 1–4.
  For Property 3 (`main.tex:76`), we provide a counterexample showing that `0 < μ_i < 1` alone does
  not guarantee `ε_j → 1`, together with the sharp necessary-and-sufficient divergence criterion
  `¬ Summable μ` and the uniform-lower-bound criterion on a growing subset `𝒮`.
* **Theorem 2** (`\label{Theorem_2}`, `main.tex:154–167`): for `L` independent uniform bits chosen
  from each independently intercepted file `i`, `ε_j^{(L)} = L (1 - ∏_i (1 - μ_i))`.
-/

public section

namespace Papers.arxiv_2410_02964

open scoped ENNReal unitInterval
open Cslib.Probability.PMF

/-! ### Helper lemmas for product PMFs and real products -/

private theorem pi_pure {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (a : ∀ i, α i) :
    pi (fun i ↦ PMF.pure (a i)) = PMF.pure a := by
  classical
  ext x
  rw [pi_apply, PMF.pure_apply]
  by_cases hx : x = a
  · subst hx; simp
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i, x i ≠ a i := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])

private theorem pi_eq_bind_update_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (i₀ : ι) (d : α i₀) :
    pi p =
      (pi (Function.update p i₀ (PMF.pure d))).bind fun x ↦
        (p i₀).map fun v ↦ Function.update x i₀ v := by
  ext y
  rw [pi_apply, PMF.bind_apply]
  have hsingle : ∀ x : ∀ i, α i, x ≠ Function.update y i₀ d →
      pi (Function.update p i₀ (PMF.pure d)) x *
        ((p i₀).map fun v ↦ Function.update x i₀ v) y = 0 := by
    intro x hx
    by_cases hxi : x i₀ = d
    · have hzero : ((p i₀).map fun v ↦ Function.update x i₀ v) y = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun v ↦ ?_
        split_ifs with h
        · exfalso
          apply hx
          funext i
          by_cases hi : i = i₀
          · subst hi; simp [hxi]
          · have := congrFun h i
            simpa [Function.update_of_ne hi] using this.symm
        · rfl
      rw [hzero, mul_zero]
    · have hzero : pi (Function.update p i₀ (PMF.pure d)) x = 0 := by
        rw [pi_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [Function.update_self, PMF.pure_apply, hxi]
      rw [hzero, zero_mul]
  rw [tsum_eq_single (Function.update y i₀ d) hsingle]
  have hinj : Function.Injective (Function.update (Function.update y i₀ d) i₀) := by
    intro v₁ v₂ h
    have := congrFun h i₀
    simpa [Function.update_self] using this
  have hmap :
      ((p i₀).map fun v ↦ Function.update (Function.update y i₀ d) i₀ v) y = p i₀ (y i₀) := by
    have hupd : Function.update (Function.update y i₀ d) i₀ (y i₀) = y := by
      simp [Function.update_idem]
    have := map_apply_of_injective (p i₀) hinj (y i₀)
    rwa [hupd] at this
  rw [hmap, pi_apply,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ p i (y i)) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ Function.update p i₀ (PMF.pure d) i (Function.update y i₀ d i))
      (Finset.mem_univ i₀)]
  simp only [Function.update_self, PMF.pure_apply_self, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
  simp [Function.update_of_ne hne]

/-- Weierstrass product lower bound: for `a_i ∈ [0, 1]`, `1 - ∑ a_i ≤ ∏ (1 - a_i)`. -/
private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha₀ : ∀ i ∈ s, 0 ≤ a i) (ha₁ : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx₀ : 0 ≤ a x := ha₀ x (Finset.mem_insert_self x s)
    have hx₁ : a x ≤ 1 := ha₁ x (Finset.mem_insert_self x s)
    have hs₀ : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha₀ i (Finset.mem_insert_of_mem hi)
    have hs₁ : ∀ i ∈ s, a i ≤ 1 := fun i hi ↦ ha₁ i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs₀
    have hih := ih hs₀ hs₁
    nlinarith

/-- Union-bound upper bound: for `a_i ∈ [0, 1]`, `1 - ∏ (1 - a_i) ≤ ∑ a_i`. -/
private theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha₀ : ∀ i ∈ s, 0 ≤ a i) (ha₁ : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  linarith [one_sub_sum_le_prod_one_sub s ha₀ ha₁]

/-! ### Conditional posterior of `K_j` given `ℰ_j` (alternative proof, `main.tex:152`) -/

/-- If Eve misses at least one bit (`e i₀ = none`), the posterior law of `K_j = xorBits 𝒳_j`
given `ℰ_j = e` is uniform on `Bool` (`main.tex:152`). -/
theorem posterior_xorBits_of_exists_none {j : ℕ} (e : Fin j → Option Bool)
    (h : ∃ i, e i = none) :
    (pi fun i ↦ singleBitPosterior (e i)).map xorBits = uniformOfFintype Bool := by
  obtain ⟨i₀, hi₀⟩ := h
  rw [pi_eq_bind_update_coord _ i₀ false, PMF.map_bind]
  have hstep : ∀ x : Fin j → Bool,
      (((singleBitPosterior (e i₀)).map fun v ↦ Function.update x i₀ v).map xorBits) =
        uniformOfFintype Bool := by
    intro x
    rw [hi₀, singleBitPosterior_none, PMF.map_comp]
    let c : Bool := xor (xorBits x) (x i₀)
    let eqv : Bool ≃ Bool :=
      { toFun := fun v ↦ xor c v
        invFun := fun v ↦ xor c v
        left_inv := fun v ↦ by cases c <;> cases v <;> rfl
        right_inv := fun v ↦ by cases c <;> cases v <;> rfl }
    have hfun : (xorBits ∘ Function.update x i₀) = eqv := by
      funext v
      simp only [Function.comp_apply, xorBits_update, eqv, Equiv.coe_fn_mk, c]
      cases xorBits x <;> cases x i₀ <;> cases v <;> rfl
    rw [hfun, uniformOfFintype_map_equiv]
  simp_rw [hstep]
  exact PMF.bind_const _ _

/-- If Eve intercepts every bit (`∀ i, e i ≠ none`), `K_j` is deterministically known to Eve
(`main.tex:152`). -/
theorem posterior_xorBits_of_forall_ne_none {j : ℕ} (e : Fin j → Option Bool)
    (h : ∀ i, e i ≠ none) :
    (pi fun i ↦ singleBitPosterior (e i)).map xorBits =
      PMF.pure (xorBits fun i ↦ (e i).getD false) := by
  have hpi : (pi fun i ↦ singleBitPosterior (e i)) =
      PMF.pure (fun i ↦ (e i).getD false) := by
    rw [← pi_pure]
    congr 1; funext i
    cases hei : e i with
    | none => exact absurd hei (h i)
    | some y => simp [singleBitPosterior_some]
  rw [hpi, PMF.pure_map]

private theorem sum_pi_erasureMarginal_all_some {j : ℕ} (μ : Fin j → I) :
    ∑ e : Fin j → Option Bool,
      ((pi fun i ↦ erasureMarginal (μ i)) e).toReal * (if ∀ i, e i ≠ none then (1 : ℝ) else 0) =
      ∏ i, (1 - (μ i : ℝ)) := by
  have hterm : ∀ e : Fin j → Option Bool,
      ((pi fun i ↦ erasureMarginal (μ i)) e).toReal * (if ∀ i, e i ≠ none then (1 : ℝ) else 0) =
        ∏ i, (erasureMarginal (μ i) (e i)).toReal * (if e i ≠ none then (1 : ℝ) else 0) := by
    intro e
    rw [pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    congr 1
    by_cases hall : ∀ i, e i ≠ none
    · simp [hall]
    · simp only [hall, ↓reduceIte]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i b ↦ (erasureMarginal (μ i) b).toReal *
    (if b ≠ none then (1 : ℝ) else 0))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, Option.some_ne_none,
    not_false_eq_true, mul_one, zero_add, erasureMarginal_apply_some_toReal]
  ring

private theorem sum_pi_erasureMarginal_exists_none {j : ℕ} (μ : Fin j → I) :
    ∑ e : Fin j → Option Bool,
      ((pi fun i ↦ erasureMarginal (μ i)) e).toReal * (if ∃ i, e i = none then (1 : ℝ) else 0) =
      1 - ∏ i, (1 - (μ i : ℝ)) := by
  have htotal : ∑ e : Fin j → Option Bool,
      ((pi fun i ↦ erasureMarginal (μ i)) e).toReal = 1 :=
    sum_toReal _
  have hsplit : ∀ e : Fin j → Option Bool,
      ((pi fun i ↦ erasureMarginal (μ i)) e).toReal * (if ∃ i, e i = none then (1 : ℝ) else 0) +
        ((pi fun i ↦ erasureMarginal (μ i)) e).toReal *
          (if ∀ i, e i ≠ none then (1 : ℝ) else 0) =
        ((pi fun i ↦ erasureMarginal (μ i)) e).toReal := by
    intro e
    by_cases h : ∃ i, e i = none
    · have hall : ¬ ∀ i, e i ≠ none := by
        obtain ⟨i, hi⟩ := h; intro hf; exact hf i hi
      simp [h, hall]
    · have hall : ∀ i, e i ≠ none := by
        intro i hi; exact h ⟨i, hi⟩
      simp [hall]
  have hadd := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) ↦ hsplit e
  rw [Finset.sum_add_distrib, sum_pi_erasureMarginal_all_some, htotal] at hadd
  linarith

/-! ### Theorem 1 (`main.tex:66–79`, eqs. `(eq:def_new)`, `(eq:Ej)`, `(eq:E1)`, `(eq:Hkjzj2)`) -/

/-- **Theorem 1, eq. `(eq:Ej)`**: for `j` independent uniform bits with Eve's erasure
probabilities `μ : Fin j → I`, the per-bit key equivocation is
`ε_j = 1 - ∏_{i=1}^j (1 - μ_i)`. -/
theorem singleBitEquivocation_eq {j : ℕ} (μ : Fin j → I) :
    singleBitEquivocation μ = 1 - ∏ i, (1 - (μ i : ℝ)) := by
  rw [singleBitEquivocation_eq_conditionalEntropy, indepKeyJoint_eq_bind_posterior,
    conditionalEntropy_bind_pair]
  have hent : ∀ e : Fin j → Option Bool,
      entropy ((pi fun i ↦ singleBitPosterior (e i)).map xorBits) =
        if ∃ i, e i = none then 1 else 0 := by
    intro e
    by_cases h : ∃ i, e i = none
    · simp [h, posterior_xorBits_of_exists_none e h, entropy_uniform]
    · have hall : ∀ i, e i ≠ none := fun i hi ↦ h ⟨i, hi⟩
      simp [h, posterior_xorBits_of_forall_ne_none e hall]
  simp_rw [hent]
  exact sum_pi_erasureMarginal_exists_none μ

/-- **Theorem 1, eq. `(eq:E1)`**: at time `j = 1`, `ε_1 = μ_1`. -/
theorem singleBitEquivocation_one (μ : I) :
    singleBitEquivocation (fun _ : Fin 1 ↦ μ) = μ := by
  rw [singleBitEquivocation_eq, Fin.prod_univ_one]
  ring

/-- **Theorem 1, eq. `(eq:Hkjzj2)`**: the equivocation recurrence
`ε_{j+1} = (1 - μ_{j+1}) ε_j + μ_{j+1}`. -/
theorem singleBitEquivocation_succ {j : ℕ} (μ : Fin (j + 1) → I) :
    singleBitEquivocation μ =
      (1 - (μ (Fin.last j) : ℝ)) * singleBitEquivocation (Fin.init μ) + μ (Fin.last j) := by
  rw [singleBitEquivocation_eq, singleBitEquivocation_eq, Fin.prod_univ_castSucc]
  change 1 - (∏ i : Fin j, (1 - (Fin.init μ i : ℝ))) * (1 - (μ (Fin.last j) : ℝ)) = _
  ring

/-- **Alternative proof identity** (`main.tex:152`): `ε_j` equals the probability `p_0` that Eve
misses at least one of the bits `X_1, …, X_j`. -/
theorem singleBitEquivocation_eq_prob_exists_none {j : ℕ} (μ : Fin j → I) :
    singleBitEquivocation μ =
      (((indepKeyJoint μ).map fun p ↦ decide (∃ i, p.1 i = none)) true).toReal := by
  rw [singleBitEquivocation_eq, ← sum_pi_erasureMarginal_exists_none]
  have hmap : ((indepKeyJoint μ).map fun p ↦ decide (∃ i, p.1 i = none)) =
      (pi fun i ↦ erasureMarginal (μ i)).map fun e ↦ decide (∃ i, e i = none) := by
    rw [indepKeyJoint_eq_bind_posterior, PMF.map_bind]
    have hconst : (fun e : Fin j → Option Bool ↦
        (((pi fun i ↦ singleBitPosterior (e i)).map xorBits).map (e, ·)).map
          fun p ↦ decide (∃ i, p.1 i = none)) =
        fun e ↦ PMF.pure (decide (∃ i, e i = none)) := by
      funext e
      rw [PMF.map_comp]
      change PMF.map (Function.const Bool (decide (∃ i, e i = none))) _ = _
      exact PMF.map_const _ _
    rw [hconst, PMF.map]
    rfl
  rw [hmap, map_apply_toReal]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : ∃ i, e i = none <;> simp [h]

/-- **Theorem 1 (additivity across `l`)**: under independent realizations across `l = 1, …, L`,
`ε_j^{(L)} = ∑_{l=1}^L ε_{l,j}` (`main.tex:67`). -/
theorem multiBitIndepEquivocation_eq_sum {L j : ℕ} (μ : Fin L → Fin j → I) :
    multiBitIndepEquivocation μ = ∑ l, singleBitEquivocation (μ l) := by
  rw [multiBitIndepEquivocation_eq_conditionalEntropy, multiBitIndepKeyJoint_eq_pi_map,
    conditionalEntropy]
  have hinj : Function.Injective (fun ω : Fin L → (Fin j → Option Bool) × Bool ↦
      (fun l ↦ (ω l).1, fun l ↦ (ω l).2)) := by
    intro ω₁ ω₂ h
    funext l
    exact Prod.ext (congrFun (Prod.mk.inj h).1 l) (congrFun (Prod.mk.inj h).2 l)
  rw [entropy_map_of_injective _ hinj, entropy_pi]
  have hfst : (((pi fun l ↦ indepKeyJoint (μ l)).map
      fun ω ↦ (fun l ↦ (ω l).1, fun l ↦ (ω l).2)).map Prod.fst) =
      pi fun l ↦ (indepKeyJoint (μ l)).map Prod.fst := by
    rw [PMF.map_comp, pi_map]
    rfl
  rw [hfst, entropy_pi, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [singleBitEquivocation_eq_conditionalEntropy, conditionalEntropy]

/-- **Theorem 1 (full closed form, `main.tex:66–71`)**:
`ε_j^{(L)} = ∑_{l=1}^L (1 - ∏_{i=1}^j (1 - μ_{l,i}))`. -/
theorem theorem1_multiBitIndepEquivocation {L j : ℕ} (μ : Fin L → Fin j → I) :
    multiBitIndepEquivocation μ = ∑ l, (1 - ∏ i, (1 - (μ l i : ℝ))) := by
  rw [multiBitIndepEquivocation_eq_sum]
  exact Finset.sum_congr rfl fun l _ ↦ singleBitEquivocation_eq (μ l)

/-- **Theorem 1, Item 1 (`main.tex:74`)**: `ε_{l,j} ≥ ε_{l,j-1}` (single-step monotonicity). -/
theorem theorem1_item1_step_monotone {j : ℕ} (μ : Fin (j + 1) → I) :
    singleBitEquivocation (Fin.init μ) ≤ singleBitEquivocation μ := by
  rw [singleBitEquivocation_succ]
  have hle1 : singleBitEquivocation (Fin.init μ) ≤ 1 := by
    rw [singleBitEquivocation_eq]
    have hprod : 0 ≤ ∏ i : Fin j, (1 - (Fin.init μ i : ℝ)) :=
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (Fin.init μ i).2.2
    linarith
  have hμ0 : 0 ≤ (μ (Fin.last j) : ℝ) := (μ (Fin.last j)).2.1
  nlinarith

/-- **Theorem 1, Item 1 (`main.tex:74`)**: `ε_{l,j}` is a non-decreasing function of `j`. -/
theorem theorem1_item1_monotone (μ : ℕ → I) :
    Monotone fun j ↦ singleBitEquivocation (fun i : Fin j ↦ μ i) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  exact theorem1_item1_step_monotone (fun i : Fin (j + 1) ↦ μ i)

/-- **Theorem 1, Item 2 (`main.tex:75`)**: if `μ_{l,i} = 1` for some `i < j_0`, then
`ε_{l,j} = 1` for all `j ≥ j_0`. -/
theorem theorem1_item2_perfect_secrecy (μ : ℕ → I) {j₀ j : ℕ} (hj : j₀ ≤ j)
    (h : ∃ i < j₀, (μ i : ℝ) = 1) :
    singleBitEquivocation (fun i : Fin j ↦ μ i) = 1 := by
  obtain ⟨i, hi, hμ⟩ := h
  rw [singleBitEquivocation_eq]
  have hprod : ∏ k : Fin j, (1 - (μ k : ℝ)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨i, lt_of_lt_of_le hi hj⟩) ?_
    simp [hμ]
  rw [hprod, sub_zero]

/-- **Counterexample to unguarded Theorem 1, Item 3 (`main.tex:76`)**:
taking `μ_i = 2^{-(i + 2)} ∈ (0, 1)` for every `i ∈ ℕ` gives `0 < μ_i < 1` on all of `ℕ`
(so `|𝒮 ∩ {0, …, j - 1}| = j → ∞`), yet `ε_j ≤ 1 / 2` for every `j`, so `ε_j ↛ 1`. -/
theorem theorem1_item3_counterexample :
    ∃ μ : ℕ → I,
      (∀ i, 0 < (μ i : ℝ) ∧ (μ i : ℝ) < 1) ∧
      (∀ j, singleBitEquivocation (fun i : Fin j ↦ μ i) ≤ 1 / 2) ∧
      ¬ Filter.Tendsto (fun j ↦ singleBitEquivocation (fun i : Fin j ↦ μ i))
          Filter.atTop (nhds 1) := by
  let f : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i + 2)
  have hf_pos : ∀ i, 0 < f i := fun i ↦ by positivity
  have hf_lt : ∀ i, f i < 1 := fun i ↦
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  let μ : ℕ → I := fun i ↦ ⟨f i, (hf_pos i).le, (hf_lt i).le⟩
  have hbound : ∀ j, singleBitEquivocation (fun i : Fin j ↦ μ i) ≤ 1 / 2 := by
    intro j
    rw [singleBitEquivocation_eq]
    have hle := one_sub_prod_le_sum (Finset.univ : Finset (Fin j))
      (fun i _ ↦ (μ i).2.1) (fun i _ ↦ (μ i).2.2)
    have hgeom : ∑ i ∈ Finset.range j, ((1 / 2 : ℝ) ^ (i + 2)) ≤ 1 / 2 := by
      have hfactor : ∑ i ∈ Finset.range j, ((1 / 2 : ℝ) ^ (i + 2)) =
          (1 / 4 : ℝ) * ∑ i ∈ Finset.range j, ((1 / 2 : ℝ) ^ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hfactor, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hpow : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
      have halg : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ j - 1) / (1 / 2 - 1)) =
          (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ j) := by ring
      linarith
    have hsum : ∑ i : Fin j, (μ i : ℝ) ≤ 1 / 2 := by
      change ∑ i : Fin j, f i ≤ 1 / 2
      rw [Fin.sum_univ_eq_sum_range f j]
      exact hgeom
    linarith
  refine ⟨μ, fun i ↦ ⟨hf_pos i, hf_lt i⟩, hbound, ?_⟩
  intro htend
  have hlim : (1 : ℝ) ≤ 1 / 2 :=
    le_of_tendsto htend (Filter.Eventually.of_forall hbound)
  linarith

/-- **Sharp repair of Theorem 1, Item 3 (`main.tex:76`)**: when `μ_i ∈ [0, 1)` for all `i`,
`ε_j → 1` as `j → ∞` if and only if `∑_{i=0}^∞ μ_i` diverges (`¬ Summable μ`). -/
theorem theorem1_item3_tendsto_iff (μ : ℕ → I) (hμ : ∀ i, (μ i : ℝ) < 1) :
    Filter.Tendsto (fun j ↦ singleBitEquivocation (fun i : Fin j ↦ μ i)) Filter.atTop (nhds 1) ↔
      ¬ Summable fun i ↦ (μ i : ℝ) := by
  have heq : (fun j ↦ singleBitEquivocation (fun i : Fin j ↦ μ i)) =
      fun j ↦ 1 - ∏ i ∈ Finset.range j, (1 - (μ i : ℝ)) := by
    funext j
    rw [singleBitEquivocation_eq, Fin.prod_univ_eq_prod_range (fun i ↦ 1 - (μ i : ℝ)) j]
  rw [heq]
  constructor
  · intro htend hsum
    have htend0 :
        Filter.Tendsto (fun j ↦ ∏ i ∈ Finset.range j, (1 - (μ i : ℝ))) Filter.atTop (nhds 0) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub htend
      simpa using h1
    have htsum_tend : Filter.Tendsto (fun N ↦ ∑' k, (μ (k + N) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_sum_nat_add (fun i ↦ (μ i : ℝ))
    have hev : ∀ᶠ N in Filter.atTop, ∑' k, (μ (k + N) : ℝ) < 1 / 2 :=
      htsum_tend.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨N, hN⟩ := hev.exists
    have hpref_pos : 0 < ∏ i ∈ Finset.range N, (1 - (μ i : ℝ)) :=
      Finset.prod_pos fun i _ ↦ sub_pos.mpr (hμ i)
    have hlower : ∀ j ≥ N,
        (∏ i ∈ Finset.range N, (1 - (μ i : ℝ))) * (1 / 2) ≤
          ∏ i ∈ Finset.range j, (1 - (μ i : ℝ)) := by
      intro j hj
      have hsplit : ∏ i ∈ Finset.range j, (1 - (μ i : ℝ)) =
          (∏ i ∈ Finset.range N, (1 - (μ i : ℝ))) *
            ∏ i ∈ Finset.Ico N j, (1 - (μ i : ℝ)) := by
        have hunion : Finset.range j = Finset.range N ∪ Finset.Ico N j := by
          simp only [Finset.range_eq_Ico]
          exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hj).symm
        rw [hunion, Finset.prod_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          simp only [Finset.mem_range] at hx₁
          simp only [Finset.mem_Ico] at hx₂
          omega)]
      rw [hsplit]
      refine mul_le_mul_of_nonneg_left ?_ hpref_pos.le
      have hweier := one_sub_sum_le_prod_one_sub (Finset.Ico N j)
        (fun i _ ↦ (μ i).2.1) (fun i _ ↦ (μ i).2.2)
      have hsum_le : ∑ i ∈ Finset.Ico N j, (μ i : ℝ) ≤ ∑' k, (μ (k + N) : ℝ) := by
        have hshift : ∑ i ∈ Finset.Ico N j, (μ i : ℝ) =
            ∑ k ∈ Finset.range (j - N), (μ (k + N) : ℝ) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [add_comm]
        rw [hshift]
        exact (hsum.comp_injective (add_left_injective N)).sum_le_tsum
          (Finset.range (j - N)) (fun k _ ↦ (μ (k + N)).2.1)
      linarith
    have hlim_ge : (∏ i ∈ Finset.range N, (1 - (μ i : ℝ))) * (1 / 2) ≤ 0 :=
      ge_of_tendsto htend0 (Filter.eventually_atTop.mpr ⟨N, hlower⟩)
    linarith
  · intro hnsum
    have hdiv : Filter.Tendsto (fun j ↦ ∑ i ∈ Finset.range j, (μ i : ℝ)) Filter.atTop
        Filter.atTop :=
      not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i ↦ (μ i).2.1) |>.mp hnsum
    have hexp : Filter.Tendsto (fun j ↦ Real.exp (-(∑ i ∈ Finset.range j, (μ i : ℝ))))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hdiv)
    have hprod0 :
        Filter.Tendsto (fun j ↦ ∏ i ∈ Finset.range j, (1 - (μ i : ℝ))) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun j ↦ Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (μ i).2.2) ?_ hexp
      intro j
      calc
        ∏ i ∈ Finset.range j, (1 - (μ i : ℝ))
            ≤ ∏ i ∈ Finset.range j, Real.exp (-(μ i : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (μ i).2.2) fun i _ ↦ ?_
          linarith [Real.add_one_le_exp (-(μ i : ℝ))]
        _ = Real.exp (-(∑ i ∈ Finset.range j, (μ i : ℝ))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hprod0
    simpa using h1

/-- **Uniform-lower-bound repair of Theorem 1, Item 3 (`main.tex:76`)**: if `μ_i ≥ δ > 0` for
every `i ∈ S` and the number of indices in `S ∩ {0, …, j - 1}` tends to infinity, then
`ε_j → 1` as `j → ∞`. -/
theorem theorem1_item3_tendsto_of_uniform_lower_bound (μ : ℕ → I) (S : Set ℕ)
    [DecidablePred (· ∈ S)] {δ : ℝ} (hδ : 0 < δ) (hS_lb : ∀ i ∈ S, δ ≤ (μ i : ℝ))
    (hS_grow : Filter.Tendsto (fun j ↦ ((Finset.range j).filter (· ∈ S)).card)
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun j ↦ singleBitEquivocation (fun i : Fin j ↦ μ i)) Filter.atTop (nhds 1) := by
  have heq : (fun j ↦ singleBitEquivocation (fun i : Fin j ↦ μ i)) =
      fun j ↦ 1 - ∏ i ∈ Finset.range j, (1 - (μ i : ℝ)) := by
    funext j
    rw [singleBitEquivocation_eq, Fin.prod_univ_eq_prod_range (fun i ↦ 1 - (μ i : ℝ)) j]
  rw [heq]
  have hprod0 :
      Filter.Tendsto (fun j ↦ ∏ i ∈ Finset.range j, (1 - (μ i : ℝ))) Filter.atTop (nhds 0) := by
    by_cases hδ1 : 1 ≤ δ
    · have hev : ∀ᶠ j in Filter.atTop, 1 ≤ ((Finset.range j).filter (· ∈ S)).card :=
        hS_grow.eventually (Filter.eventually_ge_atTop 1)
      refine tendsto_const_nhds.congr' (hev.mono fun j hj ↦ ?_)
      have hcard_pos : 0 < ((Finset.range j).filter (· ∈ S)).card :=
        lt_of_lt_of_le Nat.zero_lt_one hj
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
      have hi' : i ∈ Finset.range j ∧ i ∈ S := Finset.mem_filter.mp hi
      have hμ1 : (μ i : ℝ) = 1 := le_antisymm (μ i).2.2 (hδ1.trans (hS_lb i hi'.2))
      exact (Finset.prod_eq_zero hi'.1 (by simp [hμ1])).symm
    · push Not at hδ1
      have hpow0 : Filter.Tendsto (fun j ↦ (1 - δ) ^ ((Finset.range j).filter (· ∈ S)).card)
          Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp hS_grow
      refine squeeze_zero (fun j ↦ Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (μ i).2.2) ?_ hpow0
      intro j
      calc
        ∏ i ∈ Finset.range j, (1 - (μ i : ℝ))
            ≤ ∏ i ∈ (Finset.range j).filter (· ∈ S), (1 - (μ i : ℝ)) := by
          have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.range j) (· ∈ S)
            (fun i ↦ 1 - (μ i : ℝ))
          rw [← hsplit]
          have hnonneg : 0 ≤ ∏ i ∈ (Finset.range j).filter (· ∈ S), (1 - (μ i : ℝ)) :=
            Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (μ i).2.2
          have hle1 : ∏ i ∈ (Finset.range j).filter (fun i ↦ ¬ i ∈ S), (1 - (μ i : ℝ)) ≤ 1 :=
            Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (μ i).2.2)
              (fun i _ ↦ by linarith [(μ i).2.1])
          nlinarith
        _ ≤ (1 - δ) ^ ((Finset.range j).filter (· ∈ S)).card := by
          rw [← Finset.prod_const]
          refine Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (μ i).2.2) fun i hi ↦ ?_
          have hi' : i ∈ Finset.range j ∧ i ∈ S := Finset.mem_filter.mp hi
          linarith [hS_lb i hi'.2]
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hprod0
  simpa using h1

/-- **Theorem 1, Item 4 (`main.tex:77`)**: `ε_{l,j} = 0` iff `μ_{l,i} = 0` for all `i`. -/
theorem theorem1_item4_eq_zero_iff {j : ℕ} (μ : Fin j → I) :
    singleBitEquivocation μ = 0 ↔ ∀ i, (μ i : ℝ) = 0 := by
  rw [singleBitEquivocation_eq, sub_eq_zero, eq_comm]
  constructor
  · intro hprod i
    by_contra hne
    have hlt : 1 - (μ i : ℝ) < 1 := by
      have hpos : 0 < (μ i : ℝ) := lt_of_le_of_ne (μ i).2.1 (Ne.symm hne)
      linarith
    have hrest : ∏ k ∈ Finset.univ.erase i, (1 - (μ k : ℝ)) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ ↦ sub_nonneg.mpr (μ k).2.2) (fun k _ ↦ by linarith [(μ k).2.1])
    have hprod_lt : ∏ k : Fin j, (1 - (μ k : ℝ)) < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have h0 : 0 ≤ 1 - (μ i : ℝ) := sub_nonneg.mpr (μ i).2.2
      have hrest0 : 0 ≤ ∏ k ∈ Finset.univ.erase i, (1 - (μ k : ℝ)) :=
        Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (μ k).2.2
      nlinarith
    linarith
  · intro hall
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [hall i]

/-! ### Theorem 2 (`main.tex:154–167`) -/

private theorem posterior_fileKey_of_exists_none {L j : ℕ}
    (e : Fin j → Option (Fin L → Bool)) (h : ∃ i, e i = none) :
    (pi fun i ↦ fileBitPosterior L (e i)).map (fun x l ↦ xorBits (fun i ↦ x i l)) =
      uniformOfFintype (Fin L → Bool) := by
  obtain ⟨i₀, hi₀⟩ := h
  rw [pi_eq_bind_update_coord _ i₀ (fun _ ↦ false), PMF.map_bind]
  have hstep : ∀ x : Fin j → Fin L → Bool,
      (((fileBitPosterior L (e i₀)).map fun v ↦ Function.update x i₀ v).map
        fun y l ↦ xorBits (fun i ↦ y i l)) = uniformOfFintype (Fin L → Bool) := by
    intro x
    rw [hi₀, fileBitPosterior_none, PMF.map_comp]
    let c : Fin L → Bool := fun l ↦ xor (xorBits (fun i ↦ x i l)) (x i₀ l)
    let eqv : (Fin L → Bool) ≃ (Fin L → Bool) :=
      { toFun := fun v l ↦ xor (c l) (v l)
        invFun := fun v l ↦ xor (c l) (v l)
        left_inv := fun v ↦ by funext l; dsimp only; cases c l <;> cases v l <;> rfl
        right_inv := fun v ↦ by funext l; dsimp only; cases c l <;> cases v l <;> rfl }
    have hfun : ((fun (y : Fin j → Fin L → Bool) l ↦ xorBits (fun i ↦ y i l)) ∘
        Function.update x i₀) = eqv := by
      funext v l
      simp only [Function.comp_apply, eqv, Equiv.coe_fn_mk, c]
      have hupd : (fun i ↦ Function.update x i₀ v i l) =
          Function.update (fun i ↦ x i l) i₀ (v l) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      rw [hupd, xorBits_update]
      cases xorBits (fun i ↦ x i l) <;> cases x i₀ l <;> cases v l <;> rfl
    rw [hfun, uniformOfFintype_map_equiv]
  simp_rw [hstep]
  exact PMF.bind_const _ _

private theorem posterior_fileKey_of_forall_ne_none {L j : ℕ}
    (e : Fin j → Option (Fin L → Bool)) (h : ∀ i, e i ≠ none) :
    (pi fun i ↦ fileBitPosterior L (e i)).map (fun x l ↦ xorBits (fun i ↦ x i l)) =
      PMF.pure (fun l ↦ xorBits fun i ↦ (e i).getD (fun _ ↦ false) l) := by
  have hpi : (pi fun i ↦ fileBitPosterior L (e i)) =
      PMF.pure (fun i ↦ (e i).getD (fun _ ↦ false)) := by
    rw [← pi_pure]
    congr 1; funext i
    cases hei : e i with
    | none => exact absurd hei (h i)
    | some y => simp [fileBitPosterior_some]
  rw [hpi, PMF.pure_map]

private theorem sum_pi_fileObsMarginal_exists_none (L : ℕ) {j : ℕ} (μ : Fin j → I) :
    ∑ e : Fin j → Option (Fin L → Bool),
      ((pi fun i ↦ fileObsMarginal L (μ i)) e).toReal *
        (if ∃ i, e i = none then (1 : ℝ) else 0) =
      1 - ∏ i, (1 - (μ i : ℝ)) := by
  have hall_some :
      ∑ e : Fin j → Option (Fin L → Bool),
        ((pi fun i ↦ fileObsMarginal L (μ i)) e).toReal *
          (if ∀ i, e i ≠ none then (1 : ℝ) else 0) =
        ∏ i, (1 - (μ i : ℝ)) := by
    have hterm : ∀ e : Fin j → Option (Fin L → Bool),
        ((pi fun i ↦ fileObsMarginal L (μ i)) e).toReal *
          (if ∀ i, e i ≠ none then (1 : ℝ) else 0) =
          ∏ i, (fileObsMarginal L (μ i) (e i)).toReal * (if e i ≠ none then (1 : ℝ) else 0) := by
      intro e
      rw [pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
      congr 1
      by_cases hall : ∀ i, e i ≠ none
      · simp [hall]
      · simp only [hall, ↓reduceIte]
        push Not at hall
        obtain ⟨i, hi⟩ := hall
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun i b ↦ (fileObsMarginal L (μ i) b).toReal *
      (if b ≠ none then (1 : ℝ) else 0))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have htot : ∑ x : Option (Fin L → Bool), (fileObsMarginal L (μ i) x).toReal = 1 :=
      sum_toReal _
    rw [Fintype.sum_option] at htot ⊢
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, Option.some_ne_none,
      not_false_eq_true, mul_one, zero_add]
    rw [fileObsMarginal_apply_none_toReal] at htot
    linarith
  have htotal : ∑ e : Fin j → Option (Fin L → Bool),
      ((pi fun i ↦ fileObsMarginal L (μ i)) e).toReal = 1 :=
    sum_toReal _
  have hsplit : ∀ e : Fin j → Option (Fin L → Bool),
      ((pi fun i ↦ fileObsMarginal L (μ i)) e).toReal *
        (if ∃ i, e i = none then (1 : ℝ) else 0) +
      ((pi fun i ↦ fileObsMarginal L (μ i)) e).toReal *
        (if ∀ i, e i ≠ none then (1 : ℝ) else 0) =
      ((pi fun i ↦ fileObsMarginal L (μ i)) e).toReal := by
    intro e
    by_cases h : ∃ i, e i = none
    · have hall : ¬ ∀ i, e i ≠ none := by obtain ⟨i, hi⟩ := h; intro hf; exact hf i hi
      simp [h, hall]
    · have hall : ∀ i, e i ≠ none := fun i hi ↦ h ⟨i, hi⟩
      simp [hall]
  have hadd := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) ↦ hsplit e
  rw [Finset.sum_add_distrib, hall_some, htotal] at hadd
  linarith

/-- **Theorem 2 (`main.tex:154–157`)**: when all `L` bits `X_{1,i}, …, X_{L,i}`
are drawn independently and uniformly from file `i` and file `i` is independently missed by Eve
with probability `μ_i`, the key equivocation is `ε_j^{(L)} = L (1 - ∏_{i=1}^j (1 - μ_i))`. -/
theorem theorem2_fileKeyEquivocation (L : ℕ) {j : ℕ} (μ : Fin j → I) :
    fileKeyEquivocation L μ = (L : ℝ) * (1 - ∏ i, (1 - (μ i : ℝ))) := by
  by_cases hL : L = 0
  · subst hL
    rw [fileKeyEquivocation_eq_conditionalEntropy, Nat.cast_zero, zero_mul]
    have hle := conditionalEntropy_le_log_card (fileKeyJoint 0 μ)
    have hge := conditionalEntropy_nonneg (fileKeyJoint 0 μ)
    have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
    rw [hcard, Nat.cast_one, Real.logb_one] at hle
    linarith
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL
    let enc : (Fin j → Option (Fin L → Bool)) → (Fin L → Fin j → Option Bool) :=
      fun e l i ↦ encodeFileObs (e i) l
    have henc_inj : Function.Injective enc := by
      intro e₁ e₂ h
      funext i
      apply encodeFileObs_injective hLpos
      funext l
      exact congrFun (congrFun h l) i
    let rawJoint : PMF ((Fin j → Option (Fin L → Bool)) × (Fin L → Bool)) :=
      (pi fun i ↦ fileObsMarginal L (μ i)).bind fun e ↦
        ((pi fun i ↦ fileBitPosterior L (e i)).map fun x l ↦ xorBits (fun i ↦ x i l)).map (e, ·)
    have hjoint : fileKeyJoint L μ = rawJoint.map (Prod.map enc id) := by
      rw [fileKeyJoint_eq_bind_posterior]
      simp only [rawJoint, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply,
        id_eq, enc]
    have hcond : fileKeyEquivocation L μ = conditionalEntropy rawJoint := by
      rw [fileKeyEquivocation_eq_conditionalEntropy, hjoint, conditionalEntropy, conditionalEntropy,
        entropy_map_of_injective _ (henc_inj.prodMap Function.injective_id)]
      have hfst : (rawJoint.map (Prod.map enc id)).map Prod.fst =
          (rawJoint.map Prod.fst).map enc := by
        rw [PMF.map_comp, PMF.map_comp]; rfl
      rw [hfst, entropy_map_of_injective _ henc_inj]
    rw [hcond, conditionalEntropy_bind_pair]
    have hent : ∀ e : Fin j → Option (Fin L → Bool),
        entropy ((pi fun i ↦ fileBitPosterior L (e i)).map fun x l ↦ xorBits (fun i ↦ x i l)) =
          (L : ℝ) * (if ∃ i, e i = none then 1 else 0) := by
      intro e
      by_cases h : ∃ i, e i = none
      · rw [posterior_fileKey_of_exists_none e h, entropy_uniform, ite_eq_left h, mul_one,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
          Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      · have hall : ∀ i, e i ≠ none := fun i hi ↦ h ⟨i, hi⟩
        rw [posterior_fileKey_of_forall_ne_none e hall, entropy_pure, ite_eq_right h, mul_zero]
    simp_rw [hent, ← mul_assoc, mul_comm _ (L : ℝ), mul_assoc, ← Finset.mul_sum]
    rw [sum_pi_fileObsMarginal_exists_none]

/-- **Corollary to Theorem 2 (`main.tex:167`)**: `ε_j^{(L)} = L` whenever at least one file `i`
is missed with probability `μ_i = 1`. -/
theorem theorem2_perfect_secrecy (L : ℕ) {j : ℕ} (μ : Fin j → I)
    (h : ∃ i, (μ i : ℝ) = 1) :
    fileKeyEquivocation L μ = L := by
  obtain ⟨i, hi⟩ := h
  rw [theorem2_fileKeyEquivocation]
  have hprod : ∏ k, (1 - (μ k : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [hprod, sub_zero, mul_one]

/-! ### Non-degenerate intended-domain witness -/

/-- Non-degenerate concrete instantiation of Theorems 1 and 2 on `L = 3`, `j = 2`, with strictly
interior miss probabilities `μ = ![1/4, 1/3]`: both `multiBitIndepEquivocation` and
`fileKeyEquivocation` equal `3 / 2`, strictly inside `(0, 3)`. -/
theorem theorem1_theorem2_nontrivial_witness :
    let μ₀ : Fin 2 → I :=
      ![⟨1 / 4, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩]
    multiBitIndepEquivocation (fun _ : Fin 3 ↦ μ₀) = 3 / 2 ∧
      fileKeyEquivocation 3 μ₀ = 3 / 2 := by
  intro μ₀
  constructor
  · rw [theorem1_multiBitIndepEquivocation]
    simp only [Fin.sum_univ_three, Fin.prod_univ_two, μ₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · rw [theorem2_fileKeyEquivocation]
    simp only [Fin.prod_univ_two, μ₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num

end Papers.arxiv_2410_02964
