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
import Papers.arxiv_2410_02964.IndependentAAA
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effect of Markov-Chain Correlation on AAA Secrecy Performance (`j = 1, 2, 3`)

Formalizes the probabilistic analysis in Section 3.4 (`\label{sec:correlation}`,
`main.tex:240–339`) of Yingbo Hua, *A Simple Method for Secret-Key Generation Between Mobile Users
Across Networks* (`arXiv:2410.02964`):

* Symmetry and reversibility of the symmetric binary Markov chain (`main.tex:244–247`), consistency
  with the independent model when `α_i = 1 / 2`, and `ε_1 = μ_1` (`main.tex:249`).
* Exact `j = 2` equivocation `ε_2 = (1 - (1 - μ_1)(1 - μ_2)) h(α_2)`, together with counterexamples
  to Table 2 Row 4 / eq. `(eq:epsilon_2_2)` (`main.tex:261, 266`) and the literal weak-correlation
  threshold `h(α_2) > 1 / 2` (`main.tex:272`), plus the sharp threshold `h(α_2) > 1 / (2 - μ)`.
* Exact `j = 3` marginal and conditional probabilities (`p(x_1, x_3)`, `p_b = α_2`,
  `p_c = α_2 α_3 + (1 - α_2)(1 - α_3)`, `p_d = α_3`, and uniform `K_3` at `(†, †, †)`), the general
  closed-form `ε_3`, and the independent (`α_2 = α_3 = 1 / 2`) and extreme-correlation
  (`α_2, α_3 ∈ {0, 1}`) specializations (`main.tex:338`).
-/

public section

namespace Papers.arxiv_2410_02964

open scoped ENNReal unitInterval
open Cslib.Probability.PMF

/-! ### Basic Markov-chain symmetry and reversibility (`main.tex:244–249`) -/

private theorem uniform_bind_markovStep (α : I) :
    (uniformOfFintype Bool).bind (markovStep α) = uniformOfFintype Bool := by
  ext y
  rw [PMF.bind_apply, tsum_bool]
  simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ← mul_add]
  cases y <;> simp only [markovStep_apply, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  · rw [← ENNReal.ofReal_add α.2.1 (sub_nonneg.mpr α.2.2), add_sub_cancel,
      ENNReal.ofReal_one, mul_one]
  · rw [add_comm, ← ENNReal.ofReal_add α.2.1 (sub_nonneg.mpr α.2.2), add_sub_cancel,
      ENNReal.ofReal_one, mul_one]

/-- Every coordinate `X_i` of the symmetric binary Markov chain is marginally uniform on `Bool`
(`main.tex:246`: `p(x_i) = 1/2` for all `i ≥ 1`). -/
theorem markovSource_marginal_uniform {n : ℕ} (α : Fin n → I) (i : Fin (n + 1)) :
    (markovSource α).map (fun x ↦ x i) = uniformOfFintype Bool := by
  induction n with
  | zero =>
    rw [markovSource_zero, PMF.map_comp]
    have h : ((fun x : Fin 1 → Bool ↦ x i) ∘ fun (b : Bool) (_ : Fin 1) ↦ b) = id := rfl
    rw [h, PMF.map_id]
  | succ k ih =>
    refine Fin.lastCases ?_ ?_ i
    · rw [markovSource_succ, PMF.map_bind]
      have hstep : ∀ xs : Fin (k + 1) → Bool,
          ((markovStep (α (Fin.last k)) (xs (Fin.last k))).map
            (fun x : Bool ↦ Fin.snoc xs x)).map
            (fun y : Fin (k + 2) → Bool ↦ y (Fin.last (k + 1))) =
          markovStep (α (Fin.last k)) (xs (Fin.last k)) := by
        intro xs
        rw [PMF.map_comp]
        have hid : ((fun y : Fin (k + 2) → Bool ↦ y (Fin.last (k + 1))) ∘
            fun x : Bool ↦ Fin.snoc xs x) = id := by
          funext b; simp [Fin.snoc_last]
        rw [hid, PMF.map_id]
      simp_rw [hstep]
      have hbind : ((markovSource (Fin.init α)).bind fun xs ↦
          markovStep (α (Fin.last k)) (xs (Fin.last k))) =
          ((markovSource (Fin.init α)).map fun xs ↦ xs (Fin.last k)).bind
            (markovStep (α (Fin.last k))) := by
        rw [PMF.bind_map]
        rfl
      rw [hbind, ih (Fin.init α) (Fin.last k), uniform_bind_markovStep]
    · intro m
      rw [markovSource_succ, PMF.map_bind]
      have hconst : ∀ xs : Fin (k + 1) → Bool,
          ((markovStep (α (Fin.last k)) (xs (Fin.last k))).map
            (fun x : Bool ↦ Fin.snoc xs x)).map (fun y : Fin (k + 2) → Bool ↦ y m.castSucc) =
          PMF.pure (xs m) := by
        intro xs
        rw [PMF.map_comp]
        have hc : ((fun y : Fin (k + 2) → Bool ↦ y m.castSucc) ∘
            fun x : Bool ↦ Fin.snoc xs x) = Function.const Bool (xs m) := by
          funext b; simp [Fin.snoc_castSucc]
        rw [hc, PMF.map_const]
      simp_rw [hconst]
      exact ih (Fin.init α) m

/-- Adjacent pair law `(X_i, X_{i+1})` of the symmetric binary Markov chain. -/
theorem markovSource_pair {n : ℕ} (α : Fin n → I) (i : Fin n) :
    (markovSource α).map (fun x ↦ (x i.castSucc, x i.succ)) =
      (uniformOfFintype Bool).bind fun a ↦ (markovStep (α i) a).map (a, ·) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ ?_ i
    · rw [markovSource_succ, PMF.map_bind]
      have hstep : ∀ xs : Fin (k + 1) → Bool,
          ((markovStep (α (Fin.last k)) (xs (Fin.last k))).map
            (fun x : Bool ↦ Fin.snoc xs x)).map
            (fun y : Fin (k + 2) → Bool ↦ (y (Fin.last k).castSucc, y (Fin.last k).succ)) =
          (markovStep (α (Fin.last k)) (xs (Fin.last k))).map (xs (Fin.last k), ·) := by
        intro xs
        rw [PMF.map_comp]
        congr 1; funext b
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      simp_rw [hstep]
      have hbind : ((markovSource (Fin.init α)).bind fun xs ↦
          (markovStep (α (Fin.last k)) (xs (Fin.last k))).map (xs (Fin.last k), ·)) =
          ((markovSource (Fin.init α)).map fun xs ↦ xs (Fin.last k)).bind
            (fun a ↦ (markovStep (α (Fin.last k)) a).map (a, ·)) := by
        rw [PMF.bind_map]
        rfl
      rw [hbind, markovSource_marginal_uniform]
    · intro m
      rw [markovSource_succ, PMF.map_bind]
      have hconst : ∀ xs : Fin (k + 1) → Bool,
          ((markovStep (α (Fin.last k)) (xs (Fin.last k))).map
            (fun x : Bool ↦ Fin.snoc xs x)).map
            (fun y : Fin (k + 2) → Bool ↦ (y m.castSucc.castSucc, y m.castSucc.succ)) =
          PMF.pure (xs m.castSucc, xs m.succ) := by
        intro xs
        rw [PMF.map_comp]
        have hc : ((fun y : Fin (k + 2) → Bool ↦ (y m.castSucc.castSucc, y m.castSucc.succ)) ∘
            fun x : Bool ↦ Fin.snoc xs x) = Function.const Bool (xs m.castSucc, xs m.succ) := by
          funext b
          have h1 : Fin.snoc (α := fun _ ↦ Bool) xs b m.castSucc.castSucc = xs m.castSucc := by
            simp
          have h2 : Fin.snoc (α := fun _ ↦ Bool) xs b m.castSucc.succ = xs m.succ := by
            have hidx : m.castSucc.succ = m.succ.castSucc := Fin.ext rfl
            rw [hidx, Fin.snoc_castSucc]
          exact Prod.ext h1 h2
        rw [hc, PMF.map_const]
      simp_rw [hconst]
      exact ih (Fin.init α) m

/-- **Reversibility (`main.tex:246`)**: `p(x_{i-1} | x_i) = p(x_i | x_{i-1})` for every
adjacent pair in the symmetric binary Markov chain. -/
theorem markovSource_reversible {n : ℕ} (α : Fin n → I) (i : Fin n) (b a : Bool) :
    conditionalSnd ((markovSource α).map fun x ↦ (x i.succ, x i.castSucc)) b a =
      markovStep (α i) b a := by
  have hrev : ((markovSource α).map fun x ↦ (x i.succ, x i.castSucc)) =
      (uniformOfFintype Bool).bind fun b ↦ (markovStep (α i) b).map (b, ·) := by
    have hswap : ((markovSource α).map fun x ↦ (x i.succ, x i.castSucc)) =
        ((markovSource α).map fun x ↦ (x i.castSucc, x i.succ)).map
          (Equiv.prodComm Bool Bool) := by
      rw [PMF.map_comp]; rfl
    rw [hswap, markovSource_pair]
    ext ⟨b', a'⟩
    rw [map_equiv_apply, bind_map_prodMk_apply, bind_map_prodMk_apply]
    simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
      uniformOfFintype_apply, markovStep_symm]
  rw [hrev, conditionalSnd_bind_pair _ _ b (by simp [PMF.mem_support_iff, uniformOfFintype_apply])]

/-- Consistency with the independent model: when `α_i = 1 / 2` for all `i`, the Markov source is
uniform on `Fin (n + 1) → Bool`. -/
theorem markovSource_eq_uniform_of_half {n : ℕ} (α : Fin n → I)
    (hα : ∀ i, (α i : ℝ) = 1 / 2) :
    markovSource α = uniformOfFintype (Fin (n + 1) → Bool) := by
  ext x
  rw [markovSource_apply, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hprod : ∏ i : Fin n, markovStep (α i) (x i.castSucc) (x i.succ) =
      ((2 : ℝ≥0∞)⁻¹) ^ n := by
    have hterm : ∀ i : Fin n, markovStep (α i) (x i.castSucc) (x i.succ) = (2 : ℝ≥0∞)⁻¹ := by
      intro i
      rw [markovStep_half (hα i), uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    simp [hterm]
  rw [hprod, ENNReal.inv_pow, pow_succ', mul_comm]

/-- Consistency with Section 2: when `α_i = 1 / 2` for all `i`, `markovEquivocation μ α` agrees
with `singleBitEquivocation μ`. -/
theorem markovEquivocation_eq_indep_of_half {n : ℕ} (μ : Fin (n + 1) → I) (α : Fin n → I)
    (hα : ∀ i, (α i : ℝ) = 1 / 2) :
    markovEquivocation μ α = singleBitEquivocation μ := by
  have hstream : markovStreamJoint μ α = indepStreamJoint μ := by
    ext ⟨e, x⟩
    rw [markovStreamJoint_apply, indepStreamJoint_apply, markovSource_eq_uniform_of_half α hα,
      uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
    have hfactor : ∏ i : Fin (n + 1), singleBitJoint (μ i) (e i, x i) =
        ∏ i : Fin (n + 1), ((2 : ℝ≥0∞)⁻¹ * erasureChannel (μ i) (x i) (e i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases e i with
      | none => rw [singleBitJoint_apply_none, erasureChannel_apply_none]
      | some y =>
        rw [singleBitJoint_apply_some, erasureChannel_apply_some]
        split_ifs <;> simp
    rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [markovEquivocation_eq_conditionalEntropy, singleBitEquivocation_eq_conditionalEntropy,
    markovKeyJoint_eq_map, indepKeyJoint_eq_map, hstream]

/-- At `j = 1`, the Markov-chain equivocation equals `ε_1 = μ_1` (`main.tex:249`). -/
theorem markovEquivocation_one (μ : Fin 1 → I) (α : Fin 0 → I) :
    markovEquivocation μ α = μ 0 := by
  rw [markovEquivocation_eq_indep_of_half μ α (fun i ↦ Fin.elim0 i), singleBitEquivocation_eq,
    Fin.prod_univ_one]
  ring

/-! ### General binary conditional-entropy evaluation helpers -/

private theorem sum_fin2_eq {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    ∑ x : Fin 2 → α, f x = ∑ a : α, ∑ b : α, f ![a, b] := by
  let e : (Fin 2 → α) ≃ α × α :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun x ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2]) (fun x ↦ by
    congr 1; funext i; fin_cases i <;> rfl)]
  exact Fintype.sum_prod_type _

private theorem sum_fin3_eq {α : Type*} [Fintype α] (f : (Fin 3 → α) → ℝ) :
    ∑ x : Fin 3 → α, f x = ∑ a : α, ∑ b : α, ∑ c : α, f ![a, b, c] := by
  let e : (Fin 3 → α) ≃ α × α × α :=
    { toFun := fun x ↦ (x 0, x 1, x 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun x ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2.1, p.2.2]) (fun x ↦ by
    congr 1; funext i; fin_cases i <;> rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact Fintype.sum_prod_type _

private theorem condEntropy_term_eq_mul_binEntropyBits {E : Type*}
    (joint : PMF (E × Bool)) (e : E) {w q : ℝ}
    (h0 : (joint (e, false)).toReal = w * q)
    (h1 : (joint (e, true)).toReal = w * (1 - q)) :
    ((joint.map Prod.fst) e).toReal * entropy (conditionalSnd joint e) =
      w * binEntropyBits q := by
  have hmarg : ((joint.map Prod.fst) e).toReal = w := by
    rw [map_fst_apply, tsum_bool,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h0, h1]
    ring
  rw [hmarg]
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hsup : e ∈ (joint.map Prod.fst).support := by
      rw [PMF.mem_support_iff]
      intro hzero
      rw [hzero, ENNReal.toReal_zero] at hmarg
      exact hw0 hmarg.symm
    have hcond : entropy (conditionalSnd joint e) = binEntropyBits q := by
      rw [entropy_eq_sum, Fintype.sum_bool, binEntropyBits_eq_div_log_two,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      have hc0 : (conditionalSnd joint e false).toReal = q := by
        rw [conditionalSnd_apply joint e hsup, ENNReal.toReal_div, h0, hmarg,
          mul_div_cancel_left₀ q hw0]
      have hc1 : (conditionalSnd joint e true).toReal = 1 - q := by
        rw [conditionalSnd_apply joint e hsup, ENNReal.toReal_div, h1, hmarg,
          mul_div_cancel_left₀ (1 - q) hw0]
      rw [hc0, hc1, add_comm]
    rw [hcond]

private theorem condEntropy_term_eq_mul_add_binEntropyBits {E : Type*}
    (joint : PMF (E × Bool)) (e : E) {w u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h0 : (joint (e, false)).toReal = w * u)
    (h1 : (joint (e, true)).toReal = w * v) :
    ((joint.map Prod.fst) e).toReal * entropy (conditionalSnd joint e) =
      w * (u + v) * binEntropyBits (u / (u + v)) := by
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    have hmarg : ((joint.map Prod.fst) e).toReal = 0 := by
      rw [map_fst_apply, tsum_bool,
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h0, h1, hu0, hv0]
      ring
    rw [hmarg, huv, mul_zero, zero_mul, zero_mul]
  · refine condEntropy_term_eq_mul_binEntropyBits joint e ?_ ?_
    · rw [h0]; field_simp [huv]
    · rw [h1]; field_simp [huv]; ring

private theorem condEntropy_term_eq_zero_of_zero {E : Type*}
    (joint : PMF (E × Bool)) (e : E)
    (h : (joint (e, false)).toReal = 0 ∨ (joint (e, true)).toReal = 0) :
    ((joint.map Prod.fst) e).toReal * entropy (conditionalSnd joint e) = 0 := by
  rcases h with h0 | h1
  · have hres := condEntropy_term_eq_mul_binEntropyBits joint e (w := (joint (e, true)).toReal)
      (q := 0) (by simpa using h0) (by ring)
    simpa using hres
  · have hres := condEntropy_term_eq_mul_binEntropyBits joint e (w := (joint (e, false)).toReal)
      (q := 1) (by ring) (by simpa using h1)
    simpa using hres

private theorem markovKeyJoint_apply_toReal {n : ℕ} (μ : Fin (n + 1) → I) (α : Fin n → I)
    (e : Fin (n + 1) → Option Bool) (k : Bool) :
    (markovKeyJoint μ α (e, k)).toReal =
      ∑ x : Fin (n + 1) → Bool,
        if xorBits x = k then (markovStreamJoint μ α (e, x)).toReal else 0 := by
  rw [markovKeyJoint_eq_map, map_apply_toReal, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single e]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Prod.mk.injEq, true_and, eq_comm (a := k)]
  · intro e' _ he'
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [Ne.symm he']
  · intro h; exact absurd (Finset.mem_univ e) h

private theorem markovStreamJoint_apply_toReal {n : ℕ} (μ : Fin (n + 1) → I) (α : Fin n → I)
    (e : Fin (n + 1) → Option Bool) (x : Fin (n + 1) → Bool) :
    (markovStreamJoint μ α (e, x)).toReal =
      (1 / 2 : ℝ) *
        (∏ i : Fin n, (markovStep (α i) (x i.castSucc) (x i.succ)).toReal) *
        (∏ i : Fin (n + 1), (erasureChannel (μ i) (x i) (e i)).toReal) := by
  rw [markovStreamJoint_apply, markovSource_apply, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-! ### Length `j = 2`: Table 2, eq. `(eq:epsilon_2_2)`, counterexamples, and sharp repairs -/

private theorem markovKeyJoint2_apply_toReal (μ : Fin 2 → I) (α : Fin 1 → I)
    (e0 e1 : Option Bool) (k : Bool) :
    (markovKeyJoint μ α (![e0, e1], k)).toReal =
      ∑ x0 : Bool, ∑ x1 : Bool,
        if xor x0 x1 = k then
          (1 / 2 : ℝ) * (if x1 = x0 then (α 0 : ℝ) else 1 - α 0) *
            ((erasureChannel (μ 0) x0 e0).toReal * (erasureChannel (μ 1) x1 e1).toReal)
        else 0 := by
  rw [markovKeyJoint_apply_toReal, sum_fin2_eq]
  refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun x1 _ ↦ ?_
  rw [xorBits_two, markovStreamJoint_apply_toReal, Fin.prod_univ_one, Fin.prod_univ_two]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, markovStep_apply_toReal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- **Correction to Table 2 Row 4 (`main.tex:261`)**: when Eve misses both bits (`e = (†, †)`),
the posterior probability `P(K_2 = 0 | E_1 = †, E_2 = †)` equals `α_2` (not `1/2` unless
`α_2 = 1/2`), so `H(K_2 | E_1 = †, E_2 = †) = h(α_2)`. -/
theorem markovKeyJoint2_cond_none_none (μ : Fin 2 → I) (α : Fin 1 → I)
    (hμ₀ : 0 < (μ 0 : ℝ)) (hμ₁ : 0 < (μ 1 : ℝ)) :
    (conditionalSnd (markovKeyJoint μ α) (fun _ ↦ none) false).toReal = α 0 := by
  have hfun : (fun _ : Fin 2 ↦ (none : Option Bool)) = ![none, none] := by
    funext i; fin_cases i <;> rfl
  rw [hfun]
  have h0 : (markovKeyJoint μ α (![none, none], false)).toReal = (μ 0 : ℝ) * (μ 1 : ℝ) * α 0 := by
    rw [markovKeyJoint2_apply_toReal]
    simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal]
    norm_num
    ring
  have h1 : (markovKeyJoint μ α (![none, none], true)).toReal =
      (μ 0 : ℝ) * (μ 1 : ℝ) * (1 - α 0) := by
    rw [markovKeyJoint2_apply_toReal]
    simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal]
    norm_num
    ring
  have hmarg : (((markovKeyJoint μ α).map Prod.fst) ![none, none]).toReal =
      (μ 0 : ℝ) * (μ 1 : ℝ) := by
    rw [map_fst_apply, tsum_bool,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h0, h1]
    ring
  have hpos : (μ 0 : ℝ) * (μ 1 : ℝ) ≠ 0 := mul_ne_zero hμ₀.ne' hμ₁.ne'
  have hsup : ![none, none] ∈ ((markovKeyJoint μ α).map Prod.fst).support := by
    rw [PMF.mem_support_iff]
    intro hz
    rw [hz, ENNReal.toReal_zero] at hmarg
    exact hpos hmarg.symm
  rw [conditionalSnd_apply _ _ hsup, ENNReal.toReal_div, h0, hmarg,
    mul_div_cancel_left₀ _ hpos]

/-- **Exact `j = 2` Markov-chain equivocation (repair of eq. `(eq:epsilon_2_2)`, `main.tex:266`)**:
`ε_2 = (1 - (1 - μ_1)(1 - μ_2)) h(α_2) = (μ_1(1 - μ_2) + (1 - μ_1)μ_2 + μ_1 μ_2) h(α_2)`. -/
theorem markovEquivocation_two (μ : Fin 2 → I) (α : Fin 1 → I) :
    markovEquivocation μ α =
      (1 - (1 - (μ 0 : ℝ)) * (1 - (μ 1 : ℝ))) * binEntropyBits (α 0) := by
  rw [markovEquivocation_eq_conditionalEntropy, conditionalEntropy_eq_sum, sum_fin2_eq]
  have hterm : ∀ e0 e1 : Option Bool,
      (((markovKeyJoint μ α).map Prod.fst) ![e0, e1]).toReal *
        entropy (conditionalSnd (markovKeyJoint μ α) ![e0, e1]) =
      match e0, e1 with
      | none, none => (μ 0 : ℝ) * (μ 1 : ℝ) * binEntropyBits (α 0)
      | none, some _ => (1 / 2 : ℝ) * (μ 0 : ℝ) * (1 - (μ 1 : ℝ)) * binEntropyBits (α 0)
      | some _, none => (1 / 2 : ℝ) * (1 - (μ 0 : ℝ)) * (μ 1 : ℝ) * binEntropyBits (α 0)
      | some _, some _ => 0 := by
    intro e0 e1
    cases e0 with
    | none =>
      cases e1 with
      | none =>
        refine condEntropy_term_eq_mul_binEntropyBits _ _ ?_ ?_
        · rw [markovKeyJoint2_apply_toReal]
          simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal]; norm_num; ring
        · rw [markovKeyJoint2_apply_toReal]
          simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal]; norm_num; ring
      | some b =>
        refine condEntropy_term_eq_mul_binEntropyBits _ _ ?_ ?_
        · rw [markovKeyJoint2_apply_toReal]
          cases b <;> simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
            erasureChannel_apply_some_toReal] <;> norm_num <;> ring
        · rw [markovKeyJoint2_apply_toReal]
          cases b <;> simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
            erasureChannel_apply_some_toReal] <;> norm_num <;> ring
    | some a =>
      cases e1 with
      | none =>
        refine condEntropy_term_eq_mul_binEntropyBits _ _ ?_ ?_
        · rw [markovKeyJoint2_apply_toReal]
          cases a <;> simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
            erasureChannel_apply_some_toReal] <;> norm_num <;> ring
        · rw [markovKeyJoint2_apply_toReal]
          cases a <;> simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
            erasureChannel_apply_some_toReal] <;> norm_num <;> ring
      | some b =>
        refine condEntropy_term_eq_zero_of_zero _ _ ?_
        cases a <;> cases b
        · right; rw [markovKeyJoint2_apply_toReal]
          simp [erasureChannel_apply_some_toReal]
        · left; rw [markovKeyJoint2_apply_toReal]
          simp [erasureChannel_apply_some_toReal]
        · left; rw [markovKeyJoint2_apply_toReal]
          simp [erasureChannel_apply_some_toReal]
        · right; rw [markovKeyJoint2_apply_toReal]
          simp [erasureChannel_apply_some_toReal]
  simp_rw [hterm]
  simp only [Fintype.sum_option, Fintype.sum_bool]
  ring

/-- **Counterexample to literal eq. `(eq:epsilon_2_2)` (`main.tex:266`) and line 272**:
at `μ_1 = μ_2 = 1/2` and `α_2 = 0`, the true conditional entropy is `ε_2 = 0` (since
`X_2 = !X_1` deterministically forces `K_2 = X_1 ⊕ X_2 = 1`), whereas both the printed expression
`[μ_1(1 - μ_2) + (1 - μ_2)μ_1] h(α_2) + μ_1 μ_2` and its symmetrized form
`[μ_1(1 - μ_2) + (1 - μ_1)μ_2] h(α_2) + μ_1 μ_2` equal `1/4 ≠ 0`. -/
theorem eq_epsilon_2_2_counterexample :
    let μ₀ : Fin 2 → I := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    let α₀ : Fin 1 → I := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
    markovEquivocation μ₀ α₀ = 0 ∧
      markovEquivocation μ₀ α₀ ≠
        ((μ₀ 0 : ℝ) * (1 - μ₀ 1) + (1 - μ₀ 1) * μ₀ 0) * binEntropyBits (α₀ 0) +
          (μ₀ 0 : ℝ) * μ₀ 1 ∧
      markovEquivocation μ₀ α₀ ≠
        ((μ₀ 0 : ℝ) * (1 - μ₀ 1) + (1 - μ₀ 0) * μ₀ 1) * binEntropyBits (α₀ 0) +
          (μ₀ 0 : ℝ) * μ₀ 1 := by
  intro μ₀ α₀
  rw [markovEquivocation_two]
  simp only [μ₀, α₀, binEntropyBits_zero]
  norm_num

/-- **Section 3.4 (`main.tex:270`)**: Markov-chain correlation reduces `ε_2` relative to the
independent case `1 - (1 - μ_1)(1 - μ_2)`. -/
theorem markovEquivocation_two_le_indep (μ : Fin 2 → I) (α : Fin 1 → I) :
    markovEquivocation μ α ≤ singleBitEquivocation μ := by
  rw [markovEquivocation_two, singleBitEquivocation_eq, Fin.prod_univ_two]
  have h1 : 0 ≤ 1 - (1 - (μ 0 : ℝ)) * (1 - (μ 1 : ℝ)) := by
    nlinarith [(μ 0).2.1, (μ 0).2.2, (μ 1).2.1, (μ 1).2.2]
  nlinarith [binEntropyBits_le_one (α 0)]

/-- **Section 3.4 (`main.tex:270`)**: equality `ε_2 = ε_2^{\mathrm{indep}}` holds when
`α_2 = 1 / 2`. -/
theorem markovEquivocation_two_eq_indep_of_half (μ : Fin 2 → I) (α : Fin 1 → I)
    (hα : (α 0 : ℝ) = 1 / 2) :
    markovEquivocation μ α = singleBitEquivocation μ := by
  rw [markovEquivocation_two, singleBitEquivocation_eq, Fin.prod_univ_two, hα, binEntropyBits_half,
    mul_one]

/-- **Section 3.4 (repair of `main.tex:272`)**: under extreme correlation `α_2 ∈ {0, 1}`,
`ε_2 = 0` (which is strictly smaller than `ε_1 = μ_1` whenever `μ_1 > 0`). -/
theorem markovEquivocation_two_extreme (μ : Fin 2 → I) (α : Fin 1 → I)
    (hα : (α 0 : ℝ) = 0 ∨ (α 0 : ℝ) = 1) :
    markovEquivocation μ α = 0 := by
  rw [markovEquivocation_two]
  rcases hα with h | h <;> simp [h]

/-- **Counterexample to literal weak-correlation threshold (`main.tex:272`)**:
for `μ_1 = μ_2 = 1 / 2 ∈ (0, 1)` and `α_2 = 1 / 8`, we have `h(α_2) > 1 / 2`, yet
`ε_2 = (3 / 4) h(1 / 8) < 1 / 2 = ε_1`. -/
theorem line272_weak_correlation_counterexample :
    let μ : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let α : I := ⟨1 / 8, by norm_num, by norm_num⟩
    (0 : ℝ) < μ ∧ (μ : ℝ) < 1 ∧ (1 / 2 : ℝ) < binEntropyBits α ∧
      markovEquivocation (fun _ : Fin 2 ↦ μ) (fun _ : Fin 1 ↦ α) <
        markovEquivocation (fun _ : Fin 1 ↦ μ) Fin.elim0 := by
  intro μ α
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbin_eq : Real.binEntropy (1 / 8 : ℝ) =
      (3 / 8 : ℝ) * Real.log 2 + (7 / 8 : ℝ) * Real.log (8 / 7) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    have hlog1 : Real.log (1 / 8 : ℝ) = -((3 : ℝ) * Real.log 2) := by
      rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast; ring
    have hlog2 : Real.log (1 - 1 / 8 : ℝ) = -Real.log (8 / 7) := by
      rw [show (1 - 1 / 8 : ℝ) = (8 / 7 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hlog1, hlog2]
    ring
  have hlow : (1 / 2 : ℝ) < binEntropyBits (1 / 8) := by
    rw [binEntropyBits_eq_div_log_two, lt_div_iff₀ hlog2, hbin_eq]
    have hpow : (2 : ℝ) < (8 / 7 : ℝ) ^ (7 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hhigh : binEntropyBits (1 / 8) < 2 / 3 := by
    rw [binEntropyBits_eq_div_log_two, div_lt_iff₀ hlog2, hbin_eq]
    have hpow : (8 / 7 : ℝ) ^ (3 : ℕ) < 2 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  refine ⟨by norm_num [μ], by norm_num [μ], hlow, ?_⟩
  rw [markovEquivocation_two, markovEquivocation_one]
  change (1 - (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ))) * binEntropyBits (1 / 8) < 1 / 2
  linarith

/-- **Sharp repair of weak-correlation threshold (`main.tex:272`)**:
for `μ_1 = μ_2 = μ ∈ (0, 1)`, `ε_2 > ε_1` if and only if `h(α_2) > 1 / (2 - μ)`. -/
theorem markovEquivocation_two_gt_one_iff (μ α : I) (hμ₀ : 0 < (μ : ℝ)) (hμ₁ : (μ : ℝ) < 1) :
    markovEquivocation (fun _ : Fin 1 ↦ μ) Fin.elim0 <
        markovEquivocation (fun _ : Fin 2 ↦ μ) (fun _ : Fin 1 ↦ α) ↔
      1 / (2 - (μ : ℝ)) < binEntropyBits α := by
  rw [markovEquivocation_one, markovEquivocation_two]
  have h2m : 0 < 2 - (μ : ℝ) := by linarith
  have hfac : 1 - (1 - (μ : ℝ)) * (1 - (μ : ℝ)) = (μ : ℝ) * (2 - (μ : ℝ)) := by ring
  rw [hfac, div_lt_iff₀ h2m]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-! ### Length `j = 3`: Table 3 and general closed form (`main.tex:274–339`) -/

private theorem markovKeyJoint3_apply_toReal (μ : Fin 3 → I) (α : Fin 2 → I)
    (e0 e1 e2 : Option Bool) (k : Bool) :
    (markovKeyJoint μ α (![e0, e1, e2], k)).toReal =
      ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
        if xor (xor x0 x1) x2 = k then
          (1 / 2 : ℝ) *
            ((if x1 = x0 then (α 0 : ℝ) else 1 - α 0) *
              (if x2 = x1 then (α 1 : ℝ) else 1 - α 1)) *
            ((erasureChannel (μ 0) x0 e0).toReal *
              ((erasureChannel (μ 1) x1 e1).toReal * (erasureChannel (μ 2) x2 e2).toReal))
        else 0 := by
  rw [markovKeyJoint_apply_toReal, sum_fin3_eq]
  refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun x1 _ ↦
    Finset.sum_congr rfl fun x2 _ ↦ ?_
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h1 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have h2 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have h3 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  rw [xorBits_three, markovStreamJoint_apply_toReal, Fin.prod_univ_two, Fin.prod_univ_three]
  simp only [markovStep_apply_toReal, h0, h1, h2, h3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring_nf

/-- **Section 3.4 (`main.tex:310–313`)**: exact two-step marginal `p(x_1, x_3)` of the 3-step
Markov chain. -/
theorem markovSource3_marginal_02 (α : Fin 2 → I) (x0 x2 : Bool) :
    (((markovSource α).map fun x ↦ (x 0, x 2)) (x0, x2)).toReal =
      if x0 = x2 then
        (1 / 2 : ℝ) * ((α 0 : ℝ) * α 1 + (1 - α 0) * (1 - α 1))
      else
        (1 / 2 : ℝ) * ((1 - α 0) * α 1 + (α 0 : ℝ) * (1 - α 1)) := by
  rw [map_apply_toReal, sum_fin3_eq]
  have hterm : ∀ a b c : Bool,
      (if (x0, x2) = (![a, b, c] (0 : Fin 3), ![a, b, c] (2 : Fin 3)) then
        (markovSource α ![a, b, c]).toReal else 0) =
      if (x0, x2) = (a, c) then
        (1 / 2 : ℝ) * ((if b = a then (α 0 : ℝ) else 1 - α 0) *
          (if c = b then (α 1 : ℝ) else 1 - α 1))
      else 0 := by
    intro a b c
    have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
    have h1 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    have h2 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    have h3 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    simp only [markovSource_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div, Fin.prod_univ_two, markovStep_apply_toReal, h0, h1, h2, h3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp_rw [hterm]
  cases x0 <;> cases x2 <;> simp only [Fintype.sum_bool] <;> norm_num <;> ring

/-- **Table 3, `p_a^*` (`main.tex:300–305`)**: when Eve observes `E_1 = x_1` and `E_3 = x_3`
but misses `E_2 = †`, `p_a^* = P(K_3 = x_1 ⊕ x_3 | E_3 = (some x_1, none, some x_3))` takes the
four exact values listed in `main.tex:301–304` whenever the observation has positive mass. -/
theorem markovKeyJoint3_pa (μ : Fin 3 → I) (α : Fin 2 → I)
    (hμ₀ : (μ 0 : ℝ) < 1) (hμ₁ : 0 < (μ 1 : ℝ)) (hμ₂ : (μ 2 : ℝ) < 1) (x0 x2 : Bool)
    (hden : (if x0 = x2 then (α 0 : ℝ) * α 1 + (1 - α 0) * (1 - α 1)
      else (1 - α 0) * α 1 + (α 0 : ℝ) * (1 - α 1)) ≠ 0) :
    (conditionalSnd (markovKeyJoint μ α) ![some x0, none, some x2] (xor x0 x2)).toReal =
      match x0, x2 with
      | false, false => (α 0 : ℝ) * α 1 / ((α 0 : ℝ) * α 1 + (1 - α 0) * (1 - α 1))
      | true, true => (1 - (α 0 : ℝ)) * (1 - α 1) / ((α 0 : ℝ) * α 1 + (1 - α 0) * (1 - α 1))
      | true, false => (1 - (α 0 : ℝ)) * α 1 / ((α 0 : ℝ) * (1 - α 1) + (1 - α 0) * α 1)
      | false, true => (α 0 : ℝ) * (1 - α 1) / ((1 - α 0) * α 1 + (α 0 : ℝ) * (1 - α 1)) := by
  have h1m0 : 0 < 1 - (μ 0 : ℝ) := sub_pos.mpr hμ₀
  have h1m2 : 0 < 1 - (μ 2 : ℝ) := sub_pos.mpr hμ₂
  set w : ℝ := (1 / 2 : ℝ) * (1 - μ 0) * (μ 1 : ℝ) * (1 - μ 2)
  have hw : w ≠ 0 := by positivity
  cases x0 <;> cases x2
  · have h0 : (markovKeyJoint μ α (![some false, none, some false], false)).toReal =
        w * ((α 0 : ℝ) * α 1) := by
      rw [markovKeyJoint3_apply_toReal]
      simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
        erasureChannel_apply_some_toReal]; norm_num; dsimp only [w]; ring
    have h1 : (markovKeyJoint μ α (![some false, none, some false], true)).toReal =
        w * ((1 - (α 0 : ℝ)) * (1 - α 1)) := by
      rw [markovKeyJoint3_apply_toReal]
      simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
        erasureChannel_apply_some_toReal]; norm_num; dsimp only [w]; ring
    have hmarg : (((markovKeyJoint μ α).map Prod.fst) ![some false, none, some false]).toReal =
        w * ((α 0 : ℝ) * α 1 + (1 - α 0) * (1 - α 1)) := by
      rw [map_fst_apply, tsum_bool,
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h0, h1]; ring
    have hden' : (α 0 : ℝ) * α 1 + (1 - α 0) * (1 - α 1) ≠ 0 := by simpa using hden
    have hsup : ![some false, none, some false] ∈ ((markovKeyJoint μ α).map Prod.fst).support := by
      rw [PMF.mem_support_iff]; intro hz; rw [hz, ENNReal.toReal_zero] at hmarg
      exact mul_ne_zero hw hden' hmarg.symm
    change (conditionalSnd (markovKeyJoint μ α) ![some false, none, some false] false).toReal = _
    rw [conditionalSnd_apply _ _ hsup, ENNReal.toReal_div, h0, hmarg,
      mul_div_mul_left _ _ hw]
  · have h0 : (markovKeyJoint μ α (![some false, none, some true], false)).toReal =
        w * ((1 - (α 0 : ℝ)) * α 1) := by
      rw [markovKeyJoint3_apply_toReal]
      simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
        erasureChannel_apply_some_toReal]; norm_num; dsimp only [w]; ring
    have h1 : (markovKeyJoint μ α (![some false, none, some true], true)).toReal =
        w * ((α 0 : ℝ) * (1 - α 1)) := by
      rw [markovKeyJoint3_apply_toReal]
      simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
        erasureChannel_apply_some_toReal]; norm_num; dsimp only [w]; ring
    have hmarg : (((markovKeyJoint μ α).map Prod.fst) ![some false, none, some true]).toReal =
        w * ((1 - α 0) * α 1 + (α 0 : ℝ) * (1 - α 1)) := by
      rw [map_fst_apply, tsum_bool,
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h0, h1]; ring
    have hden' : (1 - (α 0 : ℝ)) * α 1 + (α 0 : ℝ) * (1 - α 1) ≠ 0 := by simpa using hden
    have hsup : ![some false, none, some true] ∈ ((markovKeyJoint μ α).map Prod.fst).support := by
      rw [PMF.mem_support_iff]; intro hz; rw [hz, ENNReal.toReal_zero] at hmarg
      exact mul_ne_zero hw hden' hmarg.symm
    change (conditionalSnd (markovKeyJoint μ α) ![some false, none, some true] true).toReal = _
    rw [conditionalSnd_apply _ _ hsup, ENNReal.toReal_div, h1, hmarg,
      mul_div_mul_left _ _ hw]
  · have h0 : (markovKeyJoint μ α (![some true, none, some false], false)).toReal =
        w * ((α 0 : ℝ) * (1 - α 1)) := by
      rw [markovKeyJoint3_apply_toReal]
      simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
        erasureChannel_apply_some_toReal]; norm_num; dsimp only [w]; ring
    have h1 : (markovKeyJoint μ α (![some true, none, some false], true)).toReal =
        w * ((1 - (α 0 : ℝ)) * α 1) := by
      rw [markovKeyJoint3_apply_toReal]
      simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
        erasureChannel_apply_some_toReal]; norm_num; dsimp only [w]; ring
    have hmarg : (((markovKeyJoint μ α).map Prod.fst) ![some true, none, some false]).toReal =
        w * ((α 0 : ℝ) * (1 - α 1) + (1 - α 0) * α 1) := by
      rw [map_fst_apply, tsum_bool,
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h0, h1]; ring
    have hden' : (α 0 : ℝ) * (1 - α 1) + (1 - (α 0 : ℝ)) * α 1 ≠ 0 := by
      have h : (1 - (α 0 : ℝ)) * α 1 + (α 0 : ℝ) * (1 - α 1) ≠ 0 := by simpa using hden
      rwa [add_comm]
    have hsup : ![some true, none, some false] ∈ ((markovKeyJoint μ α).map Prod.fst).support := by
      rw [PMF.mem_support_iff]; intro hz; rw [hz, ENNReal.toReal_zero] at hmarg
      exact mul_ne_zero hw hden' hmarg.symm
    change (conditionalSnd (markovKeyJoint μ α) ![some true, none, some false] true).toReal = _
    rw [conditionalSnd_apply _ _ hsup, ENNReal.toReal_div, h1, hmarg,
      mul_div_mul_left _ _ hw]
  · have h0 : (markovKeyJoint μ α (![some true, none, some true], false)).toReal =
        w * ((1 - (α 0 : ℝ)) * (1 - α 1)) := by
      rw [markovKeyJoint3_apply_toReal]
      simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
        erasureChannel_apply_some_toReal]; norm_num; dsimp only [w]; ring
    have h1 : (markovKeyJoint μ α (![some true, none, some true], true)).toReal =
        w * ((α 0 : ℝ) * α 1) := by
      rw [markovKeyJoint3_apply_toReal]
      simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
        erasureChannel_apply_some_toReal]; norm_num; dsimp only [w]; ring
    have hmarg : (((markovKeyJoint μ α).map Prod.fst) ![some true, none, some true]).toReal =
        w * ((α 0 : ℝ) * α 1 + (1 - α 0) * (1 - α 1)) := by
      rw [map_fst_apply, tsum_bool,
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h0, h1]; ring
    have hden' : (α 0 : ℝ) * α 1 + (1 - α 0) * (1 - α 1) ≠ 0 := by simpa using hden
    have hsup : ![some true, none, some true] ∈ ((markovKeyJoint μ α).map Prod.fst).support := by
      rw [PMF.mem_support_iff]; intro hz; rw [hz, ENNReal.toReal_zero] at hmarg
      exact mul_ne_zero hw hden' hmarg.symm
    change (conditionalSnd (markovKeyJoint μ α) ![some true, none, some true] false).toReal = _
    rw [conditionalSnd_apply _ _ hsup, ENNReal.toReal_div, h0, hmarg,
      mul_div_mul_left _ _ hw]

/-- **Table 3, `p_b` (`main.tex:323`)**: when Eve observes only `E_3 = x_3`,
`p_b = P(K_3 = x_3 | E_3 = (none, none, some x_3)) = α_2`. -/
theorem markovKeyJoint3_pb (μ : Fin 3 → I) (α : Fin 2 → I)
    (hμ₀ : 0 < (μ 0 : ℝ)) (hμ₁ : 0 < (μ 1 : ℝ)) (hμ₂ : (μ 2 : ℝ) < 1) (x2 : Bool) :
    (conditionalSnd (markovKeyJoint μ α) ![none, none, some x2] x2).toReal = α 0 := by
  have hx2 : (markovKeyJoint μ α (![none, none, some x2], x2)).toReal =
      (1 / 2 : ℝ) * (μ 0 : ℝ) * (μ 1 : ℝ) * (1 - μ 2) * α 0 := by
    rw [markovKeyJoint3_apply_toReal]
    cases x2 <;> simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
      erasureChannel_apply_some_toReal] <;> norm_num <;> ring
  have hnx2 : (markovKeyJoint μ α (![none, none, some x2], !x2)).toReal =
      (1 / 2 : ℝ) * (μ 0 : ℝ) * (μ 1 : ℝ) * (1 - μ 2) * (1 - α 0) := by
    rw [markovKeyJoint3_apply_toReal]
    cases x2 <;> simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
      erasureChannel_apply_some_toReal] <;> norm_num <;> ring
  have hmarg : (((markovKeyJoint μ α).map Prod.fst) ![none, none, some x2]).toReal =
      (1 / 2 : ℝ) * (μ 0 : ℝ) * (μ 1 : ℝ) * (1 - μ 2) := by
    rw [map_fst_apply, tsum_bool,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    cases x2 <;> simp only [Bool.not_false, Bool.not_true] at hx2 hnx2 <;> linarith
  have hw : (1 / 2 : ℝ) * (μ 0 : ℝ) * (μ 1 : ℝ) * (1 - μ 2) ≠ 0 := by
    have : 0 < 1 - (μ 2 : ℝ) := sub_pos.mpr hμ₂
    positivity
  have hsup : ![none, none, some x2] ∈ ((markovKeyJoint μ α).map Prod.fst).support := by
    rw [PMF.mem_support_iff]
    intro hz; rw [hz, ENNReal.toReal_zero] at hmarg; exact hw hmarg.symm
  rw [conditionalSnd_apply _ _ hsup, ENNReal.toReal_div, hx2, hmarg, mul_div_cancel_left₀ _ hw]

/-- **Table 3, `p_c` (`main.tex:331`)**: when Eve observes only `E_2 = x_2`,
`p_c = P(K_3 = x_2 | E_3 = (none, some x_2, none)) = α_2 α_3 + (1 - α_2)(1 - α_3)`. -/
theorem markovKeyJoint3_pc (μ : Fin 3 → I) (α : Fin 2 → I)
    (hμ₀ : 0 < (μ 0 : ℝ)) (hμ₁ : (μ 1 : ℝ) < 1) (hμ₂ : 0 < (μ 2 : ℝ)) (x1 : Bool) :
    (conditionalSnd (markovKeyJoint μ α) ![none, some x1, none] x1).toReal =
      (α 0 : ℝ) * α 1 + (1 - α 0) * (1 - α 1) := by
  have hx1 : (markovKeyJoint μ α (![none, some x1, none], x1)).toReal =
      (1 / 2 : ℝ) * (μ 0 : ℝ) * (1 - μ 1) * (μ 2 : ℝ) *
        ((α 0 : ℝ) * α 1 + (1 - α 0) * (1 - α 1)) := by
    rw [markovKeyJoint3_apply_toReal]
    cases x1 <;> simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
      erasureChannel_apply_some_toReal] <;> norm_num <;> ring
  have hnx1 : (markovKeyJoint μ α (![none, some x1, none], !x1)).toReal =
      (1 / 2 : ℝ) * (μ 0 : ℝ) * (1 - μ 1) * (μ 2 : ℝ) *
        ((α 0 : ℝ) * (1 - α 1) + (1 - α 0) * α 1) := by
    rw [markovKeyJoint3_apply_toReal]
    cases x1 <;> simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
      erasureChannel_apply_some_toReal] <;> norm_num <;> ring
  have hmarg : (((markovKeyJoint μ α).map Prod.fst) ![none, some x1, none]).toReal =
      (1 / 2 : ℝ) * (μ 0 : ℝ) * (1 - μ 1) * (μ 2 : ℝ) := by
    rw [map_fst_apply, tsum_bool,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    cases x1 <;> simp only [Bool.not_false, Bool.not_true] at hx1 hnx1 <;> linarith
  have hw : (1 / 2 : ℝ) * (μ 0 : ℝ) * (1 - μ 1) * (μ 2 : ℝ) ≠ 0 := by
    have : 0 < 1 - (μ 1 : ℝ) := sub_pos.mpr hμ₁
    positivity
  have hsup : ![none, some x1, none] ∈ ((markovKeyJoint μ α).map Prod.fst).support := by
    rw [PMF.mem_support_iff]
    intro hz; rw [hz, ENNReal.toReal_zero] at hmarg; exact hw hmarg.symm
  rw [conditionalSnd_apply _ _ hsup, ENNReal.toReal_div, hx1, hmarg, mul_div_cancel_left₀ _ hw]

/-- **Table 3, `p_d` (`main.tex:335`)**: when Eve observes only `E_1 = x_1`,
`p_d = P(K_3 = x_1 | E_3 = (some x_1, none, none)) = α_3`. -/
theorem markovKeyJoint3_pd (μ : Fin 3 → I) (α : Fin 2 → I)
    (hμ₀ : (μ 0 : ℝ) < 1) (hμ₁ : 0 < (μ 1 : ℝ)) (hμ₂ : 0 < (μ 2 : ℝ)) (x0 : Bool) :
    (conditionalSnd (markovKeyJoint μ α) ![some x0, none, none] x0).toReal = α 1 := by
  have hx0 : (markovKeyJoint μ α (![some x0, none, none], x0)).toReal =
      (1 / 2 : ℝ) * (1 - μ 0) * (μ 1 : ℝ) * (μ 2 : ℝ) * α 1 := by
    rw [markovKeyJoint3_apply_toReal]
    cases x0 <;> simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
      erasureChannel_apply_some_toReal] <;> norm_num <;> ring
  have hnx0 : (markovKeyJoint μ α (![some x0, none, none], !x0)).toReal =
      (1 / 2 : ℝ) * (1 - μ 0) * (μ 1 : ℝ) * (μ 2 : ℝ) * (1 - α 1) := by
    rw [markovKeyJoint3_apply_toReal]
    cases x0 <;> simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
      erasureChannel_apply_some_toReal] <;> norm_num <;> ring
  have hmarg : (((markovKeyJoint μ α).map Prod.fst) ![some x0, none, none]).toReal =
      (1 / 2 : ℝ) * (1 - μ 0) * (μ 1 : ℝ) * (μ 2 : ℝ) := by
    rw [map_fst_apply, tsum_bool,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    cases x0 <;> simp only [Bool.not_false, Bool.not_true] at hx0 hnx0 <;> linarith
  have hw : (1 / 2 : ℝ) * (1 - μ 0) * (μ 1 : ℝ) * (μ 2 : ℝ) ≠ 0 := by
    have : 0 < 1 - (μ 0 : ℝ) := sub_pos.mpr hμ₀
    positivity
  have hsup : ![some x0, none, none] ∈ ((markovKeyJoint μ α).map Prod.fst).support := by
    rw [PMF.mem_support_iff]
    intro hz; rw [hz, ENNReal.toReal_zero] at hmarg; exact hw hmarg.symm
  rw [conditionalSnd_apply _ _ hsup, ENNReal.toReal_div, hx0, hmarg, mul_div_cancel_left₀ _ hw]

/-- **Table 3, Row 8 (`main.tex:287`)**: when Eve misses all three bits (`e = (†, †, †)`),
`K_3 = X_1 ⊕ X_2 ⊕ X_3` is uniformly distributed on `Bool` for every `(α_2, α_3)`. -/
theorem markovKeyJoint3_cond_all_none (μ : Fin 3 → I) (α : Fin 2 → I)
    (hμ₀ : 0 < (μ 0 : ℝ)) (hμ₁ : 0 < (μ 1 : ℝ)) (hμ₂ : 0 < (μ 2 : ℝ)) :
    conditionalSnd (markovKeyJoint μ α) (fun _ ↦ none) = uniformOfFintype Bool := by
  have hfun : (fun _ : Fin 3 ↦ (none : Option Bool)) = ![none, none, none] := by
    funext i; fin_cases i <;> rfl
  rw [hfun]
  have h0 : (markovKeyJoint μ α (![none, none, none], false)).toReal =
      (1 / 2 : ℝ) * (μ 0 : ℝ) * (μ 1 : ℝ) * (μ 2 : ℝ) := by
    rw [markovKeyJoint3_apply_toReal]
    simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal]; norm_num; ring
  have h1 : (markovKeyJoint μ α (![none, none, none], true)).toReal =
      (1 / 2 : ℝ) * (μ 0 : ℝ) * (μ 1 : ℝ) * (μ 2 : ℝ) := by
    rw [markovKeyJoint3_apply_toReal]
    simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal]; norm_num; ring
  have hmarg : (((markovKeyJoint μ α).map Prod.fst) ![none, none, none]).toReal =
      (μ 0 : ℝ) * (μ 1 : ℝ) * (μ 2 : ℝ) := by
    rw [map_fst_apply, tsum_bool,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h0, h1]
    ring
  have hw : (μ 0 : ℝ) * (μ 1 : ℝ) * (μ 2 : ℝ) ≠ 0 := by positivity
  have hsup : ![none, none, none] ∈ ((markovKeyJoint μ α).map Prod.fst).support := by
    rw [PMF.mem_support_iff]
    intro hz; rw [hz, ENNReal.toReal_zero] at hmarg; exact hw hmarg.symm
  ext k
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [conditionalSnd_apply _ _ hsup, ENNReal.toReal_div, hmarg, uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  cases k
  · rw [h0]; field_simp [hw]
  · rw [h1]; field_simp [hw]

/-- **General closed-form `j = 3` Markov-chain equivocation (Table 3, `main.tex:275–338`)**. -/
theorem markovEquivocation_three (μ : Fin 3 → I) (α : Fin 2 → I) :
    let m0 : ℝ := μ 0
    let m1 : ℝ := μ 1
    let m2 : ℝ := μ 2
    let a0 : ℝ := α 0
    let a1 : ℝ := α 1
    let pc : ℝ := a0 * a1 + (1 - a0) * (1 - a1)
    let qc : ℝ := a0 * (1 - a1) + (1 - a0) * a1
    markovEquivocation μ α =
      m0 * m1 * m2 +
        m0 * (1 - m2) * binEntropyBits a0 +
        (1 - m0) * m2 * binEntropyBits a1 +
        m0 * (1 - m1) * m2 * binEntropyBits pc +
        (1 - m0) * m1 * (1 - m2) *
          (pc * binEntropyBits (a0 * a1 / pc) + qc * binEntropyBits (a0 * (1 - a1) / qc)) := by
  intro m0 m1 m2 a0 a1 pc qc
  rw [markovEquivocation_eq_conditionalEntropy, conditionalEntropy_eq_sum, sum_fin3_eq]
  have ha0₀ : 0 ≤ a0 := (α 0).2.1
  have ha0₁ : 0 ≤ 1 - a0 := sub_nonneg.mpr (α 0).2.2
  have ha1₀ : 0 ≤ a1 := (α 1).2.1
  have ha1₁ : 0 ≤ 1 - a1 := sub_nonneg.mpr (α 1).2.2
  have hterm : ∀ e0 e1 e2 : Option Bool,
      (((markovKeyJoint μ α).map Prod.fst) ![e0, e1, e2]).toReal *
        entropy (conditionalSnd (markovKeyJoint μ α) ![e0, e1, e2]) =
      match e0, e1, e2 with
      | none, none, none => m0 * m1 * m2
      | none, none, some _ => (1 / 2 : ℝ) * m0 * m1 * (1 - m2) * binEntropyBits a0
      | none, some _, none => (1 / 2 : ℝ) * m0 * (1 - m1) * m2 * binEntropyBits pc
      | some _, none, none => (1 / 2 : ℝ) * (1 - m0) * m1 * m2 * binEntropyBits a1
      | none, some b, some c =>
        (1 / 2 : ℝ) * m0 * (1 - m1) * (1 - m2) *
          (if c = b then a1 else 1 - a1) * binEntropyBits a0
      | some a, some b, none =>
        (1 / 2 : ℝ) * (1 - m0) * (1 - m1) * m2 *
          (if b = a then a0 else 1 - a0) * binEntropyBits a1
      | some a, none, some c =>
        (1 / 2 : ℝ) * (1 - m0) * m1 * (1 - m2) *
          if a = c then pc * binEntropyBits (a0 * a1 / pc)
          else qc * binEntropyBits (a0 * (1 - a1) / qc)
      | some _, some _, some _ => 0 := by
    intro e0 e1 e2
    cases e0 with
    | none =>
      cases e1 with
      | none =>
        cases e2 with
        | none =>
          have h := condEntropy_term_eq_mul_binEntropyBits (markovKeyJoint μ α) ![none, none, none]
            (w := m0 * m1 * m2) (q := 1 / 2)
            (by rw [markovKeyJoint3_apply_toReal]
                simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal]; norm_num; ring)
            (by rw [markovKeyJoint3_apply_toReal]
                simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal]; norm_num; ring)
          rw [binEntropyBits_half, mul_one] at h
          exact h
        | some c =>
          cases c
          · refine condEntropy_term_eq_mul_binEntropyBits _ _ ?_ ?_
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
          · have h := condEntropy_term_eq_mul_binEntropyBits (markovKeyJoint μ α)
              ![none, none, some true] (w := (1 / 2 : ℝ) * m0 * m1 * (1 - m2)) (q := 1 - a0)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
            simpa [binEntropyBits_one_sub] using h
      | some b =>
        cases e2 with
        | none =>
          cases b
          · refine condEntropy_term_eq_mul_binEntropyBits _ _ ?_ ?_
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; dsimp only [pc]; ring
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; dsimp only [pc]; ring
          · have h := condEntropy_term_eq_mul_binEntropyBits (markovKeyJoint μ α)
              ![none, some true, none] (w := (1 / 2 : ℝ) * m0 * (1 - m1) * m2) (q := 1 - pc)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; dsimp only [pc]; ring)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; dsimp only [pc]; ring)
            simpa [binEntropyBits_one_sub] using h
        | some c =>
          cases b <;> cases c
          · refine condEntropy_term_eq_mul_binEntropyBits _ _ ?_ ?_
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
          · have h := condEntropy_term_eq_mul_binEntropyBits (markovKeyJoint μ α)
              ![none, some false, some true]
              (w := (1 / 2 : ℝ) * m0 * (1 - m1) * (1 - m2) * (1 - a1)) (q := 1 - a0)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
            simpa [binEntropyBits_one_sub] using h
          · refine condEntropy_term_eq_mul_binEntropyBits _ _ ?_ ?_
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
          · have h := condEntropy_term_eq_mul_binEntropyBits (markovKeyJoint μ α)
              ![none, some true, some true]
              (w := (1 / 2 : ℝ) * m0 * (1 - m1) * (1 - m2) * a1) (q := 1 - a0)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
            simpa [binEntropyBits_one_sub] using h
    | some a =>
      cases e1 with
      | none =>
        cases e2 with
        | none =>
          cases a
          · refine condEntropy_term_eq_mul_binEntropyBits _ _ ?_ ?_
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
          · have h := condEntropy_term_eq_mul_binEntropyBits (markovKeyJoint μ α)
              ![some true, none, none] (w := (1 / 2 : ℝ) * (1 - m0) * m1 * m2) (q := 1 - a1)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
            simpa [binEntropyBits_one_sub] using h
        | some c =>
          cases a <;> cases c
          · have h := condEntropy_term_eq_mul_add_binEntropyBits (markovKeyJoint μ α)
              ![some false, none, some false]
              (w := (1 / 2 : ℝ) * (1 - m0) * m1 * (1 - m2))
              (u := a0 * a1) (v := (1 - a0) * (1 - a1))
              (by positivity) (by positivity)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
            simpa [pc, mul_assoc] using h
          · have h := condEntropy_term_eq_mul_add_binEntropyBits (markovKeyJoint μ α)
              ![some false, none, some true]
              (w := (1 / 2 : ℝ) * (1 - m0) * m1 * (1 - m2))
              (u := (1 - a0) * a1) (v := a0 * (1 - a1))
              (by positivity) (by positivity)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
            have hsym : binEntropyBits ((1 - a0) * a1 / ((1 - a0) * a1 + a0 * (1 - a1))) =
                binEntropyBits (a0 * (1 - a1) / qc) := by
              by_cases hq0 : qc = 0
              · have hq' : (1 - a0) * a1 + a0 * (1 - a1) = 0 := by dsimp only [qc] at hq0; linarith
                simp [hq0, hq']
              · rw [← binEntropyBits_one_sub (a0 * (1 - a1) / qc)]
                congr 1
                have hq0' : (1 - a0) * a1 + a0 * (1 - a1) ≠ 0 := by
                  dsimp only [qc] at hq0; rwa [add_comm]
                dsimp only [qc] at hq0 ⊢
                field_simp [hq0, hq0']
                ring
            rw [h, hsym]
            simp only [Bool.false_eq_true, ↓reduceIte, qc]
            ring
          · have h := condEntropy_term_eq_mul_add_binEntropyBits (markovKeyJoint μ α)
              ![some true, none, some false]
              (w := (1 / 2 : ℝ) * (1 - m0) * m1 * (1 - m2))
              (u := a0 * (1 - a1)) (v := (1 - a0) * a1)
              (by positivity) (by positivity)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
            simpa [qc, mul_assoc] using h
          · have h := condEntropy_term_eq_mul_add_binEntropyBits (markovKeyJoint μ α)
              ![some true, none, some true]
              (w := (1 / 2 : ℝ) * (1 - m0) * m1 * (1 - m2))
              (u := (1 - a0) * (1 - a1)) (v := a0 * a1)
              (by positivity) (by positivity)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
            have hsym : binEntropyBits ((1 - a0) * (1 - a1) / ((1 - a0) * (1 - a1) + a0 * a1)) =
                binEntropyBits (a0 * a1 / pc) := by
              by_cases hp0 : pc = 0
              · have hp' : (1 - a0) * (1 - a1) + a0 * a1 = 0 := by dsimp only [pc] at hp0; linarith
                simp [hp0, hp']
              · rw [← binEntropyBits_one_sub (a0 * a1 / pc)]
                congr 1
                have hp0' : (1 - a0) * (1 - a1) + a0 * a1 ≠ 0 := by
                  dsimp only [pc] at hp0; rwa [add_comm]
                dsimp only [pc] at hp0 ⊢
                field_simp [hp0, hp0']
                ring
            rw [h, hsym]
            simp only [↓reduceIte, pc]
            ring
      | some b =>
        cases e2 with
        | none =>
          cases a <;> cases b
          · refine condEntropy_term_eq_mul_binEntropyBits _ _ ?_ ?_
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
          · refine condEntropy_term_eq_mul_binEntropyBits _ _ ?_ ?_
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
            · rw [markovKeyJoint3_apply_toReal]
              simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                erasureChannel_apply_some_toReal]; norm_num; ring
          · have h := condEntropy_term_eq_mul_binEntropyBits (markovKeyJoint μ α)
              ![some true, some false, none]
              (w := (1 / 2 : ℝ) * (1 - m0) * (1 - m1) * m2 * (1 - a0)) (q := 1 - a1)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
            simpa [binEntropyBits_one_sub] using h
          · have h := condEntropy_term_eq_mul_binEntropyBits (markovKeyJoint μ α)
              ![some true, some true, none]
              (w := (1 / 2 : ℝ) * (1 - m0) * (1 - m1) * m2 * a0) (q := 1 - a1)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
              (by rw [markovKeyJoint3_apply_toReal]
                  simp only [Fintype.sum_bool, erasureChannel_apply_none_toReal,
                    erasureChannel_apply_some_toReal]; norm_num; ring)
            simpa [binEntropyBits_one_sub] using h
        | some c =>
          refine condEntropy_term_eq_zero_of_zero _ _ ?_
          cases a <;> cases b <;> cases c
          · right; rw [markovKeyJoint3_apply_toReal]
            simp [erasureChannel_apply_some_toReal]
          · left; rw [markovKeyJoint3_apply_toReal]
            simp [erasureChannel_apply_some_toReal]
          · left; rw [markovKeyJoint3_apply_toReal]
            simp [erasureChannel_apply_some_toReal]
          · right; rw [markovKeyJoint3_apply_toReal]
            simp [erasureChannel_apply_some_toReal]
          · left; rw [markovKeyJoint3_apply_toReal]
            simp [erasureChannel_apply_some_toReal]
          · right; rw [markovKeyJoint3_apply_toReal]
            simp [erasureChannel_apply_some_toReal]
          · right; rw [markovKeyJoint3_apply_toReal]
            simp [erasureChannel_apply_some_toReal]
          · left; rw [markovKeyJoint3_apply_toReal]
            simp [erasureChannel_apply_some_toReal]
  simp_rw [hterm]
  simp only [Fintype.sum_option, Fintype.sum_bool]
  norm_num
  ring

/-- **Section 3.4 (`main.tex:338`)**: when `α_2 = α_3 = 1 / 2`, `ε_3` recovers eq. `(eq:Ej)`
with `j = 3`. -/
theorem markovEquivocation_three_indep (μ : Fin 3 → I) (α : Fin 2 → I)
    (h0 : (α 0 : ℝ) = 1 / 2) (h1 : (α 1 : ℝ) = 1 / 2) :
    markovEquivocation μ α = 1 - (1 - (μ 0 : ℝ)) * (1 - (μ 1 : ℝ)) * (1 - (μ 2 : ℝ)) := by
  rw [markovEquivocation_eq_indep_of_half μ α (fun i ↦ by fin_cases i <;> assumption),
    singleBitEquivocation_eq, Fin.prod_univ_three]

/-- **Section 3.4 (`main.tex:338`)**: under extreme correlation `α_2, α_3 ∈ {0, 1}`,
`ε_3 = μ_1 μ_2 μ_3`. -/
theorem markovEquivocation_three_extreme (μ : Fin 3 → I) (α : Fin 2 → I)
    (h0 : (α 0 : ℝ) = 0 ∨ (α 0 : ℝ) = 1) (h1 : (α 1 : ℝ) = 0 ∨ (α 1 : ℝ) = 1) :
    markovEquivocation μ α = (μ 0 : ℝ) * (μ 1 : ℝ) * (μ 2 : ℝ) := by
  rw [markovEquivocation_three]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    simp [h0, h1]

end Papers.arxiv_2410_02964
