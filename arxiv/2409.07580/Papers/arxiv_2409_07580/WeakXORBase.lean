module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07580.Amplification
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Weak Planted XOR Public-Key PRC Construction (Section 5)

This module formalizes Section 5 of Ghentiyala and Guruswami,
*New constructions of pseudorandom codes* (`arXiv:2409.07580`, `weakxor.tex:1-146`), constructing
a `(1 - negl, 1 - negl, negl)`-public-key zero-bit pseudorandom code robust to every `p`-bounded
channel (`p < 1 / 2`) from the weak planted XOR assumption `XOR_{m, t, ε}` and `LPN[η]`.

## Main definitions

* `Papers.arxiv_2409_07580.uniformMatrixDist`, `plantRow`, `rowSum`, `rowSumFiber`,
  `condMatrixDist`, `plantedXORDistWithSecret`, `plantedXORDist`: the distributions `D_0(n, m)`,
  `D_0^s`, `D_1^s`, and `D_1(n, m, t, ε)` (`const: sparse_xor_sample`, `weakxor.tex:5-19`).
* `Papers.arxiv_2409_07580.WeakPlantedXORAssumption`: the weak planted XOR assumption
  `XOR_{m, t, ε}` (`assump: sparse-xor`, `weakxor.tex:22-26`).
* `Papers.arxiv_2409_07580.perturbOneRow`: single-row Bernoulli perturbation reduction.
* `Papers.arxiv_2409_07580.weakXORScheme`: Construction 5.3 (`cons: enc_LPN`,
  `weakxor.tex:84-95`).

## Main results

* `weakPlantedXOR_advantage_le` & `plantedXOR_implies_weakPlantedXOR` (Theorem 5.2,
  `weakxor.tex:34-78`): `XOR_{m, t, 0}` implies `XOR_{m, t, ε}` for all `1 ≤ t(n) ≤ n`.
* `weakxor_robustness_finite` & `weakxor_robustness` (Lemma 5.4, `lem: weakxor_robustness`,
  `weakxor.tex:97-115`): inverse-polynomial hypergeometric advantage on `1 - negl(n)` keys.
* `weakxor_pseudosoundness` (Lemma 5.5, `lem: weakxor_pseudosoundness`, `weakxor.tex:118-125`):
  uniform words decode to `⊥` with probability exactly `1 / 2`.
* `weakxor_pseudorandomness` (Lemma 5.6, `lem: weakxor_pseudorandomness`, `weakxor.tex:128-135`):
  multi-sample pseudorandomness from `XOR_{m, t, ε}` and sparse-secret `LPN[η]`.
* `weakxor_main_theorem` (Theorem 5.7, `thm: weakxor_bigtm`, `weakxor.tex:143-146`):
  amplification via Lemma 2.18 yields a `(1 - negl, 1 - negl, negl)`-public-key zero-bit PRC
  robust to every `p`-bounded channel.
* `weakxor_nonvacuous_witness`: concrete non-degenerate witness for Section 5.
-/

public section

namespace Papers.arxiv_2409_07580

open Cslib Cslib.Crypto MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF Matrix

/-! ### `ZMod 2` / `Bool` vector arithmetic and Bernoulli product distributions -/

/-- Canonical map `ZMod 2 → Bool` sending `0 ↦ false` and `1 ↦ true`. -/
@[expose]
def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

/-- Canonical map `Bool → ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
@[expose]
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Coordinatewise conversion `(Fin n → ZMod 2) → (Fin n → Bool)`. -/
@[expose]
def zmod2VecToBool {n : ℕ} (v : Fin n → ZMod 2) : Fin n → Bool :=
  fun i => zmod2ToBool (v i)

/-- Coordinatewise conversion `(Fin n → Bool) → (Fin n → ZMod 2)`. -/
@[expose]
def boolVecToZMod2 {n : ℕ} (v : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i => boolToZMod2 (v i)

@[simp]
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

theorem zmod2VecToBool_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    zmod2VecToBool v i = zmod2ToBool (v i) :=
  rfl

theorem boolVecToZMod2_apply {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    boolVecToZMod2 v i = boolToZMod2 (v i) :=
  rfl

/-- Equivalence `(Fin n → ZMod 2) ≃ (Fin n → Bool)`. -/
@[expose]
def zmod2VecEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ (Fin n → Bool) where
  toFun := zmod2VecToBool
  invFun := boolVecToZMod2
  left_inv v := by
    funext i
    simp only [zmod2VecToBool, boolVecToZMod2]
    have h01 : ∀ x : ZMod 2, boolToZMod2 (zmod2ToBool x) = x := by decide
    exact h01 (v i)
  right_inv v := by
    funext i
    cases h : v i <;> simp [zmod2VecToBool, boolVecToZMod2, zmod2ToBool, boolToZMod2, h]

/-- `zmod2ToBool` maps addition in `ZMod 2` to `xor`. -/
theorem zmod2ToBool_add (x y : ZMod 2) :
    zmod2ToBool (x + y) = xor (zmod2ToBool x) (zmod2ToBool y) := by
  fin_cases x <;> fin_cases y <;> decide

private theorem zmod2ToBool_mul (x y : ZMod 2) :
    zmod2ToBool (x * y) = (zmod2ToBool x && zmod2ToBool y) := by
  fin_cases x <;> fin_cases y <;> decide

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- `zmod2ToBool` of a subset sum equals `subsetParity`. -/
theorem zmod2ToBool_sum_eq_subsetParity {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    zmod2ToBool (∑ i ∈ S, x i) = subsetParity S (zmod2VecToBool x) := by
  have hodd_succ : ∀ k : ℕ, decide (Odd (k + 1)) = !(decide (Odd k)) := fun k => by
    by_cases h : Odd k <;> simp [Nat.odd_add, h]
  induction S using Finset.induction_on with
  | empty => simp [zmod2ToBool]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, zmod2ToBool_add, ih]
    have hnot : a ∉ S.filter fun i => zmod2VecToBool x i = true := fun h =>
      ha (Finset.mem_filter.mp h).1
    have hcard : subsetWeight (insert a S) (zmod2VecToBool x) =
        if zmod2ToBool (x a) = true then subsetWeight S (zmod2VecToBool x) + 1
        else subsetWeight S (zmod2VecToBool x) := by
      rw [subsetWeight_eq_card_filter, subsetWeight_eq_card_filter, Finset.filter_insert]
      by_cases h : zmod2VecToBool x a = true
      · have h' : zmod2ToBool (x a) = true := h
        simp only [h, h', ↓reduceIte, Finset.card_insert_of_notMem hnot]
      · have h' : ¬ zmod2ToBool (x a) = true := h
        simp [h, h']
    rw [subsetParity_eq_decide, subsetParity_eq_decide, hcard]
    cases zmod2ToBool (x a) <;> simp [hodd_succ]

/-- Support finset of a `ZMod 2` vector `v : Fin m → ZMod 2`. -/
@[expose]
def zmod2Support {m : ℕ} (v : Fin m → ZMod 2) : Finset (Fin m) :=
  Finset.univ.filter fun j => v j = 1

theorem zmod2Support_eq_filter {m : ℕ} (v : Fin m → ZMod 2) :
    zmod2Support v = Finset.univ.filter fun j => v j = 1 :=
  rfl

/-- `zmod2ToBool` of a `ZMod 2` dot product equals `subsetParity` on the support. -/
theorem zmod2ToBool_dotProduct {m : ℕ} (v u : Fin m → ZMod 2) :
    zmod2ToBool (dotProduct v u) = subsetParity (zmod2Support v) (zmod2VecToBool u) := by
  rw [dotProduct, ← zmod2ToBool_sum_eq_subsetParity]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => v j = 1)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j => ¬ v j = 1), v j * u j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hv : v j = 0 := by
      have hne : v j ≠ 1 := (Finset.mem_filter.mp hj).2
      generalize hx : v j = x at hne ⊢
      fin_cases x
      · rfl
      · exact absurd rfl hne
    simp [hv]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hv : v j = 1 := (Finset.mem_filter.mp hj).2
  simp [hv]

/-- Product Bernoulli distribution `Ber(m, p)` on `Fin m → ZMod 2`. -/
@[expose]
noncomputable def bernoulliZMod2Pi (m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : PMF (Fin m → ZMod 2) :=
  Cslib.Probability.PMF.pi fun _ : Fin m => bernoulliZMod2 p hp

private theorem bernoulliZMod2_map_zmod2ToBool (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliZMod2 p hp).map zmod2ToBool = bernoulliPMF p hp := by
  rw [bernoulliZMod2_eq_map, PMF.map_comp]
  have hid : (zmod2ToBool ∘ fun b : Bool => if b then (1 : ZMod 2) else 0) = id := by
    funext b; cases b <;> decide
  rw [hid, PMF.map_id]

/-- Mapping `bernoulliZMod2Pi` to `Bool` yields `bernoulliPi`. -/
theorem bernoulliZMod2Pi_map_zmod2VecToBool (m : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliZMod2Pi m p hp).map zmod2VecToBool =
      bernoulliPi (fun _ : Fin m => p) (fun _ => hp) := by
  ext b
  rw [PMF.map_apply, tsum_fintype, bernoulliPi_apply]
  have hfactor : ∀ j : Fin m,
      bernoulliPMF p hp (b j) =
        ∑ x : ZMod 2, if b j = zmod2ToBool x then bernoulliZMod2 p hp x else 0 := fun j => by
    rw [← bernoulliZMod2_map_zmod2ToBool p hp, PMF.map_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun x _ => by by_cases h : b j = zmod2ToBool x <;> simp [h]
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : b = zmod2VecToBool v
  · subst h
    simp [bernoulliZMod2Pi, Cslib.Probability.PMF.pi_apply, zmod2VecToBool]
  · simp only [h, ↓reduceIte]
    have hex : ∃ j, b j ≠ zmod2ToBool (v j) := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨j, hj⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm

/-- Exact even-parity probability of `subsetParity S` under i.i.d. `Bern(p)`. -/
theorem bernoulliPi_subsetParity_false {m : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (S : Finset (Fin m)) :
    ((bernoulliPi (fun _ : Fin m => p) (fun _ => hp)).map (subsetParity S) false).toReal =
      (1 + (1 - 2 * (p : ℝ)) ^ S.card) / 2 := by
  classical
  let eS : Fin S.card ≃ ↥S := S.equivFin.symm
  let proj : (Fin m → Bool) → (Fin S.card → Bool) := fun x i => x (eS i).1
  have hproj : (bernoulliPi (fun _ : Fin m => p) (fun _ => hp)).map proj =
      bernoulliPi (fun _ : Fin S.card => p) (fun _ => hp) := by
    let φ : (Fin m → Bool) ≃ (Fin S.card → Bool) × (↥Sᶜ → Bool) :=
      { toFun := fun x => (proj x, fun j => x j.1)
        invFun := fun ⟨u, w⟩ i =>
          if hi : i ∈ S then u (eS.symm ⟨i, hi⟩) else w ⟨i, Finset.mem_compl.mpr hi⟩
        left_inv := fun x => by
          funext i; dsimp only [proj]; split_ifs with hi
          · simp
          · rfl
        right_inv := fun ⟨u, w⟩ => Prod.ext
          (funext fun k => by dsimp only [proj]; simp [(eS k).2])
          (funext fun ⟨i, hi⟩ => by simp [Finset.mem_compl.mp hi]) }
    ext u
    rw [PMF.map_apply, tsum_fintype]
    conv_rhs => rw [bernoulliPi_apply]
    refine (Fintype.sum_equiv φ _
      (fun pair : (Fin S.card → Bool) × (↥Sᶜ → Bool) =>
        if u = pair.1 then bernoulliPi (fun _ : Fin m => p) (fun _ => hp) (φ.symm pair) else 0)
      (fun x => by
        rw [φ.symm_apply_apply]; dsimp only [φ, Equiv.coe_fn_mk]
        by_cases h : u = proj x <;> simp [h])).trans ?_
    rw [Fintype.sum_prod_type]
    have h1 : ∀ u' : Fin S.card → Bool,
        (∑ w : ↥Sᶜ → Bool,
          if u = u' then bernoulliPi (fun _ : Fin m => p) (fun _ => hp) (φ.symm (u', w)) else 0) =
        if u = u' then ∑ w : ↥Sᶜ → Bool,
          bernoulliPi (fun _ : Fin m => p) (fun _ => hp) (φ.symm (u', w)) else 0 := fun u' => by
      by_cases hu : u = u' <;> simp [hu]
    simp_rw [h1]
    rw [Finset.sum_ite_eq Finset.univ u]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hfact : ∀ w : ↥Sᶜ → Bool,
        bernoulliPi (fun _ : Fin m => p) (fun _ => hp) (φ.symm (u, w)) =
          (∏ k : Fin S.card, bernoulliPMF p hp (u k)) *
            ∏ j : ↥Sᶜ, bernoulliPMF p hp (w j) := fun w => by
      rw [bernoulliPi_apply,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i ∈ S)]
      congr 1
      · have hS : Finset.univ.filter (fun i : Fin m => i ∈ S) = S := by ext i; simp
        rw [hS, ← Finset.prod_coe_sort S]
        exact (Fintype.prod_equiv eS
          (fun k : Fin S.card => bernoulliPMF p hp (u k))
          (fun i : ↥S => bernoulliPMF p hp (φ.symm (u, w) i.1))
          (fun k => by simp [φ, (eS k).2])).symm
      · have hSc : Finset.univ.filter (fun i : Fin m => i ∉ S) = Sᶜ := by ext i; simp
        rw [hSc, ← Finset.prod_coe_sort Sᶜ]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [φ, Finset.mem_compl.mp j.2]
    simp_rw [hfact, ← Finset.mul_sum]
    have hsum_one : (∑ w : ↥Sᶜ → Bool, ∏ j : ↥Sᶜ, bernoulliPMF p hp (w j)) = 1 := by
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [Fintype.sum_bool, bernoulliPMF_true, bernoulliPMF_false, add_comm,
        tsub_add_cancel_of_le (by exact_mod_cast hp)]
    rw [hsum_one, mul_one]
  have hcomp : (bernoulliPi (fun _ : Fin m => p) (fun _ => hp)).map (subsetParity S) =
      ((bernoulliPi (fun _ : Fin m => p) (fun _ => hp)).map proj).map boolParity := by
    rw [PMF.map_comp]
    congr 1; funext x
    simp only [Function.comp_def, subsetParity_eq_decide, boolParity_eq_decide,
      subsetWeight_eq_card_filter, hammingWeight_eq_card_filter]
    congr 1
    have hcard : (S.filter fun i => x i = true).card =
        (Finset.univ.filter fun k : Fin S.card => proj x k = true).card := by
      refine Finset.card_bij (fun i hi => eS.symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj] at hi ⊢
        simpa using hi.2
      · intro i₁ _ i₂ _ h
        exact congrArg Subtype.val (eS.symm.injective h)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj] at hk
        exact ⟨(eS k).1, Finset.mem_filter.mpr ⟨(eS k).2, hk⟩, by simp⟩
    exact congrArg Odd hcard
  rw [hcomp, hproj, xoring_bias]
  simp

/-- Exact even-parity probability `1 / 2` of `subsetParity S` for nonempty `S` on uniform bits. -/
theorem uniform_subsetParity_eq_half_aux {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    (((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map (subsetParity S)) false).toReal =
      1 / 2 := by
  have hunif : Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool) =
      bernoulliPi (fun _ : Fin n => (1 / 2 : ℝ≥0)) (fun _ => by norm_num) := by
    ext x
    rw [bernoulliPi_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hhalf_coe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    have hhalf : ∀ b : Bool, bernoulliPMF (1 / 2 : ℝ≥0) (by norm_num) b = (2 : ℝ≥0∞)⁻¹ :=
      fun b => by
      cases b
      · rw [bernoulliPMF_false, hhalf_coe]
        exact ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero) <| by
          rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
      · rw [bernoulliPMF_true, hhalf_coe]
    simp_rw [hhalf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  rw [hunif, bernoulliPi_subsetParity_false]
  have hcard_ne : S.card ≠ 0 := Finset.card_ne_zero.mpr hS
  have hzero : (1 - 2 * ((1 / 2 : ℝ≥0) : ℝ)) ^ S.card = 0 := by
    rw [show (1 - 2 * ((1 / 2 : ℝ≥0) : ℝ)) = 0 by norm_num]
    exact zero_pow hcard_ne
  rw [hzero]; norm_num

/-! ### Distributions `D_0`, `D_0^s`, `D_1^s`, `D_1(n, m, t, ε)` (`weakxor.tex:4-26`) -/

/-- Uniform distribution `D_0(n, m)` over binary matrices `Matrix (Fin n) (Fin m) (ZMod 2)`. -/
@[expose]
noncomputable def uniformMatrixDist (n m : ℕ) : PMF (Matrix (Fin n) (Fin m) (ZMod 2)) :=
  Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))

theorem uniformMatrixDist_eq_uniform (n m : ℕ) :
    uniformMatrixDist n m =
      Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2)) :=
  rfl

/-- Row-sum vector `s^T G` over `ZMod 2`, where `S` is the support of the indicator vector `s`. -/
@[expose]
def rowSum {n m : ℕ} (S : Finset (Fin n)) (G : Matrix (Fin n) (Fin m) (ZMod 2)) :
    Fin m → ZMod 2 :=
  fun j => ∑ i ∈ S, G i j

theorem rowSum_apply {n m : ℕ} (S : Finset (Fin n)) (G : Matrix (Fin n) (Fin m) (ZMod 2))
    (j : Fin m) : rowSum S G j = ∑ i ∈ S, G i j :=
  rfl

/-- Set of matrices `G` with prescribed row sum `rowSum S G = v`. -/
@[expose]
def rowSumFiber {n m : ℕ} (S : Finset (Fin n)) (v : Fin m → ZMod 2) :
    Finset (Matrix (Fin n) (Fin m) (ZMod 2)) :=
  Finset.univ.filter fun G => rowSum S G = v

/-- Overwrite row `a` of `G` with `(∑_{k ∈ S \ {a}} G_k) + v`, ensuring `rowSum S = v` whenever
`a ∈ S` (`const: sparse_xor_sample`, step 3, `weakxor.tex:15`). -/
@[expose]
def plantRow {n m : ℕ} (S : Finset (Fin n)) (a : Fin n) (v : Fin m → ZMod 2)
    (G : Matrix (Fin n) (Fin m) (ZMod 2)) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun i j => if i = a then (∑ k ∈ S.erase a, G k j) + v j else G i j

private theorem rowSum_plantRow {n m : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S)
    (v : Fin m → ZMod 2) (G : Matrix (Fin n) (Fin m) (ZMod 2)) :
    rowSum S (plantRow S a v G) = v := by
  funext j
  rw [rowSum, ← Finset.add_sum_erase S _ ha]
  have herase : ∑ k ∈ S.erase a, plantRow S a v G k j = ∑ k ∈ S.erase a, G k j :=
    Finset.sum_congr rfl fun k hk => by simp [plantRow, (Finset.mem_erase.mp hk).1]
  rw [herase]
  simp only [plantRow, ↓reduceIte]
  have hcomm : (∑ k ∈ S.erase a, G k j) + v j + (∑ k ∈ S.erase a, G k j) =
      ((∑ k ∈ S.erase a, G k j) + (∑ k ∈ S.erase a, G k j)) + v j := by ring
  rw [hcomm, zmod2_add_self, zero_add]

theorem rowSumFiber_nonempty {n m : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (v : Fin m → ZMod 2) : (rowSumFiber S v).Nonempty := by
  rcases hS with ⟨a, ha⟩
  exact ⟨plantRow S a v 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rowSum_plantRow ha v 0⟩⟩

/-- Conditional uniform distribution `D_v^s` over matrices `G` with `rowSum S G = v`
(`weakxor.tex:45-47`). -/
@[expose]
noncomputable def condMatrixDist {n m : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (v : Fin m → ZMod 2) : PMF (Matrix (Fin n) (Fin m) (ZMod 2)) :=
  Cslib.Probability.PMF.uniformOfFinset (rowSumFiber S v) (rowSumFiber_nonempty hS v)

private theorem card_rowSumFiber {n m : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S)
    (v : Fin m → ZMod 2) :
    (rowSumFiber S v).card * Fintype.card (Fin m → ZMod 2) =
      Fintype.card (Matrix (Fin n) (Fin m) (ZMod 2)) := by
  classical
  let φ : Matrix (Fin n) (Fin m) (ZMod 2) ≃
      ({i : Fin n // i ≠ a} → Fin m → ZMod 2) × (Fin m → ZMod 2) :=
    { toFun := fun G => (fun i => G i.1, G a)
      invFun := fun ⟨rest, row⟩ i => if h : i = a then row else rest ⟨i, h⟩
      left_inv := fun G => by funext i j; dsimp only; split_ifs with h <;> simp [h]
      right_inv := fun ⟨rest, row⟩ => Prod.ext (funext fun ⟨i, h⟩ => by simp [h]) (by simp) }
  have hcard_fiber : (rowSumFiber S v).card =
      Fintype.card ({i : Fin n // i ≠ a} → Fin m → ZMod 2) := by
    refine Finset.card_bij (fun G _ i => G i.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro G₁ hG₁ G₂ hG₂ h
      have h1 : rowSum S G₁ = v := (Finset.mem_filter.mp hG₁).2
      have h2 : rowSum S G₂ = v := (Finset.mem_filter.mp hG₂).2
      funext i j
      by_cases hia : i = a
      · subst hia
        have hs1 := congrFun h1 j
        have hs2 := congrFun h2 j
        rw [rowSum, ← Finset.add_sum_erase S _ ha] at hs1 hs2
        have herase : ∑ k ∈ S.erase i, G₁ k j = ∑ k ∈ S.erase i, G₂ k j :=
          Finset.sum_congr rfl fun k hk =>
            congrFun (congrFun h ⟨k, (Finset.mem_erase.mp hk).1⟩) j
        rw [herase] at hs1
        exact add_right_cancel (hs1.trans hs2.symm)
      · exact congrFun (congrFun h ⟨i, hia⟩) j
    · intro rest _
      let G : Matrix (Fin n) (Fin m) (ZMod 2) :=
        plantRow S a v (fun i => if h : i = a then 0 else rest ⟨i, h⟩)
      refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rowSum_plantRow ha v _⟩, ?_⟩
      funext ⟨i, hia⟩ j
      simp [G, plantRow, hia]
  rw [hcard_fiber, ← Fintype.card_prod, ← Fintype.card_congr φ]

/-- Applying `plantRow S a v` to a uniform random matrix yields the exact conditional uniform
distribution `condMatrixDist S _ v` (independent of `a ∈ S`). -/
theorem uniformMatrix_map_plantRow_eq {n m : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S)
    (v : Fin m → ZMod 2) :
    (uniformMatrixDist n m).map (plantRow S a v) = condMatrixDist S ⟨a, ha⟩ v := by
  classical
  ext H
  dsimp only [condMatrixDist]
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases hH : H ∈ rowSumFiber S v
  · simp only [hH, ↓reduceIte]
    have hfib : (Finset.univ.filter fun G : Matrix (Fin n) (Fin m) (ZMod 2) =>
        plantRow S a v G = H).card = Fintype.card (Fin m → ZMod 2) := by
      refine Finset.card_bij (fun G _ => G a) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro G₁ hG₁ G₂ hG₂ hrow
        have e1 : plantRow S a v G₁ = H := (Finset.mem_filter.mp hG₁).2
        have e2 : plantRow S a v G₂ = H := (Finset.mem_filter.mp hG₂).2
        funext i j
        by_cases hia : i = a
        · subst hia; exact congrFun hrow j
        · have c1 := congrFun (congrFun e1 i) j
          have c2 := congrFun (congrFun e2 i) j
          simp only [plantRow, hia, ↓reduceIte] at c1 c2
          exact c1.trans c2.symm
      · intro r _
        let G : Matrix (Fin n) (Fin m) (ZMod 2) := fun i => if i = a then r else H i
        refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [G]⟩
        funext i j
        by_cases hia : i = a
        · subst hia
          simp only [plantRow, ↓reduceIte]
          have hHsum := congrFun (Finset.mem_filter.mp hH).2 j
          rw [rowSum, ← Finset.add_sum_erase S _ ha] at hHsum
          have herase : ∑ k ∈ S.erase i, G k j = ∑ k ∈ S.erase i, H k j :=
            Finset.sum_congr rfl fun k hk => by simp [G, (Finset.mem_erase.mp hk).1]
          rw [herase, ← hHsum]
          have hcomm : (∑ k ∈ S.erase i, H k j) + (H i j + ∑ k ∈ S.erase i, H k j) =
              H i j + ((∑ k ∈ S.erase i, H k j) + ∑ k ∈ S.erase i, H k j) := by ring
          rw [hcomm, zmod2_add_self, add_zero]
        · simp [plantRow, G, hia]
    have hsum : (∑ G : Matrix (Fin n) (Fin m) (ZMod 2),
          @ite ℝ≥0∞ (H = plantRow S a v G) (Classical.propDecidable _)
            (uniformMatrixDist n m G) 0) =
        ((Fintype.card (Fin m → ZMod 2) : ℝ≥0∞)) /
          (Fintype.card (Matrix (Fin n) (Fin m) (ZMod 2)) : ℝ≥0∞) := by
      have h1 : ∀ G : Matrix (Fin n) (Fin m) (ZMod 2),
          @ite ℝ≥0∞ (H = plantRow S a v G) (Classical.propDecidable _)
            (uniformMatrixDist n m G) 0 =
          if G ∈ Finset.univ.filter (fun G' => plantRow S a v G' = H) then
            ((Fintype.card (Matrix (Fin n) (Fin m) (ZMod 2)) : ℝ≥0∞))⁻¹ else 0 := fun G => by
        simp only [uniformMatrixDist, Cslib.Probability.PMF.uniformOfFintype_apply,
          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : plantRow S a v G = H
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hfib,
        div_eq_mul_inv]
    rw [hsum, ← one_div]
    have hNne : (Fintype.card (Matrix (Fin n) (Fin m) (ZMod 2)) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hNtop : (Fintype.card (Matrix (Fin n) (Fin m) (ZMod 2)) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    have hFne : ((rowSumFiber S v).card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (rowSumFiber_nonempty ⟨a, ha⟩ v).card_pos.ne'
    have hFtop : ((rowSumFiber S v).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.div_eq_div_iff hFne hFtop hNne hNtop, mul_one]
    exact_mod_cast card_rowSumFiber ha v
  · simp only [hH, ↓reduceIte]
    refine Finset.sum_eq_zero fun G _ => ?_
    have hne : H ≠ plantRow S a v G := fun heq =>
      hH (by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rowSum_plantRow ha v G⟩)
    simp [hne]

/-- `powersetCard t univ` is nonempty whenever `t ≤ n`. -/
theorem powersetCard_univ_nonempty {n t : ℕ} (htn : t ≤ n) :
    ((Finset.univ : Finset (Fin n)).powersetCard t).Nonempty := by
  rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.choose_pos htn

/-- **Construction 5.1 (`const: sparse_xor_sample`, `weakxor.tex:6-19`)**: joint distribution
`D_1(n, m, t, ε)` outputting `(G, S)` where `S` is a uniform `t`-subset of `Fin n`, `a ← S`,
`v ← Ber(m, ε)`, and row `a` of a uniform matrix `G` is overwritten to `∑_{k ∈ S \ {a}} G_k + v`. -/
@[expose]
noncomputable def plantedXORDistWithSecret (n m t : ℕ) (_ht0 : 0 < t) (htn : t ≤ n)
    (ε : ℝ≥0) (hε : ε ≤ 1) : PMF (Matrix (Fin n) (Fin m) (ZMod 2) × Finset (Fin n)) :=
  (Cslib.Probability.PMF.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard t)
      (powersetCard_univ_nonempty htn)).bind fun S =>
    if hS : S.Nonempty then
      (Cslib.Probability.PMF.uniformOfFinset S hS).bind fun a =>
        (bernoulliZMod2Pi m ε hε).bind fun v =>
          (uniformMatrixDist n m).map fun G => (plantRow S a v G, S)
    else
      (uniformMatrixDist n m).map fun G => (G, S)

/-- Marginal matrix distribution `D_1(n, m, t, ε)` (`weakxor.tex:8`). -/
@[expose]
noncomputable def plantedXORDist (n m t : ℕ) (ht0 : 0 < t) (htn : t ≤ n)
    (ε : ℝ≥0) (hε : ε ≤ 1) : PMF (Matrix (Fin n) (Fin m) (ZMod 2)) :=
  (plantedXORDistWithSecret n m t ht0 htn ε hε).map Prod.fst

theorem plantedXORDist_eq_map (n m t : ℕ) (ht0 : 0 < t) (htn : t ≤ n)
    (ε : ℝ≥0) (hε : ε ≤ 1) :
    plantedXORDist n m t ht0 htn ε hε =
      (plantedXORDistWithSecret n m t ht0 htn ε hε).map Prod.fst :=
  rfl

/-- Exact conditional-uniform characterization of `plantedXORDistWithSecret`: given `S` (`|S| = t`)
and `v ← Ber(m, ε)`, `G` is uniformly distributed on `rowSumFiber S v`. -/
theorem plantedXORDistWithSecret_eq_cond (n m t : ℕ) (ht0 : 0 < t) (htn : t ≤ n)
    (ε : ℝ≥0) (hε : ε ≤ 1) :
    plantedXORDistWithSecret n m t ht0 htn ε hε =
      (Cslib.Probability.PMF.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard t)
          (powersetCard_univ_nonempty htn)).bind fun S =>
        if hS : S.Nonempty then
          (bernoulliZMod2Pi m ε hε).bind fun v =>
            (condMatrixDist S hS v).map fun G => (G, S)
        else
          (uniformMatrixDist n m).map fun G => (G, S) := by
  unfold plantedXORDistWithSecret
  congr 1; funext S
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceDIte]
    have hconst : ∀ a ∈ (Cslib.Probability.PMF.uniformOfFinset S hS).support,
        ((bernoulliZMod2Pi m ε hε).bind fun v =>
            (uniformMatrixDist n m).map fun G => (plantRow S a v G, S)) =
          (bernoulliZMod2Pi m ε hε).bind fun v =>
            (condMatrixDist S hS v).map fun G => (G, S) := by
      intro a ha
      have haS : a ∈ S := by
        rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFinset_apply] at ha
        by_contra hnot; exact ha (by simp [hnot])
      congr 1; funext v
      have hmap : (uniformMatrixDist n m).map (fun G => (plantRow S a v G, S)) =
          ((uniformMatrixDist n m).map (plantRow S a v)).map (fun G => (G, S)) := by
        rw [PMF.map_comp]; rfl
      rw [hmap, uniformMatrix_map_plantRow_eq haS v]
    ext p
    rw [PMF.bind_apply]
    have hterm : ∀ a : Fin n,
        Cslib.Probability.PMF.uniformOfFinset S hS a *
            ((bernoulliZMod2Pi m ε hε).bind fun v =>
              (uniformMatrixDist n m).map fun G => (plantRow S a v G, S)) p =
          Cslib.Probability.PMF.uniformOfFinset S hS a *
            ((bernoulliZMod2Pi m ε hε).bind fun v =>
              (condMatrixDist S hS v).map fun G => (G, S)) p := fun a => by
      by_cases ha : a ∈ (Cslib.Probability.PMF.uniformOfFinset S hS).support
      · rw [hconst a ha]
      · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
    simp_rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · simp only [hS, ↓reduceDIte]

/-- Marginal law of the planted row-sum `rowSum S G` under `plantedXORDistWithSecret`:
it equals `bernoulliZMod2Pi m ε hε`. -/
theorem plantedXORDistWithSecret_rowSum_law (n m t : ℕ) (ht0 : 0 < t) (htn : t ≤ n)
    (ε : ℝ≥0) (hε : ε ≤ 1) :
    (plantedXORDistWithSecret n m t ht0 htn ε hε).map (fun p => rowSum p.2 p.1) =
      bernoulliZMod2Pi m ε hε := by
  rw [plantedXORDistWithSecret_eq_cond, PMF.map_bind]
  ext v
  rw [PMF.bind_apply]
  have hterm : ∀ S : Finset (Fin n),
      Cslib.Probability.PMF.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard t)
          (powersetCard_univ_nonempty htn) S *
        ((if hS : S.Nonempty then
            (bernoulliZMod2Pi m ε hε).bind fun v' => (condMatrixDist S hS v').map fun G => (G, S)
          else (uniformMatrixDist n m).map fun G => (G, S)).map (fun p => rowSum p.2 p.1)) v =
      Cslib.Probability.PMF.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard t)
          (powersetCard_univ_nonempty htn) S * bernoulliZMod2Pi m ε hε v := by
    intro S
    by_cases hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard t
    · have hScard : S.card = t := (Finset.mem_powersetCard.mp hSmem).2
      have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ ht0)
      simp only [hSne, ↓reduceDIte, PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1
      have hinner : ∀ v' : Fin m → ZMod 2,
          (condMatrixDist S hSne v').map (fun G => rowSum S G) = PMF.pure v' := fun v' => by
        ext w
        rw [PMF.map_apply, PMF.pure_apply]
        refine (tsum_congr
            (g := fun G => if w = v' then condMatrixDist S hSne v' G else 0)
            fun G => ?_).trans ?_
        · by_cases hG : G ∈ rowSumFiber S v'
          · have hr : rowSum S G = v' := (Finset.mem_filter.mp hG).2
            rw [hr]; split_ifs <;> rfl
          · have h0 : condMatrixDist S hSne v' G = 0 := by
              dsimp only [condMatrixDist]
              rw [Cslib.Probability.PMF.uniformOfFinset_apply]; simp [hG]
            simp [h0]
        · by_cases hw : w = v'
          · simp only [hw, ↓reduceIte]
            exact (condMatrixDist S hSne v').tsum_coe
          · simp [hw]
      simp_rw [hinner, PMF.bind_pure]
    · have h0 : Cslib.Probability.PMF.uniformOfFinset
          ((Finset.univ : Finset (Fin n)).powersetCard t) (powersetCard_univ_nonempty htn) S =
            0 := by
        rw [Cslib.Probability.PMF.uniformOfFinset_apply]; simp [hSmem]
      simp [h0]
  simp_rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Assumption 5.1 (`assump: sparse-xor`, `weakxor.tex:22-26`)**: the weak planted XOR
assumption `XOR_{m, t, ε}` asserting that `D_0(n, m)` and `D_1(n, m, t, ε)` are
`Negligible`-indistinguishable for `Admissible` distinguishers. -/
@[expose]
def WeakPlantedXORAssumption (m t : ℕ → ℕ) (ht0 : ∀ n, 0 < t n) (htn : ∀ n, t n ≤ n)
    (ε : ℕ → ℝ≥0) (hε : ∀ n, ε n ≤ 1)
    (Admissible : (∀ n, Matrix (Fin n) (Fin (m n)) (ZMod 2) → PMF Bool) → Prop) : Prop :=
  EnsembleIndistinguishable (fun n => uniformMatrixDist n (m n))
    (fun n => plantedXORDist n (m n) (t n) (ht0 n) (htn n) (ε n) (hε n))
    Admissible Negligible

/-! ### Theorem 5.2 (`weakxor.tex:34-78`): `XOR_{m, t, 0}` implies `XOR_{m, t, ε}` -/

/-- Add vector `v` to row `i` of matrix `G` over `ZMod 2`. -/
def addRow {n m : ℕ} (i : Fin n) (v : Fin m → ZMod 2) (G : Matrix (Fin n) (Fin m) (ZMod 2)) :
    Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun r j => if r = i then G r j + v j else G r j

private theorem addRow_involutive {n m : ℕ} (i : Fin n) (v : Fin m → ZMod 2) :
    Function.Involutive (addRow (n := n) (m := m) i v) := by
  intro G
  funext r j
  by_cases hri : r = i
  · subst hri; simp only [addRow, ↓reduceIte, add_assoc, zmod2_add_self, add_zero]
  · simp [addRow, hri]

private theorem rowSum_addRow {n m : ℕ} (S : Finset (Fin n)) (i : Fin n) (v : Fin m → ZMod 2)
    (G : Matrix (Fin n) (Fin m) (ZMod 2)) :
    rowSum S (addRow i v G) = if i ∈ S then rowSum S G + v else rowSum S G := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    funext j
    simp only [rowSum, Pi.add_apply]
    rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase S (fun r => G r j) hi]
    have herase : ∑ r ∈ S.erase i, addRow i v G r j = ∑ r ∈ S.erase i, G r j :=
      Finset.sum_congr rfl fun r hr => by simp [addRow, (Finset.mem_erase.mp hr).1]
    rw [herase]; simp only [addRow, ↓reduceIte]; ring
  · simp only [hi, ↓reduceIte]
    funext j
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : r ≠ i := fun h => hi (h ▸ hr)
    simp [addRow, hne]

private theorem condMatrixDist_map_addRow {n m : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (i : Fin n) (v : Fin m → ZMod 2) :
    (condMatrixDist S hS 0).map (addRow i v) =
      condMatrixDist S hS (if i ∈ S then v else 0) := by
  classical
  let w : Fin m → ZMod 2 := if i ∈ S then v else 0
  have hmem_iff : ∀ G : Matrix (Fin n) (Fin m) (ZMod 2),
      addRow i v G ∈ rowSumFiber S w ↔ G ∈ rowSumFiber S 0 := fun G => by
    simp only [rowSumFiber, Finset.mem_filter, Finset.mem_univ, true_and, rowSum_addRow, w]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      constructor
      · intro h
        funext j
        have hj := congrFun h j
        have : rowSum S G j + v j + v j = v j + v j := congrArg (· + v j) hj
        simpa [add_assoc, zmod2_add_self] using this
      · intro h; simp [h]
    · simp [hi]
  have hcard_eq : (rowSumFiber (m := m) S 0).card = (rowSumFiber S w).card := by
    refine Finset.card_bij (fun G _ => addRow i v G) ?_ ?_ ?_
    · intro G hG; exact (hmem_iff G).mpr hG
    · intro G₁ _ G₂ _ h; exact (addRow_involutive i v).injective h
    · intro H hH
      refine ⟨addRow i v H, (hmem_iff (addRow i v H)).mp ?_, addRow_involutive i v H⟩
      rwa [addRow_involutive i v H]
  ext H
  rw [PMF.map_apply, tsum_eq_single (addRow i v H)]
  · simp only [addRow_involutive i v H, ↓reduceIte, condMatrixDist,
      Cslib.Probability.PMF.uniformOfFinset_apply, hcard_eq]
    have hiff : addRow i v H ∈ rowSumFiber S 0 ↔ H ∈ rowSumFiber S w := by
      have h1 := hmem_iff (addRow i v H)
      rw [addRow_involutive i v H] at h1
      exact h1.symm
    have hw_eq : (if i ∈ S then v else 0) = w := rfl
    rw [hw_eq]
    by_cases hH : H ∈ rowSumFiber S w
    · simp [hH, hiff.mpr hH]
    · simp [hH, show addRow i v H ∉ rowSumFiber S 0 from fun h => hH (hiff.mp h)]
  · intro G hG
    have hne : H ≠ addRow i v G := fun heq =>
      hG (by rw [heq, addRow_involutive i v G])
    simp [hne]

/-- Randomized single-row perturbation kernel (`weakxor.tex:38`): sample a uniformly random row
`i ← Fin n` and noise vector `v ← Ber(m, ε)`, and add `v` to row `i` of `G`. -/
noncomputable def perturbOneRow {n m : ℕ} (hn : 0 < n) (ε : ℝ≥0) (hε : ε ≤ 1)
    (G : Matrix (Fin n) (Fin m) (ZMod 2)) : PMF (Matrix (Fin n) (Fin m) (ZMod 2)) :=
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin n)).bind fun i =>
    (bernoulliZMod2Pi m ε hε).map fun v => addRow i v G

/-- `perturbOneRow` preserves the uniform matrix distribution `D_0(n, m)` (`weakxor.tex:40`). -/
theorem perturbOneRow_uniform {n m : ℕ} (hn : 0 < n) (ε : ℝ≥0) (hε : ε ≤ 1) :
    (uniformMatrixDist n m).bind (perturbOneRow hn ε hε) = uniformMatrixDist n m := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold perturbOneRow
  rw [PMF.bind_comm]
  have hinner : ∀ i : Fin n,
      ((uniformMatrixDist n m).bind fun G => (bernoulliZMod2Pi m ε hε).map fun v => addRow i v G) =
        uniformMatrixDist n m := fun i => by
    have h1 : ((uniformMatrixDist n m).bind fun G =>
          (bernoulliZMod2Pi m ε hε).map fun v => addRow i v G) =
        (bernoulliZMod2Pi m ε hε).bind fun v => (uniformMatrixDist n m).map (addRow i v) :=
      PMF.bind_comm _ _ (fun G v => PMF.pure (addRow i v G))
    rw [h1]
    have h2 : ∀ v : Fin m → ZMod 2,
        (uniformMatrixDist n m).map (addRow i v) = uniformMatrixDist n m :=
      fun v => Cslib.Probability.PMF.uniformOfFintype_map_equiv
        (addRow_involutive (n := n) (m := m) i v).toPerm
    simp_rw [h2]
    ext G; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [hinner]
  ext G; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Exact mixture identity for `perturbOneRow` applied to `D_1(n, m, t, 0)`:
`Pr[(D_{1,0} >>= perturbOneRow >>= A) = 1] = (t / n) Pr[A(D_{1,ε}) =
  1] + (1 - t / n) Pr[A(D_{1,0}) = 1]`. -/
theorem perturbOneRow_plantedXOR_zero_apply {n m t : ℕ} (ht0 : 0 < t) (htn : t ≤ n)
    (ε : ℝ≥0) (hε : ε ≤ 1) (A : Matrix (Fin n) (Fin m) (ZMod 2) → PMF Bool) :
    (((plantedXORDist n m t ht0 htn 0 (by norm_num)).bind
      (perturbOneRow (lt_of_lt_of_le ht0 htn) ε hε)).bind A true).toReal =
      ((t : ℝ) / (n : ℝ)) * ((plantedXORDist n m t ht0 htn ε hε).bind A true).toReal +
        (1 - (t : ℝ) / (n : ℝ)) *
          ((plantedXORDist n m t ht0 htn 0 (by norm_num)).bind A true).toReal := by
  classical
  have hn : 0 < n := lt_of_lt_of_le ht0 htn
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hber0 : bernoulliZMod2Pi m 0 (by norm_num) = PMF.pure 0 := by
    ext v
    rw [bernoulliZMod2Pi, Cslib.Probability.PMF.pi_apply, PMF.pure_apply]
    have h0 : bernoulliZMod2 0 (by norm_num) = PMF.pure (0 : ZMod 2) := by
      ext x
      rw [bernoulliZMod2_eq_map, PMF.map_apply, tsum_fintype, Fintype.sum_bool, PMF.pure_apply]
      fin_cases x <;> simp [bernoulliPMF_false, bernoulliPMF_true]
    simp_rw [h0, PMF.pure_apply]
    by_cases hv : v = 0
    · subst hv; simp
    · simp only [hv, ↓reduceIte]
      have hex : ∃ j, v j ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hD_eq : ∀ (η : ℝ≥0) (hη : η ≤ 1),
      plantedXORDist n m t ht0 htn η hη =
        (Cslib.Probability.PMF.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard t)
            (powersetCard_univ_nonempty htn)).bind fun S =>
          if hS : S.Nonempty then
            (bernoulliZMod2Pi m η hη).bind fun v => condMatrixDist S hS v
          else uniformMatrixDist n m := fun η hη => by
    rw [plantedXORDist, plantedXORDistWithSecret_eq_cond, PMF.map_bind]
    congr 1; funext S
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte, PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1; funext v; exact PMF.map_id _
    · simp only [hS, ↓reduceDIte, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _
  have hsingle_S : ∀ (S : Finset (Fin n)) (hS : S.Nonempty), S.card = t →
      (((condMatrixDist S hS 0).bind (perturbOneRow hn ε hε)).bind A true).toReal =
        ((t : ℝ) / (n : ℝ)) *
            (((bernoulliZMod2Pi m ε hε).bind fun v => condMatrixDist S hS v).bind A true).toReal +
          (1 - (t : ℝ) / (n : ℝ)) * ((condMatrixDist S hS 0).bind A true).toReal := by
    intro S hS hScard
    have hcomm : (condMatrixDist S hS 0).bind (perturbOneRow hn ε hε) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin n)).bind fun i =>
          (bernoulliZMod2Pi m ε hε).bind fun v =>
            condMatrixDist S hS (if i ∈ S then v else 0) := by
      unfold perturbOneRow
      rw [PMF.bind_comm]
      congr 1; funext i
      have h1 : ((condMatrixDist S hS 0).bind fun G =>
            (bernoulliZMod2Pi m ε hε).map fun v => addRow i v G) =
          (bernoulliZMod2Pi m ε hε).bind fun v => (condMatrixDist S hS 0).map (addRow i v) :=
        PMF.bind_comm _ _ (fun G v => PMF.pure (addRow i v G))
      rw [h1]
      congr 1; funext v
      exact condMatrixDist_map_addRow hS i v
    rw [hcomm, PMF.bind_bind, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)]
    have hterm : ∀ i : Fin n,
        (Cslib.Probability.PMF.uniformOfFintype (Fin n) i *
          (((bernoulliZMod2Pi m ε hε).bind fun v =>
            condMatrixDist S hS (if i ∈ S then v else 0)).bind A) true).toReal =
        (n : ℝ)⁻¹ * if i ∈ S then
          (((bernoulliZMod2Pi m ε hε).bind fun v => condMatrixDist S hS v).bind A true).toReal
        else ((condMatrixDist S hS 0).bind A true).toReal := fun i => by
      rw [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
      congr 1
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hconst : ((bernoulliZMod2Pi m ε hε).bind fun _ => condMatrixDist (m := m) S hS 0) =
            condMatrixDist (m := m) S hS 0 := by
          ext G; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [hconst]
    simp_rw [hterm, ← Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
    have hS1 : (Finset.univ.filter fun i : Fin n => i ∈ S) = S := by ext i; simp
    have hS2 : (Finset.univ.filter fun i : Fin n => i ∉ S) = Sᶜ := by ext i; simp
    rw [hS1, hS2]
    have hsum1 : ∑ i ∈ S, (if i ∈ S then
          (((bernoulliZMod2Pi m ε hε).bind fun v => condMatrixDist S hS v).bind A true).toReal
        else ((condMatrixDist S hS 0).bind A true).toReal) =
        (t : ℝ) * (((bernoulliZMod2Pi m ε hε).bind fun v =>
          condMatrixDist S hS v).bind A true).toReal := by
      calc ∑ i ∈ S, (if i ∈ S then
              (((bernoulliZMod2Pi m ε hε).bind fun v => condMatrixDist S hS v).bind A true).toReal
            else ((condMatrixDist S hS 0).bind A true).toReal)
          = ∑ _i ∈ S, (((bernoulliZMod2Pi m ε hε).bind fun v =>
              condMatrixDist S hS v).bind A true).toReal :=
            Finset.sum_congr rfl fun i hi => by simp [hi]
        _ = (t : ℝ) * (((bernoulliZMod2Pi m ε hε).bind fun v =>
              condMatrixDist S hS v).bind A true).toReal := by
            rw [Finset.sum_const, hScard, nsmul_eq_mul]
    have hsum2 : ∑ i ∈ Sᶜ, (if i ∈ S then
          (((bernoulliZMod2Pi m ε hε).bind fun v => condMatrixDist S hS v).bind A true).toReal
        else ((condMatrixDist S hS 0).bind A true).toReal) =
        ((n : ℝ) - (t : ℝ)) * ((condMatrixDist S hS 0).bind A true).toReal := by
      calc ∑ i ∈ Sᶜ, (if i ∈ S then
              (((bernoulliZMod2Pi m ε hε).bind fun v => condMatrixDist S hS v).bind A true).toReal
            else ((condMatrixDist S hS 0).bind A true).toReal)
          = ∑ _i ∈ Sᶜ, ((condMatrixDist S hS 0).bind A true).toReal :=
            Finset.sum_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]
        _ = ((n : ℝ) - (t : ℝ)) * ((condMatrixDist S hS 0).bind A true).toReal := by
            rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, hScard, nsmul_eq_mul,
              Nat.cast_sub htn]
    rw [hsum1, hsum2]
    field_simp
  let U_S := Cslib.Probability.PMF.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard t)
    (powersetCard_univ_nonempty htn)
  rw [hD_eq 0 (by norm_num), hD_eq ε hε]
  simp only [hber0, PMF.pure_bind, PMF.bind_bind]
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  by_cases hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard t
  · have hScard : S.card = t := (Finset.mem_powersetCard.mp hSmem).2
    have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ ht0)
    simp only [hSne, ↓reduceDIte]
    rw [← PMF.bind_bind, hsingle_S S hSne hScard]
    ring
  · have h0 : U_S S = 0 := by rw [Cslib.Probability.PMF.uniformOfFinset_apply]; simp [hSmem]
    simp [U_S, h0]

/-- **Finite advantage reduction for Theorem 5.2 (`weakxor.tex:34-78`)**: for every `1 ≤ t ≤ n`,
`(t / n) * adv(D_0, D_{1,ε}; A) ≤ adv(D_0, D_{1,0}; A') + (1 - t / n) * adv(D_0, D_{1,0}; A)`
where `A' G = (perturbOneRow G).bind A`. -/
theorem weakPlantedXOR_advantage_le {n m t : ℕ} (ht0 : 0 < t) (htn : t ≤ n)
    (ε : ℝ≥0) (hε : ε ≤ 1) (A : Matrix (Fin n) (Fin m) (ZMod 2) → PMF Bool) :
    ((t : ℝ) / (n : ℝ)) *
        (Game.advantage ((uniformMatrixDist n m).bind A)
          ((plantedXORDist n m t ht0 htn ε hε).bind A) : ℝ) ≤
      (Game.advantage ((uniformMatrixDist n m).bind
            (fun G => (perturbOneRow (lt_of_lt_of_le ht0 htn) ε hε G).bind A))
          ((plantedXORDist n m t ht0 htn 0 (by norm_num)).bind
            (fun G => (perturbOneRow (lt_of_lt_of_le ht0 htn) ε hε G).bind A)) : ℝ) +
      (1 - (t : ℝ) / (n : ℝ)) *
        (Game.advantage ((uniformMatrixDist n m).bind A)
          ((plantedXORDist n m t ht0 htn 0 (by norm_num)).bind A) : ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le ht0 htn
  have hratio_ge : 0 ≤ (t : ℝ) / (n : ℝ) := by positivity
  have hratio_le : (t : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast htn)
  have hcomp_unif : (uniformMatrixDist n m).bind
        (fun G => (perturbOneRow hn ε hε G).bind A) = (uniformMatrixDist n m).bind A := by
    rw [← PMF.bind_bind, perturbOneRow_uniform hn ε hε]
  have hcomp_zero : (plantedXORDist n m t ht0 htn 0 (by norm_num)).bind
        (fun G => (perturbOneRow hn ε hε G).bind A) =
      ((plantedXORDist n m t ht0 htn 0 (by norm_num)).bind (perturbOneRow hn ε hε)).bind A :=
    (PMF.bind_bind _ _ _).symm
  rw [hcomp_unif, hcomp_zero]
  simp only [Game.coe_advantage, Game.coe_succProbability]
  set p0 := ((uniformMatrixDist n m).bind A true).toReal
  set p1ε := ((plantedXORDist n m t ht0 htn ε hε).bind A true).toReal
  set p10 := ((plantedXORDist n m t ht0 htn 0 (by norm_num)).bind A true).toReal
  set p2 := (((plantedXORDist n m t ht0 htn 0 (by norm_num)).bind
    (perturbOneRow hn ε hε)).bind A true).toReal
  have hmix : p2 = ((t : ℝ) / (n : ℝ)) * p1ε + (1 - (t : ℝ) / (n : ℝ)) * p10 :=
    perturbOneRow_plantedXOR_zero_apply ht0 htn ε hε A
  have hid : ((t : ℝ) / (n : ℝ)) * (p0 - p1ε) =
      (p0 - p2) + (-(1 - (t : ℝ) / (n : ℝ)) * (p0 - p10)) := by
    rw [hmix]; ring
  calc ((t : ℝ) / (n : ℝ)) * |p0 - p1ε|
      = |((t : ℝ) / (n : ℝ)) * (p0 - p1ε)| := by rw [abs_mul, abs_of_nonneg hratio_ge]
    _ = |(p0 - p2) + (-(1 - (t : ℝ) / (n : ℝ)) * (p0 - p10))| := by rw [hid]
    _ ≤ |p0 - p2| + |-(1 - (t : ℝ) / (n : ℝ)) * (p0 - p10)| := abs_add_le _ _
    _ = |p0 - p2| + (1 - (t : ℝ) / (n : ℝ)) * |p0 - p10| := by
        rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ 1 - (t : ℝ) / (n : ℝ) by linarith)]

/-- **Theorem 5.2 (`weakxor.tex:34-78`)**: for all `1 ≤ t(n) ≤ n` and `ε(n) ∈ [0, 1]`, if
`XOR_{m, t, 0}` holds against an adversary class `Admissible` closed under `perturbOneRow`,
then `XOR_{m, t, ε}` holds against `Admissible`. -/
theorem plantedXOR_implies_weakPlantedXOR {m t : ℕ → ℕ}
    (ht0 : ∀ n, 0 < t n) (htn : ∀ n, t n ≤ n)
    {ε : ℕ → ℝ≥0} (hε : ∀ n, ε n ≤ 1)
    {Admissible : (∀ n, Matrix (Fin n) (Fin (m n)) (ZMod 2) → PMF Bool) → Prop}
    (hbase : WeakPlantedXORAssumption m t ht0 htn (fun _ => 0) (fun _ => by norm_num) Admissible)
    (hclosed : ∀ A, Admissible A →
      Admissible (fun n G =>
        (perturbOneRow (lt_of_lt_of_le (ht0 n) (htn n)) (ε n) (hε n) G).bind (A n))) :
    WeakPlantedXORAssumption m t ht0 htn ε hε Admissible := by
  intro A hA
  let A' : ∀ n, Matrix (Fin n) (Fin (m n)) (ZMod 2) → PMF Bool :=
    fun n G => (perturbOneRow (lt_of_lt_of_le (ht0 n) (htn n)) (ε n) (hε n) G).bind (A n)
  have hneg1 := hbase A' (hclosed A hA)
  have hneg2 := hbase A hA
  have hsum : Negligible (fun n => (n : ℝ≥0) *
      (Game.advantage ((uniformMatrixDist n (m n)).bind (A' n))
          ((plantedXORDist n (m n) (t n) (ht0 n) (htn n) 0 (by norm_num)).bind (A' n)) +
        Game.advantage ((uniformMatrixDist n (m n)).bind (A n))
          ((plantedXORDist n (m n) (t n) (ht0 n) (htn n) 0 (by norm_num)).bind (A n)))) :=
    (hneg1.add hneg2).polynomiallyBounded_mul (by fun_prop)
  refine isErrorClass_negligible.mono hsum fun n => ?_
  change (Game.advantage ((uniformMatrixDist n (m n)).bind (A n))
      ((plantedXORDist n (m n) (t n) (ht0 n) (htn n) (ε n) (hε n)).bind (A n)) : ℝ) ≤
    (n : ℝ) * ((Game.advantage ((uniformMatrixDist n (m n)).bind (A' n))
      ((plantedXORDist n (m n) (t n) (ht0 n) (htn n) 0 (by norm_num)).bind (A' n)) : ℝ) +
      (Game.advantage ((uniformMatrixDist n (m n)).bind (A n))
      ((plantedXORDist n (m n) (t n) (ht0 n) (htn n) 0 (by norm_num)).bind (A n)) : ℝ))
  have hfin := weakPlantedXOR_advantage_le (ht0 n) (htn n) (ε n) (hε n) (A n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (ht0 n) (htn n)
  have ht_ge1 : (1 : ℝ) ≤ t n := by exact_mod_cast ht0 n
  have hratio_ge : (1 : ℝ) / (n : ℝ) ≤ (t n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right ht_ge1 hn_pos.le
  have h1 : (1 : ℝ) / (n : ℝ) *
        (Game.advantage ((uniformMatrixDist n (m n)).bind (A n))
          ((plantedXORDist n (m n) (t n) (ht0 n) (htn n) (ε n) (hε n)).bind (A n)) : ℝ) ≤
      (Game.advantage ((uniformMatrixDist n (m n)).bind (A' n))
          ((plantedXORDist n (m n) (t n) (ht0 n) (htn n) 0 (by norm_num)).bind (A' n)) : ℝ) +
      (Game.advantage ((uniformMatrixDist n (m n)).bind (A n))
          ((plantedXORDist n (m n) (t n) (ht0 n) (htn n) 0 (by norm_num)).bind (A n)) : ℝ) := by
    have hcoeff : 1 - (t n : ℝ) / (n : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ (t n : ℝ) / (n : ℝ) := by positivity
      linarith
    calc (1 : ℝ) / (n : ℝ) * _
        ≤ ((t n : ℝ) / (n : ℝ)) * _ := mul_le_mul_of_nonneg_right hratio_ge (NNReal.coe_nonneg _)
      _ ≤ _ := hfin
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (NNReal.coe_nonneg _) hcoeff)
  have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul


end Papers.arxiv_2409_07580
