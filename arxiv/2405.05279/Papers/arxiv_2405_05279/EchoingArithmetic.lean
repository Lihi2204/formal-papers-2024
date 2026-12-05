module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05279.WordValueSubspace

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace

/-!
# `$S$`-Adic Tuple Arithmetic and Echoing Block Estimates

Shared `$S$`-integer integrality, local Archimedean and non-Archimedean place bounds, `$S$`-adic
product estimates, projective height bounds, and echoing block approximation inequalities used by
both the rational-transcendental dichotomy for echoing words (`Transcendence.lean`) and outright
transcendence for strongly echoing words (`StrongTranscendence.lean`).

## Main declarations

* `prodS`, `prodS_zpow_eq_one`, `prodS_omit_eq`, `exists_kappa_bound`: `$S$`-adic place products
  over all infinite places and a finite set `Sfin` of finite places of a number field `K`.
* `a3Elem`, `ajElem`, `a3Elem_sInt`, `ajElem_sInt`, `prodS_a3Elem_le`, `prodS_ajElem_le`,
  `mulHeight_le_of_local_le`: the `$S$`-integer tuple coordinates `a_{n,3}` and `a_{n,3+j}` of the
  Subspace Theorem construction and their `$S$`-adic product and projective height bounds.
* `wordValue_echo_approx`, `norm_ajElem_le`, `norm_a3Elem_div_pow_sub_wordValue_le`: complex
  Archimedean approximation bounds for echoing mismatch intervals and partial-sum quotients.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* Equations `(3)–(7)` (`\label{eq:TUPLES}`, lines 950–1033): `a3Elem`, `ajElem`,
  `wordValue_echo_approx`, `prodS_a3Elem_le`, `prodS_ajElem_le`, `mulHeight_le_of_local_le`.

## Formalization Notes

None.
-/

@[expose] public section

open AbsoluteValue Finset Height IntermediateField Module NumberField

namespace Papers.arxiv_2405_05279

section EchoingArithmetic

/-- Product of all infinite-place absolute values (with multiplicities) and `Sfin` finite-place
absolute values of `x : K`. -/
noncomputable def prodS {K : Type*} [Field K] [NumberField K]
    (Sfin : Finset (FinitePlace K)) (x : K) : ℝ :=
  (∏ v : InfinitePlace K, v x ^ v.mult) * ∏ w ∈ Sfin, w x

/-- `prodS` is nonnegative. -/
theorem prodS_nonneg {K : Type*} [Field K] [NumberField K]
    (Sfin : Finset (FinitePlace K)) (x : K) : 0 ≤ prodS Sfin x :=
  mul_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (apply_nonneg v x) _)
    (Finset.prod_nonneg fun w _ ↦ apply_nonneg w x)

/-- `prodS` is multiplicative. -/
theorem prodS_mul {K : Type*} [Field K] [NumberField K]
    (Sfin : Finset (FinitePlace K)) (x y : K) :
    prodS Sfin (x * y) = prodS Sfin x * prodS Sfin y := by
  simp only [prodS, map_mul, mul_pow, Finset.prod_mul_distrib]; ring

/-- By the product formula, `prodS Sfin (bK ^ k) = 1` whenever `bK ≠ 0` is an `Sfin`-unit. -/
theorem prodS_zpow_eq_one {K : Type*} [Field K] [NumberField K]
    (Sfin : Finset (FinitePlace K)) {bK : K} (hbK : bK ≠ 0)
    (hS : ∀ w : FinitePlace K, w ∉ Sfin → w bK = 1) (k : ℤ) :
    prodS Sfin (bK ^ k) = 1 := by
  rw [prodS, ← NumberField.prod_abs_eq_one (zpow_ne_zero k hbK)]
  congr 1
  symm
  refine finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ ?_
  by_contra hwS
  exact hw (by change w.1 (bK ^ k) = 1; rw [map_zpow₀, ← show w bK = w.1 bK from rfl, hS w hwS,
    one_zpow])

/-- Factorization of `∏ i : ι, prodS Sfin (a i)` isolating `(i₀, v₀)`. -/
theorem prodS_omit_eq {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    [DecidableEq (InfinitePlace K)] (Sfin : Finset (FinitePlace K))
    (v₀ : InfinitePlace K) (i₀ : ι) (a : ι → K) :
    v₀ (a i₀) ^ v₀.mult *
      ((∏ i ∈ Finset.univ.erase i₀, v₀ (a i) ^ v₀.mult) *
        (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, ∏ i : ι, v (a i) ^ v.mult) *
        (∏ w ∈ Sfin, ∏ i : ι, w (a i))) =
      ∏ i : ι, prodS Sfin (a i) := by
  have h1 : v₀ (a i₀) ^ v₀.mult * ∏ i ∈ Finset.univ.erase i₀, v₀ (a i) ^ v₀.mult =
      ∏ i : ι, v₀ (a i) ^ v₀.mult :=
    Finset.mul_prod_erase Finset.univ (fun i : ι ↦ v₀ (a i) ^ v₀.mult) (Finset.mem_univ i₀)
  have h2 : (∏ i : ι, v₀ (a i) ^ v₀.mult) *
      ∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, ∏ i : ι, v (a i) ^ v.mult =
      ∏ v : InfinitePlace K, ∏ i : ι, v (a i) ^ v.mult :=
    Finset.mul_prod_erase Finset.univ (fun v : InfinitePlace K ↦ ∏ i : ι, v (a i) ^ v.mult)
      (Finset.mem_univ v₀)
  calc v₀ (a i₀) ^ v₀.mult *
        ((∏ i ∈ Finset.univ.erase i₀, v₀ (a i) ^ v₀.mult) *
          (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, ∏ i : ι, v (a i) ^ v.mult) *
          (∏ w ∈ Sfin, ∏ i : ι, w (a i)))
      = ((v₀ (a i₀) ^ v₀.mult * ∏ i ∈ Finset.univ.erase i₀, v₀ (a i) ^ v₀.mult) *
          (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀,
            ∏ i : ι, v (a i) ^ v.mult)) *
          (∏ w ∈ Sfin, ∏ i : ι, w (a i)) := by ring
    _ = (∏ v : InfinitePlace K, ∏ i : ι, v (a i) ^ v.mult) * ∏ w ∈ Sfin, ∏ i : ι, w (a i) := by
          rw [h1, h2]
    _ = (∏ i : ι, ∏ v : InfinitePlace K, v (a i) ^ v.mult) *
          ∏ i : ι, ∏ w ∈ Sfin, w (a i) := by
          rw [Finset.prod_comm, Finset.prod_comm (s := Sfin)]
    _ = ∏ i : ι, prodS Sfin (a i) := by rw [← Finset.prod_mul_distrib]; rfl

private lemma sum_pow_le_pow_succ {κ : ℝ} (hκ : 2 ≤ κ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), κ ^ k ≤ κ ^ (m + 1) := by
  induction m with
  | zero => simp; linarith
  | succ m ih =>
    calc ∑ k ∈ Finset.range (m + 1 + 1), κ ^ k
        = (∑ k ∈ Finset.range (m + 1), κ ^ k) + κ ^ (m + 1) := Finset.sum_range_succ _ (m + 1)
      _ ≤ κ ^ (m + 1) + κ ^ (m + 1) := by linarith
      _ = 2 * κ ^ (m + 1) := by ring
      _ ≤ κ * κ ^ (m + 1) := mul_le_mul_of_nonneg_right hκ (pow_nonneg (by linarith) _)
      _ = κ ^ (m + 1 + 1) := (pow_succ' κ (m + 1)).symm

private lemma nonarch_sum_le_fin {K ι : Type*} [Field K] [NumberField K]
    (w : FinitePlace K) (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.add_le _ _).trans (max_le (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma finitePlace_intCast_le_one {K : Type*} [Field K] [NumberField K]
    (w : FinitePlace K) (m : ℤ) : w (m : K) ≤ 1 := by
  rw [show (m : K) = ((m : 𝓞 K) : K) by simp, ← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K w.maximalIdeal (m : 𝓞 K)

private lemma finitePlace_sum_int_zpow_le_one {K ι : Type*} [Field K] [NumberField K]
    {bK : K} {w : FinitePlace K} (hwb : w bK = 1) (s : Finset ι) (c : ι → ℤ) (e : ι → ℤ) :
    w (∑ i ∈ s, (c i : K) * bK ^ (e i)) ≤ 1 :=
  nonarch_sum_le_fin w s _ zero_le_one fun i _ ↦ by
    change w.1 ((c i : K) * bK ^ (e i)) ≤ 1
    rw [map_mul, map_zpow₀, ← show w bK = w.1 bK from rfl, hwb, one_zpow, mul_one]
    exact finitePlace_intCast_le_one w (c i)

/-- Uniform upper bound `κ ≥ max 2 (2 * b)` on `bK` and `bK⁻¹` across all places in `S`. -/
theorem exists_kappa_bound {K : Type*} [Field K] [NumberField K]
    (Sfin : Finset (FinitePlace K)) (b : ℕ) (bK : K) :
    ∃ κ : ℝ, 2 ≤ κ ∧ 2 * (b : ℝ) ≤ κ ∧
      (∀ v : InfinitePlace K, v bK ≤ κ ∧ v bK⁻¹ ≤ κ) ∧
      (∀ w ∈ Sfin, w bK ≤ κ ∧ w bK⁻¹ ≤ κ) := by
  let B₀ : ℝ := max 2 (2 * (b : ℝ))
  let S₁ : ℝ := ∑ v : InfinitePlace K, (v bK + v bK⁻¹)
  let S₂ : ℝ := ∑ w ∈ Sfin, (w bK + w bK⁻¹)
  refine ⟨max B₀ (max S₁ S₂),
    (le_max_left 2 (2 * (b : ℝ))).trans (le_max_left B₀ (max S₁ S₂)),
    (le_max_right 2 (2 * (b : ℝ))).trans (le_max_left B₀ (max S₁ S₂)),
    fun v ↦ ?_, fun w hw ↦ ?_⟩
  · have hle : v bK + v bK⁻¹ ≤ S₁ :=
      Finset.single_le_sum (fun v' _ ↦ add_nonneg (apply_nonneg v' _) (apply_nonneg v' _))
        (Finset.mem_univ v)
    have hsum : v bK + v bK⁻¹ ≤ max B₀ (max S₁ S₂) :=
      hle.trans ((le_max_left S₁ S₂).trans (le_max_right B₀ (max S₁ S₂)))
    exact ⟨by linarith [apply_nonneg v bK⁻¹], by linarith [apply_nonneg v bK]⟩
  · have hle : w bK + w bK⁻¹ ≤ S₂ :=
      Finset.single_le_sum (fun w' _ ↦ add_nonneg (apply_nonneg w' _) (apply_nonneg w' _)) hw
    have hsum : w bK + w bK⁻¹ ≤ max B₀ (max S₁ S₂) :=
      hle.trans ((le_max_right S₁ S₂).trans (le_max_right B₀ (max S₁ S₂)))
    exact ⟨by linarith [apply_nonneg w bK⁻¹], by linarith [apply_nonneg w bK]⟩

/-- Monotonicity bridge from `x * log a ≤ y * log b` to `a ^ x ≤ b ^ y` for `1 < a, b`. -/
theorem rpow_le_rpow_of_log_le {a b x y : ℝ} (ha : 1 < a) (hb : 1 < b)
    (h : x * Real.log a ≤ y * Real.log b) : a ^ x ≤ b ^ y := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans ha), Real.rpow_def_of_pos (zero_lt_one.trans hb)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The partial-sum difference coordinate `a_{n,3} = ∑_{i=0}^s u_i β^{s-i} - ∑_{i=0}^r u_i β^{r-i}`
in Equation `(3)` of `arXiv:2405.05279`. -/
noncomputable def a3Elem {K : Type*} [Ring K] {b : ℕ} (u : ℕ → Fin b) (bK : K)
    (r s : ℕ) : K :=
  (∑ i ∈ Finset.range (s + 1), ((u i : ℕ) : K) * bK ^ (s - i)) -
    ∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : K) * bK ^ (r - i)

/-- Definitional unfolding of `a3Elem`. -/
theorem a3Elem_def {K : Type*} [Ring K] {b : ℕ} (u : ℕ → Fin b) (bK : K) (r s : ℕ) :
    a3Elem u bK r s =
      (∑ i ∈ Finset.range (s + 1), ((u i : ℕ) : K) * bK ^ (s - i)) -
        ∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : K) * bK ^ (r - i) :=
  rfl

/-- The mismatch-interval block coordinate `a_{n,3+j} = ∑_{i ∈ Jset} (u_{i+s} - u_{i+r}) β^{-i}`
in Equation `(3)` of `arXiv:2405.05279`. -/
noncomputable def ajElem {K : Type*} [Field K] {b : ℕ} (u : ℕ → Fin b) (bK : K)
    (r s : ℕ) (Jset : Finset ℕ) : K :=
  ∑ i ∈ Jset, ((((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) : K) * bK ^ (-(i : ℤ))

/-- Definitional unfolding of `ajElem`. -/
theorem ajElem_def {K : Type*} [Field K] {b : ℕ} (u : ℕ → Fin b) (bK : K)
    (r s : ℕ) (Jset : Finset ℕ) :
    ajElem u bK r s Jset =
      ∑ i ∈ Jset, ((((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) : K) * bK ^ (-(i : ℤ)) :=
  rfl

/-- `S`-integrality of `a3Elem` at every finite place where `w bK = 1`. -/
theorem a3Elem_sInt {K : Type*} [Field K] [NumberField K] {b : ℕ} (u : ℕ → Fin b)
    {bK : K} {w : FinitePlace K} (hwb : w bK = 1) (r s : ℕ) :
    w (a3Elem u bK r s) ≤ 1 := by
  rw [a3Elem, sub_eq_add_neg]
  refine (w.add_le _ _).trans (max_le ?_ ?_)
  · simpa only [Int.cast_natCast, zpow_natCast] using
      finitePlace_sum_int_zpow_le_one hwb (Finset.range (s + 1)) (fun i ↦ ((u i : ℕ) : ℤ))
        (fun i ↦ ((s - i : ℕ) : ℤ))
  · rw [show w (-∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : K) * bK ^ (r - i)) =
        w (∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : K) * bK ^ (r - i)) from w.1.map_neg _]
    simpa only [Int.cast_natCast, zpow_natCast] using
      finitePlace_sum_int_zpow_le_one hwb (Finset.range (r + 1)) (fun i ↦ ((u i : ℕ) : ℤ))
        (fun i ↦ ((r - i : ℕ) : ℤ))

/-- `S`-integrality of `ajElem` at every finite place where `w bK = 1`. -/
theorem ajElem_sInt {K : Type*} [Field K] [NumberField K] {b : ℕ} (u : ℕ → Fin b)
    {bK : K} {w : FinitePlace K} (hwb : w bK = 1) (r s : ℕ) (Jset : Finset ℕ) :
    w (ajElem u bK r s Jset) ≤ 1 := by
  simpa only [ajElem, Int.cast_sub, Int.cast_natCast] using
    finitePlace_sum_int_zpow_le_one hwb Jset
      (fun i ↦ ((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) (fun i ↦ -(i : ℤ))

/-- Infinite-place upper bound `v (a3Elem u bK r s) ≤ κ ^ (s + 2)`. -/
theorem infinitePlace_a3Elem_le {K : Type*} [Field K] {b : ℕ}
    (u : ℕ → Fin b) {bK : K} {κ : ℝ} (hκ2 : 2 ≤ κ) (hκb : 2 * (b : ℝ) ≤ κ)
    {v : InfinitePlace K} (hv : v bK ≤ κ) {r s : ℕ} (hrs : r ≤ s) :
    v (a3Elem u bK r s) ≤ κ ^ (s + 2) := by
  have hκ0 : 0 ≤ κ := by linarith
  have hsum_le (m : ℕ) (hm : m ≤ s) :
      v (∑ i ∈ Finset.range (m + 1), ((u i : ℕ) : K) * bK ^ (m - i)) ≤
        (b : ℝ) * κ ^ (s + 1) := by
    refine (v.val.sum_le _ _).trans ?_
    have h1 : ∑ i ∈ Finset.range (m + 1), v (((u i : ℕ) : K) * bK ^ (m - i)) ≤
        ∑ i ∈ Finset.range (m + 1), (b : ℝ) * κ ^ (m - i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [map_mul, map_pow, ← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast (u i).isLt.le)
        (pow_le_pow_left₀ (apply_nonneg v bK) hv _) (pow_nonneg (apply_nonneg v bK) _)
        (Nat.cast_nonneg b)
    have h2 : ∑ i ∈ Finset.range (m + 1), κ ^ (m - i) = ∑ k ∈ Finset.range (m + 1), κ ^ k := by
      refine Finset.sum_bij (fun i _ ↦ m - i)
        (fun i hi ↦ Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          have := Finset.mem_range.1 hi₁; have := Finset.mem_range.1 hi₂; omega)
        (fun k hk ↦ ⟨m - k, Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega),
          by have := Finset.mem_range.1 hk; omega⟩)
        (fun _ _ ↦ rfl)
    calc _ ≤ (b : ℝ) * ∑ i ∈ Finset.range (m + 1), κ ^ (m - i) := by
            rw [Finset.mul_sum]; exact h1
      _ = (b : ℝ) * ∑ k ∈ Finset.range (m + 1), κ ^ k := by rw [h2]
      _ ≤ (b : ℝ) * κ ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (sum_pow_le_pow_succ hκ2 m) (by positivity)
      _ ≤ (b : ℝ) * κ ^ (s + 1) := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
  have htri : v (a3Elem u bK r s) ≤
      v (∑ i ∈ Finset.range (s + 1), ((u i : ℕ) : K) * bK ^ (s - i)) +
        v (∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : K) * bK ^ (r - i)) := by
    rw [a3Elem, sub_eq_add_neg]
    exact (v.val.add_le _ _).trans_eq (by rw [v.val.map_neg]; rfl)
  calc v (a3Elem u bK r s)
      ≤ (b : ℝ) * κ ^ (s + 1) + (b : ℝ) * κ ^ (s + 1) :=
        htri.trans (add_le_add (hsum_le s le_rfl) (hsum_le r hrs))
    _ = (2 * (b : ℝ)) * κ ^ (s + 1) := by ring
    _ ≤ κ * κ ^ (s + 1) := mul_le_mul_of_nonneg_right hκb (pow_nonneg hκ0 _)
    _ = κ ^ (s + 2) := by rw [← pow_succ']

/-- Finite-place upper bound `w (a3Elem u bK r s) ≤ κ ^ (s + 2)`. -/
theorem finitePlace_a3Elem_le {K : Type*} [Field K] [NumberField K] {b : ℕ}
    (u : ℕ → Fin b) {bK : K} {κ : ℝ} (hκ2 : 2 ≤ κ) {w : FinitePlace K} (hw : w bK ≤ κ)
    {r s : ℕ} (hrs : r ≤ s) : w (a3Elem u bK r s) ≤ κ ^ (s + 2) := by
  have hκ1 : 1 ≤ κ := by linarith
  have hsum_le (m : ℕ) (hm : m ≤ s) :
      w (∑ i ∈ Finset.range (m + 1), ((u i : ℕ) : K) * bK ^ (m - i)) ≤ κ ^ (s + 2) :=
    nonarch_sum_le_fin w _ _ (pow_nonneg (by linarith) _) fun i _ ↦ by
      rw [map_mul, map_pow]
      have h1 : w ((u i : ℕ) : K) ≤ 1 := by
        simpa only [Int.cast_natCast] using finitePlace_intCast_le_one w (u i : ℕ)
      have h2 : w bK ^ (m - i) ≤ κ ^ (s + 2) :=
        (pow_le_pow_left₀ (apply_nonneg w bK) hw _).trans
          (pow_le_pow_right₀ hκ1 (by omega))
      exact (mul_le_mul h1 h2 (pow_nonneg (apply_nonneg w bK) _) zero_le_one).trans_eq (one_mul _)
  rw [a3Elem, sub_eq_add_neg]
  exact (w.add_le _ _).trans (max_le (hsum_le s le_rfl)
    (by rw [show w (-∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : K) * bK ^ (r - i)) =
          w (∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : K) * bK ^ (r - i)) from w.1.map_neg _];
        exact hsum_le r hrs))

/-- Shifted infinite-place upper bound `v (bK ^ p * ajElem u bK r s Jset) ≤ κ ^ (m + 2)`. -/
theorem infinitePlace_ajElem_shift_le {K : Type*} [Field K] [NumberField K] {b : ℕ}
    (u : ℕ → Fin b) {bK : K} (hbK : bK ≠ 0) {κ : ℝ} (hκ2 : 2 ≤ κ) (hκb : 2 * (b : ℝ) ≤ κ)
    {v : InfinitePlace K} (hv : v bK⁻¹ ≤ κ) (r s p m : ℕ) (Jset : Finset ℕ)
    (hlo : ∀ i ∈ Jset, p ≤ i) (hhi : ∀ i ∈ Jset, i - p ≤ m) :
    v (bK ^ (p : ℤ) * ajElem u bK r s Jset) ≤ κ ^ (m + 2) := by
  have hrew : bK ^ (p : ℤ) * ajElem u bK r s Jset =
      ∑ i ∈ Jset, ((((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) : K) * bK⁻¹ ^ (i - p) := by
    rw [ajElem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hp : p ≤ i := hlo i hi
    have hz : bK ^ (p : ℤ) * bK ^ (-(i : ℤ)) = bK⁻¹ ^ (i - p) := by
      rw [← zpow_add₀ hbK, show (p : ℤ) + -(i : ℤ) = -((i - p : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, inv_pow]
    calc bK ^ (p : ℤ) *
          (((((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) : K) * bK ^ (-(i : ℤ)))
        = ((((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) : K) *
            (bK ^ (p : ℤ) * bK ^ (-(i : ℤ))) := by ring
      _ = _ := by rw [hz]
  rw [hrew]
  refine (v.val.sum_le _ _).trans ?_
  have h1 : ∑ i ∈ Jset,
        v (((((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) : K) * bK⁻¹ ^ (i - p)) ≤
      ∑ i ∈ Jset, (b : ℝ) * κ ^ (i - p) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_mul, map_pow, ← v.norm_embedding_eq]
    have hdiff : ‖v.embedding ((((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) : K)‖ ≤
        (b : ℝ) := by
      simpa only [Int.cast_sub, Int.cast_natCast, map_sub, map_natCast] using
        norm_fin_natCast_sub_le (u (i + s)) (u (i + r))
    exact mul_le_mul hdiff (pow_le_pow_left₀ (apply_nonneg v bK⁻¹) hv _)
      (pow_nonneg (apply_nonneg v bK⁻¹) _) (Nat.cast_nonneg b)
  have h2 : ∑ i ∈ Jset, κ ^ (i - p) ≤ ∑ k ∈ Finset.range (m + 1), κ ^ k := by
    have himg : ∑ i ∈ Jset, κ ^ (i - p) = ∑ k ∈ Jset.image (· - p), κ ^ k := by
      symm
      refine Finset.sum_image fun i₁ hi₁ i₂ hi₂ heq ↦ ?_
      have := hlo i₁ hi₁; have := hlo i₂ hi₂; omega
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hhi i hi)))
      (fun _ _ _ ↦ pow_nonneg (by linarith) _)
  calc _ ≤ (b : ℝ) * ∑ i ∈ Jset, κ ^ (i - p) := by rw [Finset.mul_sum]; exact h1
    _ ≤ (b : ℝ) * ∑ k ∈ Finset.range (m + 1), κ ^ k :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg b)
    _ ≤ (b : ℝ) * κ ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (sum_pow_le_pow_succ hκ2 m) (Nat.cast_nonneg b)
    _ ≤ κ * κ ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) b])
          (pow_nonneg (by linarith) _)
    _ = κ ^ (m + 2) := by rw [← pow_succ']

/-- Shifted finite-place upper bound `w (bK ^ p * ajElem u bK r s Jset) ≤ κ ^ (m + 2)`. -/
theorem finitePlace_ajElem_shift_le {K : Type*} [Field K] [NumberField K] {b : ℕ}
    (u : ℕ → Fin b) {bK : K} (hbK : bK ≠ 0) {κ : ℝ} (hκ2 : 2 ≤ κ)
    {w : FinitePlace K} (hw : w bK⁻¹ ≤ κ) (r s p m : ℕ) (Jset : Finset ℕ)
    (hlo : ∀ i ∈ Jset, p ≤ i) (hhi : ∀ i ∈ Jset, i - p ≤ m) :
    w (bK ^ (p : ℤ) * ajElem u bK r s Jset) ≤ κ ^ (m + 2) := by
  have hrew : bK ^ (p : ℤ) * ajElem u bK r s Jset =
      ∑ i ∈ Jset, ((((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) : K) * bK⁻¹ ^ (i - p) := by
    rw [ajElem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hp : p ≤ i := hlo i hi
    have hz : bK ^ (p : ℤ) * bK ^ (-(i : ℤ)) = bK⁻¹ ^ (i - p) := by
      rw [← zpow_add₀ hbK, show (p : ℤ) + -(i : ℤ) = -((i - p : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, inv_pow]
    calc bK ^ (p : ℤ) *
          (((((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) : K) * bK ^ (-(i : ℤ)))
        = ((((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) : K) *
            (bK ^ (p : ℤ) * bK ^ (-(i : ℤ))) := by ring
      _ = _ := by rw [hz]
  rw [hrew]
  refine nonarch_sum_le_fin w Jset _ (pow_nonneg (by linarith) _) fun i hi ↦ ?_
  rw [map_mul, map_pow]
  have h1 : w ((((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)) : K) ≤ 1 := by
    simpa only [Int.cast_sub, Int.cast_natCast] using
      finitePlace_intCast_le_one w (((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ))
  have h2 : w bK⁻¹ ^ (i - p) ≤ κ ^ (m + 2) :=
    (pow_le_pow_left₀ (apply_nonneg w bK⁻¹) hw _).trans
      (pow_le_pow_right₀ (by linarith) (by have := hhi i hi; omega))
  exact (mul_le_mul h1 h2 (pow_nonneg (apply_nonneg w bK⁻¹) _) zero_le_one).trans_eq (one_mul _)

/-- Global `prodS` bound from a uniform local bound `B` across infinite places and `Sfin`. -/
theorem prodS_le_of_local_le {K : Type*} [Field K] [NumberField K]
    (Sfin : Finset (FinitePlace K)) {x : K} {B : ℝ} (hB : 0 ≤ B)
    (hinf : ∀ v : InfinitePlace K, v x ≤ B) (hfin : ∀ w ∈ Sfin, w x ≤ B) :
    prodS Sfin x ≤ B ^ (Module.finrank ℚ K + Sfin.card) := by
  rw [prodS, pow_add, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_const]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg v x) _)
      fun v _ ↦ pow_le_pow_left₀ (apply_nonneg v x) (hinf v) _)
    (Finset.prod_le_prod₀ (fun w _ ↦ apply_nonneg w x) hfin)
    (Finset.prod_nonneg fun w _ ↦ apply_nonneg w x)
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg hB _)

/-- Global projective `Height.mulHeight` bound for an `Sfin`-integer tuple from uniform local
bounds `B`. -/
theorem mulHeight_le_of_local_le {K ι : Type*} [Field K] [NumberField K] [Finite ι]
    (Sfin : Finset (FinitePlace K)) {a : ι → K} (ha : a ≠ 0)
    (hS : ∀ w : FinitePlace K, w ∉ Sfin → ∀ i : ι, w (a i) ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hinf : ∀ (v : InfinitePlace K) (i : ι), v (a i) ≤ B)
    (hfin : ∀ w ∈ Sfin, ∀ i : ι, w (a i) ≤ B) :
    Height.mulHeight a ≤ B ^ (Module.finrank ℚ K + Sfin.card) := by
  cases nonempty_fintype ι
  obtain ⟨j₀, _⟩ := Function.ne_iff.mp ha
  have : Nonempty ι := ⟨j₀⟩
  refine (mulHeight_le_prod_of_sInteger Sfin ha hS).trans ?_
  rw [pow_add, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_const]
  exact mul_le_mul
    (Finset.prod_le_prod₀
      (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg v (a i)) _)
      fun v _ ↦ pow_le_pow_left₀ (Real.iSup_nonneg fun i ↦ apply_nonneg v (a i))
        (ciSup_le fun i ↦ hinf v i) _)
    (Finset.prod_le_prod₀ (fun w _ ↦ Real.iSup_nonneg fun i ↦ apply_nonneg w (a i))
      fun w hw ↦ ciSup_le fun i ↦ hfin w hw i)
    (Finset.prod_nonneg fun w _ ↦ Real.iSup_nonneg fun i ↦ apply_nonneg w (a i))
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg hB _)

/-- Equation `(6)` bound on `prodS Sfin (a3Elem u bK r s)`. -/
theorem prodS_a3Elem_le {K : Type*} [Field K] [NumberField K] {b : ℕ}
    (u : ℕ → Fin b) (Sfin : Finset (FinitePlace K)) {bK : K} {κ : ℝ}
    (hκ2 : 2 ≤ κ) (hκb : 2 * (b : ℝ) ≤ κ)
    (hinf : ∀ v : InfinitePlace K, v bK ≤ κ) (hfin : ∀ w ∈ Sfin, w bK ≤ κ)
    {r s : ℕ} (hrs : r ≤ s) :
    prodS Sfin (a3Elem u bK r s) ≤ κ ^ ((Module.finrank ℚ K + Sfin.card) * (s + 2)) := by
  rw [mul_comm, pow_mul]
  exact prodS_le_of_local_le Sfin (pow_nonneg (by linarith) _)
    (fun v ↦ infinitePlace_a3Elem_le u hκ2 hκb (hinf v) hrs)
    (fun w hw ↦ finitePlace_a3Elem_le u hκ2 (hfin w hw) hrs)

/-- Equation `(7)` factor bound on `prodS Sfin (ajElem u bK r s Jset)` for a discrete interval
`Jset` (using product-formula invariance under `bK ^ min'(Jset)`). -/
theorem prodS_ajElem_le {K : Type*} [Field K] [NumberField K] {b : ℕ}
    (u : ℕ → Fin b) (Sfin : Finset (FinitePlace K)) {bK : K} (hbK : bK ≠ 0)
    (hSb : ∀ w : FinitePlace K, w ∉ Sfin → w bK = 1) {κ : ℝ}
    (hκ2 : 2 ≤ κ) (hκb : 2 * (b : ℝ) ≤ κ)
    (hinf : ∀ v : InfinitePlace K, v bK⁻¹ ≤ κ) (hfin : ∀ w ∈ Sfin, w bK⁻¹ ≤ κ)
    (r s : ℕ) {Jset : Finset ℕ} (hInt : IsNatInterval Jset) :
    prodS Sfin (ajElem u bK r s Jset) ≤
      κ ^ ((Module.finrank ℚ K + Sfin.card) * (Jset.card + 1)) := by
  let p : ℕ := Jset.min' hInt.nonempty
  have hcard : Jset.card = Jset.max' hInt.nonempty - p + 1 := hInt.card_eq_max_sub_min_add_one
  have h1 : prodS Sfin (ajElem u bK r s Jset) =
      prodS Sfin (bK ^ (p : ℤ) * ajElem u bK r s Jset) := by
    rw [prodS_mul, prodS_zpow_eq_one Sfin hbK hSb p, one_mul]
  rw [h1, show Jset.card + 1 = (Jset.card - 1) + 2 by have := hInt.nonempty.card_pos; omega,
    mul_comm (Module.finrank ℚ K + Sfin.card), pow_mul]
  exact prodS_le_of_local_le Sfin (pow_nonneg (by linarith) _)
    (fun v ↦ infinitePlace_ajElem_shift_le u hbK hκ2 hκb (hinf v) r s p (Jset.card - 1) Jset
      (fun i hi ↦ Jset.min'_le i hi)
      (fun i hi ↦ by have := Jset.le_max' i hi; omega))
    (fun w hw ↦ finitePlace_ajElem_shift_le u hbK hκ2 (hfin w hw) r s p (Jset.card - 1) Jset
      (fun i hi ↦ Jset.min'_le i hi)
      (fun i hi ↦ by have := Jset.le_max' i hi; omega))

/-- Lower bound `δ * c₂ * s ≤ (I δ).max'` from the uniform expanding-gaps lower bound `c₂ * s`. -/
theorem max'_ge_mul_c2 {I : ℕ → Finset ℕ} (hInt : ∀ j : ℕ, IsNatInterval (I j))
    (hLt : ∀ j : ℕ, NatIntervalLt (I j) (I (j + 1))) {c₂ : ℝ} {s : ℕ}
    (hdist : ∀ j : ℕ, ∀ h₁ h₂, c₂ * (s : ℝ) ≤ (natSetDist (I j) (I (j + 1)) h₁ h₂ : ℝ))
    (δ : ℕ) : (δ : ℝ) * c₂ * (s : ℝ) ≤ ((I δ).max' (hInt δ).nonempty : ℝ) := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    have hd := hdist δ (hInt δ).nonempty (hInt (δ + 1)).nonempty
    rw [natSetDist_eq_min_sub_max (hLt δ)] at hd
    have hlt := (natIntervalLt_iff_max_lt_min (hInt δ).nonempty
      (hInt (δ + 1)).nonempty).mp (hLt δ)
    have hmin_le : (I (δ + 1)).min' (hInt (δ + 1)).nonempty ≤
        (I (δ + 1)).max' (hInt (δ + 1)).nonempty :=
      (I (δ + 1)).min'_le _ ((I (δ + 1)).max'_mem (hInt (δ + 1)).nonempty)
    have hcast : (((I (δ + 1)).min' (hInt (δ + 1)).nonempty -
        (I δ).max' (hInt δ).nonempty : ℕ) : ℝ) =
        ((I (δ + 1)).min' (hInt (δ + 1)).nonempty : ℝ) -
          ((I δ).max' (hInt δ).nonempty : ℝ) :=
      Nat.cast_sub hlt.le
    rw [hcast] at hd
    have hleR : ((I (δ + 1)).min' (hInt (δ + 1)).nonempty : ℝ) ≤
        ((I (δ + 1)).max' (hInt (δ + 1)).nonempty : ℝ) := by exact_mod_cast hmin_le
    push_cast
    linarith

/-- Equation `(5)` geometric bound on `|L(a_n)|` at the canonical complex embedding. -/
theorem wordValue_echo_approx {b : ℕ} {u : ℕ → Fin b} {β : ℂ} (hβ : 1 < ‖β‖)
    {K : IntermediateField ℚ ℂ} (bK : K) (hbK : (bK : ℂ) = β)
    {r s : ℕ} {I : ℕ → Finset ℕ} (h0 : I 0 = {0}) (hInt : ∀ j : ℕ, IsNatInterval (I j))
    (hLt : ∀ j : ℕ, NatIntervalLt (I j) (I (j + 1)))
    (hcov : ∀ i : ℕ, u (i + s) ≠ u (i + r) → ∃ j : ℕ, 1 ≤ j ∧ i ∈ I j)
    (δ : ℕ) :
    ‖wordValue u β * β ^ s - wordValue u β * β ^ r - ((a3Elem u bK r s : K) : ℂ) -
        ∑ j ∈ Finset.Icc 1 δ, ((ajElem u bK r s (I j) : K) : ℂ)‖ ≤
      (b : ℝ) / (‖β‖ - 1) * ‖β‖ ^ (-((I δ).max' (hInt δ).nonempty : ℤ)) := by
  set t : ℕ := (I δ).max' (hInt δ).nonempty
  have ha3_coe : ((a3Elem u bK r s : K) : ℂ) =
      (∑ i ∈ Finset.range (s + 1), ((u i : ℕ) : ℂ) * β ^ (s - i)) -
        ∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : ℂ) * β ^ (r - i) := by
    change algebraMap K ℂ (a3Elem u bK r s) = _
    simp [a3Elem, hbK]
  have haj_coe (Jset : Finset ℕ) : ((ajElem u bK r s Jset : K) : ℂ) =
      ∑ i ∈ Jset, (((u (i + s) : ℕ) : ℂ) - ((u (i + r) : ℕ) : ℂ)) * (β ^ i)⁻¹ := by
    change algebraMap K ℂ (ajElem u bK r s Jset) = _
    simp [ajElem, hbK, zpow_neg, zpow_natCast]
  have hsum_eq : ∑ j ∈ Finset.Icc 1 δ, ((ajElem u bK r s (I j) : K) : ℂ) =
      ∑ k ∈ Finset.Icc 1 t, (((u (k + s) : ℕ) : ℂ) - ((u (k + r) : ℕ) : ℂ)) * (β ^ k)⁻¹ := by
    simp_rw [haj_coe]
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 δ : Set ℕ) I := fun j₁ _ j₂ _ hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (NatIntervalLt.of_chain_lt (fun j ↦ (hInt j).nonempty) hLt hlt).disjoint
      · exact (NatIntervalLt.of_chain_lt (fun j ↦ (hInt j).nonempty) hLt hgt).disjoint.symm
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
    · obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
      rw [Finset.mem_Icc] at hj ⊢
      have h0j := NatIntervalLt.of_chain_lt (fun m ↦ (hInt m).nonempty) hLt
        (by omega : 0 < j) 0 (by rw [h0]; exact Finset.mem_singleton_self 0) k hkj
      have hle : k ≤ t := by
        rcases eq_or_lt_of_le hj.2 with hjeq | hjδ
        · rw [hjeq] at hkj; exact (I δ).le_max' k hkj
        · exact (NatIntervalLt.of_chain_lt (fun m ↦ (hInt m).nonempty) hLt hjδ
            k hkj _ ((I δ).max'_mem (hInt δ).nonempty)).le
      exact ⟨by omega, hle⟩
    · by_cases hu : u (k + s) = u (k + r)
      · simp [hu]
      · exfalso
        obtain ⟨j, hj1, hkj⟩ := hcov k hu
        have hjδ : j ≤ δ := by
          by_contra hgt; push Not at hgt
          have hlt := NatIntervalLt.of_chain_lt (fun m ↦ (hInt m).nonempty) hLt hgt
            _ ((I δ).max'_mem (hInt δ).nonempty) k hkj
          have hkt := (Finset.mem_Icc.mp hk).2
          omega
        exact hnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjδ⟩, hkj⟩)
  rw [ha3_coe, hsum_eq, wordValue_tail_split u hβ r s t]
  exact norm_wordValue_tail_le u hβ r s t

/-- Complex norm bound on `ajElem` decaying as `(‖β‖⁻¹) ^ Jset.min'`. -/
theorem norm_ajElem_le {b : ℕ} (u : ℕ → Fin b) {β : ℂ} (hβ : 1 < ‖β‖)
    {K : IntermediateField ℚ ℂ} (bK : K) (hbK : (bK : ℂ) = β) (r s : ℕ)
    {Jset : Finset ℕ} (hne : Jset.Nonempty) :
    ‖((ajElem u bK r s Jset : K) : ℂ)‖ ≤ (b : ℝ) / (1 - ‖β‖⁻¹) * (‖β‖⁻¹) ^ (Jset.min' hne) := by
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ
  have hinv_nn : 0 ≤ ‖β‖⁻¹ := inv_nonneg.mpr hβ_pos.le
  have hinv_lt : ‖β‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have h1sub_pos : 0 < 1 - ‖β‖⁻¹ := sub_pos.mpr hinv_lt
  have hcoe : ((ajElem u bK r s Jset : K) : ℂ) =
      ∑ i ∈ Jset, (((u (i + s) : ℕ) : ℂ) - ((u (i + r) : ℕ) : ℂ)) * (β ^ i)⁻¹ := by
    change algebraMap K ℂ (ajElem u bK r s Jset) = _
    simp [ajElem, hbK, zpow_neg, zpow_natCast]
  rw [hcoe]
  let p : ℕ := Jset.min' hne
  let q : ℕ := Jset.max' hne
  have h1 : ‖∑ i ∈ Jset, (((u (i + s) : ℕ) : ℂ) - ((u (i + r) : ℕ) : ℂ)) * (β ^ i)⁻¹‖ ≤
      ∑ i ∈ Jset, (b : ℝ) * (‖β‖⁻¹) ^ i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_inv, norm_pow, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (norm_fin_natCast_sub_le _ _) (by positivity)
  have h2 : ∑ i ∈ Jset, (‖β‖⁻¹) ^ i ≤
      (‖β‖⁻¹) ^ p * ∑ k ∈ Finset.range (q - p + 1), (‖β‖⁻¹) ^ k := by
    rw [Finset.mul_sum]
    have himg : ∑ i ∈ Jset, (‖β‖⁻¹) ^ i =
        ∑ k ∈ Jset.image (· - p), (‖β‖⁻¹) ^ p * (‖β‖⁻¹) ^ k := by
      rw [Finset.sum_image fun i₁ hi₁ i₂ hi₂ h ↦ by
        have := Jset.min'_le i₁ hi₁; have := Jset.min'_le i₂ hi₂; omega]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hp : p ≤ i := Jset.min'_le i hi
      rw [← pow_add, show p + (i - p) = i by omega]
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr
          (by have := Jset.le_max' i hi; have := Jset.min'_le i hi; omega))
      (fun _ _ _ ↦ by positivity)
  have hgeom : ∑ k ∈ Finset.range (q - p + 1), (‖β‖⁻¹) ^ k ≤ (1 - ‖β‖⁻¹)⁻¹ := by
    rw [inv_eq_one_div (1 - ‖β‖⁻¹), le_div_iff₀ h1sub_pos, geom_sum_mul_neg]
    linarith [pow_nonneg hinv_nn (q - p + 1)]
  calc _ ≤ (b : ℝ) * ∑ i ∈ Jset, (‖β‖⁻¹) ^ i := by rw [Finset.mul_sum]; exact h1
    _ ≤ (b : ℝ) * ((‖β‖⁻¹) ^ p * (1 - ‖β‖⁻¹)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left hgeom (pow_nonneg hinv_nn p))) (Nat.cast_nonneg b)
    _ = (b : ℝ) / (1 - ‖β‖⁻¹) * (‖β‖⁻¹) ^ p := by ring

/-- Every proper `K`-subspace `W` of `ι → K` is annihilated by a nonzero coefficient tuple. -/
theorem exists_ne_zero_dual_of_ne_top {K ι : Type*} [Field K] [Fintype ι]
    {W : Submodule K (ι → K)} (hW : W ≠ ⊤) :
    ∃ φ : ι → K, φ ≠ 0 ∧ ∀ y ∈ W, ∑ i : ι, φ i * y i = 0 := by
  classical
  have ⟨v, hv⟩ : ∃ v : ι → K, v ∉ W := by
    by_contra hall; push Not at hall; exact hW (eq_top_iff.mpr fun v _ ↦ hall v)
  obtain ⟨ψ, hψ⟩ :=
    Projective.exists_dual_ne_zero K ((Submodule.Quotient.mk_eq_zero W).not.mpr hv)
  let f : Module.Dual K (ι → K) := ψ.comp W.mkQ
  have hdecomp (u : ι → K) : u = ∑ i : ι, u i • Pi.single i (1 : K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun i ↦ f (Pi.single i 1), fun h0 ↦ hψ ?_, fun y hy ↦ ?_⟩
  · change f v = 0; rw [hdecomp v, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, congrFun h0 i, Pi.zero_apply, smul_zero]
  · have hfy : f y = 0 := by
      change ψ (W.mkQ y) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hy, map_zero]
    rw [← hfy]; conv_rhs => rw [hdecomp y]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Finite-cover pigeonhole principle on an infinite set `A ⊆ ℕ`. -/
theorem exists_infinite_mem_of_finset_cover {α : Type*} {A : Set ℕ} (hA : A.Infinite)
    (T : Finset α) (P : α → ℕ → Prop) (hcov : ∀ n ∈ A, ∃ t ∈ T, P t n) :
    ∃ t ∈ T, {n ∈ A | P t n}.Infinite := by
  by_contra hall; push Not at hall
  have hfin : (⋃ t ∈ T, {n ∈ A | P t n}).Finite :=
    (Finset.finite_toSet T).biUnion fun t ht ↦ hall t ht
  exact hA (hfin.subset fun n hn ↦ by
    obtain ⟨t, ht, hP⟩ := hcov n hn
    exact Set.mem_biUnion ht ⟨hn, hP⟩)

/-- A complex number whose norm is bounded below every `η > 0` at large indices of an infinite set
`A ⊆ ℕ` must be `0`. -/
theorem eq_zero_of_infinite_norm_lt {A : Set ℕ} (hA : A.Infinite) {z : ℂ}
    (h : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ∈ A, N ≤ n → ‖z‖ < η) : z = 0 := by
  by_contra hz
  obtain ⟨N, hN⟩ := h ‖z‖ (norm_pos_iff.mpr hz)
  have hlt_fin : {n ∈ A | n < N}.Finite :=
    (Finset.finite_toSet (Finset.range N)).subset fun n hn ↦ Finset.mem_range.mpr hn.2
  have hge_ne : {n ∈ A | N ≤ n}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hA (hlt_fin.subset fun n hn ↦ ⟨hn, by
      by_contra hge; push Not at hge
      exact Set.notMem_empty n (hemp ▸ ⟨hn, hge⟩)⟩)
  obtain ⟨n, hnA, hnN⟩ := hge_ne
  exact (hN n hnA hnN).false

/-- Quantitative convergence of `a3Elem u bK r s / β ^ s` to `wordValue u β` as `s, s - r → ∞`. -/
theorem norm_a3Elem_div_pow_sub_wordValue_le {b : ℕ} (u : ℕ → Fin b) {β : ℂ}
    (hβ : 1 < ‖β‖) {K : IntermediateField ℚ ℂ} (bK : K) (hbK : (bK : ℂ) = β)
    {r s : ℕ} (hrs : r ≤ s) :
    ‖((a3Elem u bK r s : K) : ℂ) / β ^ s - wordValue u β‖ ≤
      (b : ℝ) / (‖β‖ - 1) * (‖β‖⁻¹) ^ s + (b : ℝ) / (1 - ‖β‖⁻¹) * (‖β‖⁻¹) ^ (s - r) := by
  have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hβ; linarith
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ
  have hinv_nn : 0 ≤ ‖β‖⁻¹ := inv_nonneg.mpr hβ_pos.le
  have hinv_lt : ‖β‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have ha3_coe : ((a3Elem u bK r s : K) : ℂ) =
      (∑ i ∈ Finset.range (s + 1), ((u i : ℕ) : ℂ) * β ^ (s - i)) -
        ∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : ℂ) * β ^ (r - i) := by
    change algebraMap K ℂ (a3Elem u bK r s) = _
    simp [a3Elem, hbK]
  have h1 : (∑ i ∈ Finset.range (s + 1), ((u i : ℕ) : ℂ) * β ^ (s - i)) / β ^ s - wordValue u β =
      -(∑' i : ℕ, ((u (i + 1 + s) : ℕ) : ℂ) * (β ^ (i + 1))⁻¹) / β ^ s := by
    have hmul := wordValue_mul_pow_sub_sum u hβ s
    rw [← hmul]; field_simp [pow_ne_zero s hβ0]; ring
  have h2 : (∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : ℂ) * β ^ (r - i)) / β ^ s =
      (∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : ℂ) / β ^ i) * (β ^ (s - r))⁻¹ := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : β ^ s = β ^ (r - i) * β ^ i * β ^ (s - r) := by
      rw [← pow_add, ← pow_add, show r - i + i + (s - r) = s by omega]
    rw [hpow]; field_simp [pow_ne_zero _ hβ0]
  have hsplit : ((a3Elem u bK r s : K) : ℂ) / β ^ s - wordValue u β =
      ((∑ i ∈ Finset.range (s + 1), ((u i : ℕ) : ℂ) * β ^ (s - i)) / β ^ s - wordValue u β) -
        (∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : ℂ) * β ^ (r - i)) / β ^ s := by
    rw [ha3_coe, sub_div]; ring
  rw [hsplit, h1, h2]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_neg, norm_pow, div_eq_mul_inv, ← inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsumm := summable_wordValue_shift u hβ s
    have hgeom : Summable fun i : ℕ ↦ (b : ℝ) * ‖β‖⁻¹ * (‖β‖⁻¹) ^ i :=
      (summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left _
    have hle : ∀ i : ℕ, ‖((u (i + 1 + s) : ℕ) : ℂ) * (β ^ (i + 1))⁻¹‖ ≤
        (b : ℝ) * ‖β‖⁻¹ * (‖β‖⁻¹) ^ i := fun i ↦ by
      rw [norm_mul, Complex.norm_natCast, norm_inv, norm_pow, ← inv_pow, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (u _).isLt.le) (by positivity)
    refine ((norm_tsum_le_tsum_norm hsumm.norm).trans
      (hsumm.norm.tsum_le_tsum hle hgeom)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nn hinv_lt]
    have h1sub : 1 - ‖β‖⁻¹ ≠ 0 := by linarith
    field_simp [hβ_pos.ne', (sub_pos.mpr hβ).ne', h1sub]
  · rw [norm_mul, norm_inv, norm_pow, ← inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsum_le : ‖∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : ℂ) / β ^ i‖ ≤
        (b : ℝ) * ∑ i ∈ Finset.range (r + 1), (‖β‖⁻¹) ^ i := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_div, Complex.norm_natCast, norm_pow, div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (u i).isLt.le) (by positivity)
    have hgeom : ∑ i ∈ Finset.range (r + 1), (‖β‖⁻¹) ^ i ≤ (1 - ‖β‖⁻¹)⁻¹ := by
      rw [inv_eq_one_div (1 - ‖β‖⁻¹), le_div_iff₀ (sub_pos.mpr hinv_lt), geom_sum_mul_neg]
      linarith [pow_nonneg hinv_nn (r + 1)]
    exact (hsum_le.trans (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg b))).trans_eq
      (div_eq_mul_inv _ _).symm

end EchoingArithmetic

end Papers.arxiv_2405_05279
