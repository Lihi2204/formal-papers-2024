module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2410_20094.Communication
public import Papers.arxiv_2410_20094.LinearAlgebra
public import Papers.arxiv_2410_20094.Problems

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_20094.RandomProjections
import Papers.arxiv_2410_20094.SubspaceMatrices

/-!
# Subspace Intersection Small-Error Upper Bounds

Formalization of Section 5.8 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.subspacePreservesGood`: the four dimension-preservation conditions
  for random linear projections `(X, Y)` (`lem:S-T-XS-XT`).

## Main results

* `prob_subspacePreservesGood_ge`, `subspacePreservesGood_dims` (`lem:S-T-XS-XT`).
* `subspaceUpper_correct_when_well_behaved` (`claim:correct-when-XY-well-behaved`).
* `rcc_intersectTotal_small_error`, `rcc_intersectTotal_eq_case`
  (`thm:subspace-upper-bound-small-error`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix Cslib.Communication Cslib.Probability

/-! ### Auxiliary communication and linear-algebra helpers -/

section SubspaceUpperHelpers

private def bitsToNatU : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, bs => bitsToNatU (Fin.init bs) + if bs (Fin.last k) then 2 ^ k else 0

private theorem bitsToNatU_testBit : ∀ (k n : ℕ), n < 2 ^ k →
    bitsToNatU (fun i : Fin k ↦ n.testBit i.1) = n
  | 0, n, hn => by simp [bitsToNatU]; omega
  | k + 1, n, hn => by
    simp only [bitsToNatU, Fin.val_last]
    have hmod : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    have hbits : Fin.init (fun i : Fin (k + 1) ↦ n.testBit i.1) =
        (fun i : Fin k ↦ (n % 2 ^ k).testBit i.1) := by
      ext i
      simp only [Fin.init, Fin.val_castSucc]
      rw [Nat.testBit_mod_two_pow]
      simp [i.2]
    rw [hbits, bitsToNatU_testBit k (n % 2 ^ k) hmod]
    have hdiv : n / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hn
    have hcases : n / 2 ^ k = 0 ∨ n / 2 ^ k = 1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv)
    have htb : n.testBit k = decide (n / 2 ^ k = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [htb]
    have hdm := Nat.div_add_mod n (2 ^ k)
    rcases hcases with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [h0, mul_zero, zero_add] at hdm; exact hdm
    · simp only [h1, decide_true, ↓reduceIte]
      rw [h1, mul_one, add_comm] at hdm; exact hdm

private def aliceSendBitsU {X Y α Z : Type*} (f : X → α) (bits : α → ℕ → Bool) :
    (k : ℕ) → ((Fin k → Bool) → Protocol X Y Z) → Protocol X Y Z
  | 0, cont => cont Fin.elim0
  | k + 1, cont =>
      Protocol.alice (fun x ↦ bits (f x) k)
        (aliceSendBitsU f bits k fun bs ↦ cont (Fin.snoc bs false))
        (aliceSendBitsU f bits k fun bs ↦ cont (Fin.snoc bs true))

private theorem run_aliceSendBitsU {X Y α Z : Type*} (f : X → α) (bits : α → ℕ → Bool) :
    ∀ (k : ℕ) (cont : (Fin k → Bool) → Protocol X Y Z) (x : X) (y : Y),
      (aliceSendBitsU f bits k cont).run x y =
        (cont (fun i : Fin k ↦ bits (f x) i.1)).run x y
  | 0, cont, x, y => by
    simp only [aliceSendBitsU]; congr 2; ext i; exact Fin.elim0 i
  | k + 1, cont, x, y => by
    simp only [aliceSendBitsU, Protocol.run_alice]
    cases hb : bits (f x) k
    · simp only [run_aliceSendBitsU]
      have hfun : Fin.snoc (fun i : Fin k ↦ bits (f x) i.1) false =
          fun i : Fin (k + 1) ↦ bits (f x) i.1 := by
        ext i; refine Fin.lastCases (by simp [hb]) (fun _ ↦ by simp) i
      rw [hfun]; rfl
    · simp only [run_aliceSendBitsU]
      have hfun : Fin.snoc (fun i : Fin k ↦ bits (f x) i.1) true =
          fun i : Fin (k + 1) ↦ bits (f x) i.1 := by
        ext i; refine Fin.lastCases (by simp [hb]) (fun _ ↦ by simp) i
      rw [hfun]; rfl

private theorem depth_aliceSendBitsU_le {X Y α Z : Type*} (f : X → α) (bits : α → ℕ → Bool) :
    ∀ (k d : ℕ) (cont : (Fin k → Bool) → Protocol X Y Z),
      (∀ bs, (cont bs).depth ≤ d) → (aliceSendBitsU f bits k cont).depth ≤ k + d
  | 0, _, cont, hc => by simpa [aliceSendBitsU] using hc Fin.elim0
  | k + 1, d, cont, hc => by
    simp only [aliceSendBitsU, Protocol.depth]
    have h0 := depth_aliceSendBitsU_le f bits k d _ (fun bs ↦ hc (Fin.snoc bs false))
    have h1 := depth_aliceSendBitsU_le f bits k d _ (fun bs ↦ hc (Fin.snoc bs true))
    omega

private def bobSendBitsU {X Y α Z : Type*} (g : Y → α) (bits : α → ℕ → Bool) :
    (k : ℕ) → ((Fin k → Bool) → Protocol X Y Z) → Protocol X Y Z
  | 0, cont => cont Fin.elim0
  | k + 1, cont =>
      Protocol.bob (fun y ↦ bits (g y) k)
        (bobSendBitsU g bits k fun bs ↦ cont (Fin.snoc bs false))
        (bobSendBitsU g bits k fun bs ↦ cont (Fin.snoc bs true))

private theorem run_bobSendBitsU {X Y α Z : Type*} (g : Y → α) (bits : α → ℕ → Bool) :
    ∀ (k : ℕ) (cont : (Fin k → Bool) → Protocol X Y Z) (x : X) (y : Y),
      (bobSendBitsU g bits k cont).run x y =
        (cont (fun i : Fin k ↦ bits (g y) i.1)).run x y
  | 0, cont, x, y => by
    simp only [bobSendBitsU]; congr 2; ext i; exact Fin.elim0 i
  | k + 1, cont, x, y => by
    simp only [bobSendBitsU, Protocol.run_bob]
    cases hb : bits (g y) k
    · simp only [run_bobSendBitsU]
      have hfun : Fin.snoc (fun i : Fin k ↦ bits (g y) i.1) false =
          fun i : Fin (k + 1) ↦ bits (g y) i.1 := by
        ext i; refine Fin.lastCases (by simp [hb]) (fun _ ↦ by simp) i
      rw [hfun]; rfl
    · simp only [run_bobSendBitsU]
      have hfun : Fin.snoc (fun i : Fin k ↦ bits (g y) i.1) true =
          fun i : Fin (k + 1) ↦ bits (g y) i.1 := by
        ext i; refine Fin.lastCases (by simp [hb]) (fun _ ↦ by simp) i
      rw [hfun]; rfl

private theorem depth_bobSendBitsU_le {X Y α Z : Type*} (g : Y → α) (bits : α → ℕ → Bool) :
    ∀ (k d : ℕ) (cont : (Fin k → Bool) → Protocol X Y Z),
      (∀ bs, (cont bs).depth ≤ d) → (bobSendBitsU g bits k cont).depth ≤ k + d
  | 0, _, cont, hc => by simpa [bobSendBitsU] using hc Fin.elim0
  | k + 1, d, cont, hc => by
    simp only [bobSendBitsU, Protocol.depth]
    have h0 := depth_bobSendBitsU_le g bits k d _ (fun bs ↦ hc (Fin.snoc bs false))
    have h1 := depth_bobSendBitsU_le g bits k d _ (fun bs ↦ hc (Fin.snoc bs true))
    omega

/-- Alice sends `f x : α` using `Nat.clog 2 |α|` bits. -/
noncomputable def aliceSendVal {X Y α Z : Type*} [Fintype α] [Nonempty α]
    (f : X → α) (cont : α → Protocol X Y Z) : Protocol X Y Z :=
  let e := Fintype.equivFin α
  let k := Nat.clog 2 (Fintype.card α)
  let bits : α → ℕ → Bool := fun a i ↦ (e a).1.testBit i
  let decode (bs : Fin k → Bool) : α :=
    if h : bitsToNatU bs < Fintype.card α then e.symm ⟨bitsToNatU bs, h⟩ else Classical.arbitrary α
  aliceSendBitsU f bits k (fun bs ↦ cont (decode bs))

/-- Execution semantics of `aliceSendVal`. -/
theorem run_aliceSendVal {X Y α Z : Type*} [Fintype α] [Nonempty α]
    (f : X → α) (cont : α → Protocol X Y Z) (x : X) (y : Y) :
    (aliceSendVal f cont).run x y = (cont (f x)).run x y := by
  unfold aliceSendVal
  dsimp only
  rw [run_aliceSendBitsU]
  set e := Fintype.equivFin α
  set k := Nat.clog 2 (Fintype.card α)
  have hlt : (e (f x)).1 < 2 ^ k := lt_of_lt_of_le (e (f x)).2 (Nat.le_pow_clog one_lt_two _)
  have hdec := bitsToNatU_testBit k _ hlt
  simp only [hdec, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

/-- Depth bound for `aliceSendVal`. -/
theorem depth_aliceSendVal_le {X Y α Z : Type*} [Fintype α] [Nonempty α]
    (f : X → α) (cont : α → Protocol X Y Z) {d : ℕ} (hcont : ∀ a, (cont a).depth ≤ d) :
    (aliceSendVal f cont).depth ≤ Nat.clog 2 (Fintype.card α) + d :=
  depth_aliceSendBitsU_le _ _ _ _ _ (fun _ ↦ hcont _)

/-- Bob sends `g y : α` using `Nat.clog 2 |α|` bits. -/
noncomputable def bobSendVal {X Y α Z : Type*} [Fintype α] [Nonempty α]
    (g : Y → α) (cont : α → Protocol X Y Z) : Protocol X Y Z :=
  let e := Fintype.equivFin α
  let k := Nat.clog 2 (Fintype.card α)
  let bits : α → ℕ → Bool := fun a i ↦ (e a).1.testBit i
  let decode (bs : Fin k → Bool) : α :=
    if h : bitsToNatU bs < Fintype.card α then e.symm ⟨bitsToNatU bs, h⟩ else Classical.arbitrary α
  bobSendBitsU g bits k (fun bs ↦ cont (decode bs))

/-- Execution semantics of `bobSendVal`. -/
theorem run_bobSendVal {X Y α Z : Type*} [Fintype α] [Nonempty α]
    (g : Y → α) (cont : α → Protocol X Y Z) (x : X) (y : Y) :
    (bobSendVal g cont).run x y = (cont (g y)).run x y := by
  unfold bobSendVal
  dsimp only
  rw [run_bobSendBitsU]
  set e := Fintype.equivFin α
  set k := Nat.clog 2 (Fintype.card α)
  have hlt : (e (g y)).1 < 2 ^ k := lt_of_lt_of_le (e (g y)).2 (Nat.le_pow_clog one_lt_two _)
  have hdec := bitsToNatU_testBit k _ hlt
  simp only [hdec, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

/-- Depth bound for `bobSendVal`. -/
theorem depth_bobSendVal_le {X Y α Z : Type*} [Fintype α] [Nonempty α]
    (g : Y → α) (cont : α → Protocol X Y Z) {d : ℕ} (hcont : ∀ a, (cont a).depth ≤ d) :
    (bobSendVal g cont).depth ≤ Nat.clog 2 (Fintype.card α) + d :=
  depth_bobSendBitsU_le _ _ _ _ _ (fun _ ↦ hcont _)

/-- `Nat.clog 2 (q ^ k) ≤ k * Nat.clog 2 q` and `Nat.clog 2 q ≤ 2 * Real.logb 2 q` for `q ≥ 2`. -/
theorem clog_pow_le {q k : ℕ} :
    Nat.clog 2 (q ^ k) ≤ k * Nat.clog 2 q := by
  have hle : q ^ k ≤ 2 ^ (k * Nat.clog 2 q) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two q) k
  exact (Nat.clog_le_iff_le_pow one_lt_two).mpr hle

/-- `⌈log₂ q⌉₊ ≤ 2 log₂ q` for `q ≥ 2`. -/
theorem clog_two_le_two_mul_logb {q : ℕ} (hq : 2 ≤ q) :
    (Nat.clog 2 q : ℝ) ≤ 2 * Real.logb 2 (q : ℝ) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (q : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hqR
  have hlt : (Nat.clog 2 q : ℝ) < Real.logb 2 (q : ℝ) + 1 := by
    have hpos : 0 < Nat.clog 2 q := Nat.clog_pos one_lt_two (by omega)
    have hpow : 2 ^ (Nat.clog 2 q - 1) < q :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hpowR : (2 : ℝ) ^ (Nat.clog 2 q - 1) < (q : ℝ) := by exact_mod_cast hpow
    have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpowR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    have hsub : ((Nat.clog 2 q - 1 : ℕ) : ℝ) = (Nat.clog 2 q : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith
  linarith

/-- Any subspace `A ≤ B` of a finite-dimensional vector space can be extended to a subspace `C`
with `A ≤ C ≤ B` of any intermediate dimension `dim A ≤ d ≤ dim B`. -/
theorem exists_subspace_between {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {A B : Submodule F V} (hAB : A ≤ B) {d : ℕ}
    (hlo : finrank F A ≤ d) (hhi : d ≤ finrank F B) :
    ∃ C : Submodule F V, A ≤ C ∧ C ≤ B ∧ finrank F C = d := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlo
  induction k generalizing A with
  | zero => exact ⟨A, le_rfl, hAB, by omega⟩
  | succ k ih =>
    have hlt : finrank F A < finrank F B := by omega
    have hne : A ≠ B := fun h ↦ by subst h; omega
    have hex : ∃ v ∈ B, v ∉ A := by
      by_contra hall
      push Not at hall
      exact hne (le_antisymm hAB fun v hv ↦ hall v hv)
    obtain ⟨v, hvB, hvA⟩ := hex
    let A' : Submodule F V := A ⊔ Submodule.span F {v}
    have hAA' : A ≤ A' := le_sup_left
    have hA'B : A' ≤ B := sup_le hAB (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvB))
    have hinf : A ⊓ Submodule.span F {v} = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxA, hxS⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxS
      obtain ⟨c, rfl⟩ := hxS
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [this] at hvA
        exact hvA (A.smul_mem c⁻¹ hxA)
    have hv0 : v ≠ 0 := fun h ↦ hvA (h ▸ A.zero_mem)
    have hdimA' : finrank F A' = finrank F A + 1 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span F {v})
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hmod
      exact hmod
    obtain ⟨C, hA'C, hCB, hdimC⟩ := ih hA'B (by omega) (by omega)
    exact ⟨C, hAA'.trans hA'C, hCB, hdimC⟩

/-- Encoding a `k`-dimensional subspace of `Fin d → F` as a `k`-tuple of basis vectors. -/
@[expose] noncomputable def subspaceToBasis {F : Type*} [Field F] {d k : ℕ}
    (W : Submodule F (Fin d → F)) : Fin k → Fin d → F :=
  if h : finrank F W = k then fun i ↦ (Module.finBasisOfFinrankEq F W h i).1
  else fun _ ↦ 0

/-- Span of `subspaceToBasis` recovers `W`. -/
theorem span_subspaceToBasis {F : Type*} [Field F] {d k : ℕ}
    {W : Submodule F (Fin d → F)} (h : finrank F W = k) :
    Submodule.span F (Set.range (subspaceToBasis (k := k) W)) = W := by
  simp only [subspaceToBasis, dite_eq_left h]
  have h1 : Set.range (fun i : Fin k ↦ (Module.finBasisOfFinrankEq F W h i).1) =
      W.subtype '' Set.range (Module.finBasisOfFinrankEq F W h) := by
    ext v; simp
  rw [h1, ← Submodule.map_span, Basis.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Explicit basis-vector formula for `subspaceToBasis` when `finrank F W = k`. -/
theorem subspaceToBasis_apply_of_finrank_eq {F : Type*} [Field F] {d k : ℕ}
    {W : Submodule F (Fin d → F)} (h : finrank F W = k) (i : Fin k) :
    subspaceToBasis (k := k) W i = (Module.finBasisOfFinrankEq F W h i).1 := by
  simp only [subspaceToBasis, dite_eq_left h]

/-- Number of vectors in a finite-dimensional subspace `W ≤ Fin d → F` is `q^(dim W)`. -/
theorem card_mem_subspace {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (W : Submodule F (Fin d → F)) [DecidablePred (· ∈ W)] :
    #{v : Fin d → F | v ∈ W} = Fintype.card F ^ finrank F W := by
  classical
  have h1 : #{v : Fin d → F | v ∈ W} = Fintype.card W := (Fintype.card_subtype _).symm
  rw [h1]
  let e : W ≃ₗ[F] (Fin (finrank F W) → F) := (Module.finBasis F W).equivFun
  rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, Fintype.card_fin]

/-- Expected sign of a uniform finite-sample protocol that outputs `true` iff `P s` and otherwise
outputs an independent uniform random bit `b : Bool`. -/
theorem expectedSign_if_else_coin {X Y Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → X → Y → Bool)
    (protOf : Ω × Bool → Protocol X Y Bool)
    (hrun : ∀ s b x y, (protOf (s, b)).run x y = if P s x y then true else b) (x : X) (y : Y) :
    expectedSign ((PMF.uniformOfFintype (Ω × Bool)).map protOf) x y =
      (#{s : Ω | P s x y = true} : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  rw [expectedSign_eq_two_mul_sub_one, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hΩpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hunif (sb : Ω × Bool) :
      ((PMF.uniformOfFintype (Ω × Bool)) sb).toReal = (2 * (Fintype.card Ω : ℝ))⁻¹ := by
    simp [PMF.uniformOfFintype_apply, Fintype.card_prod, mul_comm]
  simp_rw [hunif]
  have hsum :
      (∑ sb : Ω × Bool, if sb ∈ protOf ⁻¹' {p | p.run x y = true} then
          (2 * (Fintype.card Ω : ℝ))⁻¹ else 0) =
      ((#{s : Ω | P s x y = true} : ℝ) + (Fintype.card Ω : ℝ)) /
        (2 * (Fintype.card Ω : ℝ)) := by
    rw [Fintype.sum_prod_type]
    have hinner (s : Ω) :
        (∑ b : Bool, if (s, b) ∈ protOf ⁻¹' {p | p.run x y = true} then
            (2 * (Fintype.card Ω : ℝ))⁻¹ else 0) =
        (if P s x y = true then (1 : ℝ) else 0) * (2 * (Fintype.card Ω : ℝ))⁻¹ +
          (2 * (Fintype.card Ω : ℝ))⁻¹ := by
      rw [Fintype.sum_bool]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hrun]
      cases P s x y <;> simp
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      div_eq_mul_inv, add_mul]
  rw [hsum]
  field_simp [hΩpos.ne']
  ring

end SubspaceUpperHelpers

/-! ### Section 5.8: Random projection lemma and small-error upper bound -/

section SubspaceSmallError

/-- The four dimension-preservation conditions (`eq:preserve-S`–`eq:preserve-XT`,
`lem:S-T-XS-XT`, `ff-rank.tex:5417`) for matrices `X ∈ F^{(m + ℓ - r + Δ) × n}` and
`Y ∈ F^{(m + ℓ - 2r + 3Δ) × (m + ℓ - r + Δ)}`. -/
@[expose] def subspacePreservesGood (F : Type*) [Field F] {n m ℓ r Δ : ℕ}
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ)
    (X : Matrix (Fin (m + ℓ - r + Δ)) (Fin n) F)
    (Y : Matrix (Fin (m + ℓ - 2 * r + 3 * Δ)) (Fin (m + ℓ - r + Δ)) F) : Prop :=
  finrank F (S.1.map X.mulVecLin) = m ∧
  finrank F (T.1.map X.mulVecLin) = ℓ ∧
  finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin) =
    finrank F (orthComp (S.1.map X.mulVecLin)) ∧
  finrank F ((orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) =
    finrank F (orthComp (T.1.map X.mulVecLin))

/-- Decidability of `subspacePreservesGood`. -/
noncomputable instance instDecidableSubspacePreservesGood (F : Type*) [Field F] {n m ℓ r Δ : ℕ}
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ)
    (X : Matrix (Fin (m + ℓ - r + Δ)) (Fin n) F)
    (Y : Matrix (Fin (m + ℓ - 2 * r + 3 * Δ)) (Fin (m + ℓ - r + Δ)) F) :
    Decidable (subspacePreservesGood F S T X Y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **Probability of four preservation events** (`lem:S-T-XS-XT` part 1, `ff-rank.tex:5415`):
for `r ≤ min m ℓ` and `max m ℓ ≤ n`, uniformly random `(X, Y)` satisfy `subspacePreservesGood`
with probability at least `1 - 16 q^{-(Δ + 1)}`. -/
theorem prob_subspacePreservesGood_ge (F : Type*) [Field F] [Fintype F]
    {n m ℓ r Δ : ℕ} (hr : r ≤ min m ℓ) (_hm : m ≤ n) (_hℓ : ℓ ≤ n)
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
    let d₁ := m + ℓ - r + Δ
    let d₂ := m + ℓ - 2 * r + 3 * Δ
    let q : ℝ := (Fintype.card F : ℝ)
    1 - 16 * q ^ (-((Δ + 1 : ℕ) : ℤ)) ≤
      (#{XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F |
          subspacePreservesGood F S T XY.1 XY.2} : ℝ) /
        (Fintype.card (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) : ℝ) := by
  classical
  intro d₁ d₂ q
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hN1 : (0 : ℝ) < Fintype.card (Matrix (Fin d₁) (Fin n) F) := by
    exact_mod_cast Fintype.card_pos
  have hN2 : (0 : ℝ) < Fintype.card (Matrix (Fin d₂) (Fin d₁) F) := by
    exact_mod_cast Fintype.card_pos
  have hle_map (d : ℕ) {k : ℕ} (W : Submodule F (Fin k → F)) (M : Matrix (Fin d) (Fin k) F) :
      finrank F (W.map M.mulVecLin) ≤ finrank F W := Submodule.finrank_map_le _ _
  have hE1 :
      (#{X : Matrix (Fin d₁) (Fin n) F | finrank F (S.1.map X.mulVecLin) ≠ m} : ℝ) /
        (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) ≤ 4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by
    have hfilt : #{X : Matrix (Fin d₁) (Fin n) F | finrank F (S.1.map X.mulVecLin) ≠ m} =
        #{X : Matrix (Fin d₁) (Fin n) F | (finrank F (S.1.map X.mulVecLin) : ℤ) ≤ (m : ℤ) - 1} := by
      congr 1; ext X
      have hle : finrank F (S.1.map X.mulVecLin) ≤ m := (hle_map d₁ S.1 X).trans_eq S.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]
    have hpr := prob_finrank_map_le F (d := d₁) S.1 (t := (m : ℤ) - 1) (by rw [S.2]; omega)
    rw [S.2] at hpr
    refine hpr.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le ?_) (by norm_num))
    have : (1 : ℤ) * ((d₁ : ℤ) - ((m : ℤ) - 1)) ≥ ((Δ + 1 : ℕ) : ℤ) := by dsimp only [d₁]; omega
    nlinarith
  have hE2 :
      (#{X : Matrix (Fin d₁) (Fin n) F | finrank F (T.1.map X.mulVecLin) ≠ ℓ} : ℝ) /
        (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) ≤ 4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by
    have hfilt : #{X : Matrix (Fin d₁) (Fin n) F | finrank F (T.1.map X.mulVecLin) ≠ ℓ} =
        #{X : Matrix (Fin d₁) (Fin n) F | (finrank F (T.1.map X.mulVecLin) : ℤ) ≤ (ℓ : ℤ) - 1} := by
      congr 1; ext X
      have hle : finrank F (T.1.map X.mulVecLin) ≤ ℓ := (hle_map d₁ T.1 X).trans_eq T.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]
    have hpr := prob_finrank_map_le F (d := d₁) T.1 (t := (ℓ : ℤ) - 1) (by rw [T.2]; omega)
    rw [T.2] at hpr
    refine hpr.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le ?_) (by norm_num))
    have : (1 : ℤ) * ((d₁ : ℤ) - ((ℓ : ℤ) - 1)) ≥ ((Δ + 1 : ℕ) : ℤ) := by dsimp only [d₁]; omega
    nlinarith
  have hE3 (X : Matrix (Fin d₁) (Fin n) F) (hX1 : finrank F (S.1.map X.mulVecLin) = m) :
      (#{Y : Matrix (Fin d₂) (Fin d₁) F |
          finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin) ≠
            finrank F (orthComp (S.1.map X.mulVecLin))} : ℝ) /
        (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ) ≤ 4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by
    set W := orthComp (S.1.map X.mulVecLin)
    have hW : finrank F W = ℓ - r + Δ := by
      rw [finrank_orthComp, hX1]; dsimp only [d₁]; omega
    have hfilt : #{Y : Matrix (Fin d₂) (Fin d₁) F | finrank F (W.map Y.mulVecLin) ≠ finrank F W} =
        #{Y : Matrix (Fin d₂) (Fin d₁) F | (finrank F (W.map Y.mulVecLin) : ℤ) ≤
          (finrank F W : ℤ) - 1} := by
      congr 1; ext Y
      have hle : finrank F (W.map Y.mulVecLin) ≤ finrank F W := hle_map d₂ W Y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, hW]
    have hpr := prob_finrank_map_le F (d := d₂) W (t := ((ℓ - r + Δ : ℕ) : ℤ) - 1)
      (by rw [hW]; dsimp only [d₂]; omega)
    rw [hW] at hpr
    refine hpr.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le ?_) (by norm_num))
    have : ((d₂ : ℤ) - (((ℓ - r + Δ : ℕ) : ℤ) - 1)) ≥ ((Δ + 1 : ℕ) : ℤ) := by
      dsimp only [d₂]; omega
    nlinarith
  have hE4 (X : Matrix (Fin d₁) (Fin n) F) (hX2 : finrank F (T.1.map X.mulVecLin) = ℓ) :
      (#{Y : Matrix (Fin d₂) (Fin d₁) F |
          finrank F ((orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) ≠
            finrank F (orthComp (T.1.map X.mulVecLin))} : ℝ) /
        (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ) ≤ 4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by
    set W := orthComp (T.1.map X.mulVecLin)
    have hW : finrank F W = m - r + Δ := by
      rw [finrank_orthComp, hX2]; dsimp only [d₁]; omega
    have hfilt : #{Y : Matrix (Fin d₂) (Fin d₁) F | finrank F (W.map Y.mulVecLin) ≠ finrank F W} =
        #{Y : Matrix (Fin d₂) (Fin d₁) F | (finrank F (W.map Y.mulVecLin) : ℤ) ≤
          (finrank F W : ℤ) - 1} := by
      congr 1; ext Y
      have hle : finrank F (W.map Y.mulVecLin) ≤ finrank F W := hle_map d₂ W Y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, hW]
    have hpr := prob_finrank_map_le F (d := d₂) W (t := ((m - r + Δ : ℕ) : ℤ) - 1)
      (by rw [hW]; dsimp only [d₂]; omega)
    rw [hW] at hpr
    refine hpr.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le ?_) (by norm_num))
    have : ((d₂ : ℤ) - (((m - r + Δ : ℕ) : ℤ) - 1)) ≥ ((Δ + 1 : ℕ) : ℤ) := by
      dsimp only [d₂]; omega
    nlinarith
  -- Union bound over the bad set.
  have hbad_le :
      (#{XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F |
          ¬subspacePreservesGood F S T XY.1 XY.2} : ℝ) /
        (Fintype.card (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) : ℝ) ≤
      16 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by
    have hnat :
        #{XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F |
            ¬subspacePreservesGood F S T XY.1 XY.2} ≤
        (#{X : Matrix (Fin d₁) (Fin n) F | finrank F (S.1.map X.mulVecLin) ≠ m} +
         #{X : Matrix (Fin d₁) (Fin n) F | finrank F (T.1.map X.mulVecLin) ≠ ℓ}) *
          Fintype.card (Matrix (Fin d₂) (Fin d₁) F) +
        ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin d₁) (Fin n) F ↦
            finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ),
          (#{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (S.1.map X.mulVecLin))} +
           #{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (T.1.map X.mulVecLin))}) := by
      have hcard_prod :
          #{XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F |
              ¬subspacePreservesGood F S T XY.1 XY.2} =
          ∑ X : Matrix (Fin d₁) (Fin n) F,
            #{Y : Matrix (Fin d₂) (Fin d₁) F | ¬subspacePreservesGood F S T X Y} := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun X _ ↦ (Finset.card_filter _ _).symm
      rw [hcard_prod]
      have hsplit : (Finset.univ : Finset (Matrix (Fin d₁) (Fin n) F)) =
          (Finset.univ.filter fun X ↦
            finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ) ∪
          (Finset.univ.filter fun X ↦
            ¬(finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ)) := by
        ext X; simp [em]
      have hdisj : Disjoint
          (Finset.univ.filter fun X : Matrix (Fin d₁) (Fin n) F ↦
            finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ)
          (Finset.univ.filter fun X : Matrix (Fin d₁) (Fin n) F ↦
            ¬(finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ)) := by
        rw [Finset.disjoint_left]; intro X h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      conv_lhs => rw [hsplit, Finset.sum_union hdisj, add_comm]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin d₁) (Fin n) F ↦
                ¬(finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ)),
                #{Y : Matrix (Fin d₂) (Fin d₁) F | ¬subspacePreservesGood F S T X Y}
            ≤ ∑ _X ∈ Finset.univ.filter (fun X : Matrix (Fin d₁) (Fin n) F ↦
                ¬(finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ)),
                Fintype.card (Matrix (Fin d₂) (Fin d₁) F) :=
              Finset.sum_le_sum fun X _ ↦ Finset.card_filter_le _ _
          _ = #{X : Matrix (Fin d₁) (Fin n) F |
                ¬(finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ)} *
              Fintype.card (Matrix (Fin d₂) (Fin d₁) F) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (#{X : Matrix (Fin d₁) (Fin n) F | finrank F (S.1.map X.mulVecLin) ≠ m} +
               #{X : Matrix (Fin d₁) (Fin n) F | finrank F (T.1.map X.mulVecLin) ≠ ℓ}) *
              Fintype.card (Matrix (Fin d₂) (Fin d₁) F) := by
              refine Nat.mul_le_mul_right _ ?_
              have hsub :
                  (Finset.univ.filter fun X : Matrix (Fin d₁) (Fin n) F ↦
                    ¬(finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ)) ⊆
                  (Finset.univ.filter fun X ↦ finrank F (S.1.map X.mulVecLin) ≠ m) ∪
                  (Finset.univ.filter fun X ↦ finrank F (T.1.map X.mulVecLin) ≠ ℓ) := by
                intro X hX; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
                  true_and] at hX ⊢; tauto
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      · refine Finset.sum_le_sum fun X hX ↦ ?_
        have ⟨hX1, hX2⟩ := (Finset.mem_filter.mp hX).2
        have hsub :
            (Finset.univ.filter fun Y : Matrix (Fin d₂) (Fin d₁) F ↦
              ¬subspacePreservesGood F S T X Y) ⊆
            (Finset.univ.filter fun Y ↦
              finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (S.1.map X.mulVecLin))) ∪
            (Finset.univ.filter fun Y ↦
              finrank F ((orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (T.1.map X.mulVecLin))) := by
          intro Y hY
          dsimp only [d₁, d₂] at hX1 hX2 hY ⊢
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
            subspacePreservesGood, hX1, hX2] at hY ⊢
          tauto
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hnatR :
        (#{XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F |
            ¬subspacePreservesGood F S T XY.1 XY.2} : ℝ) ≤
        ((#{X : Matrix (Fin d₁) (Fin n) F | finrank F (S.1.map X.mulVecLin) ≠ m} : ℝ) +
         (#{X : Matrix (Fin d₁) (Fin n) F | finrank F (T.1.map X.mulVecLin) ≠ ℓ} : ℝ)) *
          (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ) +
        ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin d₁) (Fin n) F ↦
            finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ),
          ((#{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (S.1.map X.mulVecLin))} : ℝ) +
           (#{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (T.1.map X.mulVecLin))} : ℝ)) := by exact_mod_cast hnat
    rw [Fintype.card_prod, Nat.cast_mul]
    have hsum_bd :
        (∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin d₁) (Fin n) F ↦
            finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ),
          ((#{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (S.1.map X.mulVecLin))} : ℝ) +
           (#{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (T.1.map X.mulVecLin))} : ℝ))) /
          ((Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) *
            (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ)) ≤
        8 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by
      have hterm (X : Matrix (Fin d₁) (Fin n) F)
          (hX : X ∈ Finset.univ.filter (fun X : Matrix (Fin d₁) (Fin n) F ↦
            finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ)) :
          ((#{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (S.1.map X.mulVecLin))} : ℝ) +
           (#{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (T.1.map X.mulVecLin))} : ℝ)) ≤
          8 * q ^ (-((Δ + 1 : ℕ) : ℤ)) * (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ) := by
        have ⟨hX1, hX2⟩ := (Finset.mem_filter.mp hX).2
        have h3 := (div_le_iff₀ hN2).mp (hE3 X hX1)
        have h4 := (div_le_iff₀ hN2).mp (hE4 X hX2)
        linarith
      have hs := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hs
      have hfilt_le :
          (#{X : Matrix (Fin d₁) (Fin n) F |
              finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ} : ℝ) ≤
          (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      rw [div_le_iff₀ (mul_pos hN1 hN2)]
      have hnn : 0 ≤ 8 * q ^ (-((Δ + 1 : ℕ) : ℤ)) *
          (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ) := by positivity
      calc _ ≤ _ := hs
        _ ≤ (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) *
              (8 * q ^ (-((Δ + 1 : ℕ) : ℤ)) *
                (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ)) :=
            mul_le_mul_of_nonneg_right hfilt_le hnn
        _ = 8 * q ^ (-((Δ + 1 : ℕ) : ℤ)) *
              ((Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) *
                (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ)) := by ring
    calc _ ≤ _ := div_le_div_of_nonneg_right hnatR (by positivity)
      _ = (#{X : Matrix (Fin d₁) (Fin n) F | finrank F (S.1.map X.mulVecLin) ≠ m} : ℝ) /
            (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) +
          (#{X : Matrix (Fin d₁) (Fin n) F | finrank F (T.1.map X.mulVecLin) ≠ ℓ} : ℝ) /
            (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) + _ := by
          rw [add_div, mul_div_mul_right _ _ hN2.ne', add_div]
      _ ≤ 4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) + 4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) +
            8 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by linarith
      _ = 16 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by ring
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F)))
    (fun XY ↦ subspacePreservesGood F S T XY.1 XY.2)
  have htotR :
      (#{XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F |
          subspacePreservesGood F S T XY.1 XY.2} : ℝ) +
      (#{XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F |
          ¬subspacePreservesGood F S T XY.1 XY.2} : ℝ) =
      (Fintype.card (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) : ℝ) := by
    exact_mod_cast htot
  have hNpos : (0 : ℝ) <
      Fintype.card (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) := by
    exact_mod_cast Fintype.card_pos
  have hsum1 :
      (#{XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F |
          subspacePreservesGood F S T XY.1 XY.2} : ℝ) /
        (Fintype.card (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) : ℝ) +
      (#{XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F |
          ¬subspacePreservesGood F S T XY.1 XY.2} : ℝ) /
        (Fintype.card (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) : ℝ) = 1 := by
    rw [← add_div, htotR, div_self hNpos.ne']
  linarith

/-- **Dimension identities for `S' = Y((X(S))⊥)` and `T' = Y((X(T))⊥)`** (`lem:S-T-XS-XT` part 2,
`eq:Sprime`–`eq:Sprime-Tprime`, `ff-rank.tex:5426`): assuming `subspacePreservesGood`,
`dim S' = ℓ - r + Δ`, `dim T' = m - r + Δ`, and
`dim(S' ∩ T') + dim(X(S + T)) + dim(Y((X(S))⊥ + (X(T))⊥)) =
  m + ℓ - r + Δ + dim((X(S))⊥ + (X(T))⊥)`. -/
theorem subspacePreservesGood_dims (F : Type*) [Field F] {n m ℓ r Δ : ℕ}
    (hr : r ≤ min m ℓ) (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ)
    {X : Matrix (Fin (m + ℓ - r + Δ)) (Fin n) F}
    {Y : Matrix (Fin (m + ℓ - 2 * r + 3 * Δ)) (Fin (m + ℓ - r + Δ)) F}
    (hgood : subspacePreservesGood F S T X Y) :
    let S' := (orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin
    let T' := (orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin
    finrank F S' = ℓ - r + Δ ∧
    finrank F T' = m - r + Δ ∧
    finrank F (S' ⊓ T' : Submodule F (Fin (m + ℓ - 2 * r + 3 * Δ) → F)) +
        finrank F ((S.1 ⊔ T.1).map X.mulVecLin) +
        finrank F ((orthComp (S.1.map X.mulVecLin) ⊔
          orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) =
      (m + ℓ - r + Δ) +
        finrank F (orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin) :
          Submodule F (Fin (m + ℓ - r + Δ) → F)) := by
  rcases hgood with ⟨hE1, hE2, hE3, hE4⟩
  have hXS : finrank F (orthComp (S.1.map X.mulVecLin)) = ℓ - r + Δ := by
    rw [finrank_orthComp, hE1]; omega
  have hXT : finrank F (orthComp (T.1.map X.mulVecLin)) = m - r + Δ := by
    rw [finrank_orthComp, hE2]; omega
  have hS' : finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin) = ℓ - r + Δ := by
    rw [hE3, hXS]
  have hT' : finrank F ((orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) = m - r + Δ := by
    rw [hE4, hXT]
  refine ⟨hS', hT', ?_⟩
  have horth :
      finrank F (orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin) :
          Submodule F (Fin (m + ℓ - r + Δ) → F)) +
        finrank F (S.1.map X.mulVecLin ⊓ T.1.map X.mulVecLin :
          Submodule F (Fin (m + ℓ - r + Δ) → F)) = m + ℓ - r + Δ := by
    rw [← orthComp_inf, finrank_orthComp]
    have hle : finrank F (S.1.map X.mulVecLin ⊓ T.1.map X.mulVecLin :
        Submodule F (Fin (m + ℓ - r + Δ) → F)) ≤ m + ℓ - r + Δ := by
      simpa [finrank_fin_fun] using
        Submodule.finrank_le (S.1.map X.mulVecLin ⊓ T.1.map X.mulVecLin)
    omega
  have hmodX := Submodule.finrank_sup_add_finrank_inf_eq (S.1.map X.mulVecLin) (T.1.map X.mulVecLin)
  rw [← Submodule.map_sup, hE1, hE2] at hmodX
  have hmodY := Submodule.finrank_sup_add_finrank_inf_eq
    ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin)
    ((orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin)
  rw [← Submodule.map_sup, hS', hT'] at hmodY
  omega

/-- **Correctness under the six well-behaved projection conditions**
(`claim:correct-when-XY-well-behaved`, `ff-rank.tex:5549`):
under `subspacePreservesGood`, `dim(X(S + T)) ≥ min(dim(S + T), m + ℓ - r)`, and
`dim(Y((X(S))⊥ + (X(T))⊥)) = dim((X(S))⊥ + (X(T))⊥)`, we have
`dim(S' ∩ T') ≤ Δ ↔ dim(S ∩ T) ≤ r`. -/
theorem subspaceUpper_correct_when_well_behaved (F : Type*) [Field F] {n m ℓ r Δ : ℕ}
    (hr : r ≤ min m ℓ) (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ)
    {X : Matrix (Fin (m + ℓ - r + Δ)) (Fin n) F}
    {Y : Matrix (Fin (m + ℓ - 2 * r + 3 * Δ)) (Fin (m + ℓ - r + Δ)) F}
    (hgood : subspacePreservesGood F S T X Y)
    (h5 : min (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))) (m + ℓ - r) ≤
      finrank F ((S.1 ⊔ T.1).map X.mulVecLin))
    (h6 : finrank F ((orthComp (S.1.map X.mulVecLin) ⊔
        orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) =
      finrank F (orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin) :
        Submodule F (Fin (m + ℓ - r + Δ) → F))) :
    finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin ⊓
        (orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin :
        Submodule F (Fin (m + ℓ - 2 * r + 3 * Δ) → F)) ≤ Δ ↔
      finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) ≤ r := by
  have ⟨_, _, hdim⟩ := subspacePreservesGood_dims F hr S T hgood
  rw [h6] at hdim
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S.1 T.1
  rw [S.2, T.2] at hmod
  have hmap_le : finrank F ((S.1 ⊔ T.1).map X.mulVecLin) ≤
      finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) :=
    Submodule.finrank_map_le _ _
  omega

/-- Parametric small-error upper bound (`eq:comm-cost`, `ff-rank.tex:5600`):
for `r = R - 1 < min m ℓ`, `max m ℓ ≤ n`, and any `Δ : ℕ`,
`R_{24 q^{-(Δ + 1)}}(INTERSECT_R^{F, n, m, ℓ}) ≤
  2 + (min m ℓ - r + Δ) * (m + ℓ - 2r + 3Δ) * ⌈log₂ q⌉₊`. -/
private theorem rcc_intersectTotal_param_le (F : Type*) [Field F] [Fintype F]
    {n m ℓ R : ℕ} (hR : 0 < R) (hRmin : R ≤ min m ℓ) (hm : m ≤ n) (hℓ : ℓ ≤ n) (Δ : ℕ) :
    let r := R - 1
    rcc (24 * (Fintype.card F : ℝ) ^ (-((Δ + 1 : ℕ) : ℤ))) (intersectTotal F n m ℓ R) ≤
      2 + (min m ℓ - r + Δ) * (m + ℓ - 2 * r + 3 * Δ) * Nat.clog 2 (Fintype.card F) := by
  classical
  -- Reduce to the case `ℓ ≤ m` via `rcc_swap`.
  suffices hsym : ∀ (m' ℓ' : ℕ), R ≤ ℓ' → ℓ' ≤ m' → m' ≤ n → ℓ' ≤ n →
      let r := R - 1
      rcc (24 * (Fintype.card F : ℝ) ^ (-((Δ + 1 : ℕ) : ℤ))) (intersectTotal F n m' ℓ' R) ≤
        2 + (ℓ' - r + Δ) * (m' + ℓ' - 2 * r + 3 * Δ) * Nat.clog 2 (Fintype.card F) by
    rcases le_total ℓ m with hℓm | hmℓ
    · have hmin : min m ℓ = ℓ := min_eq_right hℓm
      rw [hmin]
      exact hsym m ℓ (by omega) hℓm hm hℓ
    · have hmin : min m ℓ = m := min_eq_left hmℓ
      rw [hmin]
      have hsw : intersectTotal F n m ℓ R = fun S T ↦ intersectTotal F n ℓ m R T S := by
        funext S T; simp only [intersectTotal_apply, Option.some.injEq, decide_eq_decide]
        rw [inf_comm]
      have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
      rw [hsw, rcc_swap (by positivity)]
      have hcomm : (ℓ : ℕ∞) + (m : ℕ∞) = (m : ℕ∞) + (ℓ : ℕ∞) := add_comm _ _
      have hres := hsym ℓ m (by omega) hmℓ hℓ hm
      dsimp only at hres ⊢
      rw [hcomm] at hres
      exact hres
  intro m' ℓ' hRℓ hℓm hm' hℓ'
  set r := R - 1
  set d₁ := m' + ℓ' - r + Δ
  set d₂ := m' + ℓ' - 2 * r + 3 * Δ
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hN1 : (0 : ℝ) < Fintype.card (Matrix (Fin d₁) (Fin n) F) := by
    exact_mod_cast Fintype.card_pos
  have hN2 : (0 : ℝ) < Fintype.card (Matrix (Fin d₂) (Fin d₁) F) := by
    exact_mod_cast Fintype.card_pos
  let Sample := Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F
  let kS := ℓ' - r + Δ
  let goodA (XY : Sample) (S : SubspaceOfDim F n m') : Bool :=
    decide (finrank F (S.1.map XY.1.mulVecLin) = m' ∧
      finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin) =
        finrank F (orthComp (S.1.map XY.1.mulVecLin)))
  let goodB (XY : Sample) (T : SubspaceOfDim F n ℓ') : Bool :=
    decide (finrank F (T.1.map XY.1.mulVecLin) = ℓ' ∧
      finrank F ((orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin) =
        finrank F (orthComp (T.1.map XY.1.mulVecLin)))
  let prot2 (XY : Sample) :
      Protocol (SubspaceOfDim F n m') (SubspaceOfDim F n ℓ') Bool :=
    Protocol.alice (goodA XY) (Protocol.output false)
      (aliceSendVal
        (fun S : SubspaceOfDim F n m' ↦
          subspaceToBasis (k := kS) ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin))
        (fun basisS ↦
          Protocol.bob
            (fun T : SubspaceOfDim F n ℓ' ↦
              goodB XY T && decide (finrank F (Submodule.span F (Set.range basisS) ⊓
                (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
                Submodule F (Fin d₂ → F)) ≤ Δ))
            (Protocol.output false) (Protocol.output true)))
  have hdepth2 (XY : Sample) :
      (prot2 XY).depth ≤ 2 + kS * d₂ * Nat.clog 2 (Fintype.card F) := by
    have hcard : Fintype.card (Fin kS → Fin d₂ → F) = Fintype.card F ^ (kS * d₂) := by
      simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
    have hsend := depth_aliceSendVal_le
      (fun S : SubspaceOfDim F n m' ↦
        subspaceToBasis (k := kS) ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin))
      (fun basisS ↦ Protocol.bob (fun T : SubspaceOfDim F n ℓ' ↦
        goodB XY T && decide (finrank F (Submodule.span F (Set.range basisS) ⊓
          (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
          Submodule F (Fin d₂ → F)) ≤ Δ)) (Protocol.output false) (Protocol.output true))
      (d := 1) (fun _ ↦ by simp [Protocol.depth])
    rw [hcard] at hsend
    have hclog := clog_pow_le (q := Fintype.card F) (k := kS * d₂)
    simp only [prot2, Protocol.depth]
    omega
  let ν : PublicCoin (SubspaceOfDim F n m') (SubspaceOfDim F n ℓ') Bool :=
    (PMF.uniformOfFintype Sample).map prot2
  have hν_depth : ν.depth ≤ 2 + kS * d₂ * Nat.clog 2 (Fintype.card F) := by
    refine PublicCoin.depth_le_iff.mpr fun p hp ↦ ?_
    obtain ⟨XY, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact_mod_cast hdepth2 XY
  have hν_sol : ν.Solves (24 * q ^ (-((Δ + 1 : ℕ) : ℤ)))
      (partialRel (intersectTotal F n m' ℓ' R)) Set.univ Set.univ := by
    rw [publicCoin_solves_partialRel_iff (by positivity)]
    intro S T b hF
    simp only [intersectTotal_apply, Option.some.injEq] at hF
    subst hF
    rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hunif (XY : Sample) :
        ((PMF.uniformOfFintype Sample) XY).toReal = (Fintype.card Sample : ℝ)⁻¹ := by
      simp [PMF.uniformOfFintype_apply]
    simp_rw [hunif]
    have hsum_card :
        (∑ XY : Sample,
          if XY ∈ prot2 ⁻¹' {p | p.run S T ≠
              decide (finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) < R)} then
            (Fintype.card Sample : ℝ)⁻¹ else 0) =
        (#{XY : Sample | (prot2 XY).run S T ≠
            decide (finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) < R)} : ℝ) /
          (Fintype.card Sample : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hsum_card]
    -- Show error implies one of the 6 conditions fails.
    have herr_sub :
        #{XY : Sample | (prot2 XY).run S T ≠
            decide (finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) < R)} ≤
        #{XY : Sample | ¬subspacePreservesGood F S T XY.1 XY.2} +
        #{X : Matrix (Fin d₁) (Fin n) F |
            finrank F ((S.1 ⊔ T.1).map X.mulVecLin) <
              min (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))) (m' + ℓ' - r)} *
          Fintype.card (Matrix (Fin d₂) (Fin d₁) F) +
        ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin d₁) (Fin n) F ↦
            finrank F (S.1.map X.mulVecLin) = m' ∧ finrank F (T.1.map X.mulVecLin) = ℓ'),
          #{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (S.1.map X.mulVecLin) ⊔
                  orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin) :
                  Submodule F (Fin d₁ → F))} := by
      have hsub :
          (Finset.univ.filter fun XY : Sample ↦
              (prot2 XY).run S T ≠
                decide (finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) < R)) ⊆
          (Finset.univ.filter fun XY : Sample ↦ ¬subspacePreservesGood F S T XY.1 XY.2) ∪
          ((Finset.univ.filter fun X : Matrix (Fin d₁) (Fin n) F ↦
              finrank F ((S.1 ⊔ T.1).map X.mulVecLin) <
                min (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))) (m' + ℓ' - r)) ×ˢ
            Finset.univ) ∪
          ((Finset.univ.filter fun X : Matrix (Fin d₁) (Fin n) F ↦
              finrank F (S.1.map X.mulVecLin) = m' ∧
              finrank F (T.1.map X.mulVecLin) = ℓ').biUnion fun X ↦
            ({X} : Finset _) ×ˢ (Finset.univ.filter fun Y : Matrix (Fin d₂) (Fin d₁) F ↦
              finrank F ((orthComp (S.1.map X.mulVecLin) ⊔
                  orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin) :
                  Submodule F (Fin d₁ → F)))) := by
        intro ⟨X, Y⟩ hXY
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hXY
        by_cases hgood : subspacePreservesGood F S T X Y
        · by_cases h5 : min (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))) (m' + ℓ' - r) ≤
              finrank F ((S.1 ⊔ T.1).map X.mulVecLin)
          · by_cases h6 :
                finrank F ((orthComp (S.1.map X.mulVecLin) ⊔
                    orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) =
                  finrank F (orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin) :
                    Submodule F (Fin d₁ → F))
            · exfalso
              apply hXY
              have hgA : goodA (X, Y) S = true := decide_eq_true ⟨hgood.1, hgood.2.2.1⟩
              have hgB : goodB (X, Y) T = true := decide_eq_true ⟨hgood.2.1, hgood.2.2.2⟩
              have hS'dim : finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin) = kS :=
                (subspacePreservesGood_dims F (by omega) S T hgood).1
              have hrun : (prot2 (X, Y)).run S T =
                  decide (finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin ⊓
                    (orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin :
                    Submodule F (Fin d₂ → F)) ≤ Δ) := by
                simp only [prot2, Protocol.run_alice, hgA, Bool.cond_true, run_aliceSendVal,
                  Protocol.run_bob, hgB, Bool.true_and, Protocol.run_output]
                rw [span_subspaceToBasis hS'dim]
                cases decide (finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin ⊓
                    (orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin :
                    Submodule F (Fin d₂ → F)) ≤ Δ) <;> rfl
              rw [hrun, decide_eq_decide]
              have hcorr := subspaceUpper_correct_when_well_behaved F (by omega) S T hgood h5 h6
              rw [hcorr]; omega
            · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨X,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood.1, hgood.2.1⟩,
                Finset.mem_product.mpr ⟨Finset.mem_singleton_self X,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h6⟩⟩⟩)
          · push Not at h5
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5⟩,
                Finset.mem_univ _⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩))
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      refine Nat.add_le_add ?_ ?_
      · refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_product, Finset.card_univ]
      · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun X _ ↦ ?_)
        rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hbad1 :
        (#{XY : Sample | ¬subspacePreservesGood F S T XY.1 XY.2} : ℝ) /
          (Fintype.card Sample : ℝ) ≤ 16 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by
      have hgood_ge := prob_subspacePreservesGood_ge F (r := r) (Δ := Δ) (by omega) hm' hℓ' S T
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Sample))
        (fun XY ↦ subspacePreservesGood F S T XY.1 XY.2)
      have htotR : (#{XY : Sample | subspacePreservesGood F S T XY.1 XY.2} : ℝ) +
          (#{XY : Sample | ¬subspacePreservesGood F S T XY.1 XY.2} : ℝ) =
          (Fintype.card Sample : ℝ) := by exact_mod_cast htot
      have hSpos : (0 : ℝ) < Fintype.card Sample := by exact_mod_cast Fintype.card_pos
      have hsum1 : (#{XY : Sample | subspacePreservesGood F S T XY.1 XY.2} : ℝ) /
            (Fintype.card Sample : ℝ) +
          (#{XY : Sample | ¬subspacePreservesGood F S T XY.1 XY.2} : ℝ) /
            (Fintype.card Sample : ℝ) = 1 := by
        rw [← add_div, htotR, div_self hSpos.ne']
      linarith
    have hbad5 :
        (#{X : Matrix (Fin d₁) (Fin n) F |
            finrank F ((S.1 ⊔ T.1).map X.mulVecLin) <
              min (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))) (m' + ℓ' - r)} : ℝ) /
          (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) ≤ 4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by
      set t : ℤ := (min (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))) (m' + ℓ' - r) : ℤ) - 1
      have hfilt : #{X : Matrix (Fin d₁) (Fin n) F |
            finrank F ((S.1 ⊔ T.1).map X.mulVecLin) <
              min (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))) (m' + ℓ' - r)} =
          #{X : Matrix (Fin d₁) (Fin n) F |
            (finrank F ((S.1 ⊔ T.1).map X.mulVecLin) : ℤ) ≤ t} := by
        congr 1; ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, t]; omega
      rw [hfilt]
      have hpr := prob_finrank_map_le F (d := d₁) (S.1 ⊔ T.1) (t := t)
        (by dsimp only [t, d₁]; omega)
      refine hpr.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le ?_) (by norm_num))
      have ha : (1 : ℤ) ≤ (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) : ℤ) - t := by
        dsimp only [t]; omega
      have hb : ((Δ + 1 : ℕ) : ℤ) ≤ (d₁ : ℤ) - t := by dsimp only [t, d₁]; omega
      nlinarith
    have hbad6 :
        (∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin d₁) (Fin n) F ↦
            finrank F (S.1.map X.mulVecLin) = m' ∧ finrank F (T.1.map X.mulVecLin) = ℓ'),
          (#{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (S.1.map X.mulVecLin) ⊔
                  orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin) :
                  Submodule F (Fin d₁ → F))} : ℝ)) /
          (Fintype.card Sample : ℝ) ≤ 4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by
      have hterm (X : Matrix (Fin d₁) (Fin n) F)
          (hX : X ∈ Finset.univ.filter (fun X : Matrix (Fin d₁) (Fin n) F ↦
            finrank F (S.1.map X.mulVecLin) = m' ∧ finrank F (T.1.map X.mulVecLin) = ℓ')) :
          (#{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (S.1.map X.mulVecLin) ⊔
                  orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin) :
                  Submodule F (Fin d₁ → F))} : ℝ) ≤
          4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) * (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ) := by
        have ⟨hX1, hX2⟩ := (Finset.mem_filter.mp hX).2
        set W := orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin)
        have hW_le : finrank F W ≤ m' + ℓ' - 2 * r + 2 * Δ := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq
            (orthComp (S.1.map X.mulVecLin)) (orthComp (T.1.map X.mulVecLin))
          rw [finrank_orthComp, finrank_orthComp, hX1, hX2] at hmod
          change finrank F W + _ = _ at hmod
          dsimp only [d₁, r] at hmod ⊢
          omega
        have hfilt : #{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F (W.map Y.mulVecLin) ≠ finrank F W} =
            #{Y : Matrix (Fin d₂) (Fin d₁) F |
              (finrank F (W.map Y.mulVecLin) : ℤ) ≤ (finrank F W : ℤ) - 1} := by
          congr 1; ext Y
          have hle : finrank F (W.map Y.mulVecLin) ≤ finrank F W := Submodule.finrank_map_le _ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [← div_le_iff₀ hN2, hfilt]
        have hpr := prob_finrank_map_le F (d := d₂) W (t := (finrank F W : ℤ) - 1)
          (by dsimp only [d₂]; omega)
        refine hpr.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le ?_) (by norm_num))
        have hb : ((Δ + 1 : ℕ) : ℤ) ≤ (d₂ : ℤ) - ((finrank F W : ℤ) - 1) := by
          dsimp only [d₂]; omega
        nlinarith
      have hs := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hs
      have hfilt_le :
          (#{X : Matrix (Fin d₁) (Fin n) F |
              finrank F (S.1.map X.mulVecLin) = m' ∧ finrank F (T.1.map X.mulVecLin) = ℓ'} : ℝ) ≤
          (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos hN1 hN2)]
      calc _ ≤ _ := hs
        _ ≤ (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) *
              (4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) *
                (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ)) :=
            mul_le_mul_of_nonneg_right hfilt_le (by positivity)
        _ = _ := by ring
    have herrR :
        (#{XY : Sample | (prot2 XY).run S T ≠
            decide (finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) < R)} : ℝ) ≤
        (#{XY : Sample | ¬subspacePreservesGood F S T XY.1 XY.2} : ℝ) +
        (#{X : Matrix (Fin d₁) (Fin n) F |
            finrank F ((S.1 ⊔ T.1).map X.mulVecLin) <
              min (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))) (m' + ℓ' - r)} : ℝ) *
          (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ) +
        ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin d₁) (Fin n) F ↦
            finrank F (S.1.map X.mulVecLin) = m' ∧ finrank F (T.1.map X.mulVecLin) = ℓ'),
          (#{Y : Matrix (Fin d₂) (Fin d₁) F |
              finrank F ((orthComp (S.1.map X.mulVecLin) ⊔
                  orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) ≠
                finrank F (orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin) :
                  Submodule F (Fin d₁ → F))} : ℝ) := by exact_mod_cast herr_sub
    have hSpos : (0 : ℝ) < Fintype.card Sample := by exact_mod_cast Fintype.card_pos
    have hmid :
        (#{X : Matrix (Fin d₁) (Fin n) F |
            finrank F ((S.1 ⊔ T.1).map X.mulVecLin) <
              min (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))) (m' + ℓ' - r)} : ℝ) *
          (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ) / (Fintype.card Sample : ℝ) =
        (#{X : Matrix (Fin d₁) (Fin n) F |
            finrank F ((S.1 ⊔ T.1).map X.mulVecLin) <
              min (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))) (m' + ℓ' - r)} : ℝ) /
          (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul, mul_div_mul_right _ _ hN2.ne']
    calc _ ≤ _ := div_le_div_of_nonneg_right herrR hSpos.le
      _ = (#{XY : Sample | ¬subspacePreservesGood F S T XY.1 XY.2} : ℝ) /
            (Fintype.card Sample : ℝ) +
          (#{X : Matrix (Fin d₁) (Fin n) F |
              finrank F ((S.1 ⊔ T.1).map X.mulVecLin) <
                min (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))) (m' + ℓ' - r)} : ℝ) /
            (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) + _ := by
          rw [add_div, add_div, hmid]
      _ ≤ 16 * q ^ (-((Δ + 1 : ℕ) : ℤ)) + 4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) +
            4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by linarith
      _ = 24 * q ^ (-((Δ + 1 : ℕ) : ℤ)) := by ring
  exact (rcc_le_depth hν_sol).trans hν_depth

/-- **Small-error upper bound for subspace intersection**
(`thm:subspace-upper-bound-small-error`, `eq:subspace-upper-bound-high-accuracy`,
`ff-rank.tex:5502`): there is an absolute constant `C > 0` such that for `0 < R ≤ min m ℓ`,
`max m ℓ ≤ n`, and `0 < ε ≤ 1 / 3`,
`R_ε(INTERSECT_R^{F, n, m, ℓ}) ≤ C (m - R + ⌈log_q(1/ε)⌉₊)(ℓ - R + ⌈log_q(1/ε)⌉₊) log₂ q`. -/
theorem rcc_intersectTotal_small_error :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F] {n m ℓ R : ℕ} {ε : ℝ},
      0 < R → R ≤ min m ℓ → m ≤ n → ℓ ≤ n → 0 < ε → ε ≤ 1 / 3 →
      rcc ε (intersectTotal F n m ℓ R) ≤
        Nat.ceil (C *
          ((m - R + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) *
          ((ℓ - R + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) *
          Real.logb 2 (Fintype.card F)) := by
  refine ⟨300, by norm_num, fun F _ _ n m ℓ R ε hR hRmin hm hℓ hε0 hε1 ↦ ?_⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq2R : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set L : ℕ := Nat.ceil (Real.logb q (1 / ε))
  have hL1 : 1 ≤ L := by
    have hgt : 1 < 1 / ε := by rw [one_lt_div hε0]; linarith
    exact Nat.ceil_pos.mpr (Real.logb_pos hq1 hgt)
  set Δ : ℕ := Nat.floor (Real.logb q (24 / ε))
  have h24_le : 24 * q ^ (-((Δ + 1 : ℕ) : ℤ)) ≤ ε := by
    rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hq0 _)]
    have hlt : Real.logb q (24 / ε) < (Δ + 1 : ℕ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb q (24 / ε))
    have hpow : 24 / ε < q ^ (Δ + 1) := by
      calc 24 / ε = q ^ Real.logb q (24 / ε) :=
            (Real.rpow_logb hq0 hq1.ne' (by positivity)).symm
        _ < q ^ ((Δ + 1 : ℕ) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq1 hlt
        _ = q ^ (Δ + 1) := Real.rpow_natCast q _
    rw [div_lt_iff₀ hε0] at hpow
    linarith
  have hΔ_le : Δ ≤ L + 5 := by
    have hq5 : (24 : ℝ) ≤ q ^ (5 : ℕ) := by
      have : (2 : ℝ) ^ (5 : ℕ) ≤ q ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hq2R 5
      norm_num at this; linarith
    have hlog24 : Real.logb q 24 ≤ 5 := by
      calc Real.logb q 24 ≤ Real.logb q (q ^ (5 : ℕ)) :=
            Real.logb_le_logb_of_le hq1 (by norm_num) hq5
        _ = 5 := by rw [Real.logb_pow, Real.logb_self_eq_one hq1]; norm_num
    have hlogeq : Real.logb q (24 / ε) = Real.logb q 24 + Real.logb q (1 / ε) := by
      rw [show (24 : ℝ) / ε = 24 * (1 / ε) by ring, Real.logb_mul (by norm_num) (by positivity)]
    exact Nat.floor_le_of_le (by push_cast; linarith [Nat.le_ceil (Real.logb q (1 / ε))])
  have hparam := (rcc_anti h24_le).trans (rcc_intersectTotal_param_le F hR hRmin hm hℓ Δ)
  refine hparam.trans ?_
  have hlog2 : (1 : ℝ) ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq2R
  have hclog : (Nat.clog 2 (Fintype.card F) : ℝ) ≤ 2 * Real.logb 2 q :=
    clog_two_le_two_mul_logb hq2
  have hbound :
      ((2 + (min m ℓ - (R - 1) + Δ) * (m + ℓ - 2 * (R - 1) + 3 * Δ) *
        Nat.clog 2 (Fintype.card F) : ℕ) : ℝ) ≤
      300 * ((m - R + L : ℕ) : ℝ) * ((ℓ - R + L : ℕ) : ℝ) * Real.logb 2 q := by
    have ha : min m ℓ - (R - 1) + Δ ≤ 7 * (min m ℓ - R + L) := by omega
    have hb : m + ℓ - 2 * (R - 1) + 3 * Δ ≤ 21 * (max m ℓ - R + L) := by omega
    have hprod_nat :
        (min m ℓ - (R - 1) + Δ) * (m + ℓ - 2 * (R - 1) + 3 * Δ) ≤
        147 * ((m - R + L) * (ℓ - R + L)) := by
      have hcomm : (min m ℓ - R + L) * (max m ℓ - R + L) = (m - R + L) * (ℓ - R + L) := by
        rcases le_total m ℓ with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, mul_comm]
      calc (min m ℓ - (R - 1) + Δ) * (m + ℓ - 2 * (R - 1) + 3 * Δ)
          ≤ (7 * (min m ℓ - R + L)) * (21 * (max m ℓ - R + L)) := Nat.mul_le_mul ha hb
        _ = 147 * ((min m ℓ - R + L) * (max m ℓ - R + L)) := by ring
        _ = 147 * ((m - R + L) * (ℓ - R + L)) := by rw [hcomm]
    have hprodR :
        (((min m ℓ - (R - 1) + Δ) * (m + ℓ - 2 * (R - 1) + 3 * Δ) : ℕ) : ℝ) ≤
        147 * ((m - R + L : ℕ) : ℝ) * ((ℓ - R + L : ℕ) : ℝ) := by
      have h1 : (((min m ℓ - (R - 1) + Δ) * (m + ℓ - 2 * (R - 1) + 3 * Δ) : ℕ) : ℝ) ≤
          ((147 * ((m - R + L) * (ℓ - R + L)) : ℕ) : ℝ) := by exact_mod_cast hprod_nat
      push_cast at h1 ⊢
      linarith
    have hmL : (1 : ℝ) ≤ ((m - R + L : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - R + L by omega)
    have hℓL : (1 : ℝ) ≤ ((ℓ - R + L : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ ℓ - R + L by omega)
    have hprod1 : (1 : ℝ) ≤ ((m - R + L : ℕ) : ℝ) * ((ℓ - R + L : ℕ) : ℝ) * Real.logb 2 q := by
      nlinarith
    have hmul := mul_le_mul hprodR hclog (Nat.cast_nonneg _) (by positivity)
    push_cast at hmul hprod1 ⊢
    linarith
  exact_mod_cast (Nat.le_ceil _ |>.trans' hbound)

/-- **Equality case of subspace intersection** (`thm:subspace-upper-bound-small-error`,
`eq:intersect-equality`, `ff-rank.tex:5511`): when `m = ℓ = R`,
`R_ε(INTERSECT_R^{F, n, R, R}) ≤ 2 ⌈log₂(1/ε)⌉₊`. -/
theorem rcc_intersectTotal_eq_case (F : Type*) [Field F] [Finite F] {n R : ℕ} {ε : ℝ}
    (hε : 0 < ε) :
    rcc ε (intersectTotal F n R R R) ≤ 2 * Nat.ceil (Real.logb 2 (1 / ε)) := by
  classical
  have : Finite (SubspaceOfDim F n R) := finite_subspaceOfDim F n R
  have hneg_eq : intersectTotal F n R R R =
      fun S T : SubspaceOfDim F n R ↦ (some (decide (S = T))).map (! ·) := by
    funext S T
    simp only [intersectTotal_apply, Option.map_some, Option.some.injEq]
    have hiff : finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) < R ↔ S ≠ T := by
      have hle : finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) ≤ R :=
        (Submodule.finrank_mono inf_le_left).trans_eq S.2
      constructor
      · intro hlt heq; subst heq; rw [inf_idem, S.2] at hlt; omega
      · intro hne
        by_contra hge
        have heq_dim : finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = R := by omega
        have h1 : S.1 ⊓ T.1 = S.1 :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [heq_dim, S.2])
        have h2 : S.1 ⊓ T.1 = T.1 :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [heq_dim, T.2])
        exact hne (Subtype.ext (h1.symm.trans h2))
    cases h : decide (S = T)
    · simp only [Bool.not_false, decide_eq_true_eq]
      exact hiff.mpr (of_decide_eq_false h)
    · simp only [Bool.not_true, decide_eq_false_iff_not]
      intro hlt; exact hiff.mp hlt (of_decide_eq_true h)
  rw [hneg_eq, rcc_neg hε.le]
  exact rcc_equality_le (X := SubspaceOfDim F n R) hε

end SubspaceSmallError

/-! ### Section 5.9: Large-error communication upper bounds -/

section SubspaceLargeError

/-- **Relative dimensions** (`prop:relative-dimensions`, `eq:relative-dimensions`,
`ff-rank.tex:5617`): if `A' ≤ A`, then `dim(A ∩ B) - dim(A' ∩ B) ≤ dim(A) - dim(A')`. -/
theorem finrank_inf_sub_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {A A' B : Submodule F V} (h : A' ≤ A) :
    finrank F (A ⊓ B : Submodule F V) - finrank F (A' ⊓ B : Submodule F V) ≤
      finrank F A - finrank F A' := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) A'
  have hsup : (A ⊓ B) ⊔ A' ≤ A := sup_le inf_le_left h
  have hsup_le : finrank F ((A ⊓ B) ⊔ A' : Submodule F V) ≤ finrank F A :=
    Submodule.finrank_mono hsup
  have hinf : (A ⊓ B) ⊓ A' = A' ⊓ B := by
    rw [inf_comm (A ⊓ B) A', ← inf_assoc, inf_eq_left.mpr h]
  rw [hinf] at hmod
  omega

/-- **Low-bias expectation bound (small intersection)** (`lem:low-bias-expectation` (1),
`ff-rank.tex:5643`): if `dim(S ∩ T) ≤ r`, then
`E[Z q^{dim(S' ∩ T')}] ≤ q^Δ (1 + 8 q^{-Δ})^2`. -/
theorem expect_pow_inter_small (F : Type*) [Field F] [Fintype F]
    {n m ℓ r Δ : ℕ} (hr : r < min m ℓ) (_hm : m ≤ n) (_hℓ : ℓ ≤ n)
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ)
    (hinter : finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) ≤ r) :
    let d₁ := m + ℓ - r + Δ
    let d₂ := m + ℓ - 2 * r + 3 * Δ
    let q : ℝ := (Fintype.card F : ℝ)
    (∑ XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F,
        if subspacePreservesGood F S T XY.1 XY.2 then
          q ^ finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓
            (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
            Submodule F (Fin d₂ → F))
        else 0) /
      (Fintype.card (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) : ℝ) ≤
      q ^ Δ * (1 + 8 * q ^ (-(Δ : ℤ))) ^ 2 := by
  classical
  intro d₁ d₂ q
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  have hN1 : (0 : ℝ) < Fintype.card (Matrix (Fin d₁) (Fin n) F) := by
    exact_mod_cast Fintype.card_pos
  have hN2 : (0 : ℝ) < Fintype.card (Matrix (Fin d₂) (Fin d₁) F) := by
    exact_mod_cast Fintype.card_pos
  let A (X : Matrix (Fin d₁) (Fin n) F) : ℤ :=
    (m + ℓ - r : ℕ) - min ((m + ℓ - r : ℕ) : ℤ) (finrank F ((S.1 ⊔ T.1).map X.mulVecLin) : ℤ)
  let B (X : Matrix (Fin d₁) (Fin n) F) (Y : Matrix (Fin d₂) (Fin d₁) F) : ℤ :=
    (finrank F (orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin) :
      Submodule F (Fin d₁ → F)) : ℤ) -
      (finrank F ((orthComp (S.1.map X.mulVecLin) ⊔
        orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) : ℤ)
  have hpt (X : Matrix (Fin d₁) (Fin n) F) (Y : Matrix (Fin d₂) (Fin d₁) F) :
      (if subspacePreservesGood F S T X Y then
        q ^ finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin ⊓
          (orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin :
          Submodule F (Fin d₂ → F))
      else 0) ≤
      (if finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ then
        q ^ (Δ : ℤ) * q ^ (A X) * q ^ (B X Y)
      else 0) := by
    by_cases hgood : subspacePreservesGood F S T X Y
    · have hZ' : finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ :=
        ⟨hgood.1, hgood.2.1⟩
      simp only [hgood, hZ', ↓reduceIte]
      rw [← zpow_natCast, ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
      refine zpow_le_zpow_right₀ hq.le ?_
      have ⟨_, _, hdim⟩ := subspacePreservesGood_dims F (by omega) S T hgood
      have hmin_le : min ((m + ℓ - r : ℕ) : ℤ) (finrank F ((S.1 ⊔ T.1).map X.mulVecLin) : ℤ) ≤
          (finrank F ((S.1 ⊔ T.1).map X.mulVecLin) : ℤ) := min_le_right _ _
      dsimp only [A, B, d₁, d₂] at hdim hmin_le ⊢
      omega
    · simp only [hgood, ↓reduceIte]
      split_ifs <;> positivity
  have hB_exp (X : Matrix (Fin d₁) (Fin n) F)
      (hX : finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ) :
      (∑ Y : Matrix (Fin d₂) (Fin d₁) F, q ^ (B X Y)) /
        (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ) ≤ 1 + 8 * q ^ (-(Δ : ℤ)) := by
    set W := orthComp (S.1.map X.mulVecLin) ⊔ orthComp (T.1.map X.mulVecLin)
    have hW_le : finrank F W ≤ m + ℓ - 2 * r + 2 * Δ := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq
        (orthComp (S.1.map X.mulVecLin)) (orthComp (T.1.map X.mulVecLin))
      rw [finrank_orthComp, finrank_orthComp, hX.1, hX.2] at hmod
      have hW_le1 : finrank F W ≤ (d₁ - m) + (d₁ - ℓ) := by
        change finrank F W + _ = _ at hmod; omega
      have hsum_le : (d₁ - m) + (d₁ - ℓ) ≤ m + ℓ - 2 * r + 2 * Δ := by
        dsimp only [d₁]; omega
      exact hW_le1.trans hsum_le
    have hB_eq (Y : Matrix (Fin d₂) (Fin d₁) F) :
        B X Y = (finrank F W : ℤ) - min (finrank F W : ℤ) (finrank F (W.map Y.mulVecLin) : ℤ) := by
      have hle : finrank F (W.map Y.mulVecLin) ≤ finrank F W := Submodule.finrank_map_le _ _
      have hmin : min (finrank F W : ℤ) (finrank F (W.map Y.mulVecLin) : ℤ) =
          (finrank F (W.map Y.mulVecLin) : ℤ) := min_eq_right (by exact_mod_cast hle)
      dsimp only [B, W]
      rw [hmin]
    simp_rw [hB_eq]
    have hpr := expect_pow_sub_min_finrank_map F (d := d₂) W (T := (finrank F W : ℤ))
      (by dsimp only [d₂]; omega)
    refine hpr.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ hq.le ?_) (by norm_num)) 1)
    dsimp only [d₂]; omega
  have hA_exp :
      (∑ X : Matrix (Fin d₁) (Fin n) F, q ^ (A X)) /
        (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) ≤ 1 + 8 * q ^ (-(Δ : ℤ)) := by
    have hsup_ge : m + ℓ - r ≤ finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq S.1 T.1
      rw [S.2, T.2] at hmod; omega
    have hpr := expect_pow_sub_min_finrank_map F (d := d₁) (S.1 ⊔ T.1)
      (T := ((m + ℓ - r : ℕ) : ℤ)) (by dsimp only [d₁]; omega)
    refine hpr.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ hq.le ?_) (by norm_num)) 1)
    have ha : (1 : ℤ) ≤
        (finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) : ℤ) - ((m + ℓ - r : ℕ) : ℤ) + 1 := by
      omega
    have hb : (Δ : ℤ) + 1 ≤ (d₁ : ℤ) - ((m + ℓ - r : ℕ) : ℤ) + 1 := by
      dsimp only [d₁]; omega
    nlinarith
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  calc (∑ X : Matrix (Fin d₁) (Fin n) F, ∑ Y : Matrix (Fin d₂) (Fin d₁) F,
          if subspacePreservesGood F S T X Y then
            q ^ finrank F ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin ⊓
              (orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin : Submodule F (Fin d₂ → F))
          else 0) /
        ((Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) *
          (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ))
      ≤ (∑ X : Matrix (Fin d₁) (Fin n) F, ∑ Y : Matrix (Fin d₂) (Fin d₁) F,
          if finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ then
            q ^ (Δ : ℤ) * q ^ (A X) * q ^ (B X Y) else 0) /
        ((Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) *
          (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ)) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun Y _ ↦ hpt X Y) (by positivity)
    _ ≤ (∑ X : Matrix (Fin d₁) (Fin n) F,
          q ^ (Δ : ℤ) * q ^ (A X) * (1 + 8 * q ^ (-(Δ : ℤ))) *
            (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ)) /
        ((Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ) *
          (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ)) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun X _ ↦ ?_) (by positivity)
        by_cases hX : finrank F (S.1.map X.mulVecLin) = m ∧ finrank F (T.1.map X.mulVecLin) = ℓ
        · simp only [hX, and_self, ↓reduceIte, ← Finset.mul_sum]
          have hB' := (div_le_iff₀ hN2).mp (hB_exp X hX)
          have h1 := mul_le_mul_of_nonneg_left hB' (show 0 ≤ q ^ (Δ : ℤ) * q ^ (A X) by positivity)
          linarith
        · simp only [hX, ↓reduceIte, Finset.sum_const_zero]
          positivity
    _ = q ^ Δ * (1 + 8 * q ^ (-(Δ : ℤ))) *
        ((∑ X : Matrix (Fin d₁) (Fin n) F, q ^ (A X)) /
          (Fintype.card (Matrix (Fin d₁) (Fin n) F) : ℝ)) := by
        rw [zpow_natCast]
        have hfac :
            (∑ X : Matrix (Fin d₁) (Fin n) F,
              q ^ Δ * q ^ (A X) * (1 + 8 * q ^ (-(Δ : ℤ))) *
                (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ)) =
            (q ^ Δ * (1 + 8 * q ^ (-(Δ : ℤ))) * (∑ X : Matrix (Fin d₁) (Fin n) F, q ^ (A X))) *
              (Fintype.card (Matrix (Fin d₂) (Fin d₁) F) : ℝ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun X _ ↦ by ring
        rw [hfac, mul_div_mul_right _ _ hN2.ne', mul_div_assoc]
    _ ≤ q ^ Δ * (1 + 8 * q ^ (-(Δ : ℤ))) * (1 + 8 * q ^ (-(Δ : ℤ))) :=
        mul_le_mul_of_nonneg_left hA_exp (by positivity)
    _ = q ^ Δ * (1 + 8 * q ^ (-(Δ : ℤ))) ^ 2 := by ring

/-- **Low-bias expectation bound (large intersection)** (`lem:low-bias-expectation` (2),
`ff-rank.tex:5645`): if `dim(S ∩ T) ≥ r + 1`, then
`E[Z q^{min(dim(S' ∩ T'), Δ + 1)}] ≥ q^{Δ + 1} (1 - 16 q^{-(Δ + 1)})`. -/
theorem expect_pow_inter_large (F : Type*) [Field F] [Fintype F]
    {n m ℓ r Δ : ℕ} (hr : r < min m ℓ) (hm : m ≤ n) (hℓ : ℓ ≤ n)
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ)
    (hinter : r + 1 ≤ finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F))) :
    let d₁ := m + ℓ - r + Δ
    let d₂ := m + ℓ - 2 * r + 3 * Δ
    let q : ℝ := (Fintype.card F : ℝ)
    q ^ (Δ + 1) * (1 - 16 * q ^ (-((Δ + 1 : ℕ) : ℤ))) ≤
      (∑ XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F,
          if subspacePreservesGood F S T XY.1 XY.2 then
            q ^ min (finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓
              (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
              Submodule F (Fin d₂ → F))) (Δ + 1)
          else 0) /
        (Fintype.card (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) : ℝ) := by
  classical
  intro d₁ d₂ q
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  have hterm (XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) :
      (if subspacePreservesGood F S T XY.1 XY.2 then q ^ (Δ + 1) else 0) =
      (if subspacePreservesGood F S T XY.1 XY.2 then
        q ^ min (finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓
          (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
          Submodule F (Fin d₂ → F))) (Δ + 1)
      else 0) := by
    by_cases hgood : subspacePreservesGood F S T XY.1 XY.2
    · simp only [hgood, ↓reduceIte]
      have ⟨_, _, hdim⟩ := subspacePreservesGood_dims F (by omega) S T hgood
      have hmapX : finrank F ((S.1 ⊔ T.1).map XY.1.mulVecLin) ≤
          finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) :=
        Submodule.finrank_map_le _ _
      have hmapY :
          finrank F ((orthComp (S.1.map XY.1.mulVecLin) ⊔
            orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin) ≤
          finrank F (orthComp (S.1.map XY.1.mulVecLin) ⊔ orthComp (T.1.map XY.1.mulVecLin) :
            Submodule F (Fin d₁ → F)) :=
        Submodule.finrank_map_le _ _
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq S.1 T.1
      rw [S.2, T.2] at hmod
      have hge : Δ + 1 ≤ finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓
          (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
          Submodule F (Fin d₂ → F)) := by
        dsimp only [d₁, d₂] at hdim hmapX hmapY ⊢
        omega
      rw [min_eq_right hge]
    · simp [hgood]
  simp_rw [← hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_comm _ (q ^ (Δ + 1)), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (prob_subspacePreservesGood_ge F (by omega) hm hℓ S T) (by positivity)

end SubspaceLargeError

end Papers.arxiv_2410_20094
