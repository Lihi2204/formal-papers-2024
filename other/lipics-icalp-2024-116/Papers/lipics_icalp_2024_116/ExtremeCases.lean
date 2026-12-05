module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Podolskii and Dmitrii Sluch,
   "One-Way Communication Complexity of Partial XOR Functions", lipics-icalp-2024-116, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.116. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_116.Equality
public import Papers.lipics_icalp_2024_116.Separations
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Section 6: Extreme Values of Complexity Measures

This module formalizes Section 6 (Theorems 32–36) of Podolskii & Sluch (ICALP 2024),
covering the boundary cases of small `D_cc^→(F)` and large `NADT^⊕(f)`:

- **Theorem 32** (`theorem32_oneWay_eq_one`): `D_cc^→(F) = 1 → NADT^⊕(f) = 1` for all partial
  functions `f`.
- **Theorem 33** (`theorem33_oneWay_eq_two`): if `D_cc^→(F) = 2` and `f` has fewer than
  `2^(n - 3)` undefined inputs, then `NADT^⊕(f) = 2`.
- **Theorem 34** (`theorem34_nadt_ge_pred`): if `NADT^⊕(f) ≥ n - 1`, then
  `D_cc^→(F) = NADT^⊕(f)`.
- **Theorem 35** (`theorem35_nadt_n_sub_2`): for `n ≥ 3`, `D_cc^→(F_{n-3}) ≤ n - ⌊log₂(n+1)⌋`,
  `NADT^⊕(f_{n-3}) = n - 2`, and `undefCount (f_{n-3}) = n(n + 1) / 2` (plus boundary witness
  `theorem35_needs_n_ge_3` at `n = 2`).
- **Theorem 36** (`theorem36_oneWay_le_seven`): for `n ≥ 32`, `D_cc^→(F_7) ≤ 7` and
  `NADT^⊕(f_7) = 8`, proved via a self-contained algebraic proof that the first-order
  Reed–Muller code `RM(1, 5)` has covering radius at most `12` (`rm15_covering_code`).
- Joint non-vacuity witnesses confirming that the hypotheses of the main theorems are
  jointly satisfiable on concrete partial XOR functions.
-/

@[expose] public section

namespace Papers.lipics_icalp_2024_116

open Cslib Cslib.BitString

/-! ### 1. Elementary Helpers on `BitString n` and Protocols -/

private lemma oneWayComplexity_eq_zero_of_const {n : ℕ} {f : PartialBoolFun n} (b : Bool)
    (hconst : ∀ x : BitString n, ∀ v : Bool, f x = some v → v = b) :
    oneWayComplexity f = 0 := by
  let P : OneWayProtocol n 0 :=
    { alice := fun _ => fun i => Fin.elim0 i
      bob := fun _ _ => b }
  have hP : P.Computes f := by
    intro x y v hv
    exact (hconst (x + y) v hv).symm
  exact Nat.eq_zero_of_le_zero (oneWayComplexity_le P hP)

private lemma exists_false_and_true_of_oneWay_pos {n : ℕ} {f : PartialBoolFun n}
    (hpos : 0 < oneWayComplexity f) :
    (∃ x : BitString n, f x = some false) ∧ (∃ y : BitString n, f y = some true) := by
  constructor
  · by_contra hno
    push Not at hno
    have h0 := oneWayComplexity_eq_zero_of_const (f := f) true fun x v hv => by
      cases v
      · exact absurd hv (hno x)
      · rfl
    omega
  · by_contra hno
    push Not at hno
    have h0 := oneWayComplexity_eq_zero_of_const (f := f) false fun x v hv => by
      cases v
      · rfl
      · exact absurd hv (hno x)
    omega

private lemma card_bitString_image_add {n : ℕ} (v : BitString n) (S : Finset (BitString n)) :
    (S.image (fun x => v + x)).card = S.card :=
  Finset.card_image_of_injective S fun _ _ h => add_left_cancel h

private lemma dotProduct_comm_bitString {n : ℕ} (s x : BitString n) :
    dotProduct s x = dotProduct x s := by
  unfold dotProduct
  congr 1; funext i; exact Bool.and_comm (s i) (x i)

private lemma dotProduct_zero_left {n : ℕ} (x : BitString n) :
    dotProduct (0 : BitString n) x = false := by
  rw [dotProduct_comm_bitString]
  exact dotProduct_zero x

private lemma dotProduct_add_left {n : ℕ} (s t x : BitString n) :
    dotProduct (s + t) x = xor (dotProduct s x) (dotProduct t x) := by
  rw [dotProduct_comm_bitString, dotProduct_add,
    dotProduct_comm_bitString x s, dotProduct_comm_bitString x t]
  rfl

/-- The hyperplane `{x : BitString n | s · x = false}` as a `Bool`-submodule. -/
private def hyperplane {n : ℕ} (s : BitString n) : Submodule Bool (BitString n) where
  carrier := {x : BitString n | dotProduct s x = false}
  zero_mem' := dotProduct_zero s
  add_mem' {x y} hx hy := by
    change dotProduct s (x + y) = false
    rw [dotProduct_add, hx, hy]; rfl
  smul_mem' c {x} hx := by
    cases c
    · change dotProduct s 0 = false; exact dotProduct_zero s
    · change dotProduct s x = false; exact hx

lemma dotProduct_eq_zero_iff_zmod {n : ℕ} (s x : BitString n) :
    dotProduct s x = false ↔
      (∑ i : Fin n, (if s i then (1 : ZMod 2) else 0) *
        (if x i then (1 : ZMod 2) else 0)) = 0 := by
  have hsum : ∀ T : Finset (Fin n),
      (if (∑ i ∈ T, (s i && x i)) then (1 : ZMod 2) else 0) =
        ∑ i ∈ T, (if s i then (1 : ZMod 2) else 0) * (if x i then (1 : ZMod 2) else 0) := by
    intro T
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a T ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      change (if xor (s a && x a) (∑ i ∈ T, (s i && x i)) then (1 : ZMod 2) else 0) =
        (if s a then (1 : ZMod 2) else 0) * (if x a then (1 : ZMod 2) else 0) +
        (if (∑ i ∈ T, (s i && x i)) then (1 : ZMod 2) else 0)
      cases s a <;> cases x a <;> cases (∑ i ∈ T, (s i && x i)) <;> decide
  have h := hsum Finset.univ
  change (if dotProduct s x then (1 : ZMod 2) else 0) = _ at h
  rw [← h]
  cases dotProduct s x <;> decide

private lemma finrank_hyperplane {n : ℕ} {s : BitString n} (hs : s ≠ 0) :
    Module.finrank Bool (hyperplane s) = n - 1 := by
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => ∑ i : Fin n, (if s i then (1 : ZMod 2) else 0) * v i
      map_add' := fun u v => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hker : submoduleZModIso (Fin n) (hyperplane s) = LinearMap.ker φ := by
    ext v
    have hmem : v ∈ submoduleZModIso (Fin n) (hyperplane s) ↔
        (toZModSpace (Fin n)).symm v ∈ hyperplane s := by
      have h := toZModSpace_mem_submoduleZModIso (ι := Fin n) (V := hyperplane s)
        (x := (toZModSpace (Fin n)).symm v)
      rw [(toZModSpace (Fin n)).apply_symm_apply] at h
      exact h
    rw [hmem, LinearMap.mem_ker]
    change dotProduct s ((toZModSpace (Fin n)).symm v) = false ↔ φ v = 0
    have hdot := dotProduct_eq_zero_iff_zmod s ((toZModSpace (Fin n)).symm v)
    have hφ : φ v = ∑ i : Fin n,
        (if s i then (1 : ZMod 2) else 0) *
          (if (toZModSpace (Fin n)).symm v i then (1 : ZMod 2) else 0) := by
      change ∑ i : Fin n, (if s i then (1 : ZMod 2) else 0) * v i = _
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hvi := congrFun ((toZModSpace (Fin n)).apply_symm_apply v) i
      rw [toZModSpace_apply] at hvi
      rw [← hvi]
      cases ((toZModSpace (Fin n)).symm v) i <;> rfl
    rw [hφ]
    exact hdot
  have hsurj : LinearMap.range φ = ⊤ := by
    have hex : ∃ i : Fin n, s i = true := by
      by_contra hall
      push Not at hall
      apply hs; funext i
      cases hsi : s i
      · rfl
      · exact absurd hsi (hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [eq_top_iff]
    intro c _
    refine ⟨Pi.single i₀ c, ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  rw [← finrank_submoduleZModIso (ι := Fin n), hker]
  omega

private lemma card_hyperplane {n : ℕ} {s : BitString n} (hs : s ≠ 0) :
    (Finset.univ.filter fun x : BitString n => dotProduct s x = false).card = 2 ^ (n - 1) := by
  classical
  have h := card_filter_mem_submodule (hyperplane s)
  rw [finrank_hyperplane hs] at h
  convert h using 2
  ext x; simp [hyperplane]

lemma card_not_hyperplane {n : ℕ} {s : BitString n} (hs : s ≠ 0) :
    (Finset.univ.filter fun x : BitString n => dotProduct s x = true).card = 2 ^ (n - 1) := by
  have h1 : (Finset.univ.filter fun x : BitString n => dotProduct s x = true).card +
      (Finset.univ.filter fun x : BitString n => dotProduct s x = false).card = 2 ^ n := by
    have hfilt : (Finset.univ.filter fun x : BitString n => dotProduct s x = false) =
        Finset.univ.filter fun x : BitString n => ¬ (dotProduct s x = true) := by
      refine Finset.filter_congr fun x _ => ?_
      cases dotProduct s x <;> simp
    rw [hfilt, Finset.card_filter_add_card_filter_not, card_bitString_univ]
  have h2 := card_hyperplane hs
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hs (funext fun i => Fin.elim0 i)
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_two]
  omega

/-! ### 2. Walsh–Hadamard Characters and Parseval / Convolution Identities -/

/-- Integer Walsh–Hadamard character `χ_s(x) = (-1)^{s · x} ∈ {-1, 1}`. -/
def whCharInt {n : ℕ} (s x : BitString n) : ℤ :=
  if dotProduct s x then -1 else 1

lemma whCharInt_apply {n : ℕ} (s x : BitString n) :
    whCharInt s x = if dotProduct s x then -1 else 1 := rfl

lemma whCharInt_of_false {n : ℕ} {s x : BitString n} (h : dotProduct s x = false) :
    whCharInt s x = 1 := by
  simp [whCharInt, h]

lemma whCharInt_of_true {n : ℕ} {s x : BitString n} (h : dotProduct s x = true) :
    whCharInt s x = -1 := by
  simp [whCharInt, h]

private lemma whCharInt_comm {n : ℕ} (s x : BitString n) :
    whCharInt s x = whCharInt x s := by
  simp only [whCharInt, dotProduct_comm_bitString]

lemma whCharInt_zero_left {n : ℕ} (x : BitString n) :
    whCharInt (0 : BitString n) x = 1 := by
  simp [whCharInt]

private lemma whCharInt_zero_right {n : ℕ} (s : BitString n) :
    whCharInt s (0 : BitString n) = 1 := by
  simp [whCharInt, dotProduct_zero]

private lemma whCharInt_add_right {n : ℕ} (s x y : BitString n) :
    whCharInt s (x + y) = whCharInt s x * whCharInt s y := by
  simp only [whCharInt, dotProduct_add]
  cases dotProduct s x <;> cases dotProduct s y <;> decide

lemma whCharInt_add_left {n : ℕ} (s t x : BitString n) :
    whCharInt (s + t) x = whCharInt s x * whCharInt t x := by
  rw [whCharInt_comm, whCharInt_add_right, whCharInt_comm s x, whCharInt_comm t x]

lemma whCharInt_mul_self {n : ℕ} (s x : BitString n) :
    whCharInt s x * whCharInt s x = 1 := by
  simp only [whCharInt]
  cases dotProduct s x <;> norm_num

lemma sum_whCharInt {n : ℕ} (s : BitString n) :
    ∑ x : BitString n, whCharInt s x = if s = 0 then (2 ^ n : ℤ) else 0 := by
  by_cases hs : s = 0
  · subst hs
    simp [whCharInt_zero_left]
  · rw [ite_eq_right (by intro h; exact absurd h hs)]
    have hsplit : ∑ x : BitString n, whCharInt s x =
        ∑ x ∈ Finset.univ.filter (fun x => dotProduct s x = false), (1 : ℤ) +
        ∑ x ∈ Finset.univ.filter (fun x => dotProduct s x = true), (-1 : ℤ) := by
      have hunion : (Finset.univ : Finset (BitString n)) =
          (Finset.univ.filter fun x => dotProduct s x = false) ∪
          (Finset.univ.filter fun x => dotProduct s x = true) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        cases dotProduct s x <;> simp
      have hdisj : Disjoint
          (Finset.univ.filter fun x : BitString n => dotProduct s x = false)
          (Finset.univ.filter fun x : BitString n => dotProduct s x = true) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        rw [hx1] at hx2; exact Bool.false_ne_true hx2
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp [whCharInt, (Finset.mem_filter.mp hx).2]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp [whCharInt, (Finset.mem_filter.mp hx).2]
    rw [hsplit, Finset.sum_const, Finset.sum_const, card_hyperplane hs, card_not_hyperplane hs]
    simp

private lemma sum_whCharInt_dual {n : ℕ} (x : BitString n) :
    ∑ s : BitString n, whCharInt s x = if x = 0 then (2 ^ n : ℤ) else 0 := by
  simpa only [whCharInt_comm] using sum_whCharInt x

lemma whInt_parseval {n : ℕ} (g : BitString n → ℤ) :
    ∑ s : BitString n, (∑ x : BitString n, g x * whCharInt s x) ^ 2 =
      (2 ^ n : ℤ) * ∑ x : BitString n, (g x) ^ 2 := by
  have hexp : ∀ s : BitString n,
      (∑ x : BitString n, g x * whCharInt s x) ^ 2 =
        ∑ x : BitString n, ∑ y : BitString n, g x * g y * whCharInt s (x + y) := by
    intro s
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [whCharInt_add_right]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hinner : ∀ y : BitString n,
      (∑ s : BitString n, g x * g y * whCharInt s (x + y)) =
        g x * g y * (if x + y = 0 then (2 ^ n : ℤ) else 0) := by
    intro y
    rw [← Finset.mul_sum, sum_whCharInt_dual]
  simp_rw [hinner]
  rw [Finset.sum_eq_single x]
  · rw [bitString_add_self]; simp; ring
  · intro y _ hyx
    have hne : x + y ≠ 0 := fun h0 => hyx (by
      calc y = x + (x + y) := by rw [← add_assoc, bitString_add_self, zero_add]
        _ = x + 0 := by rw [h0]
        _ = x := add_zero x)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

lemma whInt_inversion {n : ℕ} (g : BitString n → ℤ) (x : BitString n) :
    ∑ s : BitString n, (∑ y : BitString n, g y * whCharInt s y) * whCharInt s x =
      (2 ^ n : ℤ) * g x := by
  have hexp : ∀ s : BitString n,
      (∑ y : BitString n, g y * whCharInt s y) * whCharInt s x =
        ∑ y : BitString n, g y * whCharInt s (y + x) := by
    intro s
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [whCharInt_add_right]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ y : BitString n,
      ∑ s : BitString n, g y * whCharInt s (y + x) =
        g y * (if y + x = 0 then (2 ^ n : ℤ) else 0) := by
    intro y
    rw [← Finset.mul_sum, sum_whCharInt_dual]
  simp_rw [hinner]
  rw [Finset.sum_eq_single x]
  · rw [bitString_add_self]; simp; ring
  · intro y _ hyx
    have hne : y + x ≠ 0 := fun h0 => hyx (by
      calc y = (y + x) + x := by rw [add_assoc, bitString_add_self, add_zero]
        _ = 0 + x := by rw [h0]
        _ = x := zero_add x)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma whInt_convolution {n : ℕ} (f g h : BitString n → ℤ) :
    ∑ s : BitString n,
        (∑ x : BitString n, f x * whCharInt s x) *
        (∑ y : BitString n, g y * whCharInt s y) *
        (∑ z : BitString n, h z * whCharInt s z) =
      (2 ^ n : ℤ) * ∑ x : BitString n, ∑ y : BitString n, f x * g y * h (x + y) := by
  have hexp : ∀ s : BitString n,
      (∑ x : BitString n, f x * whCharInt s x) *
      (∑ y : BitString n, g y * whCharInt s y) *
      (∑ z : BitString n, h z * whCharInt s z) =
        ∑ x : BitString n, ∑ y : BitString n, ∑ z : BitString n,
          f x * g y * h z * whCharInt s (x + y + z) := by
    intro s
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [whCharInt_add_right, whCharInt_add_right]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
    arg 2; ext y
    rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hinner : ∀ z : BitString n,
      ∑ s : BitString n, f x * g y * h z * whCharInt s (x + y + z) =
        f x * g y * h z * (if x + y + z = 0 then (2 ^ n : ℤ) else 0) := by
    intro z
    rw [← Finset.mul_sum, sum_whCharInt_dual]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (x + y)]
  · rw [bitString_add_self]; simp; ring
  · intro z _ hz
    have hne : x + y + z ≠ 0 := fun h0 => hz (by
      calc z = (x + y) + (x + y + z) := by rw [← add_assoc, bitString_add_self, zero_add]
        _ = (x + y) + 0 := by rw [h0]
        _ = x + y := add_zero _)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ (x + y)) h

/-! ### 3. Theorem 32: `D_cc^→(F) = 1 → NADT^⊕(f) = 1` -/

/-- **Theorem 32**: For any partial Boolean function `f : {0, 1}^n → {0, 1, ⊥}`,
if `D_cc^→(F) = 1`, then `NADT^⊕(f) = 1`. -/
theorem theorem32_oneWay_eq_one {n : ℕ} {f : PartialBoolFun n}
    (hcc : oneWayComplexity f = 1) :
    nadtComplexity f = 1 := by
  classical
  have hge : 1 ≤ nadtComplexity f := hcc ▸ oneWayComplexity_le_nadtComplexity f
  refine le_antisymm ?_ hge
  have hexP : ∃ P : OneWayProtocol n 1, P.Computes f :=
    hcc ▸ exists_oneWayProtocol_of_oneWayComplexity f
  obtain ⟨P, hP⟩ := hexP
  obtain ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩⟩ :=
    exists_false_and_true_of_oneWay_pos (by omega : 0 < oneWayComplexity f)
  -- For any `u` with `f u = some false` and `v` with `f v = some true`, `u + v` is not a good
  -- shift,
  -- hence shifting by `u + v` swaps the two 1-bit fibers of `P.alice`.
  have hswap : ∀ u v : BitString n, f u = some false → f v = some true →
      ∀ x : BitString n, P.alice (x + (u + v)) 0 = !(P.alice x 0) := by
    intro u v hu hv x
    have hng : ¬ IsGoodShift P.alice (u + v) := by
      intro hg
      have heq := eq_of_isGoodShift hP hg hu hv
      exact Bool.false_ne_true heq
    have hne : P.alice x ≠ P.alice (x + (u + v)) := by
      intro heq
      exact hng ⟨x, x + (u + v), by rw [← add_assoc, bitString_add_self, zero_add], heq⟩
    have hne0 : P.alice x 0 ≠ P.alice (x + (u + v)) 0 := by
      intro h0
      apply hne; funext i
      have hi : i = 0 := Fin.eq_zero i
      rw [hi]; exact h0
    cases h1 : P.alice x 0 <;> cases h2 : P.alice (x + (u + v)) 0 <;> simp_all
  -- Define the stabilizer subspace `L` of the 0-fiber of `P.alice`.
  let L : Submodule Bool (BitString n) :=
    { carrier := {g : BitString n | ∀ x : BitString n, P.alice (x + g) 0 = P.alice x 0}
      zero_mem' := fun x => by simp
      add_mem' := fun {g₁ g₂} hg₁ hg₂ x => by
        change P.alice (x + (g₁ + g₂)) 0 = P.alice x 0
        rw [← add_assoc, hg₂ (x + g₁), hg₁ x]
      smul_mem' := fun c {g} hg => by
        cases c
        · intro x; change P.alice (x + 0) 0 = P.alice x 0; simp
        · exact hg }
  let s₀ : BitString n := a₀ + a₁
  have hs₀_not_mem : s₀ ∉ L := by
    intro hmem
    have h1 := hmem 0
    have h2 := hswap a₀ a₁ ha₀ ha₁ 0
    rw [h1] at h2
    cases h3 : P.alice 0 0 <;> simp [h3] at h2
  -- Extend `L` to a hyperplane `W` not containing `s₀` via a complement in `Fin n → ZMod 2`.
  let LZ : Submodule (ZMod 2) (Fin n → ZMod 2) := submoduleZModIso (Fin n) L
  let s₀Z : Fin n → ZMod 2 := toZModSpace (Fin n) s₀
  have hs₀Z_not_mem : s₀Z ∉ LZ := fun h => hs₀_not_mem (toZModSpace_mem_submoduleZModIso.mp h)
  obtain ⟨M, hM⟩ := Submodule.exists_isCompl (LZ ⊔ Submodule.span (ZMod 2) {s₀Z})
  let WZ : Submodule (ZMod 2) (Fin n → ZMod 2) := LZ ⊔ M
  have hs₀Z_not_WZ : s₀Z ∉ WZ := by
    intro hmem
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨l, hl, m, hm, heq⟩
    have hm_in : m ∈ LZ ⊔ Submodule.span (ZMod 2) {s₀Z} := by
      have hm_eq : m = s₀Z - l := eq_sub_of_add_eq' heq
      rw [hm_eq]
      exact Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left hl)
    have hm0 : m = 0 := by
      have := hM.disjoint.le_bot ⟨hm_in, hm⟩
      simpa using this
    rw [hm0, add_zero] at heq
    exact hs₀Z_not_mem (heq ▸ hl)
  have hcompl_WZ : IsCompl WZ (Submodule.span (ZMod 2) {s₀Z}) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro v ⟨hvW, hvS⟩
      change v ∈ Submodule.span (ZMod 2) {s₀Z} at hvS
      rw [Submodule.mem_span_singleton] at hvS
      rcases hvS with ⟨c, rfl⟩
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · have hc1 : c = 1 := by
          have hlt := c.val_lt
          have hv0 : c.val ≠ 0 := fun hv => hc (by
            have h := ZMod.natCast_zmod_val c; rw [hv] at h; simpa using h.symm)
          have hv1 : c.val = 1 := by omega
          have h := ZMod.natCast_zmod_val c; rw [hv1] at h; simpa using h.symm
        rw [hc1, one_smul] at hvW
        exact absurd hvW hs₀Z_not_WZ
    · rw [codisjoint_iff]
      calc
        WZ ⊔ Submodule.span (ZMod 2) {s₀Z}
            = (LZ ⊔ M) ⊔ Submodule.span (ZMod 2) {s₀Z} := rfl
        _ = (LZ ⊔ Submodule.span (ZMod 2) {s₀Z}) ⊔ M := by ac_rfl
        _ = ⊤ := hM.sup_eq_top
  have hdim_span : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {s₀Z}) = 1 := by
    refine finrank_span_singleton ?_
    intro h0; exact hs₀Z_not_mem (h0 ▸ LZ.zero_mem)
  have hdim_WZ : Module.finrank (ZMod 2) WZ = n - 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl_WZ
    rw [hdim_span, Module.finrank_fin_fun] at hadd
    omega
  let W : Submodule Bool (BitString n) := (submoduleZModIso (Fin n)).symm WZ
  have hdim_W : Module.finrank Bool W = n - 1 := by
    rw [← finrank_submoduleZModIso (ι := Fin n) W]
    change Module.finrank (ZMod 2)
      ((submoduleZModIso (Fin n)) ((submoduleZModIso (Fin n)).symm WZ)) =
      n - 1
    rw [(submoduleZModIso (Fin n)).apply_symm_apply]
    exact hdim_WZ
  have hLW : L ≤ W := by
    intro g hg
    change g ∈ (submoduleZModIso (Fin n)).symm WZ
    rw [← toZModSpace_mem_submoduleZModIso, (submoduleZModIso (Fin n)).apply_symm_apply]
    exact Submodule.mem_sup_left (toZModSpace_mem_submoduleZModIso.mpr hg)
  have hs₀_not_W : s₀ ∉ W := by
    intro hmem
    have := toZModSpace_mem_submoduleZModIso.mpr hmem
    change s₀Z ∈ (submoduleZModIso (Fin n)) ((submoduleZModIso (Fin n)).symm WZ) at this
    rw [(submoduleZModIso (Fin n)).apply_symm_apply] at this
    exact hs₀Z_not_WZ this
  -- Show `ConstOnCosets f W`: if `u + v ∈ W`, then `f u = f v`.
  have hconst : ConstOnCosets f W := by
    intro u v huv bu bv hfu hfv
    cases bu <;> cases bv
    · rfl
    · exfalso
      have hmemL : (u + v) + s₀ ∈ L := by
        intro x
        rw [← add_assoc, hswap a₀ a₁ ha₀ ha₁ (x + (u + v)), hswap u v hfu hfv x, Bool.not_not]
      have hmemW : (u + v) + s₀ ∈ W := hLW hmemL
      have hs₀W : s₀ ∈ W := by
        have hsum : (u + v) + ((u + v) + s₀) ∈ W := W.add_mem huv hmemW
        have hcancel : (u + v) + ((u + v) + s₀) = s₀ := by
          rw [← add_assoc, bitString_add_self, zero_add]
        rwa [hcancel] at hsum
      exact hs₀_not_W hs₀W
    · exfalso
      have hmemL : (v + u) + s₀ ∈ L := by
        intro x
        rw [← add_assoc, hswap a₀ a₁ ha₀ ha₁ (x + (v + u)), hswap v u hfv hfu x, Bool.not_not]
      have hmemW : (v + u) + s₀ ∈ W := hLW hmemL
      have huv' : v + u ∈ W := by rwa [add_comm]
      have hs₀W : s₀ ∈ W := by
        have hsum : (v + u) + ((v + u) + s₀) ∈ W := W.add_mem huv' hmemW
        have hcancel : (v + u) + ((v + u) + s₀) = s₀ := by
          rw [← add_assoc, bitString_add_self, zero_add]
        rwa [hcancel] at hsum
      exact hs₀_not_W hs₀W
    · rfl
  have hn1 : 1 ≤ n := by
    have := oneWayComplexity_le_self f; omega
  exact (nadtComplexity_le_of_constOnCosets (p := 1) W (by omega) hconst)

/-! ### 4. Theorem 33: `D_cc^→(F) = 2` with `< 2^(n - 3)` Undefined Inputs -/

/-- **Freiman `3/2` lemma in `(ℤ/2ℤ)^n`**: if `S ⊆ BitString n` satisfies
`2 * |(S + S)| < 3 * |S|`, then `S + S` is closed under addition (hence a linear subspace). -/
private lemma sumset_add_closed_of_small_doubling {n : ℕ} {S : Finset (BitString n)}
    (hsmall : 2 * (S.biUnion fun a => S.image fun b => a + b).card < 3 * S.card) :
    let D := S.biUnion fun a => S.image fun b => a + b
    ∀ u ∈ D, ∀ v ∈ D, u + v ∈ D := by
  classical
  intro D u hu v hv
  have hlarge : ∀ w ∈ D,
      2 * S.card ≤ (S ∩ S.image (fun x => w + x)).card + D.card := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨a, ha, hwa⟩
    rcases Finset.mem_image.mp hwa with ⟨b, hb, rfl⟩
    let T₁ := S.image fun x => a + x
    let T₂ := S.image fun x => b + x
    have hT₁_sub : T₁ ⊆ D := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    have hT₂_sub : T₂ ⊆ D := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    have hunion_le : (T₁ ∪ T₂).card ≤ D.card :=
      Finset.card_le_card (Finset.union_subset hT₁_sub hT₂_sub)
    have hcard_eq : (T₁ ∩ T₂).card = (S ∩ S.image fun x => (a + b) + x).card := by
      have hshift : (T₁ ∩ T₂).image (fun z => a + z) = S ∩ S.image (fun x => (a + b) + x) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_inter, T₁, T₂]
        constructor
        · rintro ⟨w, ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyw⟩⟩, rfl⟩
          refine ⟨by simpa only [← add_assoc, bitString_add_self, zero_add] using hx,
            y, hy, ?_⟩
          calc (a + b) + y = a + (b + y) := add_assoc a b y
            _ = a + (a + x) := by rw [hyw]
        · rintro ⟨hzS, y, hyS, rfl⟩
          refine ⟨b + y, ⟨⟨(a + b) + y, hzS, ?_⟩, ⟨y, hyS, rfl⟩⟩, ?_⟩
          · rw [← add_assoc, ← add_assoc, bitString_add_self, zero_add]
          · rw [add_assoc]
      rw [← hshift, card_bitString_image_add]
    have hiu := Finset.card_union_add_card_inter T₁ T₂
    rw [card_bitString_image_add, card_bitString_image_add, hcard_eq] at hiu
    omega
  have hu_ge := hlarge u hu
  have hv_ge := hlarge v hv
  let I₁ := S ∩ S.image (fun x => u + x)
  let I₂ := S ∩ S.image (fun x => v + x)
  have hI_union : (I₁ ∪ I₂).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hI_inter : 0 < (I₁ ∩ I₂).card := by
    have := Finset.card_union_add_card_inter I₁ I₂
    dsimp only [D, I₁, I₂] at *
    omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hI_inter
  rcases Finset.mem_inter.mp hs with ⟨hs1, hs2⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hs1).2 with ⟨x₁, hx₁, hux₁⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hs2).2 with ⟨x₂, hx₂, hvx₂⟩
  have huv_eq : x₁ + x₂ = u + v := by
    have h1 : u + x₁ = v + x₂ := hux₁.trans hvx₂.symm
    have h2 : (u + x₁) + (u + x₂) = (v + x₂) + (u + x₂) := congrArg (· + (u + x₂)) h1
    have hL : (u + x₁) + (u + x₂) = x₁ + x₂ := by
      calc (u + x₁) + (u + x₂) = (u + u) + (x₁ + x₂) := by abel
        _ = 0 + (x₁ + x₂) := by rw [bitString_add_self]
        _ = x₁ + x₂ := zero_add _
    have hR : (v + x₂) + (u + x₂) = u + v := by
      calc (v + x₂) + (u + x₂) = (u + v) + (x₂ + x₂) := by abel
        _ = (u + v) + 0 := by rw [bitString_add_self]
        _ = u + v := add_zero _
    rw [hL, hR] at h2
    exact h2
  rw [← huv_eq]
  exact Finset.mem_biUnion.mpr ⟨x₁, hx₁, Finset.mem_image.mpr ⟨x₂, hx₂, rfl⟩⟩

/-- If `h : BitString n → BitString 2` (`n ≥ 3`) is NOT a coset partition of an
`(n - 2)`-dimensional subspace, then `|goodShifts h| ≥ 3 * 2^(n - 3)`. -/
private lemma card_goodShifts_ge_three_mul_of_two_bits {n : ℕ} (hn : 3 ≤ n)
    (h : BitString n → BitString 2)
    (hncos : ¬ ∃ L : Submodule Bool (BitString n),
      Module.finrank Bool L = n - 2 ∧ IsCosetPartition h L) :
    3 * 2 ^ (n - 3) ≤ (Finset.univ.filter fun d : BitString n => IsGoodShift h d).card := by
  classical
  let D : Finset (BitString n) := Finset.univ.filter fun d => IsGoodShift h d
  let fiber : BitString 2 → Finset (BitString n) := fun a => Finset.univ.filter fun x => h x = a
  have hsum_fibers : ∑ a : BitString 2, (fiber a).card = 2 ^ n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := h)
      (s := (Finset.univ : Finset (BitString n))) (t := (Finset.univ : Finset (BitString 2)))
      (fun _ _ => Finset.mem_univ _)
    rw [card_bitString_univ] at h1
    exact h1.symm
  have hsumset_sub : ∀ a : BitString 2,
      ((fiber a).biUnion fun x => (fiber a).image fun y => x + y) ⊆ D := by
    intro a z hz
    rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hzx⟩
    rcases Finset.mem_image.mp hzx with ⟨y, hy, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, rfl, ?_⟩
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have hpow_split : 2 ^ n = 4 * 2 ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    ring
  have hpow23 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, mul_comm]
  -- Case 1: some fiber has `|(fiber a) + (fiber a)| ≥ 3 * 2^(n - 3)`.
  by_cases hbig : ∃ a : BitString 2,
      3 * 2 ^ (n - 3) ≤ ((fiber a).biUnion fun x => (fiber a).image fun y => x + y).card
  · obtain ⟨a, ha⟩ := hbig
    exact ha.trans (Finset.card_le_card (hsumset_sub a))
  · push Not at hbig
    -- Every fiber `S = fiber a` has `|S + S| < 3 * 2^(n - 3)`.
    have hle : ∀ a : BitString 2, (fiber a).card ≤ 2 ^ (n - 2) := by
      intro a
      by_contra hgt
      push Not at hgt
      let S := fiber a
      let SS := S.biUnion fun x => S.image fun y => x + y
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by
        have hpos : 0 < 2 ^ (n - 2) := by positivity
        dsimp only [S]; omega)
      have hsmall : 2 * SS.card < 3 * S.card := by
        have hlt := hbig a
        dsimp only [S, SS]; omega
      have hclosed := sumset_add_closed_of_small_doubling hsmall
      have hzero : (0 : BitString n) ∈ SS := by
        obtain ⟨x, hx⟩ := hS_ne
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨x, hx, bitString_add_self x⟩⟩
      let L : Submodule Bool (BitString n) :=
        { carrier := (SS : Set (BitString n))
          zero_mem' := hzero
          add_mem' := fun hx hy => hclosed _ hx _ hy
          smul_mem' := fun c {x} hx => by
            cases c
            · change (0 : BitString n) ∈ SS; exact hzero
            · exact hx }
      have hLcard : SS.card = 2 ^ Module.finrank Bool L := by
        have hfilt := card_filter_mem_submodule L
        have heq : (Finset.univ.filter fun x : BitString n => x ∈ L) = SS := by
          ext x; simp [L]
        rw [heq] at hfilt; exact hfilt
      have hS_le_SS : S.card ≤ SS.card := by
        obtain ⟨x₀, hx₀⟩ := hS_ne
        calc S.card = (S.image fun y => x₀ + y).card := (card_bitString_image_add x₀ S).symm
          _ ≤ SS.card := Finset.card_le_card fun z hz =>
              Finset.mem_biUnion.mpr ⟨x₀, hx₀, hz⟩
      have hdim_gt : n - 2 < Module.finrank Bool L := by
        by_contra hle_d
        push Not at hle_d
        have hpow_le : 2 ^ Module.finrank Bool L ≤ 2 ^ (n - 2) :=
          Nat.pow_le_pow_right (by norm_num) hle_d
        dsimp only [S, SS] at *; omega
      have hSS_ge : 2 ^ (n - 1) ≤ SS.card := by
        rw [hLcard]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow13 : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
        conv_lhs => rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
        rw [mul_comm]; norm_num
      have hlt := hbig a
      dsimp only [S, SS] at *; omega
    -- Since `∑ a : BitString 2, |fiber a| = 4 * 2^(n - 2)` and `|BitString 2| = 4`,
    -- EVERY fiber has size EXACTLY `2^(n - 2)`.
    have heq_all : ∀ a : BitString 2, (fiber a).card = 2 ^ (n - 2) := by
      intro a
      by_contra hne
      have hlt : (fiber a).card < 2 ^ (n - 2) := lt_of_le_of_ne (hle a) hne
      have hsum_lt : ∑ b : BitString 2, (fiber b).card < ∑ _b : BitString 2, 2 ^ (n - 2) :=
        Finset.sum_lt_sum (fun b _ => hle b) ⟨a, Finset.mem_univ a, hlt⟩
      simp only [Finset.sum_const, card_bitString_univ, smul_eq_mul] at hsum_lt
      omega
    -- For every `a : BitString 2`, `S + S` is a subspace `L a` of dimension `n - 2`.
    have hsub_of_fiber : ∀ a : BitString 2,
        ∃ L : Submodule Bool (BitString n),
          Module.finrank Bool L = n - 2 ∧
          (∀ z : BitString n, z ∈ L ↔
            z ∈ ((fiber a).biUnion fun x => (fiber a).image fun y => x + y)) := by
      intro a
      let S := fiber a
      let SS := S.biUnion fun x => S.image fun y => x + y
      have hScard : S.card = 2 ^ (n - 2) := heq_all a
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; positivity)
      have hsmall : 2 * SS.card < 3 * S.card := by
        have hlt := hbig a
        dsimp only [S, SS] at *; omega
      have hclosed := sumset_add_closed_of_small_doubling hsmall
      have hzero : (0 : BitString n) ∈ SS := by
        obtain ⟨x, hx⟩ := hS_ne
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨x, hx, bitString_add_self x⟩⟩
      let L : Submodule Bool (BitString n) :=
        { carrier := (SS : Set (BitString n))
          zero_mem' := hzero
          add_mem' := fun hx hy => hclosed _ hx _ hy
          smul_mem' := fun c {x} hx => by
            cases c
            · change (0 : BitString n) ∈ SS; exact hzero
            · exact hx }
      have hLcard : SS.card = 2 ^ Module.finrank Bool L := by
        have hfilt := card_filter_mem_submodule L
        have heq : (Finset.univ.filter fun x : BitString n => x ∈ L) = SS := by
          ext x; simp [L]
        rw [heq] at hfilt; exact hfilt
      have hS_le_SS : S.card ≤ SS.card := by
        obtain ⟨x₀, hx₀⟩ := hS_ne
        calc S.card = (S.image fun y => x₀ + y).card := (card_bitString_image_add x₀ S).symm
          _ ≤ SS.card := Finset.card_le_card fun z hz =>
              Finset.mem_biUnion.mpr ⟨x₀, hx₀, hz⟩
      have hdim_ge : n - 2 ≤ Module.finrank Bool L := by
        by_contra hlt_d
        push Not at hlt_d
        have hpow_lt : 2 ^ Module.finrank Bool L < 2 ^ (n - 2) :=
          Nat.pow_lt_pow_right (by norm_num) hlt_d
        omega
      have hdim_le : Module.finrank Bool L ≤ n - 2 := by
        by_contra hgt_d
        push Not at hgt_d
        have hSS_ge : 2 ^ (n - 1) ≤ SS.card := by
          rw [hLcard]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpow13 : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
          conv_lhs => rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
          rw [mul_comm]; norm_num
        have hlt := hbig a
        dsimp only [S, SS] at *; omega
      exact ⟨L, by omega, fun _ => Iff.rfl⟩
    let Lf : BitString 2 → Submodule Bool (BitString n) := fun a => (hsub_of_fiber a).choose
    have hLf_dim : ∀ a, Module.finrank Bool (Lf a) = n - 2 :=
      fun a => (hsub_of_fiber a).choose_spec.1
    have hLf_mem : ∀ a z, z ∈ Lf a ↔
        z ∈ ((fiber a).biUnion fun x => (fiber a).image fun y => x + y) :=
      fun a => (hsub_of_fiber a).choose_spec.2
    -- Not all `Lf a` can be equal (otherwise `h` is a coset partition of `Lf 0`).
    have hnot_all_eq : ∃ a b : BitString 2, Lf a ≠ Lf b := by
      by_contra hall
      push Not at hall
      apply hncos
      refine ⟨Lf 0, hLf_dim 0, ?_⟩
      intro x y
      constructor
      · intro hxy
        have hmem : x + y ∈ Lf (h x) := by
          rw [hLf_mem]
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩, rfl⟩⟩
        rwa [hall (h x) 0] at hmem
      · intro hxy
        have hsub_cos : fiber (h x) ⊆ Finset.univ.filter (fun z => z + x ∈ Lf 0) := by
          intro z hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hall (h x) 0, hLf_mem]
          exact Finset.mem_biUnion.mpr ⟨z, hz,
            Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
        have hcard_cos : (Finset.univ.filter fun z : BitString n => z + x ∈ Lf 0).card =
            2 ^ (n - 2) := by
          rw [card_coset (Lf 0) x, hLf_dim 0]
        have heq_cos : fiber (h x) = Finset.univ.filter fun z => z + x ∈ Lf 0 :=
          Finset.eq_of_subset_of_card_le hsub_cos (by rw [heq_all, hcard_cos])
        have hy_mem : y ∈ fiber (h x) := by
          rw [heq_cos]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rwa [add_comm]
        exact (Finset.mem_filter.mp hy_mem).2.symm
    obtain ⟨a, b, hab⟩ := hnot_all_eq
    let Fa : Finset (BitString n) := Finset.univ.filter fun z => z ∈ Lf a
    let Fb : Finset (BitString n) := Finset.univ.filter fun z => z ∈ Lf b
    have hFa_sub : Fa ⊆ D :=
      fun z hz => hsumset_sub a ((hLf_mem a z).mp (Finset.mem_filter.mp hz).2)
    have hFb_sub : Fb ⊆ D :=
      fun z hz => hsumset_sub b ((hLf_mem b z).mp (Finset.mem_filter.mp hz).2)
    have hFa_card : Fa.card = 2 ^ (n - 2) := by
      rw [card_filter_mem_submodule, hLf_dim a]
    have hFb_card : Fb.card = 2 ^ (n - 2) := by
      rw [card_filter_mem_submodule, hLf_dim b]
    have hInter_lt :
        Module.finrank Bool ((Lf a ⊓ Lf b : Submodule Bool (BitString n))) < n - 2 := by
      by_contra hge
      push Not at hge
      have hle_a : Module.finrank Bool ((Lf a ⊓ Lf b : Submodule Bool (BitString n))) ≤
          Module.finrank Bool (Lf a) := by
        rw [← finrank_submoduleZModIso, ← finrank_submoduleZModIso]
        exact Submodule.finrank_mono ((submoduleZModIso (Fin n)).monotone inf_le_left)
      have hle_b : Module.finrank Bool ((Lf a ⊓ Lf b : Submodule Bool (BitString n))) ≤
          Module.finrank Bool (Lf b) := by
        rw [← finrank_submoduleZModIso, ← finrank_submoduleZModIso]
        exact Submodule.finrank_mono ((submoduleZModIso (Fin n)).monotone inf_le_right)
      have heq_dim_a : Module.finrank Bool (Lf a ⊓ Lf b : Submodule Bool (BitString n)) =
          Module.finrank Bool (Lf a) :=
        le_antisymm hle_a (by rw [hLf_dim a]; exact hge)
      have heq_dim_b : Module.finrank Bool (Lf a ⊓ Lf b : Submodule Bool (BitString n)) =
          Module.finrank Bool (Lf b) :=
        le_antisymm hle_b (by rw [hLf_dim b]; exact hge)
      have heq_a : Lf a ⊓ Lf b = Lf a := by
        refine (submoduleZModIso (Fin n)).injective ?_
        apply Submodule.eq_of_le_of_finrank_eq
          ((submoduleZModIso (Fin n)).monotone inf_le_left)
        rw [finrank_submoduleZModIso, finrank_submoduleZModIso]
        exact heq_dim_a
      have heq_b : Lf a ⊓ Lf b = Lf b := by
        refine (submoduleZModIso (Fin n)).injective ?_
        apply Submodule.eq_of_le_of_finrank_eq
          ((submoduleZModIso (Fin n)).monotone inf_le_right)
        rw [finrank_submoduleZModIso, finrank_submoduleZModIso]
        exact heq_dim_b
      exact hab (heq_a.symm.trans heq_b)
    have hInter_card : (Fa ∩ Fb).card ≤ 2 ^ (n - 3) := by
      have heq_int : Fa ∩ Fb = Finset.univ.filter fun z : BitString n => z ∈ Lf a ⊓ Lf b := by
        ext z; simp [Fa, Fb]
      rw [heq_int, card_filter_mem_submodule]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hunion_le : (Fa ∪ Fb).card ≤ D.card :=
      Finset.card_le_card (Finset.union_subset hFa_sub hFb_sub)
    have hiu := Finset.card_union_add_card_inter Fa Fb
    dsimp only [D] at hunion_le
    omega

/-- **Fourier / hyperplane separation lemma**: if `A, B ⊆ BitString n` (`n ≥ 3`) are nonempty
disjoint sets missing `< 2^(n - 3)` elements of `BitString n`, and `D ⊆ BitString n` has
`|D| ≥ 3 * 2^(n - 3)` with `(A + B) ∩ D = ∅`, then there exists a nonzero `s : BitString n`
whose hyperplane `hyperplane s` separates `A` and `B`. -/
private lemma exists_separating_hyperplane {n : ℕ} (hn : 3 ≤ n)
    (A B D : Finset (BitString n))
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (hU : (Finset.univ \ (A ∪ B)).card < 2 ^ (n - 3))
    (hD : 3 * 2 ^ (n - 3) ≤ D.card)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, a + b ∉ D) :
    ∃ s : BitString n, s ≠ 0 ∧
      ((∀ a ∈ A, dotProduct s a = false) ∧ (∀ b ∈ B, dotProduct s b = true) ∨
       (∀ a ∈ A, dotProduct s a = true) ∧ (∀ b ∈ B, dotProduct s b = false)) := by
  classical
  let U : Finset (BitString n) := Finset.univ \ (A ∪ B)
  let N : ℕ := 2 ^ n
  have hN_eq : N = 8 * 2 ^ (n - 3) := by
    dsimp only [N]
    conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
    rw [mul_comm]; norm_num
  have hN_pos : 0 < N := by positivity
  have hABU : A.card + B.card + U.card = N := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
    rw [Finset.card_union_of_disjoint hAB, card_bitString_univ] at h1
    dsimp only [U, N]; omega
  -- Upper bounds `|A| ≤ 5 * 2^(n - 3)` and `|B| ≤ 5 * 2^(n - 3)`, hence `|A|, |B| > 2 * 2^(n - 3)`.
  have hB_le : B.card + D.card ≤ N := by
    obtain ⟨a₀, ha₀⟩ := hA
    have hdisj_BD : Disjoint B (D.image fun d => a₀ + d) := by
      rw [Finset.disjoint_left]
      intro x hxB hxD
      rcases Finset.mem_image.mp hxD with ⟨d, hd, rfl⟩
      have hd_eq : a₀ + (a₀ + d) = d := by rw [← add_assoc, bitString_add_self, zero_add]
      exact hdisj a₀ ha₀ (a₀ + d) hxB (hd_eq.symm ▸ hd)
    have h := Finset.card_le_univ (B ∪ D.image fun d => a₀ + d)
    rw [Finset.card_union_of_disjoint hdisj_BD, card_bitString_image_add,
      Fintype.card_pi_const, Fintype.card_bool] at h
    exact h
  have hA_le : A.card + D.card ≤ N := by
    obtain ⟨b₀, hb₀⟩ := hB
    have hdisj_AD : Disjoint A (D.image fun d => b₀ + d) := by
      rw [Finset.disjoint_left]
      intro x hxA hxD
      rcases Finset.mem_image.mp hxD with ⟨d, hd, rfl⟩
      have hd_eq : (b₀ + d) + b₀ = d := by
        rw [add_comm b₀ d, add_assoc, bitString_add_self, add_zero]
      exact hdisj (b₀ + d) hxA b₀ hb₀ (hd_eq.symm ▸ hd)
    have h := Finset.card_le_univ (A ∪ D.image fun d => b₀ + d)
    rw [Finset.card_union_of_disjoint hdisj_AD, card_bitString_image_add,
      Fintype.card_pi_const, Fintype.card_bool] at h
    exact h
  -- Set up integer indicator functions and their Walsh–Hadamard transforms.
  let fA : BitString n → ℤ := fun x => if x ∈ A then 1 else 0
  let fB : BitString n → ℤ := fun x => if x ∈ B then 1 else 0
  let fU : BitString n → ℤ := fun x => if x ∈ U then 1 else 0
  let fD : BitString n → ℤ := fun x => if x ∈ D then 1 else 0
  let g : BitString n → ℤ := fun x => fA x - fB x
  let aHat : BitString n → ℤ := fun s => ∑ x : BitString n, fA x * whCharInt s x
  let bHat : BitString n → ℤ := fun s => ∑ x : BitString n, fB x * whCharInt s x
  let uHat : BitString n → ℤ := fun s => ∑ x : BitString n, fU x * whCharInt s x
  let dHat : BitString n → ℤ := fun s => ∑ x : BitString n, fD x * whCharInt s x
  let gHat : BitString n → ℤ := fun s => ∑ x : BitString n, g x * whCharInt s x
  have ha0 : aHat 0 = (A.card : ℤ) := by
    simp [aHat, fA, whCharInt_zero_left]
  have hb0 : bHat 0 = (B.card : ℤ) := by
    simp [bHat, fB, whCharInt_zero_left]
  have hu0 : uHat 0 = (U.card : ℤ) := by
    simp [uHat, fU, whCharInt_zero_left]
  have hd0 : dHat 0 = (D.card : ℤ) := by
    simp [dHat, fD, whCharInt_zero_left]
  have hg0 : gHat 0 = (A.card : ℤ) - (B.card : ℤ) := by
    simp [gHat, g, fA, fB, whCharInt_zero_left, Finset.sum_sub_distrib]
  -- Convolution is zero because `(A + B) ∩ D = ∅`.
  have hconv : ∑ s : BitString n, aHat s * bHat s * dHat s = 0 := by
    rw [whInt_convolution fA fB fD]
    have hzero : ∀ x y : BitString n, fA x * fB y * fD (x + y) = 0 := by
      intro x y
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · simp [fA, fB, fD, hx, hy, hdisj x hx y hy]
        · simp [fB, hy]
      · simp [fA, hx]
    simp [hzero]
  -- For `s ≠ 0`, `aHat s + bHat s + uHat s = 0` and `gHat s = aHat s - bHat s`,
  -- giving `-4 * aHat s * bHat s = (gHat s)^2 - (uHat s)^2`.
  have hpart_one : ∀ x : BitString n, fA x + fB x + fU x = 1 := by
    intro x
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := Finset.disjoint_left.mp hAB hxA
      have hxU : x ∉ U := by simp [U, hxA]
      simp [fA, fB, fU, hxA, hxB, hxU]
    · by_cases hxB : x ∈ B
      · have hxU : x ∉ U := by simp [U, hxB]
        simp [fA, fB, fU, hxA, hxB, hxU]
      · have hxU : x ∈ U := by simp [U, hxA, hxB]
        simp [fA, fB, fU, hxA, hxB, hxU]
  have hab_id : ∀ s : BitString n, s ≠ 0 →
      -(4 * aHat s * bHat s) = (gHat s) ^ 2 - (uHat s) ^ 2 := by
    intro s hs
    have hsum0 : aHat s + bHat s + uHat s = 0 := by
      have : aHat s + bHat s + uHat s =
        ∑ x : BitString n, (fA x + fB x + fU x) * whCharInt s x := by
        simp only [aHat, bHat, uHat, add_mul, Finset.sum_add_distrib]
      rw [this]
      simp_rw [hpart_one, one_mul]
      rw [sum_whCharInt]
      simp [hs]
    have hg_eq : gHat s = aHat s - bHat s := by
      simp only [gHat, g, aHat, bHat, sub_mul, Finset.sum_sub_distrib]
    have hu_eq : uHat s = -(aHat s + bHat s) := by linarith only [hsum0]
    rw [hg_eq, hu_eq]; ring
  -- Choose `s₀ ≠ 0` maximizing `dHat s`.
  let nonZero : Finset (BitString n) := Finset.univ.erase 0
  have hnonZero_ne : nonZero.Nonempty := by
    refine ⟨fun _ => true, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h0
    have h := congrFun h0 ⟨0, by omega⟩
    cases h
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := Finset.exists_max_image nonZero dHat hnonZero_ne
  have hs₀_ne : s₀ ≠ 0 := (Finset.mem_erase.mp hs₀_mem).1
  let M : ℤ := dHat s₀
  have hdHat_eq : ∀ s : BitString n, dHat s = ∑ x ∈ D, whCharInt s x := by
    intro s
    simp only [dHat, fD, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have hdHat_bounds : ∀ s : BitString n, -(D.card : ℤ) ≤ dHat s ∧ dHat s ≤ (D.card : ℤ) := by
    intro s
    rw [hdHat_eq s]
    constructor
    · calc -(D.card : ℤ) = ∑ _x ∈ D, (-1 : ℤ) := by simp
        _ ≤ ∑ x ∈ D, whCharInt s x := Finset.sum_le_sum fun x _ => by
            dsimp [whCharInt]; split_ifs <;> omega
    · calc ∑ x ∈ D, whCharInt s x ≤ ∑ _x ∈ D, (1 : ℤ) := Finset.sum_le_sum fun x _ => by
            dsimp [whCharInt]; split_ifs <;> omega
        _ = (D.card : ℤ) := by simp
  -- Parseval sums over `nonZero`.
  have hparseval_g : ∑ s ∈ nonZero, (gHat s) ^ 2 =
      4 * (A.card : ℤ) * (B.card : ℤ) + (U.card : ℤ) * ((A.card : ℤ) + (B.card : ℤ)) := by
    have hp := whInt_parseval g
    have hsplit : ∑ s : BitString n, (gHat s) ^ 2 = (gHat 0) ^ 2 + ∑ s ∈ nonZero, (gHat s) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : BitString n))]
    have hgx2 : ∑ x : BitString n, (g x) ^ 2 = (A.card : ℤ) + (B.card : ℤ) := by
      have hpoint : ∀ x : BitString n, (g x) ^ 2 = fA x + fB x := by
        intro x
        by_cases hxA : x ∈ A
        · have hxB : x ∉ B := Finset.disjoint_left.mp hAB hxA
          simp [g, fA, fB, hxA, hxB]
        · by_cases hxB : x ∈ B
          · simp [g, fA, fB, hxA, hxB]
          · simp [g, fA, fB, hxA, hxB]
      simp_rw [hpoint, Finset.sum_add_distrib]
      simp [fA, fB]
    change ∑ s : BitString n, (gHat s) ^ 2 = (2 ^ n : ℤ) * ∑ x : BitString n, (g x) ^ 2 at hp
    rw [hsplit, hg0, hgx2] at hp
    have hpowZ : (2 ^ n : ℤ) = (A.card : ℤ) + (B.card : ℤ) + (U.card : ℤ) := by
      exact_mod_cast hABU.symm
    rw [hpowZ] at hp
    linarith only [hp]
  have hparseval_u : ∑ s ∈ nonZero, (uHat s) ^ 2 =
      (U.card : ℤ) * ((A.card : ℤ) + (B.card : ℤ)) := by
    have hp := whInt_parseval fU
    have hsplit : ∑ s : BitString n, (uHat s) ^ 2 = (uHat 0) ^ 2 + ∑ s ∈ nonZero, (uHat s) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : BitString n))]
    have hux2 : ∑ x : BitString n, (fU x) ^ 2 = (U.card : ℤ) := by
      have hpoint : ∀ x : BitString n, (fU x) ^ 2 = fU x := by
        intro x; dsimp [fU]; split_ifs <;> norm_num
      simp_rw [hpoint]; simp [fU]
    change ∑ s : BitString n, (uHat s) ^ 2 = (2 ^ n : ℤ) * ∑ x : BitString n, (fU x) ^ 2 at hp
    rw [hsplit, hu0, hux2] at hp
    have hpowZ : (2 ^ n : ℤ) = (A.card : ℤ) + (B.card : ℤ) + (U.card : ℤ) := by
      exact_mod_cast hABU.symm
    rw [hpowZ] at hp
    linarith only [hp]
  -- Main Fourier bound: `4 |A| |B| |D| ≤ M * ∑ gHat^2 + |D| * ∑ uHat^2`.
  have hmain_eq : 4 * (A.card : ℤ) * (B.card : ℤ) * (D.card : ℤ) =
      ∑ s ∈ nonZero, ((gHat s) ^ 2 - (uHat s) ^ 2) * dHat s := by
    have hsplit : ∑ s : BitString n, aHat s * bHat s * dHat s =
        aHat 0 * bHat 0 * dHat 0 + ∑ s ∈ nonZero, aHat s * bHat s * dHat s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : BitString n))]
    rw [hsplit, ha0, hb0, hd0] at hconv
    have hsum_eq : ∑ s ∈ nonZero, ((gHat s) ^ 2 - (uHat s) ^ 2) * dHat s =
        -(4 * ∑ s ∈ nonZero, aHat s * bHat s * dHat s) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hne : s ≠ 0 := (Finset.mem_erase.mp hs).1
      rw [← hab_id s hne]; ring
    linarith only [hconv, hsum_eq]
  have hmain_le : 4 * (A.card : ℤ) * (B.card : ℤ) * (D.card : ℤ) ≤
      M * (4 * (A.card : ℤ) * (B.card : ℤ) + (U.card : ℤ) * ((A.card : ℤ) + (B.card : ℤ))) +
      (D.card : ℤ) * ((U.card : ℤ) * ((A.card : ℤ) + (B.card : ℤ))) := by
    rw [hmain_eq, ← hparseval_g, ← hparseval_u, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have h1 : (gHat s) ^ 2 * dHat s ≤ M * (gHat s) ^ 2 := by
      have hle := hs₀_max s hs
      have hnn := sq_nonneg (gHat s)
      calc (gHat s) ^ 2 * dHat s ≤ (gHat s) ^ 2 * M := mul_le_mul_of_nonneg_left hle hnn
        _ = M * (gHat s) ^ 2 := mul_comm _ _
    have h2 : -((uHat s) ^ 2 * dHat s) ≤ (D.card : ℤ) * (uHat s) ^ 2 := by
      have hlo := (hdHat_bounds s).1
      have hnn := sq_nonneg (uHat s)
      have := mul_le_mul_of_nonneg_left (neg_le.mp hlo) hnn
      linarith only [this]
    linarith only [h1, h2]
  -- Deduce `13 * |D| < 20 * M`.
  have hM_le_D : M ≤ (D.card : ℤ) := (hdHat_bounds s₀).2
  have hDM_le : ((D.card : ℤ) - M) * (2 * (A.card : ℤ) * (B.card : ℤ)) ≤
      (D.card : ℤ) * (U.card : ℤ) * ((A.card : ℤ) + (B.card : ℤ)) := by
    have hpos_UAB : 0 ≤ (U.card : ℤ) * ((A.card : ℤ) + (B.card : ℤ)) := by positivity
    have hMU : M * ((U.card : ℤ) * ((A.card : ℤ) + (B.card : ℤ))) ≤
        (D.card : ℤ) * ((U.card : ℤ) * ((A.card : ℤ) + (B.card : ℤ))) :=
      mul_le_mul_of_nonneg_right hM_le_D hpos_UAB
    linarith only [hmain_le, hMU]
  have hU_lt_nat : U.card < 2 ^ (n - 3) := hU
  have hquad : 5 * (N : ℤ) * ((A.card : ℤ) + (B.card : ℤ)) ≤ 28 * (A.card : ℤ) * (B.card : ℤ) := by
    have hA5 : 8 * (A.card : ℤ) ≤ 5 * (N : ℤ) := by omega
    have hB5 : 8 * (B.card : ℤ) ≤ 5 * (N : ℤ) := by omega
    have hAB7 : 7 * (N : ℤ) ≤ 8 * ((A.card : ℤ) + (B.card : ℤ)) := by omega
    have hprod : 0 ≤ (5 * (N : ℤ) - 8 * (A.card : ℤ)) * (5 * (N : ℤ) - 8 * (B.card : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have hN_ab : 0 ≤ (N : ℤ) * (8 * ((A.card : ℤ) + (B.card : ℤ)) - 7 * (N : ℤ)) :=
      mul_nonneg (Nat.cast_nonneg N) (by omega)
    have hid : 64 * (28 * (A.card : ℤ) * (B.card : ℤ) - 5 * (N : ℤ) * ((A.card : ℤ) +
      (B.card : ℤ))) =
        28 * ((5 * (N : ℤ) - 8 * (A.card : ℤ)) * (5 * (N : ℤ) - 8 * (B.card : ℤ))) +
        100 * ((N : ℤ) * (8 * ((A.card : ℤ) + (B.card : ℤ)) - 7 * (N : ℤ))) := by ring
    linarith only [hid, hprod, hN_ab]
  have h13_20 : 13 * (D.card : ℤ) < 20 * M := by
    have hDM_nn : 0 ≤ (D.card : ℤ) - M := by linarith only [hM_le_D]
    have h1 : 5 * (N : ℤ) * ((A.card : ℤ) + (B.card : ℤ)) * ((D.card : ℤ) - M) ≤
        28 * (A.card : ℤ) * (B.card : ℤ) * ((D.card : ℤ) - M) :=
      mul_le_mul_of_nonneg_right hquad hDM_nn
    have h2 : 28 * (A.card : ℤ) * (B.card : ℤ) * ((D.card : ℤ) - M) ≤
        14 * (D.card : ℤ) * (U.card : ℤ) * ((A.card : ℤ) + (B.card : ℤ)) := by
          linarith only [hDM_le]
    have hU_lt : 8 * (U.card : ℤ) < (N : ℤ) := by omega
    have hD_pos : (0 : ℤ) < (D.card : ℤ) := by
      have : 0 < 2 ^ (n - 3) := by positivity
      omega
    have hAB_pos : (0 : ℤ) < (A.card : ℤ) + (B.card : ℤ) := by
      have : 0 < A.card := Finset.card_pos.mpr hA
      omega
    have h3 : 14 * (D.card : ℤ) * (8 * (U.card : ℤ)) * ((A.card : ℤ) + (B.card : ℤ)) <
        14 * (D.card : ℤ) * (N : ℤ) * ((A.card : ℤ) + (B.card : ℤ)) := by
      have := mul_lt_mul_of_pos_left hU_lt (by positivity : (0 : ℤ) < 14 * (D.card : ℤ))
      exact mul_lt_mul_of_pos_right this hAB_pos
    have h4 : (N : ℤ) * ((A.card : ℤ) + (B.card : ℤ)) * (40 * ((D.card : ℤ) - M)) <
        (N : ℤ) * ((A.card : ℤ) + (B.card : ℤ)) * (14 * (D.card : ℤ)) := by
      linarith only [h1, h2, h3]
    have hNAB_pos : (0 : ℤ) < (N : ℤ) * ((A.card : ℤ) + (B.card : ℤ)) := by positivity
    have h5 := lt_of_mul_lt_mul_left h4 hNAB_pos.le
    omega
  -- Convert `13 * |D| < 20 * M` into `320 * |D ∩ H_{s₀}| > 99 * N`.
  let H0 : Finset (BitString n) := Finset.univ.filter fun x => dotProduct s₀ x = false
  let H1 : Finset (BitString n) := Finset.univ.filter fun x => dotProduct s₀ x = true
  have hH0_card : H0.card = 4 * 2 ^ (n - 3) := by
    have hc := card_hyperplane hs₀_ne
    have hpow : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
      conv_lhs => rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
      rw [mul_comm]; norm_num
    exact hc.trans hpow
  have hH1_card : H1.card = 4 * 2 ^ (n - 3) := by
    have hc := card_not_hyperplane hs₀_ne
    have hpow : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
      conv_lhs => rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
      rw [mul_comm]; norm_num
    exact hc.trans hpow
  have hM_eq : M = 2 * ((D ∩ H0).card : ℤ) - (D.card : ℤ) := by
    have hsplitD : D = (D ∩ H0) ∪ (D ∩ H1) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, H0, H1]
      cases dotProduct s₀ x <;> simp
    have hdisjD : Disjoint (D ∩ H0) (D ∩ H1) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx0).2).2
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
      rw [h0] at h1; exact Bool.false_ne_true h1
    have hD_sum : (D ∩ H0).card + (D ∩ H1).card = D.card := by
      rw [← Finset.card_union_of_disjoint hdisjD, ← hsplitD]
    have hd_eval : M = ((D ∩ H0).card : ℤ) - ((D ∩ H1).card : ℤ) := by
      change dHat s₀ = _
      conv_lhs => rw [hdHat_eq s₀, hsplitD, Finset.sum_union hdisjD]
      have hs0 : ∑ x ∈ D ∩ H0, whCharInt s₀ x = ((D ∩ H0).card : ℤ) := by
        calc ∑ x ∈ D ∩ H0, whCharInt s₀ x = ∑ _x ∈ D ∩ H0, (1 : ℤ) :=
              Finset.sum_congr rfl fun x hx => by
                simp [whCharInt, (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2]
          _ = ((D ∩ H0).card : ℤ) := by simp
      have hs1 : ∑ x ∈ D ∩ H1, whCharInt s₀ x = -((D ∩ H1).card : ℤ) := by
        calc ∑ x ∈ D ∩ H1, whCharInt s₀ x = ∑ _x ∈ D ∩ H1, (-1 : ℤ) :=
              Finset.sum_congr rfl fun x hx => by
                simp [whCharInt, (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2]
          _ = -((D ∩ H1).card : ℤ) := by simp
      rw [hs0, hs1]; ring
    omega
  have hDH0_big : 99 * N < 320 * (D ∩ H0).card := by
    have : 33 * (D.card : ℤ) < 40 * ((D ∩ H0).card : ℤ) := by linarith only [h13_20, hM_eq]
    omega
  -- Key pigeonhole lemma on either coset `C ∈ {H0, H1}` of `hyperplane s₀`.
  have hcoset_excl : ∀ (b : Bool),
      let C := Finset.univ.filter fun x : BitString n => dotProduct s₀ x = b
      ((D ∩ H0).card + (A ∩ C).card > 4 * 2 ^ (n - 3) → B ∩ C = ∅) ∧
      ((D ∩ H0).card + (B ∩ C).card > 4 * 2 ^ (n - 3) → A ∩ C = ∅) := by
    intro b C
    have hC_card : C.card = 4 * 2 ^ (n - 3) := by
      cases b
      · exact hH0_card
      · exact hH1_card
    constructor
    · intro hgt
      by_contra hne
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      rcases Finset.mem_inter.mp hy with ⟨hyB, hyC⟩
      have hyb : dotProduct s₀ y = b := (Finset.mem_filter.mp hyC).2
      have hshift_sub : ((D ∩ H0).image fun d => y + d) ⊆ C := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨d, hd, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [dotProduct_add, hyb, (Finset.mem_filter.mp (Finset.mem_inter.mp hd).2).2]
        cases b <;> rfl
      have hdisj_AC : Disjoint (A ∩ C) ((D ∩ H0).image fun d => y + d) := by
        rw [Finset.disjoint_left]
        intro z hzA hzD
        rcases Finset.mem_image.mp hzD with ⟨d, hd, rfl⟩
        have hsum : (y + d) + y = d := by rw [add_comm y d, add_assoc, bitString_add_self, add_zero]
        exact hdisj (y + d) (Finset.mem_inter.mp hzA).1 y hyB
          (hsum.symm ▸ (Finset.mem_inter.mp hd).1)
      have hle_C := Finset.card_le_card
        (Finset.union_subset (Finset.inter_subset_right (s₁ := A)) hshift_sub)
      rw [Finset.card_union_of_disjoint hdisj_AC, card_bitString_image_add, hC_card] at hle_C
      omega
    · intro hgt
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxC⟩
      have hxb : dotProduct s₀ x = b := (Finset.mem_filter.mp hxC).2
      have hshift_sub : ((D ∩ H0).image fun d => x + d) ⊆ C := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨d, hd, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [dotProduct_add, hxb, (Finset.mem_filter.mp (Finset.mem_inter.mp hd).2).2]
        cases b <;> rfl
      have hdisj_BC : Disjoint (B ∩ C) ((D ∩ H0).image fun d => x + d) := by
        rw [Finset.disjoint_left]
        intro z hzB hzD
        rcases Finset.mem_image.mp hzD with ⟨d, hd, rfl⟩
        have hsum : x + (x + d) = d := by rw [← add_assoc, bitString_add_self, zero_add]
        exact hdisj x hxA (x + d) (Finset.mem_inter.mp hzB).1
          (hsum.symm ▸ (Finset.mem_inter.mp hd).1)
      have hle_C := Finset.card_le_card
        (Finset.union_subset (Finset.inter_subset_right (s₁ := B)) hshift_sub)
      rw [Finset.card_union_of_disjoint hdisj_BC, card_bitString_image_add, hC_card] at hle_C
      omega
  have hcoset_part : ∀ (b : Bool),
      let C := Finset.univ.filter fun x : BitString n => dotProduct s₀ x = b
      (A ∩ C).card + (B ∩ C).card + (U ∩ C).card = 4 * 2 ^ (n - 3) := by
    intro b C
    have hdisj1 : Disjoint (A ∩ C) (B ∩ C) :=
      hAB.mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisj2 : Disjoint ((A ∩ C) ∪ (B ∩ C)) (U ∩ C) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxU := (Finset.mem_inter.mp hx2).1
      rcases Finset.mem_union.mp hx1 with hA' | hB'
      · exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_union_left _ (Finset.mem_inter.mp hA').1)
      · exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_union_right _ (Finset.mem_inter.mp hB').1)
    have hunion : ((A ∩ C) ∪ (B ∩ C)) ∪ (U ∩ C) = C := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at hcard
    have hC_card : C.card = 4 * 2 ^ (n - 3) := by
      cases b
      · exact hH0_card
      · exact hH1_card
    omega
  have hU_split : (U ∩ H0).card + (U ∩ H1).card = U.card := by
    have hdisjU : Disjoint (U ∩ H0) (U ∩ H1) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx0).2).2
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
      rw [h0] at h1; exact Bool.false_ne_true h1
    have hunionU : (U ∩ H0) ∪ (U ∩ H1) = U := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, H0, H1]
      cases dotProduct s₀ x <;> simp
    rw [← Finset.card_union_of_disjoint hdisjU, hunionU]
  have hA_split : (A ∩ H0).card + (A ∩ H1).card = A.card := by
    have hdisjA : Disjoint (A ∩ H0) (A ∩ H1) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx0).2).2
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
      rw [h0] at h1; exact Bool.false_ne_true h1
    have hunionA : (A ∩ H0) ∪ (A ∩ H1) = A := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, H0, H1]
      cases dotProduct s₀ x <;> simp
    rw [← Finset.card_union_of_disjoint hdisjA, hunionA]
  have hB_split : (B ∩ H0).card + (B ∩ H1).card = B.card := by
    have hdisjB : Disjoint (B ∩ H0) (B ∩ H1) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx0).2).2
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
      rw [h0] at h1; exact Bool.false_ne_true h1
    have hunionB : (B ∩ H0) ∪ (B ∩ H1) = B := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, H0, H1]
      cases dotProduct s₀ x <;> simp
    rw [← Finset.card_union_of_disjoint hdisjB, hunionB]
  have hA_gt : 2 * 2 ^ (n - 3) < A.card := by omega
  have hB_gt : 2 * 2 ^ (n - 3) < B.card := by omega
  have finish_from_empty :
      ((B ∩ H0 = ∅ ∧ A ∩ H1 = ∅) ∨ (A ∩ H0 = ∅ ∧ B ∩ H1 = ∅)) →
      ∃ s : BitString n, s ≠ 0 ∧
        ((∀ a ∈ A, dotProduct s a = false) ∧ (∀ b ∈ B, dotProduct s b = true) ∨
         (∀ a ∈ A, dotProduct s a = true) ∧ (∀ b ∈ B, dotProduct s b = false)) := by
    rintro (⟨hBH0, hAH1⟩ | ⟨hAH0, hBH1⟩)
    · refine ⟨s₀, hs₀_ne, Or.inl ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
      · cases hda : dotProduct s₀ a
        · rfl
        · exfalso
          have : a ∈ A ∩ H1 :=
            Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda⟩⟩
          rw [hAH1] at this; exact Finset.notMem_empty a this
      · cases hdb : dotProduct s₀ b
        · exfalso
          have : b ∈ B ∩ H0 :=
            Finset.mem_inter.mpr ⟨hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdb⟩⟩
          rw [hBH0] at this; exact Finset.notMem_empty b this
        · rfl
    · refine ⟨s₀, hs₀_ne, Or.inr ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
      · cases hda : dotProduct s₀ a
        · exfalso
          have : a ∈ A ∩ H0 :=
            Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda⟩⟩
          rw [hAH0] at this; exact Finset.notMem_empty a this
        · rfl
      · cases hdb : dotProduct s₀ b
        · rfl
        · exfalso
          have : b ∈ B ∩ H1 :=
            Finset.mem_inter.mpr ⟨hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdb⟩⟩
          rw [hBH1] at this; exact Finset.notMem_empty b this
  apply finish_from_empty
  have hpart0 : (A ∩ H0).card + (B ∩ H0).card + (U ∩ H0).card = 4 * 2 ^ (n - 3) :=
    hcoset_part false
  have hpart1 : (A ∩ H1).card + (B ∩ H1).card + (U ∩ H1).card = 4 * 2 ^ (n - 3) :=
    hcoset_part true
  have hexcl0_A : (D ∩ H0).card + (A ∩ H0).card > 4 * 2 ^ (n - 3) → B ∩ H0 = ∅ :=
    (hcoset_excl false).1
  have hexcl0_B : (D ∩ H0).card + (B ∩ H0).card > 4 * 2 ^ (n - 3) → A ∩ H0 = ∅ :=
    (hcoset_excl false).2
  have hexcl1_A : (D ∩ H0).card + (A ∩ H1).card > 4 * 2 ^ (n - 3) → B ∩ H1 = ∅ :=
    (hcoset_excl true).1
  have hexcl1_B : (D ∩ H0).card + (B ∩ H1).card > 4 * 2 ^ (n - 3) → A ∩ H1 = ∅ :=
    (hcoset_excl true).2
  by_cases hU0 : 2 * (U ∩ H0).card < 2 ^ (n - 3)
  · by_cases hA0 : (B ∩ H0).card ≤ (A ∩ H0).card
    · have hBH0 : B ∩ H0 = ∅ := hexcl0_A (by omega)
      have hBH0_card : (B ∩ H0).card = 0 := by rw [hBH0]; rfl
      have hAH1 : A ∩ H1 = ∅ := hexcl1_B (by omega)
      exact Or.inl ⟨hBH0, hAH1⟩
    · have hAH0 : A ∩ H0 = ∅ := hexcl0_B (by omega)
      have hAH0_card : (A ∩ H0).card = 0 := by rw [hAH0]; rfl
      have hBH1 : B ∩ H1 = ∅ := hexcl1_A (by omega)
      exact Or.inr ⟨hAH0, hBH1⟩
  · have hU1 : 2 * (U ∩ H1).card < 2 ^ (n - 3) := by omega
    by_cases hA1 : (B ∩ H1).card ≤ (A ∩ H1).card
    · have hBH1 : B ∩ H1 = ∅ := hexcl1_A (by omega)
      have hBH1_card : (B ∩ H1).card = 0 := by rw [hBH1]; rfl
      have hAH0 : A ∩ H0 = ∅ := hexcl0_B (by omega)
      exact Or.inr ⟨hAH0, hBH1⟩
    · have hAH1 : A ∩ H1 = ∅ := hexcl1_B (by omega)
      have hAH1_card : (A ∩ H1).card = 0 := by rw [hAH1]; rfl
      have hBH0 : B ∩ H0 = ∅ := hexcl0_A (by omega)
      exact Or.inl ⟨hBH0, hAH1⟩

/-- **Theorem 33**: If `D_cc^→(F) = 2` and `f` is undefined on fewer than `2^(n - 3)` inputs,
then `NADT^⊕(f) = 2`. -/
theorem theorem33_oneWay_eq_two {n : ℕ} {f : PartialBoolFun n}
    (hcc : oneWayComplexity f = 2)
    (hundef : undefCount f < 2 ^ (n - 3)) :
    nadtComplexity f = 2 := by
  classical
  have hge : 2 ≤ nadtComplexity f := hcc ▸ oneWayComplexity_le_nadtComplexity f
  refine le_antisymm ?_ hge
  -- For `n ≤ 2`, `nadtComplexity f ≤ n ≤ 2` immediately.
  by_cases hn : n < 3
  · exact (nadtComplexity_le_self f).trans (by omega)
  push Not at hn
  have hexP : ∃ P : OneWayProtocol n 2, P.Computes f :=
    hcc ▸ exists_oneWayProtocol_of_oneWayComplexity f
  obtain ⟨P, hP⟩ := hexP
  -- Case 1: `P.alice` is a coset partition of an `(n - 2)`-dimensional subspace → Lemma 20.
  by_cases hcos : ∃ L : Submodule Bool (BitString n),
      Module.finrank Bool L = n - 2 ∧ IsCosetPartition P.alice L
  · obtain ⟨L, hdim, hpart⟩ := hcos
    exact lemma20_nadt_le_of_coset_partition P hP L hdim hpart
  · -- Case 2: `|goodShifts P.alice| ≥ 3 * 2^(n - 3)` → Fourier hyperplane separation gives
    -- `nadtComplexity f ≤ 1`, contradicting `2 ≤ nadtComplexity f`.
    exfalso
    let A : Finset (BitString n) := Finset.univ.filter fun x => f x = some false
    let B : Finset (BitString n) := Finset.univ.filter fun x => f x = some true
    let D : Finset (BitString n) := Finset.univ.filter fun d => IsGoodShift P.alice d
    obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ :=
      exists_false_and_true_of_oneWay_pos (by omega : 0 < oneWayComplexity f)
    have hA_ne : A.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
    have hB_ne : B.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀⟩⟩
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h1 := (Finset.mem_filter.mp hxA).2
      have h2 := (Finset.mem_filter.mp hxB).2
      rw [h1] at h2; cases h2
    have hU_eq : Finset.univ \ (A ∪ B) = Finset.univ.filter fun x : BitString n => f x = none := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, A, B]
      cases f x with
      | none => simp
      | some b => cases b <;> simp
    have hU_lt : (Finset.univ \ (A ∪ B)).card < 2 ^ (n - 3) := by
      rw [hU_eq]; exact hundef
    have hD_ge : 3 * 2 ^ (n - 3) ≤ D.card :=
      card_goodShifts_ge_three_mul_of_two_bits hn P.alice hcos
    have hdisj_ABD : ∀ a ∈ A, ∀ b ∈ B, a + b ∉ D := by
      intro a ha b hb hd
      have hfa := (Finset.mem_filter.mp ha).2
      have hfb := (Finset.mem_filter.mp hb).2
      have hg := (Finset.mem_filter.mp hd).2
      exact Bool.false_ne_true (eq_of_isGoodShift hP hg hfa hfb)
    obtain ⟨s, hs_ne, hsep⟩ :=
      exists_separating_hyperplane hn A B D hA_ne hB_ne hAB_disj hU_lt hD_ge hdisj_ABD
    have hconst : ConstOnCosets f (hyperplane s) := by
      intro u v huv bu bv hfu hfv
      have hdot_eq : dotProduct s u = dotProduct s v := by
        have h0 : dotProduct s (u + v) = false := huv
        rw [dotProduct_add] at h0
        cases hdu : dotProduct s u <;> cases hdv : dotProduct s v <;> simp_all
      have huA : bu = false → u ∈ A := fun hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ hfu⟩
      have huB : bu = true → u ∈ B := fun hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ hfu⟩
      have hvA : bv = false → v ∈ A := fun hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ hfv⟩
      have hvB : bv = true → v ∈ B := fun hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ hfv⟩
      rcases hsep with ⟨hAf, hBt⟩ | ⟨hAt, hBf⟩
      · cases bu <;> cases bv
        · rfl
        · have := hAf u (huA rfl); have := hBt v (hvB rfl); simp_all
        · have := hBt u (huB rfl); have := hAf v (hvA rfl); simp_all
        · rfl
      · cases bu <;> cases bv
        · rfl
        · have := hAt u (huA rfl); have := hBf v (hvB rfl); simp_all
        · have := hBf u (huB rfl); have := hAt v (hvA rfl); simp_all
        · rfl
    have hnadt_le1 : nadtComplexity f ≤ 1 :=
      nadtComplexity_le_of_constOnCosets (p := 1) (hyperplane s)
        (by rw [finrank_hyperplane hs_ne]) hconst
    omega


end Papers.lipics_icalp_2024_116
