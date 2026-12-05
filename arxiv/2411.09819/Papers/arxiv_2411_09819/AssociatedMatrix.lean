module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranjal Jain, Shuo Li, "On the Partial Sum
   of Subword-Counting Sequences", arXiv:2411.09819 (v1), https://arxiv.org/abs/2411.09819.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2411_09819.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Associated Matrices and Spectral Growth Criterion

This module formalizes Section 3 of `arXiv:2411.09819`: symmetry and linearity
of the bit transformations `S` and `T`, binary bracket recurrences, bijectivity and orbit bounds,
row/column uniqueness and isometry of `M₀` and `M₁`, the affine matrix recurrence for partial-sum
vectors, and the spectral radius criterion (`eval_growth`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09819.S_not_wordNot`, `Papers.arxiv_2411_09819.T_not_wordNot`:
  complement symmetry.
- `Papers.arxiv_2411_09819.bracket_two_mul`,
  `Papers.arxiv_2411_09819.bracket_two_mul_add_one`: binary bracket recurrences.
- `Papers.arxiv_2411_09819.S_bijective`, `Papers.arxiv_2411_09819.SPermOrbit`:
  permutation action on words and orbits.
- `Papers.arxiv_2411_09819.card_orbit_le`, `Papers.arxiv_2411_09819.le_card_orbit_unitLast`:
  orbit size bounds `ℓ ≤ |O_w| ≤ 2^{ℓ-1}`.
- `Papers.arxiv_2411_09819.norm_MBit_toEuclideanLin`: unitary action of `M₀` and `M₁`.
- `Papers.arxiv_2411_09819.vec_two_mul_add_bit`,
  `Papers.arxiv_2411_09819.partialSumVec_two_mul_add_one`: matrix-vector recurrences.
- `Papers.arxiv_2411_09819.eval_growth`,
  `Papers.arxiv_2411_09819.propertyP_of_eigenvalues_lt_two`: spectral criterion for
  *Property Q* and *Property P*.

## Source correspondence

Formalizes lines 392–680 of `subwords-counting.tex`.
-/

namespace Papers.arxiv_2411_09819

public section

open Filter
open scoped NNReal ENNReal

/-! ### Complement symmetry -/

theorem S_not_wordNot {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    S (!a) (wordNot w) u = S a w u := by
  ext i
  simp only [S_apply, wordNot_apply]
  split_ifs with h
  · cases w ⟨i.val + 1, h⟩ <;> cases a <;> rfl
  · rfl

theorem T_not_wordNot {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    T (!a) (wordNot w) u = T a w u := by
  simp only [T_def, wordNot_apply]
  split_ifs with h
  · cases w ⟨0, h⟩ <;> cases a <;> rfl
  · rfl

theorem SWord_map_not_wordNot {ℓ : ℕ} (h : List Bool) (w u : Fin ℓ → Bool) :
    SWord (h.map (!·)) (wordNot w) u = SWord h w u := by
  induction h with
  | nil => simp [SWord_nil]
  | cons a h ih =>
    simp only [List.map_cons, SWord_cons, S_not_wordNot, ih]

theorem TWord_map_not_wordNot {ℓ : ℕ} (h : List Bool) (w u : Fin ℓ → Bool) :
    TWord (h.map (!·)) (wordNot w) u = TWord h w u := by
  induction h with
  | nil => simp [TWord_nil]
  | cons a h ih =>
    simp only [List.map_cons, TWord_cons, SWord_map_not_wordNot, T_not_wordNot, ih]

/-! ### Binary recurrences for `bracket` -/

private lemma s_take_succ_two_mul_add_bit {ℓ : ℕ} (a : Bool) (w : Fin ℓ → Bool)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin ℓ) :
    s ((List.ofFn w).take (i.val + 1)) (2 * n + a.toNat) =
      s ((List.ofFn w).take (i.val + 1)) n +
        if w i == a then s ((List.ofFn w).take i.val) n else 0 := by
  have hi : i.val < (List.ofFn w).length := by simp
  have htake :
      (List.ofFn w).take (i.val + 1) = (List.ofFn w).take i.val ++ [w i] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.getElem_ofFn]
  rw [htake]
  cases ha : a <;> cases hw : w i
  · simpa [Bool.toNat] using s_append_false_two_mul ((List.ofFn w).take i.val) hn
  · simpa [Bool.toNat] using s_append_true_two_mul ((List.ofFn w).take i.val) hn
  · simpa [Bool.toNat] using s_append_false_two_mul_add_one ((List.ofFn w).take i.val) hn
  · simpa [Bool.toNat] using s_append_true_two_mul_add_one ((List.ofFn w).take i.val) hn

private lemma ite_xor_mod_two (b₁ b₂ : Bool) (c : ℕ) :
    (if xor b₁ b₂ then c else 0) % 2 =
      ((if b₁ then c else 0) + (if b₂ then c else 0)) % 2 := by
  cases b₁ <;> cases b₂ <;> simp; omega

theorem bracket_two_mul_add_bit {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool) (w u : Fin ℓ → Bool)
    {n : ℕ} (hn : 1 ≤ n) :
    bracket w u (2 * n + a.toNat) =
      (bracket w (S a w u) n + (T a w u).toNat) % 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  let A : Fin (m + 1) → ℕ := fun i ↦ s ((List.ofFn w).take (i.val + 1)) n
  let v : Fin (m + 1) → Bool := fun i ↦
    if h : i.val + 1 < m + 1 then (w ⟨i.val + 1, h⟩ == a) && u ⟨i.val + 1, h⟩ else false
  have hS : ∀ i : Fin (m + 1), S a w u i = xor (v i) (u i) := by
    intro i
    rw [S_apply]
    dsimp only [v]
    split_ifs <;> simp
  have hv_sum :
      (∑ i : Fin (m + 1), if (w i == a) && u i then s ((List.ofFn w).take i.val) n else 0) =
        (T a w u).toNat + ∑ i : Fin (m + 1), if v i then A i else 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 :
        (if (w 0 == a) && u 0 then s ((List.ofFn w).take (0 : Fin (m + 1)).val) n else 0) =
          (T a w u).toNat := by
      rw [T_eq_of_pos (Nat.zero_lt_succ m)]
      have htake0 : (List.ofFn w).take (0 : Fin (m + 1)).val = [] := by simp
      rw [htake0, s_nil]
      have hzero : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := rfl
      rw [hzero]
      cases (w ⟨0, Nat.zero_lt_succ m⟩ == a) && u ⟨0, Nat.zero_lt_succ m⟩ <;> rfl
    have hlast : (if v (Fin.last m) then A (Fin.last m) else 0) = 0 := by
      have hnot : ¬ ((Fin.last m).val + 1 < m + 1) := by simp
      have hv : v (Fin.last m) = false := dite_eq_right_iff.mpr fun h ↦ absurd h hnot
      rw [hv]
      simp
    have htail :
        (∑ j : Fin m, if (w j.succ == a) && u j.succ then
          s ((List.ofFn w).take j.succ.val) n else 0) =
          ∑ j : Fin m, if v j.castSucc then A j.castSucc else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.castSucc.val + 1 < m + 1 := by simp [Fin.castSucc]
      have hsucc : (⟨j.castSucc.val + 1, hj⟩ : Fin (m + 1)) = j.succ := by
        ext; simp
      have hval : j.succ.val = j.castSucc.val + 1 := by simp
      simp only [v, hj, ↓reduceDIte, hsucc, A, hval]
    rw [h0, hlast, add_zero, htail]
  have hLHS :
      bracket w u (2 * n + a.toNat) =
        ((∑ i : Fin (m + 1), if u i then A i else 0) +
          ((T a w u).toNat + ∑ i : Fin (m + 1), if v i then A i else 0)) % 2 := by
    rw [bracket_def]
    have hterm :
        ∀ i : Fin (m + 1),
          (if u i then s ((List.ofFn w).take (i.val + 1)) (2 * n + a.toNat) else 0) =
            (if u i then A i else 0) +
              (if (w i == a) && u i then s ((List.ofFn w).take i.val) n else 0) := by
      intro i
      rw [s_take_succ_two_mul_add_bit a w hn i]
      cases u i <;> cases (w i == a) <;> simp [A]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [hv_sum]
  have hRHS :
      (bracket w (S a w u) n + (T a w u).toNat) % 2 =
        ((∑ i : Fin (m + 1), if u i then A i else 0) +
          ((T a w u).toNat + ∑ i : Fin (m + 1), if v i then A i else 0)) % 2 := by
    rw [bracket_def, Nat.mod_add_mod]
    have hsum_mod :
        (∑ i : Fin (m + 1), if S a w u i then A i else 0) % 2 =
          (∑ i : Fin (m + 1), ((if v i then A i else 0) + (if u i then A i else 0))) % 2 := by
      rw [Finset.sum_nat_mod, eq_comm, Finset.sum_nat_mod, eq_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hS i, ite_xor_mod_two]
    rw [← Nat.mod_add_mod, hsum_mod, Nat.mod_add_mod, Finset.sum_add_distrib]
    congr 1
    ac_rfl
  rw [hLHS, hRHS]

theorem bracket_two_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    bracket w u (2 * n) = (bracket w (S false w u) n + (T false w u).toNat) % 2 := by
  simpa [Bool.toNat] using bracket_two_mul_add_bit hℓ false w u hn

theorem bracket_two_mul_add_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool)
    {n : ℕ} (hn : 1 ≤ n) :
    bracket w u (2 * n + 1) = (bracket w (S true w u) n + (T true w u).toNat) % 2 := by
  simpa [Bool.toNat] using bracket_two_mul_add_bit hℓ true w u hn

private lemma neg_one_pow_mod_two (k : ℕ) : (-1 : ℂ) ^ (k % 2) = (-1 : ℂ) ^ k := by
  have hk : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  conv_rhs => rw [← hk, pow_add, pow_mul]
  norm_num

theorem neg_one_pow_bracket_two_mul_add_bit {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool)
    (w u : Fin ℓ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℂ) ^ bracket w u (2 * n + a.toNat) =
      (-1 : ℂ) ^ bracket w (S a w u) n * (if T a w u then (-1 : ℂ) else 1) := by
  rw [bracket_two_mul_add_bit hℓ a w u hn, neg_one_pow_mod_two, pow_add]
  cases T a w u <;> simp

/-! ### Linearity and suffix compatibility -/

theorem S_wordXor {ℓ : ℕ} (a : Bool) (w u₁ u₂ : Fin ℓ → Bool) :
    S a w (wordXor u₁ u₂) = wordXor (S a w u₁) (S a w u₂) := by
  ext i
  simp only [S_apply, wordXor_apply]
  split_ifs with h
  · cases (w ⟨i.val + 1, h⟩ == a) <;> cases u₁ ⟨i.val + 1, h⟩ <;>
      cases u₂ ⟨i.val + 1, h⟩ <;> cases u₁ i <;> cases u₂ i <;> rfl
  · rfl

theorem T_wordXor {ℓ : ℕ} (a : Bool) (w u₁ u₂ : Fin ℓ → Bool) :
    T a w (wordXor u₁ u₂) = xor (T a w u₁) (T a w u₂) := by
  simp only [T_def, wordXor_apply]
  split_ifs with h
  · cases (w ⟨0, h⟩ == a) <;> cases u₁ ⟨0, h⟩ <;> cases u₂ ⟨0, h⟩ <;> rfl
  · rfl

theorem SWord_wordXor {ℓ : ℕ} (h : List Bool) (w u₁ u₂ : Fin ℓ → Bool) :
    SWord h w (wordXor u₁ u₂) = wordXor (SWord h w u₁) (SWord h w u₂) := by
  induction h with
  | nil => simp [SWord_nil]
  | cons a h ih => simp only [SWord_cons, ih, S_wordXor]

theorem TWord_wordXor {ℓ : ℕ} (h : List Bool) (w u₁ u₂ : Fin ℓ → Bool) :
    TWord h w (wordXor u₁ u₂) = xor (TWord h w u₁) (TWord h w u₂) := by
  induction h with
  | nil => simp [TWord_nil]
  | cons a h ih =>
    simp only [TWord_cons, SWord_wordXor, T_wordXor, ih]
    cases T a w (SWord h w u₁) <;> cases T a w (SWord h w u₂) <;>
      cases TWord h w u₁ <;> cases TWord h w u₂ <;> rfl

theorem S_allZero {ℓ : ℕ} (a : Bool) (w : Fin ℓ → Bool) :
    S a w (allZero ℓ) = allZero ℓ := by
  ext i
  simp [S_apply]

theorem SWord_allZero {ℓ : ℕ} (h : List Bool) (w : Fin ℓ → Bool) :
    SWord h w (allZero ℓ) = allZero ℓ := by
  induction h with
  | nil => simp [SWord_nil]
  | cons a h ih => simp only [SWord_cons, ih, S_allZero]

theorem T_allZero {ℓ : ℕ} (a : Bool) (w : Fin ℓ → Bool) :
    T a w (allZero ℓ) = false := by
  simp [T_def]

theorem TWord_allZero {ℓ : ℕ} (h : List Bool) (w : Fin ℓ → Bool) :
    TWord h w (allZero ℓ) = false := by
  induction h with
  | nil => simp [TWord_nil]
  | cons a h ih => simp only [TWord_cons, SWord_allZero, T_allZero, ih, Bool.xor_false]

/-- Extract the length-`k` suffix of a length-`ℓ` binary word (`k ≤ ℓ`). -/
def suffixOf {ℓ k : ℕ} (hk : k ≤ ℓ) (u : Fin ℓ → Bool) : Fin k → Bool :=
  fun i ↦ u ⟨ℓ - k + i.val, by omega⟩

@[simp]
lemma suffixOf_apply {ℓ k : ℕ} (hk : k ≤ ℓ) (u : Fin ℓ → Bool) (i : Fin k) :
    suffixOf hk u i = u ⟨ℓ - k + i.val, by omega⟩ := by rfl

theorem S_suffixOf {ℓ k : ℕ} (hk : k ≤ ℓ) (a : Bool) (w u : Fin ℓ → Bool) :
    suffixOf hk (S a w u) = S a (suffixOf hk w) (suffixOf hk u) := by
  ext i
  simp only [suffixOf_apply, S_apply]
  by_cases h : i.val + 1 < k
  · have h' : (ℓ - k + i.val) + 1 < ℓ := by omega
    simp only [h, h', ↓reduceDIte]
    have hidx : (⟨(ℓ - k + i.val) + 1, h'⟩ : Fin ℓ) = ⟨ℓ - k + (i.val + 1), by omega⟩ := by
      ext; dsimp; omega
    rw [hidx]
  · have h' : ¬ ((ℓ - k + i.val) + 1 < ℓ) := by omega
    simp [h, h']

theorem SWord_suffixOf {ℓ k : ℕ} (hk : k ≤ ℓ) (h : List Bool) (w u : Fin ℓ → Bool) :
    suffixOf hk (SWord h w u) = SWord h (suffixOf hk w) (suffixOf hk u) := by
  induction h with
  | nil => simp [SWord_nil]
  | cons a h ih => simp only [SWord_cons, S_suffixOf, ih]

/-! ### Permutations on `{0,1}^ℓ` and orbits -/

private lemma bool_xor_left_inj (b x y : Bool) (h : xor b x = xor b y) : x = y := by
  cases b <;> cases x <;> cases y <;> simp_all

theorem S_injective {ℓ : ℕ} (a : Bool) (w : Fin ℓ → Bool) : Function.Injective (S a w) := by
  intro u₁ u₂ hS
  have hrev :
      ∀ d : ℕ, (hd : d < ℓ) →
        u₁ ⟨ℓ - 1 - d, by omega⟩ = u₂ ⟨ℓ - 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hlast : (⟨ℓ - 1 - 0, by omega⟩ : Fin ℓ).val + 1 = ℓ := by simp; omega
      have h1 := S_apply_last a w u₁ hlast
      have h2 := S_apply_last a w u₂ hlast
      have hpt := congr_fun hS ⟨ℓ - 1 - 0, by omega⟩
      rw [h1, h2] at hpt
      exact hpt
    | succ d ih =>
      intro hd
      let i : Fin ℓ := ⟨ℓ - 1 - (d + 1), by omega⟩
      have hi : i.val + 1 < ℓ := by simp [i]; omega
      have hnext : (⟨i.val + 1, hi⟩ : Fin ℓ) = ⟨ℓ - 1 - d, by omega⟩ := by
        ext; simp [i]; omega
      have hprev : u₁ ⟨i.val + 1, hi⟩ = u₂ ⟨i.val + 1, hi⟩ := by
        rw [hnext]
        exact ih (by omega)
      have hpt := congr_fun hS i
      rw [S_apply_lt a w u₁ hi, S_apply_lt a w u₂ hi, hprev] at hpt
      exact bool_xor_left_inj _ _ _ hpt
  ext i
  have hi : ℓ - 1 - i.val < ℓ := by omega
  have heq : (⟨ℓ - 1 - (ℓ - 1 - i.val), by omega⟩ : Fin ℓ) = i := by
    ext; simp; omega
  rw [← heq]
  exact hrev (ℓ - 1 - i.val) hi

theorem S_bijective {ℓ : ℕ} (a : Bool) (w : Fin ℓ → Bool) : Function.Bijective (S a w) :=
  (Finite.injective_iff_bijective).mp (S_injective a w)

theorem SWord_bijective {ℓ : ℕ} (h : List Bool) (w : Fin ℓ → Bool) :
    Function.Bijective (SWord h w) := by
  induction h with
  | nil =>
    have hnil : SWord [] w = id := funext (SWord_nil w)
    rw [hnil]
    exact Function.bijective_id
  | cons a h ih =>
    have hcons : SWord (a :: h) w = S a w ∘ SWord h w := funext (SWord_cons a h w)
    rw [hcons]
    exact (S_bijective a w).comp ih

/-- `S a w` packaged as a permutation of `Fin ℓ → Bool`. -/
noncomputable def SPerm {ℓ : ℕ} (a : Bool) (w : Fin ℓ → Bool) : Equiv.Perm (Fin ℓ → Bool) :=
  Equiv.ofBijective (S a w) (S_bijective a w)

@[simp]
lemma SPerm_apply {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) : SPerm a w u = S a w u := by
  rfl

/-- Restriction of `S a w` as a permutation of the finite orbit `orbit w u`. -/
noncomputable def SPermOrbit {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    Equiv.Perm (orbit w u) :=
  Equiv.ofBijective (fun x : orbit w u ↦ ⟨S a w x.1, S_mem_orbit a x.2⟩)
    ((Finite.injective_iff_bijective).mp fun _ _ hxy ↦
      Subtype.ext (S_injective a w (congrArg Subtype.val hxy)))

@[simp]
lemma SPermOrbit_apply {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) (x : orbit w u) :
    (SPermOrbit a w u x).1 = S a w x.1 := by
  rfl

@[simp]
lemma S_SPermOrbit_symm {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) (x : orbit w u) :
    S a w ((SPermOrbit a w u).symm x).1 = x.1 := by
  have h := congrArg Subtype.val ((SPermOrbit a w u).apply_symm_apply x)
  rw [SPermOrbit_apply] at h
  exact h

/-! ### Suffix preservation and orbit upper bound -/

private lemma S_preserves_suffix_one_zeros {ℓ k : ℕ} (hk : k < ℓ) (a : Bool)
    (w u : Fin ℓ → Bool) (h1 : u ⟨ℓ - 1 - k, by omega⟩ = true)
    (h0 : ∀ j : Fin ℓ, ℓ - 1 - k < j.val → u j = false) :
    S a w u ⟨ℓ - 1 - k, by omega⟩ = true ∧
      ∀ j : Fin ℓ, ℓ - 1 - k < j.val → S a w u j = false := by
  constructor
  · by_cases hk0 : k = 0
    · have hlast : (⟨ℓ - 1 - k, by omega⟩ : Fin ℓ).val + 1 = ℓ := by simp; omega
      rw [S_apply_last a w u hlast]
      exact h1
    · have hlt : (⟨ℓ - 1 - k, by omega⟩ : Fin ℓ).val + 1 < ℓ := by simp; omega
      rw [S_apply_lt a w u hlt]
      have hj0 : u ⟨(⟨ℓ - 1 - k, by omega⟩ : Fin ℓ).val + 1, hlt⟩ = false := h0 _ (by simp)
      simp [hj0, h1]
  · intro j hj
    by_cases hlt : j.val + 1 < ℓ
    · rw [S_apply_lt a w u hlt]
      have hj0 : u j = false := h0 j hj
      have hj1 : u ⟨j.val + 1, hlt⟩ = false := h0 _ (by simp; omega)
      simp [hj0, hj1]
    · rw [S_apply_last a w u (by omega)]
      exact h0 j hj

theorem S_suffix_one_zeros {ℓ k : ℕ} (hk : k < ℓ) (w u : Fin ℓ → Bool)
    (h1 : u ⟨ℓ - 1 - k, by omega⟩ = true)
    (h0 : ∀ j : Fin ℓ, ℓ - 1 - k < j.val → u j = false)
    {u' : Fin ℓ → Bool} (hu' : u' ∈ orbit w u) :
    u' ⟨ℓ - 1 - k, by omega⟩ = true ∧ ∀ j : Fin ℓ, ℓ - 1 - k < j.val → u' j = false := by
  rcases mem_orbit.mp hu' with ⟨h, rfl⟩
  clear hu'
  induction h with
  | nil => simpa [SWord_nil] using ⟨h1, h0⟩
  | cons a h ih =>
    rw [SWord_cons]
    exact S_preserves_suffix_one_zeros hk a w _ ih.1 ih.2

lemma mem_orbit_last {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool)
    {u' : Fin ℓ → Bool} (hu' : u' ∈ orbit w u) :
    u' ⟨ℓ - 1, by omega⟩ = u ⟨ℓ - 1, by omega⟩ := by
  rcases mem_orbit.mp hu' with ⟨h, rfl⟩
  clear hu'
  induction h with
  | nil => rw [SWord_nil]
  | cons a h ih =>
    rw [SWord_cons, S_apply_last a w _ (by simp; omega), ih]

lemma mem_orbit_unitLast_last {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w : Fin ℓ → Bool)
    {u' : Fin ℓ → Bool} (hu' : u' ∈ orbit w unitLast) :
    u' ⟨ℓ - 1, by omega⟩ = true := by
  have h := S_suffix_one_zeros (k := 0) (by omega) w unitLast
    (by simp [unitLast_apply, Nat.sub_add_cancel hℓ])
    (fun j hj ↦ by exfalso; simp at hj; omega) hu'
  simpa using h.1

theorem card_orbit_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool) :
    (orbit w u).card ≤ 2 ^ (ℓ - 1) := by
  have hcard :
      Fintype.card (orbit w u) ≤ Fintype.card (Fin (ℓ - 1) → Bool) := by
    refine Fintype.card_le_of_injective
      (fun u' : orbit w u ↦ fun i : Fin (ℓ - 1) ↦ u'.1 ⟨i.val, by omega⟩) ?_
    intro u₁ u₂ h
    apply Subtype.ext
    ext j
    by_cases hj : j.val < ℓ - 1
    · exact congr_fun h ⟨j.val, hj⟩
    · have hj_eq : j = ⟨ℓ - 1, by omega⟩ := by ext; simp; omega
      rw [hj_eq, mem_orbit_last hℓ w u u₁.2, mem_orbit_last hℓ w u u₂.2]
  simpa [Fintype.card_coe] using hcard

/-! ### Prefix zeros and orbit lower bound -/

lemma S_prefix_zeros {ℓ k : ℕ} (hk : k ≤ ℓ) (a : Bool) (w u : Fin ℓ → Bool)
    (hu : ∀ i : Fin ℓ, i.val < k → u i = false) :
    ∀ i : Fin ℓ, i.val + 1 < k → S a w u i = false := by
  intro i hi
  have hlt : i.val + 1 < ℓ := by omega
  rw [S_apply_lt a w u hlt]
  have h1 : u i = false := hu i (by omega)
  have h2 : u ⟨i.val + 1, hlt⟩ = false := hu ⟨i.val + 1, hlt⟩ hi
  simp [h1, h2]

theorem SWord_prefix_zeros {ℓ k : ℕ} (hk : k ≤ ℓ) (h : List Bool) (w u : Fin ℓ → Bool)
    (hu : ∀ i : Fin ℓ, i.val + 1 < k → u i = false) (hh : h.length < k) :
    ∀ i : Fin ℓ, i.val + 1 < k - h.length → SWord h w u i = false := by
  induction h generalizing k with
  | nil => simpa using hu
  | cons a h ih =>
    intro i hi
    simp only [List.length_cons] at hh hi
    rw [SWord_cons]
    have hih : ∀ j : Fin ℓ, j.val < k - h.length - 1 → SWord h w u j = false := by
      intro j hj
      exact ih hk hu (by omega) j (by omega)
    exact S_prefix_zeros (k := k - h.length - 1) (by omega) a w (SWord h w u) hih i
      (by omega)

lemma SWord_unitLast_prefix_zeros {ℓ : ℕ} (h : List Bool) (w : Fin ℓ → Bool)
    (hh : h.length < ℓ) :
    ∀ i : Fin ℓ, i.val + 1 < ℓ - h.length → SWord h w unitLast i = false := by
  refine SWord_prefix_zeros (k := ℓ) le_rfl h w unitLast ?_ hh
  intro i hi
  simp [unitLast_apply, show i.val + 1 ≠ ℓ by omega]

/-- Standard basis word `0^i 1 0^{ℓ - 1 - i}` in `{0, 1}^ℓ`. -/
def basisWord {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ → Bool :=
  fun j ↦ decide (j = i)

@[simp]
lemma basisWord_apply {ℓ : ℕ} (i j : Fin ℓ) : basisWord i j = decide (j = i) := by rfl

lemma S_basisWord_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Bool) (w : Fin ℓ → Bool) :
    S a w (basisWord ⟨0, hℓ⟩) = basisWord ⟨0, hℓ⟩ := by
  ext j
  rw [S_apply]
  by_cases hj : j.val + 1 < ℓ
  · simp only [hj, ↓reduceDIte, basisWord_apply]
    have hne : (⟨j.val + 1, hj⟩ : Fin ℓ) ≠ ⟨0, hℓ⟩ := by
      intro h; exact absurd (congrArg Fin.val h) (by simp)
    simp [hne]
  · simp [hj]

lemma S_basisWord_self {ℓ : ℕ} (w : Fin ℓ → Bool) {i : Fin ℓ} (hi : 0 < i.val) :
    S (w i) w (basisWord i) = wordXor (basisWord ⟨i.val - 1, by omega⟩) (basisWord i) := by
  ext j
  rw [S_apply, wordXor_apply]
  by_cases hj : j.val + 1 < ℓ
  · simp only [hj, ↓reduceDIte, basisWord_apply]
    by_cases hj1 : j.val + 1 = i.val
    · have h1 : (⟨j.val + 1, hj⟩ : Fin ℓ) = i := Fin.ext hj1
      have h2 : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
      have h3 : j ≠ i := by intro h; exact absurd (congrArg Fin.val h) (by omega)
      rw [h1, decide_eq_true rfl, decide_eq_false h3]
      have h2' : decide (j = ⟨i.val - 1, by omega⟩) = true := decide_eq_true h2
      simp [h2']
    · have h1 : (⟨j.val + 1, hj⟩ : Fin ℓ) ≠ i := by
        intro h; exact hj1 (congrArg Fin.val h)
      have h2 : j ≠ ⟨i.val - 1, by omega⟩ := by
        intro h; exact hj1 (by have := congrArg Fin.val h; simp at this; omega)
      simp [h1, h2]
  · have h2 : j ≠ ⟨i.val - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hj, h2]

lemma S_basisWord_not_self {ℓ : ℕ} (w : Fin ℓ → Bool) (i : Fin ℓ) :
    S (!(w i)) w (basisWord i) = basisWord i := by
  ext j
  rw [S_apply]
  by_cases hj : j.val + 1 < ℓ
  · simp only [hj, ↓reduceDIte, basisWord_apply]
    by_cases hj1 : j.val + 1 = i.val
    · have h1 : (⟨j.val + 1, hj⟩ : Fin ℓ) = i := Fin.ext hj1
      rw [h1]
      cases w i <;> simp
    · have h1 : (⟨j.val + 1, hj⟩ : Fin ℓ) ≠ i := by
        intro h; exact hj1 (congrArg Fin.val h)
      simp [h1]
  · simp [hj]

lemma S_prefix_zero_one {ℓ : ℕ} (w u : Fin ℓ → Bool) {i : ℕ} (hi : i < ℓ) (hi1 : 1 ≤ i)
    (hpre : ∀ j : Fin ℓ, j.val < i → u j = false) (hu : u ⟨i, hi⟩ = true) :
    (∀ j : Fin ℓ, j.val < i - 1 → S (w ⟨i, hi⟩) w u j = false) ∧
      S (w ⟨i, hi⟩) w u ⟨i - 1, by omega⟩ = true := by
  constructor
  · intro j hj
    have hlt : j.val + 1 < ℓ := by omega
    rw [S_apply_lt _ w u hlt]
    rw [hpre j (by omega), hpre ⟨j.val + 1, hlt⟩ (by simp; omega)]
    simp
  · have hlt : (⟨i - 1, by omega⟩ : Fin ℓ).val + 1 < ℓ := by simp; omega
    rw [S_apply_lt _ w u hlt]
    have heq : (⟨(⟨i - 1, by omega⟩ : Fin ℓ).val + 1, hlt⟩ : Fin ℓ) = ⟨i, hi⟩ := by
      ext; simp; omega
    rw [heq, hu, hpre ⟨i - 1, by omega⟩ (by simp; omega)]
    simp

private noncomputable def unitLastChain {ℓ : ℕ} (w : Fin ℓ → Bool) : ℕ → Fin ℓ → Bool
  | 0 => unitLast
  | k + 1 =>
    if h : k + 1 < ℓ then S (w ⟨ℓ - 1 - k, by omega⟩) w (unitLastChain w k)
    else unitLastChain w k

private lemma unitLastChain_mem_orbit {ℓ : ℕ} (w : Fin ℓ → Bool) (k : ℕ) :
    unitLastChain w k ∈ orbit w unitLast := by
  induction k with
  | zero => exact self_mem_orbit w unitLast
  | succ k ih =>
    unfold unitLastChain
    split_ifs
    · exact S_mem_orbit _ ih
    · exact ih

private lemma unitLastChain_prefix {ℓ : ℕ} (w : Fin ℓ → Bool) :
    ∀ k : ℕ, (hk : k < ℓ) →
      (∀ j : Fin ℓ, j.val < ℓ - 1 - k → unitLastChain w k j = false) ∧
        unitLastChain w k ⟨ℓ - 1 - k, by omega⟩ = true
  | 0, hk => by
    refine ⟨fun j hj ↦ ?_, by simp [unitLastChain, unitLast_apply]; omega⟩
    simp [unitLastChain, unitLast_apply]
    omega
  | k + 1, hk => by
    have ih := unitLastChain_prefix w k (by omega)
    have hstep := S_prefix_zero_one w (unitLastChain w k) (i := ℓ - 1 - k)
      (by omega) (by omega) ih.1 ih.2
    have hdef : unitLastChain w (k + 1) =
        S (w ⟨ℓ - 1 - k, by omega⟩) w (unitLastChain w k) := by
      simp [unitLastChain, hk]
    rw [hdef]
    refine ⟨fun j hj ↦ hstep.1 j (by omega), ?_⟩
    have hfin : (⟨ℓ - 1 - (k + 1), by omega⟩ : Fin ℓ) = ⟨ℓ - 1 - k - 1, by omega⟩ := by
      ext; simp; omega
    rw [hfin]
    exact hstep.2

theorem le_card_orbit_unitLast {ℓ : ℕ} (w : Fin ℓ → Bool) :
    ℓ ≤ (orbit w unitLast).card := by
  have hinj : Function.Injective (fun i : Fin ℓ ↦
      (⟨unitLastChain w i.val, unitLastChain_mem_orbit w i.val⟩ : orbit w unitLast)) := by
    intro i j hij
    have hval : unitLastChain w i.val = unitLastChain w j.val := congrArg Subtype.val hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hi := unitLastChain_prefix w i.val i.isLt
      have hj := unitLastChain_prefix w j.val j.isLt
      have h0 : unitLastChain w i.val ⟨ℓ - 1 - j.val, by omega⟩ = false :=
        hi.1 ⟨ℓ - 1 - j.val, by omega⟩ (by simp; omega)
      have h1 : unitLastChain w j.val ⟨ℓ - 1 - j.val, by omega⟩ = true := hj.2
      rw [hval, h1] at h0
      exact Bool.false_ne_true h0.symm
    · have hi := unitLastChain_prefix w i.val i.isLt
      have hj := unitLastChain_prefix w j.val j.isLt
      have h0 : unitLastChain w j.val ⟨ℓ - 1 - i.val, by omega⟩ = false :=
        hj.1 ⟨ℓ - 1 - i.val, by omega⟩ (by simp; omega)
      have h1 : unitLastChain w i.val ⟨ℓ - 1 - i.val, by omega⟩ = true := hi.2
      rw [← hval, h1] at h0
      exact Bool.false_ne_true h0.symm
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj

/-! ### Associated matrix properties -/

lemma MBit_apply_SPermOrbit {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) (u' : orbit w u) :
    MBit a w u u' (SPermOrbit a w u u') = if T a w u'.1 then (-1 : ℂ) else 1 := by
  rw [MBit_apply, SPermOrbit_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

lemma MBit_apply_eq_zero_of_ne {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool)
    {u' u'' : orbit w u} (hne : u'' ≠ SPermOrbit a w u u') :
    MBit a w u u' u'' = 0 := by
  rw [MBit_apply]
  have hneq : S a w u'.1 ≠ u''.1 := fun h ↦ hne (Subtype.ext h.symm)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hneq

theorem MBit_row_unique {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) (u' : orbit w u) :
    ∃! u'' : orbit w u, MBit a w u u' u'' ≠ 0 := by
  refine ⟨SPermOrbit a w u u', ?_, ?_⟩
  · dsimp only
    rw [MBit_apply_SPermOrbit]
    split_ifs <;> norm_num
  · intro u'' hu''
    by_contra hne
    exact hu'' (MBit_apply_eq_zero_of_ne a w u hne)

theorem MBit_col_unique {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) (u'' : orbit w u) :
    ∃! u' : orbit w u, MBit a w u u' u'' ≠ 0 := by
  refine ⟨(SPermOrbit a w u).symm u'', ?_, ?_⟩
  · dsimp only
    rw [MBit_apply, S_SPermOrbit_symm, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    split_ifs <;> norm_num
  · intro u' hu'
    rw [MBit_apply] at hu'
    have heq : S a w u'.1 = u''.1 := by
      by_contra hne
      exact hu' (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    have hsp : SPermOrbit a w u u' = u'' := Subtype.ext heq
    rw [← hsp, (SPermOrbit a w u).symm_apply_apply]

lemma MBit_toEuclideanLin_apply {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool)
    (v : EuclideanSpace ℂ (orbit w u)) (u' : orbit w u) :
    (MBit a w u).toEuclideanLin v u' =
      (if T a w u'.1 then (-1 : ℂ) else 1) * v (SPermOrbit a w u u') := by
  change Matrix.mulVec (MBit a w u) v.ofLp u' = _
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (SPermOrbit a w u u')]
  · rw [MBit_apply_SPermOrbit]
  · intro u'' _ hne
    rw [MBit_apply_eq_zero_of_ne a w u hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem norm_MBit_toEuclideanLin {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool)
    (v : EuclideanSpace ℂ (orbit w u)) :
    ‖(MBit a w u).toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖(MBit a w u).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hterm :
        ∀ u' : orbit w u, ‖(MBit a w u).toEuclideanLin v u'‖ ^ 2 =
          ‖v (SPermOrbit a w u u')‖ ^ 2 := by
      intro u'
      rw [MBit_toEuclideanLin_apply, norm_mul]
      have h1 : ‖if T a w u'.1 then (-1 : ℂ) else 1‖ = 1 := by
        cases T a w u'.1 <;> simp
      rw [h1, one_mul]
    simp_rw [hterm]
    exact Fintype.sum_equiv (SPermOrbit a w u)
      (fun u' ↦ ‖v (SPermOrbit a w u u')‖ ^ 2) (fun u'' ↦ ‖v u''‖ ^ 2) (fun _ ↦ rfl)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_M₀_toEuclideanLin {ℓ : ℕ} (w u : Fin ℓ → Bool)
    (v : EuclideanSpace ℂ (orbit w u)) :
    ‖(M₀ w u).toEuclideanLin v‖ = ‖v‖ := by
  rw [M₀_eq, norm_MBit_toEuclideanLin]

theorem norm_M₁_toEuclideanLin {ℓ : ℕ} (w u : Fin ℓ → Bool)
    (v : EuclideanSpace ℂ (orbit w u)) :
    ‖(M₁ w u).toEuclideanLin v‖ = ‖v‖ := by
  rw [M₁_eq, norm_MBit_toEuclideanLin]

/-! ### Matrix recurrence for `vec` and `partialSumVec` -/

theorem vec_two_mul_add_bit {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool) (w u : Fin ℓ → Bool)
    {n : ℕ} (hn : 1 ≤ n) :
    vec w u (2 * n + a.toNat) = (MBit a w u).toEuclideanLin (vec w u n) := by
  ext u'
  rw [vec_apply, MBit_toEuclideanLin_apply, vec_apply, SPermOrbit_apply,
    mul_comm (if T a w u'.1 then (-1 : ℂ) else 1)]
  exact neg_one_pow_bracket_two_mul_add_bit hℓ a w u'.1 hn

theorem vec_two_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    vec w u (2 * n) = (M₀ w u).toEuclideanLin (vec w u n) := by
  simpa [M₀_eq, Bool.toNat] using vec_two_mul_add_bit hℓ false w u hn

theorem vec_two_mul_add_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    vec w u (2 * n + 1) = (M₁ w u).toEuclideanLin (vec w u n) := by
  simpa [M₁_eq, Bool.toNat] using vec_two_mul_add_bit hℓ true w u hn

/-- Constant affine offset `c(w, u) = (I - M(w, u)) v(w, u)(0) + v(w, u)(1)` from
`\label{matrix-recurrence}`. -/
noncomputable def constVec {ℓ : ℕ} (w u : Fin ℓ → Bool) : EuclideanSpace ℂ (orbit w u) :=
  (1 - M w u).toEuclideanLin (vec w u 0) + vec w u 1

lemma constVec_def {ℓ : ℕ} (w u : Fin ℓ → Bool) :
    constVec w u = (1 - M w u).toEuclideanLin (vec w u 0) + vec w u 1 := by
  rfl

private lemma one_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    (1 : Matrix ι ι ℂ).toEuclideanLin v = v := by
  have h := congr_arg (fun f ↦ f v)
    (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (n := ι) (𝕜 := ℂ) 1)
  rw [map_one] at h
  exact h.symm

theorem partialSumVec_two_mul_add_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool) (N : ℕ) :
    partialSumVec w u (2 * N + 1) =
      (M w u).toEuclideanLin (partialSumVec w u N) + constVec w u := by
  induction N with
  | zero =>
    rw [constVec_def, map_sub, LinearMap.sub_apply, one_toEuclideanLin]
    have hL : partialSumVec w u 1 = vec w u 0 + vec w u 1 := by
      simp [partialSumVec_def, Finset.sum_range_succ]
    have h0 : partialSumVec w u 0 = vec w u 0 := by
      simp [partialSumVec_def]
    rw [mul_zero, zero_add, hL, h0]
    abel
  | succ N ih =>
    have h1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
    have hsum :
        partialSumVec w u (2 * (N + 1) + 1) =
          partialSumVec w u (2 * N + 1) + vec w u (2 * (N + 1)) +
            vec w u (2 * (N + 1) + 1) := by
      simp only [partialSumVec_def]
      have heq : 2 * (N + 1) + 1 + 1 = (2 * N + 1 + 1) + 1 + 1 := by omega
      rw [heq, Finset.sum_range_succ, Finset.sum_range_succ]
      have hidx1 : 2 * N + 1 + 1 = 2 * (N + 1) := by omega
      have hidx2 : 2 * N + 1 + 1 + 1 = 2 * (N + 1) + 1 := by omega
      rw [hidx1, hidx2, add_assoc]
    have hnext : partialSumVec w u (N + 1) = partialSumVec w u N + vec w u (N + 1) := by
      simp [partialSumVec_def, Finset.sum_range_succ]
    rw [hsum, ih, vec_two_mul hℓ w u h1, vec_two_mul_add_one hℓ w u h1, hnext, map_add]
    have hM :
        (M w u).toEuclideanLin (vec w u (N + 1)) =
          (M₀ w u).toEuclideanLin (vec w u (N + 1)) +
            (M₁ w u).toEuclideanLin (vec w u (N + 1)) := by
      rw [M_eq, map_add, LinearMap.add_apply]
    rw [hM]
    abel

/-! ### Spectral growth criterion -/

private lemma norm_vec_eq_sqrt_card {ℓ : ℕ} (w u : Fin ℓ → Bool) (n : ℕ) :
    ‖vec w u n‖ = √((orbit w u).card : ℝ) := by
  have hsq : ‖vec w u n‖ ^ 2 = (orbit w u).card := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ u' : orbit w u, ‖vec w u n u'‖ ^ 2 = 1 := by
      intro u'
      rw [vec_apply, norm_pow, norm_neg, norm_one, one_pow, one_pow]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma partialSumVec_step {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool) (N : ℕ) :
    ∃ d : EuclideanSpace ℂ (orbit w u),
      ‖d‖ ≤ √((orbit w u).card : ℝ) ∧
        partialSumVec w u N =
          (M w u).toEuclideanLin (partialSumVec w u (N / 2)) + (constVec w u + d) := by
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hdiv : N / 2 = m := by omega
    have hV : partialSumVec w u (2 * m + 1) = partialSumVec w u N + vec w u (N + 1) := by
      simp only [partialSumVec_def]
      have heq : 2 * m + 1 + 1 = (N + 1) + 1 := by omega
      rw [heq, Finset.sum_range_succ]
    refine ⟨-vec w u (N + 1), by rw [norm_neg, norm_vec_eq_sqrt_card], ?_⟩
    have hsub : partialSumVec w u N = partialSumVec w u (2 * m + 1) - vec w u (N + 1) := by
      rw [hV]; abel
    rw [hsub, partialSumVec_two_mul_add_one hℓ w u m, hdiv]
    abel
  · have hdiv : N / 2 = m := by omega
    refine ⟨0, by simp [Real.sqrt_nonneg], ?_⟩
    rw [hdiv, hm, partialSumVec_two_mul_add_one hℓ w u m, add_zero]

private lemma partialSumVec_decomp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool) :
    ∀ k N : ℕ, N < 2 ^ k →
      ∃ m : ℕ, m ≤ k ∧ ∃ f : ℕ → EuclideanSpace ℂ (orbit w u),
        (∀ r ≤ m, ‖f r‖ ≤ ‖constVec w u‖ + √((orbit w u).card : ℝ)) ∧
          partialSumVec w u N =
            ∑ r ∈ Finset.range (m + 1),
              (Matrix.toEuclideanCLM (n := orbit w u) (𝕜 := ℂ) (M w u) ^ r) (f r) := by
  intro k
  induction k with
  | zero =>
    intro N hN
    have hN0 : N = 0 := by rw [pow_zero] at hN; omega
    subst hN0
    refine ⟨0, le_rfl, fun _ ↦ vec w u 0, ?_, ?_⟩
    · intro r _
      rw [norm_vec_eq_sqrt_card]
      exact le_add_of_nonneg_left (norm_nonneg _)
    · simp [partialSumVec_def]
  | succ k ih =>
    intro N hN
    by_cases hN0 : N = 0
    · subst hN0
      refine ⟨0, Nat.zero_le _, fun _ ↦ vec w u 0, ?_, ?_⟩
      · intro r _
        rw [norm_vec_eq_sqrt_card]
        exact le_add_of_nonneg_left (norm_nonneg _)
      · simp [partialSumVec_def]
    · have hdiv : N / 2 < 2 ^ k := by
        rw [pow_succ'] at hN
        omega
      obtain ⟨m, hm, f, hf_bound, hf_sum⟩ := ih (N / 2) hdiv
      obtain ⟨d, hd_norm, hd_eq⟩ := partialSumVec_step hℓ w u N
      let T : EuclideanSpace ℂ (orbit w u) →L[ℂ] EuclideanSpace ℂ (orbit w u) :=
        Matrix.toEuclideanCLM (n := orbit w u) (𝕜 := ℂ) (M w u)
      have hTM : ∀ x, (M w u).toEuclideanLin x = T x := fun x ↦
        (congr_arg (fun g ↦ g x) (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (M w u))).symm
      let g : ℕ → EuclideanSpace ℂ (orbit w u)
        | 0 => constVec w u + d
        | r + 1 => f r
      refine ⟨m + 1, Nat.succ_le_succ hm, g, ?_, ?_⟩
      · intro r hr
        cases r with
        | zero =>
          calc ‖g 0‖ = ‖constVec w u + d‖ := rfl
            _ ≤ ‖constVec w u‖ + ‖d‖ := norm_add_le _ _
            _ ≤ ‖constVec w u‖ + √((orbit w u).card : ℝ) := add_le_add_right hd_norm _
        | succ r =>
          exact hf_bound r (Nat.succ_le_succ_iff.mp hr)
      · calc partialSumVec w u N
            = T (∑ r ∈ Finset.range (m + 1), (T ^ r) (f r)) + (constVec w u + d) := by
                rw [hd_eq, hTM, hf_sum]
          _ = (∑ r ∈ Finset.range (m + 1), (T ^ (r + 1)) (g (r + 1))) + (T ^ 0) (g 0) := by
                rw [map_sum, pow_zero]
                congr 1
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [pow_succ']
                rfl
          _ = ∑ r ∈ Finset.range (m + 1 + 1), (T ^ r) (g r) :=
                (Finset.sum_range_succ' (fun r ↦ (T ^ r) (g r)) (m + 1)).symm

private lemma geom_sum_le_of_one_lt {ρ : ℝ} (hρ : 1 < ρ) (n : ℕ) :
    ∑ r ∈ Finset.range n, ρ ^ r ≤ ρ ^ n / (ρ - 1) := by
  rw [geom_sum_eq hρ.ne']
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_pos.mpr hρ).le

theorem eval_growth {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w u : Fin ℓ → Bool)
    (heig : ∀ μ : ℂ, Module.End.HasEigenvalue (M w u).toEuclideanLin μ → ‖μ‖ < 2) :
    PropertyQ w u ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ u' : orbit w u,
        (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ bracket w u'.1 n) =O[atTop]
          fun N : ℕ ↦ (N : ℝ) ^ (1 - ε) := by
  let E := EuclideanSpace ℂ (orbit w u)
  let T : E →L[ℂ] E := Matrix.toEuclideanCLM (n := orbit w u) (𝕜 := ℂ) (M w u)
  have hNonempty : Nonempty (orbit w u) := ⟨⟨u, self_mem_orbit w u⟩⟩
  have hNontrivE : Nontrivial E := by
    let v₀ : E := EuclideanSpace.single ⟨u, self_mem_orbit w u⟩ (1 : ℂ)
    exact { exists_pair_ne := ⟨v₀, 0, fun hv ↦ by
      have hpt := congr_arg (fun x : E ↦ x ⟨u, self_mem_orbit w u⟩) hv
      simp [v₀] at hpt⟩ }
  have hNontrivT : Nontrivial (E →L[ℂ] E) := by
    obtain ⟨x, y, hxy⟩ := hNontrivE
    exact { exists_pair_ne := ⟨1, 0, fun h10 ↦ hxy (by
      calc x = (1 : E →L[ℂ] E) x := rfl
        _ = (0 : E →L[ℂ] E) x := congr_arg (fun f : E →L[ℂ] E ↦ f x) h10
        _ = 0 := rfl
        _ = (0 : E →L[ℂ] E) y := rfl
        _ = (1 : E →L[ℂ] E) y := (congr_arg (fun f : E →L[ℂ] E ↦ f y) h10).symm
        _ = y := rfl)⟩ }
  have hspec : ∀ μ ∈ spectrum ℂ T, ‖μ‖₊ < (2 : ℝ≥0) := by
    intro μ hμ
    rw [ContinuousLinearMap.spectrum_eq] at hμ
    have hTlin : (T : Module.End ℂ E) = (M w u).toEuclideanLin :=
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (M w u)
    rw [hTlin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
    exact heig μ hμ
  have hsr : spectralRadius ℂ T < ((2 : ℝ≥0) : ℝ≥0∞) :=
    spectrum.spectralRadius_lt_of_forall_lt T hspec
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hsr
  have hgr : gelfandRadius T < 2 := by
    by_contra hle
    push Not at hle
    have hle' : ((2 : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (gelfandRadius T) := by
      simpa using ENNReal.ofReal_le_ofReal hle
    exact hsr.not_ge hle'
  let ρ : ℝ := max (3 / 2) ((gelfandRadius T + 2) / 2)
  have hρ1 : 1 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρg : gelfandRadius T < ρ :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hρ2 : ρ < 2 := max_lt (by norm_num) (by linarith)
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨C, hC0, hCbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hρg
  let α : ℝ := Real.log ρ / Real.log 2
  let ε : ℝ := 1 - α
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ1
  have hlogρ_lt : Real.log ρ < Real.log 2 := Real.log_lt_log hρ0 hρ2
  have hα0 : 0 < α := div_pos hlogρ_pos hlog2
  have hα1 : α < 1 := (div_lt_one hlog2).mpr hlogρ_lt
  have hε : 0 < ε := by simp only [ε]; linarith
  let K : ℝ := ‖constVec w u‖ + √((orbit w u).card : ℝ)
  have hK : 0 ≤ K := add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  let C' : ℝ := C * K * ρ ^ 2 / (ρ - 1)
  have hO_eps :
      (fun N : ℕ ↦ partialSumVec w u N) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 - ε) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C', eventually_atTop.mpr ⟨1, fun N hN1 ↦ ?_⟩⟩
    have hlogN : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by omega) N
    obtain ⟨m, hm, f, hf_bound, hf_sum⟩ :=
      partialSumVec_decomp hℓ w u (Nat.log 2 N + 1) N hlogN
    have hnorm1 : ‖partialSumVec w u N‖ ≤
        ∑ r ∈ Finset.range (m + 1), (C * ρ ^ r) * K := by
      rw [hf_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      calc ‖(T ^ r) (f r)‖ ≤ ‖T ^ r‖ * ‖f r‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C * ρ ^ r) * K :=
          mul_le_mul (hCbound r) (hf_bound r hrm) (norm_nonneg _) (by positivity)
    have hnorm2 :
        ∑ r ∈ Finset.range (m + 1), (C * ρ ^ r) * K ≤
          (C * K) * ∑ r ∈ Finset.range (Nat.log 2 N + 2), ρ ^ r := by
      have hrw :
          ∑ r ∈ Finset.range (m + 1), (C * ρ ^ r) * K =
            (C * K) * ∑ r ∈ Finset.range (m + 1), ρ ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hrw]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0.le hK)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : m + 1 ≤ Nat.log 2 N + 2))
        (fun _ _ _ ↦ pow_nonneg hρ0.le _)
    have hgeom :
        ∑ r ∈ Finset.range (Nat.log 2 N + 2), ρ ^ r ≤
          ρ ^ 2 * ρ ^ Nat.log 2 N / (ρ - 1) := by
      have h := geom_sum_le_of_one_lt hρ1 (Nat.log 2 N + 2)
      rwa [pow_add, mul_comm (ρ ^ Nat.log 2 N) (ρ ^ 2)] at h
    have hpow : ρ ^ Nat.log 2 N ≤ (N : ℝ) ^ α := by
      have h2ρ : (2 : ℝ) ^ α = ρ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul : Real.log 2 * α = Real.log ρ := by
          simp only [α]
          field_simp [hlog2.ne']
        rw [hmul, Real.exp_log hρ0]
      have hnat : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      calc ρ ^ Nat.log 2 N = ((2 : ℝ) ^ α) ^ (Nat.log 2 N : ℝ) := by
            rw [h2ρ, Real.rpow_natCast]
        _ = ((2 : ℝ) ^ (Nat.log 2 N : ℕ)) ^ α := by
            rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ (N : ℝ) ^ α :=
            Real.rpow_le_rpow (by positivity) hnat hα0.le
    have hN_rpow : 0 ≤ (N : ℝ) ^ (1 - ε) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have h1ε : 1 - ε = α := by simp only [ε]; ring
    calc ‖partialSumVec w u N‖
        ≤ (C * K) * (ρ ^ 2 * ρ ^ Nat.log 2 N / (ρ - 1)) :=
          hnorm1.trans (hnorm2.trans (mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC0.le hK)))
      _ = C' * ρ ^ Nat.log 2 N := by simp only [C']; ring
      _ ≤ C' * (N : ℝ) ^ α := by
          refine mul_le_mul_of_nonneg_left hpow ?_
          have : 0 < ρ - 1 := sub_pos.mpr hρ1
          positivity
      _ = C' * ‖(N : ℝ) ^ (1 - ε)‖ := by rw [← h1ε, Real.norm_of_nonneg hN_rpow]
  have hQ : PropertyQ w u := (propertyQ_iff w u).mpr ⟨ε, hε, hO_eps⟩
  refine ⟨hQ, ε, hε, fun u' ↦ ?_⟩
  rw [Asymptotics.isBigO_iff] at hO_eps ⊢
  obtain ⟨c, hc⟩ := hO_eps
  refine ⟨c, ?_⟩
  filter_upwards [hc] with N hN
  have hpt : ‖partialSumVec w u N u'‖ ≤ ‖partialSumVec w u N‖ := PiLp.norm_apply_le _ _
  rw [partialSumVec_apply] at hpt
  exact hpt.trans hN

theorem propertyP_of_propertyQ_unitLast {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w : Fin ℓ → Bool)
    (hQ : PropertyQ w unitLast) :
    PropertyP (List.ofFn w) := by
  rw [propertyQ_iff] at hQ
  rw [propertyP_iff]
  rcases hQ with ⟨ε, hε, hO⟩
  refine ⟨ε, hε, ?_⟩
  rw [Asymptotics.isBigO_iff] at hO ⊢
  obtain ⟨c, hc⟩ := hO
  refine ⟨c, ?_⟩
  filter_upwards [hc] with N hN
  let u₀ : orbit w unitLast := ⟨unitLast, self_mem_orbit w unitLast⟩
  have hnorm :
      ‖∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ s (List.ofFn w) n‖ =
        ‖partialSumVec w unitLast N u₀‖ := by
    have hcast :
        ((∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ s (List.ofFn w) n : ℝ) : ℂ) =
          partialSumVec w unitLast N u₀ := by
      rw [partialSumVec_apply]
      push_cast
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change (-1 : ℂ) ^ s (List.ofFn w) n = (-1 : ℂ) ^ bracket w unitLast n
      rw [bracket_unitLast hℓ w n, neg_one_pow_mod_two]
    rw [← Complex.norm_real, hcast]
  rw [hnorm]
  exact (PiLp.norm_apply_le _ _).trans hN

theorem propertyP_of_eigenvalues_lt_two {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w : Fin ℓ → Bool)
    (heig : ∀ μ : ℂ, Module.End.HasEigenvalue (M w unitLast).toEuclideanLin μ → ‖μ‖ < 2) :
    PropertyP (List.ofFn w) :=
  propertyP_of_propertyQ_unitLast hℓ w (eval_growth hℓ w unitLast heig).1

end

end Papers.arxiv_2411_09819
