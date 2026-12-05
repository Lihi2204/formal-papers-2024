module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil Immerman,
   Phokion G. Kolaitis, Jonathan Lenchner, and Rik Sengupta, "On the Number of Quantifiers Needed
   to Define Boolean Functions", lipics-mfcs-2024-34, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.34. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2024_34.Prop14Lower
public import Papers.lipics_mfcs_2024_34.StringSeparation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Arbitrary and Sparse Boolean Function Quantifier Bounds (Theorems 19, A, and B)

This module formalizes:
- `DefinesBooleanFunction` and `IsSparseFamily`,
- **Theorem 19** (Arbitrary vs. Arbitrary counting lower bound),
- **Theorem A** (worst-case quantifier number bounds for arbitrary Boolean functions),
- **Theorem B** (quantifier number bounds for sparse Boolean function families).
-/

public section

open FirstOrder Language Structure

universe u v w

namespace Papers.lipics_mfcs_2024_34

/-! ### Boolean function definability and sparsity -/

/-- A `tauString`-sentence `φ` defines `f : (Fin n → Bool) → Bool` when it separates
`{B_str hn w | f w = true}` from `{B_str hn w | f w = false}`. -/
@[expose] def DefinesBooleanFunction {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool)
    (φ : tauString.Sentence) : Prop :=
  Separates φ
    { A | ∃ w : Fin n → Bool, f w = true ∧ A = B_str hn w }
    { B | ∃ w : Fin n → Bool, f w = false ∧ B = B_str hn w }

/-- A family `f n` (`n ≥ 1`) of Boolean functions is *sparse* when `|{w | f n w = true}|` is
polynomially bounded in `n`. -/
@[expose] def IsSparseFamily (f : ∀ n : ℕ, 1 ≤ n → (Fin n → Bool) → Bool) : Prop :=
  ∃ C k : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n),
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun w => f n hn w = true)).card ≤ C * n ^ k

theorem definesBooleanFunction_iff_separates {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Bool) → Bool) (φ : tauString.Sentence) :
    DefinesBooleanFunction hn f φ ↔
      Separates φ
        { A | ∃ w ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun w => f w = true),
          A = B_str hn w }
        { B | ∃ w ∉ (Finset.univ : Finset (Fin n → Bool)).filter (fun w => f w = true),
          B = B_str hn w } := by
  simp only [DefinesBooleanFunction, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.not_eq_true]

/-! ### Theorem 19 (Arbitrary vs. Arbitrary - Lower Bound) -/

private instance : Fintype Quantifier :=
  ⟨{.ex, .all}, fun q => by cases q <;> simp⟩

private theorem card_quantifier : Fintype.card Quantifier = 2 := by decide

private theorem card_ordConst : Fintype.card OrdConst = 2 := by decide

private structure OrdType (m : ℕ) where
  rank : OrdConst ⊕ Fin m → Fin (m + 2)
  bit : OrdConst ⊕ Fin m → Bool
  deriving DecidableEq

private def ordTypeEquiv (m : ℕ) :
    OrdType m ≃ (OrdConst ⊕ Fin m → Fin (m + 2)) × (OrdConst ⊕ Fin m → Bool) where
  toFun T := (T.rank, T.bit)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeOrdType (m : ℕ) : Fintype (OrdType m) :=
  Fintype.ofEquiv _ (ordTypeEquiv m).symm

private theorem card_ordType (m : ℕ) :
    Fintype.card (OrdType m) = (2 * (m + 2)) ^ (m + 2) := by
  rw [Fintype.card_congr (ordTypeEquiv m), Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_sum, card_ordConst, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool,
    add_comm 2 m, ← mul_pow, mul_comm (m + 2) 2]

private def ordTypePt {n m : ℕ} (hn : 1 ≤ n) (xs : Fin m → Fin n) :
    OrdConst ⊕ Fin m → Fin n
  | .inl .min => ⟨0, hn⟩
  | .inl .max => ⟨n - 1, by omega⟩
  | .inr i => xs i

private theorem ordTypePt_eq_eval {n m : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) (xs : Fin m → Fin n)
    (p : tauString.Constants ⊕ Fin m) :
    ordTypePt hn xs p =
      ({ Carrier := Fin n, str := stringStruct hn w, nonempty := ⟨⟨0, hn⟩⟩,
         pebbles := xs } : PebbledStructure tauString m).eval p := by
  rcases p with (_ | _) | i <;> rfl

private def ordTypeOf {n m : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) (xs : Fin m → Fin n) :
    OrdType m :=
  let vals : Finset (Fin n) := Finset.univ.image (ordTypePt hn xs)
  { rank := fun p => ⟨(vals.filter (fun z => z < ordTypePt hn xs p)).card, by
      have hsub : vals.filter (fun z => z < ordTypePt hn xs p) ⊆ vals := Finset.filter_subset _ _
      have hcard : vals.card ≤ m + 2 := by
        calc
          vals.card ≤ Fintype.card (OrdConst ⊕ Fin m) := Finset.card_image_le.trans (by simp)
          _ = m + 2 := by
            rw [Fintype.card_sum, card_ordConst, Fintype.card_fin]
            omega
      have hmem : ordTypePt hn xs p ∈ vals := Finset.mem_image_of_mem _ (Finset.mem_univ p)
      have hlt_vals : (vals.filter (fun z => z < ordTypePt hn xs p)).card < vals.card :=
        Finset.card_lt_card ⟨hsub, fun h => by
          have := (Finset.mem_filter.1 (h hmem)).2
          exact lt_irrefl _ this⟩
      exact hlt_vals.trans_le hcard⟩
    bit := fun p => w (ordTypePt hn xs p) }

private theorem rank_lt_iff_pt_lt {n m : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) (xs : Fin m → Fin n)
    (p q : OrdConst ⊕ Fin m) :
    ((ordTypeOf hn w xs).rank p).val < ((ordTypeOf hn w xs).rank q).val ↔
      ordTypePt hn xs p < ordTypePt hn xs q := by
  let vals : Finset (Fin n) := Finset.univ.image (ordTypePt hn xs)
  let a := ordTypePt hn xs p
  let b := ordTypePt hn xs q
  have ha : a ∈ vals := Finset.mem_image_of_mem _ (Finset.mem_univ p)
  have hb : b ∈ vals := Finset.mem_image_of_mem _ (Finset.mem_univ q)
  have hmono : ∀ x y : Fin n, x ∈ vals → y ∈ vals → x < y →
      (vals.filter (· < x)).card < (vals.filter (· < y)).card := by
    intro x y hx hy hxy
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hxy⟩
    · have := (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hx, hxy⟩))).2
      exact lt_irrefl _ this
  change (vals.filter (· < a)).card < (vals.filter (· < b)).card ↔ a < b
  constructor
  · intro hcard
    rcases lt_trichotomy a b with h | heq | h
    · exact h
    · simp [heq] at hcard
    · exfalso; exact lt_asymm hcard (hmono b a hb ha h)
  · exact hmono a b ha hb

private theorem match_of_ordTypeOf_eq {n m : ℕ} (hn : 1 ≤ n)
    {w₁ w₂ : Fin n → Bool} {xs₁ xs₂ : Fin m → Fin n}
    (heq : ordTypeOf hn w₁ xs₁ = ordTypeOf hn w₂ xs₂) :
    ({ Carrier := Fin n, str := stringStruct hn w₁, nonempty := ⟨⟨0, hn⟩⟩,
       pebbles := xs₁ } : PebbledStructure tauString m).IsMatchingPair
      { Carrier := Fin n, str := stringStruct hn w₂, nonempty := ⟨⟨0, hn⟩⟩,
        pebbles := xs₂ } := by
  have hlt : ∀ p q : OrdConst ⊕ Fin m,
      ordTypePt hn xs₁ p < ordTypePt hn xs₁ q ↔ ordTypePt hn xs₂ p < ordTypePt hn xs₂ q := by
    intro p q
    rw [← rank_lt_iff_pt_lt hn w₁ xs₁, ← rank_lt_iff_pt_lt hn w₂ xs₂, heq]
  have heq_pt : ∀ p q : OrdConst ⊕ Fin m,
      ordTypePt hn xs₁ p = ordTypePt hn xs₁ q ↔ ordTypePt hn xs₂ p = ordTypePt hn xs₂ q := by
    intro p q
    constructor
    · intro h
      have h1 := hlt p q
      have h2 := hlt q p
      rw [h] at h1 h2
      rcases lt_trichotomy (ordTypePt hn xs₂ p) (ordTypePt hn xs₂ q) with hlt2 | heq2 | hgt2
      · exfalso; exact (lt_irrefl _ (h1.2 hlt2))
      · exact heq2
      · exfalso; exact (lt_irrefl _ (h2.2 hgt2))
    · intro h
      have h1 := hlt p q
      have h2 := hlt q p
      rw [h] at h1 h2
      rcases lt_trichotomy (ordTypePt hn xs₁ p) (ordTypePt hn xs₁ q) with hlt1 | heq1 | hgt1
      · exfalso; exact (lt_irrefl _ (h1.1 hlt1))
      · exact heq1
      · exfalso; exact (lt_irrefl _ (h2.1 hgt1))
  refine ⟨fun p q => ?_, fun {l} R f => ?_⟩
  · simpa only [← ordTypePt_eq_eval] using heq_pt p q
  · match l, R with
    | 1, .S =>
      have hb : (ordTypeOf hn w₁ xs₁).bit (f 0) = (ordTypeOf hn w₂ xs₂).bit (f 0) := by
        rw [heq]
      change w₁ (ordTypePt hn xs₁ (f 0)) = w₂ (ordTypePt hn xs₂ (f 0)) at hb
      change (w₁ _ = true) ↔ (w₂ _ = true)
      simp only [Function.comp_apply, ← ordTypePt_eq_eval]
      rw [hb]
    | 2, .lt =>
      change _ < _ ↔ _ < _
      simpa only [Function.comp_apply, ← ordTypePt_eq_eval] using hlt (f 0) (f 1)
    | 0, R | _ + 3, R => exact R.elim

private noncomputable def evalOrdPrefix {n : ℕ} (hn : 1 ≤ n) :
    ∀ {k' : ℕ} (P : List Quantifier), (OrdType (addLen k' P) → Bool) →
      (Fin n → Bool) → (Fin k' → Fin n) → Bool
  | _, [], g, w, xs => g (ordTypeOf hn w xs)
  | _, .all :: P, g, w, xs =>
      let _ := Classical.propDecidable
      decide (∀ x : Fin n, evalOrdPrefix hn P g w (Fin.snoc xs x) = true)
  | _, .ex :: P, g, w, xs =>
      let _ := Classical.propDecidable
      decide (∃ x : Fin n, evalOrdPrefix hn P g w (Fin.snoc xs x) = true)

private theorem prenex_factors_through_ordType {n : ℕ} (hn : 1 ≤ n) :
    ∀ {k' : ℕ} {P : List Quantifier} {ψ : tauString.BoundedFormula Empty k'},
      HasPrefix P ψ →
      ∃ g : OrdType (addLen k' P) → Bool,
        ∀ (w : Fin n → Bool) (xs : Fin k' → Fin n),
          @BoundedFormula.Realize tauString (Fin n) (stringStruct hn w) Empty k' ψ default xs ↔
            evalOrdPrefix hn P g w xs = true
  | k', [], ψ, .nil hqf => by
      classical
      let g : OrdType k' → Bool := fun T =>
        decide (∃ (w' : Fin n → Bool) (xs' : Fin k' → Fin n), ordTypeOf hn w' xs' = T ∧
          @BoundedFormula.Realize tauString (Fin n) (stringStruct hn w') Empty k' ψ default xs')
      refine ⟨g, fun w xs => ?_⟩
      simp only [evalOrdPrefix, g, decide_eq_true_eq]
      constructor
      · intro hreal; exact ⟨w, xs, rfl, hreal⟩
      · rintro ⟨w', xs', heq, hreal'⟩
        exact ((match_of_ordTypeOf_eq hn heq).realize_iff_of_isQF
          hasNoPositiveArityFunctions_tauString hqf).1 hreal'
  | k', .all :: P, _, .all hpref => by
      obtain ⟨g, hg⟩ := prenex_factors_through_ordType hn hpref
      refine ⟨g, fun w xs => ?_⟩
      simp only [BoundedFormula.realize_all, evalOrdPrefix, decide_eq_true_eq]
      exact forall_congr' fun x => hg w (Fin.snoc xs x)
  | k', .ex :: P, _, .ex hpref => by
      obtain ⟨g, hg⟩ := prenex_factors_through_ordType hn hpref
      refine ⟨g, fun w xs => ?_⟩
      simp only [BoundedFormula.realize_ex, evalOrdPrefix, decide_eq_true_eq]
      exact exists_congr fun x => hg w (Fin.snoc xs x)

private theorem addLen_zero_eq_length : ∀ (k' : ℕ) (P : List Quantifier),
    addLen k' P = k' + P.length
  | k', [] => by simp [addLen]
  | k', _ :: P => by
    rw [addLen, addLen_zero_eq_length (k' + 1) P, List.length_cons]
    omega

private theorem evalOrdPrefix_cast {n k' : ℕ} (hn : 1 ≤ n)
    {P₁ P₂ : List Quantifier} (hP : P₁ = P₂)
    {g₁ : OrdType (addLen k' P₁) → Bool} {g₂ : OrdType (addLen k' P₂) → Bool}
    (hg : HEq g₁ g₂) (w : Fin n → Bool) (xs : Fin k' → Fin n) :
    evalOrdPrefix hn P₁ g₁ w xs = evalOrdPrefix hn P₂ g₂ w xs := by
  subst hP
  cases hg
  rfl

/-- **Theorem 19 (Arbitrary vs. Arbitrary - Lower Bound)** (`paper.md:362`): For all sufficiently
large `n`, there exists a nonempty proper subset `𝒜_sets ⊂ Fin n → Bool` such that every
sentence separating `{B_str hn w | w ∈ 𝒜_sets}` from `{B_str hn w | w ∉ 𝒜_sets}` has at least
`n / log₂ n` quantifiers. -/
theorem theorem19_arbitrary_lower :
    ∃ N : ℕ, ∀ {n : ℕ} (hn : 1 ≤ n), N ≤ n →
      ∃ 𝒜_sets : Finset (Fin n → Bool),
        𝒜_sets.Nonempty ∧ 𝒜_sets ≠ Finset.univ ∧
        ∀ φ : tauString.Sentence,
          Separates φ { A | ∃ w ∈ 𝒜_sets, A = B_str hn w }
            { B | ∃ w ∉ 𝒜_sets, B = B_str hn w } →
          (n : ℝ) / Real.logb 2 n ≤ quantifierNumber φ := by
  refine ⟨2 ^ 64, fun {n} hn hn64 => ?_⟩
  let u : ℕ := Nat.log 2 n
  have hu64 : 64 ≤ u := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hn64
  have hlog_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) hn64)
  let k : ℕ := Nat.floor ((n : ℝ) / Real.logb 2 n)
  let Prog := Sigma fun m : Fin (k + 1) =>
    (Fin m.val → Quantifier) × (OrdType m.val → Bool)
  have hProg_card : Fintype.card Prog ≤ (k + 1) * 2 ^ k * 2 ^ ((2 * (k + 2)) ^ (k + 2)) := by
    rw [Fintype.card_sigma]
    have hterm : ∀ m : Fin (k + 1),
        Fintype.card ((Fin m.val → Quantifier) × (OrdType m.val → Bool)) ≤
          2 ^ k * 2 ^ ((2 * (k + 2)) ^ (k + 2)) := by
      intro m
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, card_quantifier, card_ordType m.val]
      refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
        (Nat.pow_le_pow_right (by norm_num) ?_)
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc
      ∑ m : Fin (k + 1), Fintype.card ((Fin m.val → Quantifier) × (OrdType m.val → Bool))
        ≤ ∑ _ : Fin (k + 1), 2 ^ k * 2 ^ ((2 * (k + 2)) ^ (k + 2)) := Finset.sum_le_sum fun m _ =>
            hterm m
      _ = (k + 1) * (2 ^ k * 2 ^ ((2 * (k + 2)) ^ (k + 2))) := by simp
      _ = (k + 1) * 2 ^ k * 2 ^ ((2 * (k + 2)) ^ (k + 2)) := by ring
  by_contra hnone
  push Not at hnone
  let evalProg : Prog → Finset (Fin n → Bool) := fun ⟨m, qv, g⟩ =>
    let P := List.ofFn qv
    let g' : OrdType (addLen 0 P) → Bool :=
      cast (by rw [addLen_zero_eq_length, zero_add, List.length_ofFn]) g
    Finset.univ.filter fun w => evalOrdPrefix hn P g' w Fin.elim0 = true
  have hlt_2n : 2 ^ (2 ^ n) - 2 > Fintype.card Prog := by
    have hlog_ge_u : (u : ℝ) ≤ Real.logb 2 n := nat_log_le_real_logb hn
    have hkn : k * u ≤ n := by
      have hk_le : (k : ℝ) ≤ (n : ℝ) / Real.logb 2 n := Nat.floor_le (by positivity)
      have hku : (k : ℝ) * (u : ℝ) ≤ (n : ℝ) := by
        have h1 : (k : ℝ) * (u : ℝ) ≤ (k : ℝ) * Real.logb 2 n :=
          mul_le_mul_of_nonneg_left hlog_ge_u (Nat.cast_nonneg _)
        have h2 : (k : ℝ) * Real.logb 2 n ≤ ((n : ℝ) / Real.logb 2 n) * Real.logb 2 n :=
          mul_le_mul_of_nonneg_right hk_le hlog_pos.le
        rw [div_mul_cancel₀ _ hlog_pos.ne'] at h2
        exact h1.trans h2
      exact_mod_cast hku
    have hn_lt : n < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2u_le_n : 2 ^ u ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2k2_le : 2 * (k + 2) ≤ 2 ^ (u - 3) := by
      have hku' : k ≤ n / u := (Nat.le_div_iff_mul_le (by omega)).2 hkn
      have hn_u : n / u ≤ 2 ^ (u + 1) / 64 := by
        calc
          n / u ≤ 2 ^ (u + 1) / u := Nat.div_le_div_right hn_lt.le
          _ ≤ 2 ^ (u + 1) / 64 := Nat.div_le_div_left hu64 (by norm_num)
      have hpow6 : 2 ^ (u + 1) / 64 = 2 ^ (u - 5) := by
        rw [show u + 1 = 6 + (u - 5) by omega, pow_add, show 2 ^ 6 = 64 by norm_num,
          Nat.mul_div_right _ (by norm_num)]
      have h4_le : 4 ≤ 2 ^ (u - 5) := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (u - 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc
        2 * (k + 2) ≤ 2 * (2 ^ (u - 5) + 2) := by omega
        _ = 2 * 2 ^ (u - 5) + 4 := by ring
        _ ≤ 2 * 2 ^ (u - 5) + 2 * 2 ^ (u - 5) := by omega
        _ = 2 ^ (u - 3) := by
          rw [show u - 3 = 2 + (u - 5) by omega, pow_add]
          ring
    have hexp_lt : (u - 3) * (k + 2) ≤ n - 2 := by
      by_cases hku : u ≤ k
      · have h3k : 2 * u - 6 ≤ 3 * k := by omega
        zify [show 3 ≤ u by omega, show 2 ≤ n by omega]
        nlinarith [show k * u ≤ n by exact hkn]
      · have hk_lt : k + 2 ≤ u + 1 := by omega
        have hu2 : (u + 1) * u ≤ 2 ^ u := two_mul_add_two_le_two_pow u (by omega)
        have hm : (u - 3) * (k + 2) + 2 ≤ (u + 1) * u := by
          zify [show 3 ≤ u by omega]
          nlinarith [show (k : ℤ) + 2 ≤ u + 1 by exact_mod_cast hk_lt,
            show (64 : ℤ) ≤ u by exact_mod_cast hu64]
        omega
    have hpow_inner : (2 * (k + 2)) ^ (k + 2) ≤ 2 ^ (n - 2) := by
      calc
        (2 * (k + 2)) ^ (k + 2) ≤ (2 ^ (u - 3)) ^ (k + 2) :=
          Nat.pow_le_pow_left h2k2_le (k + 2)
        _ = 2 ^ ((u - 3) * (k + 2)) := (pow_mul 2 (u - 3) (k + 2)).symm
        _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) hexp_lt
    have hk_le_n2 : k + 1 ≤ 2 ^ (n - 2) := by
      have hk_le_n : k ≤ n := by
        calc
          k ≤ k * u := Nat.le_mul_of_pos_right k (by omega)
          _ ≤ n := hkn
      have h1 : n + 1 ≤ 2 ^ (n - 2) := by
        have hnsub : n = (n - 2) + 2 := by omega
        have hm : 100 ≤ n - 2 := by
          have : 2 ^ 64 ≥ 1000 := by norm_num
          omega
        have h2n2 : (n - 2 + 1) * (n - 2) ≤ 2 ^ (n - 2) :=
          two_mul_add_two_le_two_pow (n - 2) (by omega)
        have hlin : (n - 2) + 3 ≤ (n - 2 + 1) * (n - 2) := by nlinarith [hm]
        omega
      omega
    have hk2_le : k ≤ 2 ^ (n - 2) := by omega
    have hprod_lt : (k + 1) * 2 ^ k * 2 ^ ((2 * (k + 2)) ^ (k + 2)) ≤ 2 ^ (3 * 2 ^ (n - 2)) := by
      calc
        (k + 1) * 2 ^ k * 2 ^ ((2 * (k + 2)) ^ (k + 2))
          ≤ 2 ^ (2 ^ (n - 2)) * 2 ^ (2 ^ (n - 2)) * 2 ^ (2 ^ (n - 2)) := by
            refine Nat.mul_le_mul (Nat.mul_le_mul (hk_le_n2.trans (nat_lt_two_pow _).le)
              (Nat.pow_le_pow_right (by norm_num) hk2_le))
              (Nat.pow_le_pow_right (by norm_num) hpow_inner)
        _ = 2 ^ (3 * 2 ^ (n - 2)) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have h4_eq : 2 ^ n = 4 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n = 2 + (n - 2) by omega, pow_add]
      ring
    have hroom : 2 ^ (3 * 2 ^ (n - 2)) + 2 < 2 ^ (4 * 2 ^ (n - 2)) := by
      have h2n2 : 16 ≤ 2 ^ (n - 2) := by
        calc
          16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow_step : 2 ^ (3 * 2 ^ (n - 2)) * 4 ≤ 2 ^ (4 * 2 ^ (n - 2)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 1 ≤ 2 ^ (3 * 2 ^ (n - 2)) := Nat.one_le_pow _ _ (by norm_num)
      omega
    rw [h4_eq]
    omega
  let ProperSub := { s : Finset (Fin n → Bool) // s.Nonempty ∧ s ≠ Finset.univ }
  have hProper_card : 2 ^ (2 ^ n) - 2 ≤ Fintype.card ProperSub := by
    have hfilt : (Finset.univ : Finset (Finset (Fin n → Bool))).filter
        (fun s => s.Nonempty ∧ s ≠ Finset.univ) =
        ((Finset.univ : Finset (Finset (Fin n → Bool))).erase ∅).erase Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.nonempty_iff_ne_empty, and_comm]
    have hcard_filt : ((Finset.univ : Finset (Finset (Fin n → Bool))).filter
        (fun s => s.Nonempty ∧ s ≠ Finset.univ)).card = 2 ^ (2 ^ n) - 2 := by
      rw [hfilt, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
      · simp; omega
      · simp
      · exact Finset.mem_erase.2 ⟨(Finset.univ_nonempty (α := Fin n → Bool)).ne_empty,
          Finset.mem_univ _⟩
    rw [Fintype.card_subtype]
    exact hcard_filt.symm.le
  have hmap : ∀ s : ProperSub, ∃ p : Prog, evalProg p = s.1 := by
    intro ⟨s, hs_ne, hs_nu⟩
    obtain ⟨φ, hsep, hlt_qn⟩ := hnone s hs_ne hs_nu
    have hqn_le : quantifierNumber φ ≤ k := by
      have hlt_floor : (quantifierNumber φ : ℝ) < (k : ℝ) + 1 :=
        hlt_qn.trans (Nat.lt_floor_add_one _)
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast hlt_floor)
    obtain ⟨P, ψ, hPlen, hpref, hequiv⟩ := exists_prenex_hasPrefix_equiv φ
    obtain ⟨g, hg⟩ := prenex_factors_through_ordType hn hpref
    let m : Fin (k + 1) := ⟨P.length, by omega⟩
    let qv : Fin m.val → Quantifier := fun i => P.get i
    have hP_eq : List.ofFn qv = P := List.ofFn_get P
    let g' : OrdType m.val → Bool :=
      cast (by rw [addLen_zero_eq_length, zero_add]) g
    refine ⟨⟨m, qv, g'⟩, ?_⟩
    ext w
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hcast_eq : evalOrdPrefix hn (List.ofFn qv)
        (cast (by rw [addLen_zero_eq_length, zero_add, List.length_ofFn]) g') w Fin.elim0 =
        evalOrdPrefix hn P g w Fin.elim0 :=
      evalOrdPrefix_cast hn hP_eq (by simp [g']) w Fin.elim0
    rw [hcast_eq, ← hg w Fin.elim0, @hequiv (Fin n) (stringStruct hn w) ⟨⟨0, hn⟩⟩ default Fin.elim0]
    constructor
    · intro hreal
      by_contra hw
      exact hsep.2 (B_str hn w) ⟨w, hw, rfl⟩ hreal
    · intro hw
      exact hsep.1 (B_str hn w) ⟨w, hw, rfl⟩
  choose toProg htoProg using hmap
  have hinj : Function.Injective toProg := by
    intro s₁ s₂ heq
    apply Subtype.ext
    rw [← htoProg s₁, ← htoProg s₂, heq]
  have hle_card := Fintype.card_le_of_injective toProg hinj
  omega

/-! ### Theorems A and B: Boolean Function Complexity -/

/-- **Theorem A** (`paper.md:49`): For every `ε > 0`, there is a constant `C` such that every
`n`-bit Boolean function (`n ≥ 1`) is definable by a `tauString`-sentence with at most
`(1 + ε) n / log₂ n + C` quantifiers; conversely, for all sufficiently large `n`, there exist
`n`-bit Boolean functions requiring at least `n / log₂ n` quantifiers to define. -/
theorem theoremA_boolean_functions :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool),
      ∃ φ : tauString.Sentence,
        (quantifierNumber φ : ℝ) ≤ (1 + ε) * (n : ℝ) / Real.logb 2 n + C ∧
        DefinesBooleanFunction hn f φ) ∧
    (∃ N : ℕ, ∀ {n : ℕ} (hn : 1 ≤ n), N ≤ n → ∃ f : (Fin n → Bool) → Bool,
      ∀ φ : tauString.Sentence, DefinesBooleanFunction hn f φ →
        (n : ℝ) / Real.logb 2 n ≤ quantifierNumber φ) := by
  constructor
  · intro ε hε
    obtain ⟨C, hC⟩ := theorem18_arbitrary_upper hε
    refine ⟨C, fun {n} hn f => ?_⟩
    classical
    let 𝒜_sets := (Finset.univ : Finset (Fin n → Bool)).filter (fun w => f w = true)
    let ℬ_sets := Finset.univ \ 𝒜_sets
    obtain ⟨φ, hqn, hsep⟩ := hC hn 𝒜_sets ℬ_sets disjoint_sdiff_self_right
    refine ⟨φ, hqn, ?_⟩
    rw [definesBooleanFunction_iff_separates]
    simpa [𝒜_sets, ℬ_sets] using hsep
  · obtain ⟨N, hN⟩ := theorem19_arbitrary_lower
    refine ⟨N, fun {n} hn hnN => ?_⟩
    obtain ⟨𝒜_sets, _, _, hlb⟩ := hN hn hnN
    classical
    let f : (Fin n → Bool) → Bool := fun w => decide (w ∈ 𝒜_sets)
    refine ⟨f, fun φ hdef => ?_⟩
    apply hlb φ
    have hfilt : (Finset.univ : Finset (Fin n → Bool)).filter (fun w => f w = true) = 𝒜_sets := by
      ext w; simp [f]
    rw [definesBooleanFunction_iff_separates, hfilt] at hdef
    exact hdef

/-- **Theorem B** (`paper.md:53`): For every `ε > 0` and every sparse family `f` of Boolean
functions, there is a constant `C` (depending on `f, ε`) such that for all `n ≥ 1`, `f n` is
definable by a sentence with at most `(1 + ε) log₂ n + C` quantifiers; conversely, there is a
sparse family of Boolean functions requiring at least `Nat.log 2 n` quantifiers for all `n ≥ 4`. -/
theorem theoremB_sparse_boolean_functions :
    (∀ (f : ∀ n : ℕ, 1 ≤ n → (Fin n → Bool) → Bool), IsSparseFamily f →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n),
        ∃ φ : tauString.Sentence,
          (quantifierNumber φ : ℝ) ≤ (1 + ε) * Real.logb 2 n + C ∧
          DefinesBooleanFunction hn (f n hn) φ) ∧
    (∃ f : ∀ n : ℕ, 1 ≤ n → (Fin n → Bool) → Bool, IsSparseFamily f ∧
      ∀ (n : ℕ) (hn : 1 ≤ n), 4 ≤ n → ∀ φ : tauString.Sentence,
        DefinesBooleanFunction hn (f n hn) φ → Nat.log 2 n ≤ quantifierNumber φ) := by
  constructor
  · rintro f ⟨C_s, k_s, hsparse⟩ ε hε
    let g : ℕ → ℕ := fun n => max n (C_s * n ^ k_s)
    have hg_inf : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ g n :=
      fun M => ⟨M, fun n hn => hn.trans (le_max_left _ _)⟩
    have hg_poly : ∃ C_p N_p : ℕ, ∀ n ≥ N_p, g n ≤ C_p * n ^ max 1 k_s := by
      refine ⟨max 1 C_s, 1, fun n hn => ?_⟩
      dsimp [g]
      refine max_le ?_ ?_
      · calc
          n ≤ n ^ max 1 k_s := Nat.le_self_pow (by omega) n
          _ ≤ max 1 C_s * n ^ max 1 k_s := Nat.le_mul_of_pos_left _ (by positivity)
      · exact Nat.mul_le_mul (le_max_right 1 C_s) (Nat.pow_le_pow_right hn (le_max_right 1 k_s))
    obtain ⟨C, hC⟩ := theorem17_poly_vs_all g hg_inf hg_poly hε
    refine ⟨C, fun n hn => ?_⟩
    let 𝒜_sets := (Finset.univ : Finset (Fin n → Bool)).filter (fun w => f n hn w = true)
    have hcard : 𝒜_sets.card ≤ g n := (hsparse n hn).trans (le_max_right _ _)
    obtain ⟨φ, hqn, hsep⟩ := hC hn 𝒜_sets hcard
    refine ⟨φ, hqn, ?_⟩
    rw [definesBooleanFunction_iff_separates]
    exact hsep
  · classical
    let f : ∀ n : ℕ, 1 ≤ n → (Fin n → Bool) → Bool := fun n _ w =>
      if h4 : 4 ≤ n then decide (w = (prop14_one_vs_one_lower h4).choose) else false
    refine ⟨f, ⟨1, 0, fun n hn => ?_⟩, fun n hn hn4 φ hdef => ?_⟩
    · by_cases h4 : 4 ≤ n
      · have hfilt : (Finset.univ : Finset (Fin n → Bool)).filter (fun w => f n hn w = true) =
            {(prop14_one_vs_one_lower h4).choose} := by
          ext w; simp [f, h4]
        rw [hfilt, Finset.card_singleton]; norm_num
      · have hfilt : (Finset.univ : Finset (Fin n → Bool)).filter (fun w => f n hn w = true) =
            ∅ := by
          ext w; simp [f, h4]
        rw [hfilt, Finset.card_empty]; exact Nat.zero_le _
    · let w := (prop14_one_vs_one_lower hn4).choose
      have hw'_spec := (prop14_one_vs_one_lower hn4).choose_spec
      let w' := hw'_spec.choose
      obtain ⟨hne, hlb⟩ := hw'_spec.choose_spec
      refine hlb φ ⟨?_, ?_⟩
      · intro A hA
        rw [Set.mem_singleton_iff.1 hA]
        refine hdef.1 (B_str hn w) ⟨w, ?_, rfl⟩
        simp [f, hn4, w]
      · intro B hB
        rw [Set.mem_singleton_iff.1 hB]
        refine hdef.2 (B_str hn w') ⟨w', ?_, rfl⟩
        simp only [f, hn4, ↓reduceDIte, decide_eq_false_iff_not]
        exact hne.symm

end Papers.lipics_mfcs_2024_34
