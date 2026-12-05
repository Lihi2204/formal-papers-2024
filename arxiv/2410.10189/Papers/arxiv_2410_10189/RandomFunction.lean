module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, "Toward Better Depth Lower Bounds: Strong Composition of XOR and a Random
   Function", arXiv:2410.10189, https://arxiv.org/abs/2410.10189. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10189.Defs
import CslibFrontier.Computability.Circuit.Boolean.Formula.ConstantFree
import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import Papers.arxiv_2410_10189.GraphLemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Entropy, Formula Counting, and Random Function Hardness

Formalizes the counting and probabilistic lemmas from Sections 2 and 2.3 of `arXiv:2410.10189`:

* `binEntropy` (`h(x) = -x log₂ x - (1 - x) log₂ (1 - x)`) and the binomial upper bound
  `choose_le_two_rpow_binEntropy` (`\eqref{eq:binomialestimate}`).
* `card_deMorganFormulas_le` (Lemma `\eqref{eq:totalformulas}`, `inverse-andreev.tex:412-427`):
  the number of constant-free NNF De Morgan formulas over `n` variables with at most `l`
  leaves is at most `(17 * n) ^ l` for all `l ≥ 1` (in particular all `l ≥ 71`).
* `balanced_hard_random_function` (Lemma `lemma:balanced_hard`, `inverse-andreev.tex:435-457`):
  for any constant `α ∈ (3 / 8, 1 / 2)` (indeed any `α ∈ (0, 1 / 2)`), a uniformly random
  Boolean function `f ∈ B_n` is `α`-balanced and satisfies `L_{3/4}(f) = Ω(2^n / log₂ n)`
  with probability `1 - o(1)` as `n → ∞`.
-/

public section

namespace Papers.arxiv_2410_10189

open Cslib Cslib.Circuits Finset Filter

/-! ### Binary entropy and binomial coefficient upper bound -/

/-- The binary entropy function `h(x) = -x log₂ x - (1 - x) log₂ (1 - x)`. -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- Upper bound of `\eqref{eq:binomialestimate}` (`inverse-andreev.tex:217`):
`C(N, k) ≤ 2 ^ (h(k / N) * N)` for all `0 ≤ k ≤ N`. -/
theorem choose_le_two_rpow_binEntropy {N k : ℕ} (hk : k ≤ N) :
    (N.choose k : ℝ) ≤ (2 : ℝ) ^ (binEntropy ((k : ℝ) / N) * N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Nat.le_zero.1 hk]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [binEntropy]
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk_pos.ne'
    simp [binEntropy, div_self hk_ne]
  set p : ℝ := (k : ℝ) / N
  have hN_R : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have hk_R : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos
  have hNmk_R : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hk_lt)
  have hp0 : 0 < p := div_pos hk_R hN_R
  have hp1 : p < 1 := (div_lt_one hN_R).2 (Nat.cast_lt.2 hk_lt)
  have h1mp0 : 0 < 1 - p := sub_pos.2 hp1
  have h1 : (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤ 1 := by
    calc (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
        ≤ ∑ j ∈ range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) :=
          single_le_sum (f := fun j => (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j))
            (fun j _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hk))
      _ = ∑ j ∈ range (N + 1), p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) :=
          sum_congr rfl fun _ _ => by ring
      _ = (p + (1 - p)) ^ N := (add_pow p (1 - p) N).symm
      _ = 1 := by simp only [add_sub_cancel, one_pow]
  have hexp : p ^ k * (1 - p) ^ (N - k) = (2 : ℝ) ^ (-(binEntropy p * N)) := by
    have hkp : (k : ℝ) = p * N := by simp only [p]; field_simp [hN_R.ne']
    have hNmk : ((N - k : ℕ) : ℝ) = (1 - p) * N := by
      rw [Nat.cast_sub hk, hkp]; ring
    have hpow1 : p ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 p) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hp0, Real.rpow_natCast]
    have hpow2 : (1 - p) ^ (N - k) = (2 : ℝ) ^ (((N - k : ℕ) : ℝ) * Real.logb 2 (1 - p)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) h1mp0, Real.rpow_natCast]
    rw [hpow1, hpow2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [binEntropy, hkp, hNmk]
    ring
  rw [mul_assoc, hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv] at h1
  exact (div_le_one (Real.rpow_pos_of_pos (by norm_num) _)).1 h1

/-! ### Counting constant-free NNF De Morgan formulas (`\eqref{eq:totalformulas}`) -/

/-- Explicit inductive type of constant-free NNF De Morgan formulas over `n` variables
(Section 2.3): leaves are literals `x_i` or `¬x_i`, internal nodes are binary `∧`/`∨`. -/
private inductive DMFormula (n : ℕ) : Type where
  | lit (i : Fin n) (neg : Bool) : DMFormula n
  | and (a b : DMFormula n) : DMFormula n
  | or (a b : DMFormula n) : DMFormula n
  deriving DecidableEq

namespace DMFormula

private def leafSize {n : ℕ} : DMFormula n → ℕ
  | .lit _ _ => 1
  | .and a b => a.leafSize + b.leafSize
  | .or a b => a.leafSize + b.leafSize

private theorem leafSize_pos {n : ℕ} (F : DMFormula n) : 1 ≤ F.leafSize := by
  induction F with
  | lit _ _ => exact le_rfl
  | and _ _ ih₁ _ | or _ _ ih₁ _ => simp only [leafSize]; omega

private def toFormula {n : ℕ} : DMFormula n → Formula Boolean.signature n
  | .lit i false => Formula.input i
  | .lit i true => (Formula.input i).not
  | .and a b => a.toFormula.and b.toFormula
  | .or a b => a.toFormula.or b.toFormula

private theorem toFormula_leafSize {n : ℕ} (F : DMFormula n) :
    F.toFormula.leafSize = F.leafSize := by
  induction F with
  | lit i b => cases b <;> simp [toFormula, leafSize]
  | and a b iha ihb => simp [toFormula, leafSize, iha, ihb]
  | or a b iha ihb => simp [toFormula, leafSize, iha, ihb]

private theorem toFormula_isConstantFree {n : ℕ} (F : DMFormula n) :
    F.toFormula.IsConstantFree := by
  induction F with
  | lit i b => cases b <;> trivial
  | and a b iha ihb => exact ⟨iha, ihb⟩
  | or a b iha ihb => exact ⟨iha, ihb⟩

private theorem toFormula_isNNF {n : ℕ} (F : DMFormula n) :
    F.toFormula.IsNNF := by
  induction F with
  | lit i b =>
    cases b
    · exact .input i
    · exact .not_input i
  | and a b iha ihb => exact .and iha ihb
  | or a b iha ihb => exact .or iha ihb

private theorem exists_toFormula_eq {n : ℕ} {F : Formula Boolean.signature n}
    (hcf : F.IsConstantFree) (hnnf : F.IsNNF) :
    ∃ D : DMFormula n, D.toFormula = F := by
  induction hnnf with
  | input i => exact ⟨.lit i false, rfl⟩
  | not_input i => exact ⟨.lit i true, rfl⟩
  | const _ => exact hcf.elim
  | and _ _ ih₁ ih₂ =>
    obtain ⟨D₁, rfl⟩ := ih₁ hcf.1
    obtain ⟨D₂, rfl⟩ := ih₂ hcf.2
    exact ⟨.and D₁ D₂, rfl⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨D₁, rfl⟩ := ih₁ hcf.1
    obtain ⟨D₂, rfl⟩ := ih₂ hcf.2
    exact ⟨.or D₁ D₂, rfl⟩

/-- Preorder serialization of a `DMFormula n` into `(shape bits, leaf literals, gate ops)`. -/
private def encode {n : ℕ} : DMFormula n → List Bool × List (Fin n × Bool) × List Bool
  | .lit i b => ([true], [(i, b)], [])
  | .and a b =>
    let (sa, la, ga) := a.encode
    let (sb, lb, gb) := b.encode
    (false :: sa ++ sb, la ++ lb, false :: ga ++ gb)
  | .or a b =>
    let (sa, la, ga) := a.encode
    let (sb, lb, gb) := b.encode
    (false :: sa ++ sb, la ++ lb, true :: ga ++ gb)

private theorem encode_lengths {n : ℕ} (F : DMFormula n) :
    (F.encode).1.length = 2 * F.leafSize - 1 ∧
      (F.encode).2.1.length = F.leafSize ∧
      (F.encode).2.2.length = F.leafSize - 1 := by
  induction F with
  | lit i b => simp [encode, leafSize]
  | and a b iha ihb | or a b iha ihb =>
    have ha := a.leafSize_pos
    have hb := b.leafSize_pos
    rcases hpa : a.encode with ⟨sa, la, ga⟩
    rcases hpb : b.encode with ⟨sb, lb, gb⟩
    simp only [hpa, hpb] at iha ihb
    rcases iha with ⟨ha1, ha2, ha3⟩
    rcases ihb with ⟨hb1, hb2, hb3⟩
    simp only [encode, hpa, hpb, leafSize, List.length_cons, List.length_append]
    omega

/-- Prefix-code property of `encode`: if two formulas have encoded triples that agree on a
prefix, the formulas (and hence their tails) coincide. -/
private theorem encode_prefix_inj {n : ℕ} (F₁ F₂ : DMFormula n)
    {s₁ s₂ : List Bool} {l₁ l₂ : List (Fin n × Bool)} {g₁ g₂ : List Bool}
    (hs : F₁.encode.1 ++ s₁ = F₂.encode.1 ++ s₂)
    (hl : F₁.encode.2.1 ++ l₁ = F₂.encode.2.1 ++ l₂)
    (hg : F₁.encode.2.2 ++ g₁ = F₂.encode.2.2 ++ g₂) :
    F₁ = F₂ ∧ s₁ = s₂ ∧ l₁ = l₂ ∧ g₁ = g₂ := by
  induction F₁ generalizing F₂ s₁ s₂ l₁ l₂ g₁ g₂ with
  | lit i₁ b₁ =>
    cases F₂ with
    | lit i₂ b₂ =>
      simp only [encode, List.cons_append, List.nil_append, List.cons.injEq,
        Prod.mk.injEq] at hs hl hg
      exact ⟨by rw [hl.1.1, hl.1.2], hs.2, hl.2, hg⟩
    | and _ _ | or _ _ =>
      simp [encode] at hs
  | and a₁ b₁ iha ihb =>
    cases F₂ with
    | lit _ _ => simp [encode] at hs
    | or _ _ => simp [encode] at hg
    | and a₂ b₂ =>
      simp only [encode, List.cons_append, List.append_assoc, List.cons.injEq] at hs hl hg
      obtain ⟨rfl, hs', hl', hg'⟩ := iha a₂ hs.2 hl hg.2
      obtain ⟨rfl, hs'', hl'', hg''⟩ := ihb b₂ hs' hl' hg'
      exact ⟨rfl, hs'', hl'', hg''⟩
  | or a₁ b₁ iha ihb =>
    cases F₂ with
    | lit _ _ => simp [encode] at hs
    | and _ _ => simp [encode] at hg
    | or a₂ b₂ =>
      simp only [encode, List.cons_append, List.append_assoc, List.cons.injEq] at hs hl hg
      obtain ⟨rfl, hs', hl', hg'⟩ := iha a₂ hs.2 hl hg.2
      obtain ⟨rfl, hs'', hl'', hg''⟩ := ihb b₂ hs' hl' hg'
      exact ⟨rfl, hs'', hl'', hg''⟩

private theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro F₁ F₂ h
  have hs : F₁.encode.1 ++ [] = F₂.encode.1 ++ [] := by simp [h]
  have hl : F₁.encode.2.1 ++ [] = F₂.encode.2.1 ++ [] := by simp [h]
  have hg : F₁.encode.2.2 ++ [] = F₂.encode.2.2 ++ [] := by simp [h]
  exact (encode_prefix_inj F₁ F₂ hs hl hg).1

/-- Number of `DMFormula n` with exact leaf size `k` (`k ≥ 1`) is at most
`2^(2k - 1) * (2n)^k * 2^(k - 1)` (via the preorder encoding). -/
private theorem ncard_exact_leafSize {n k : ℕ} (hk : 1 ≤ k) :
    Nat.card {F : DMFormula n // F.leafSize = k} ≤
      2 ^ (2 * k - 1) * (2 * n) ^ k * 2 ^ (k - 1) := by
  let enc : {F : DMFormula n // F.leafSize = k} →
      (Fin (2 * k - 1) → Bool) × (Fin k → Fin n × Bool) × (Fin (k - 1) → Bool) := fun ⟨F, hF⟩ =>
    let len := F.encode_lengths
    (fun j => F.encode.1[j.val]'(by omega),
     fun j => F.encode.2.1[j.val]'(by omega),
     fun j => F.encode.2.2[j.val]'(by omega))
  have hinj : Function.Injective enc := by
    rintro ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ heq
    have hlen₁ := F₁.encode_lengths
    have hlen₂ := F₂.encode_lengths
    have h1 : F₁.encode.1 = F₂.encode.1 := by
      refine List.ext_getElem (by omega) fun j hj₁ hj₂ => ?_
      have := congrFun (congrArg Prod.fst heq) ⟨j, by omega⟩
      exact this
    have h2 : F₁.encode.2.1 = F₂.encode.2.1 := by
      refine List.ext_getElem (by omega) fun j hj₁ hj₂ => ?_
      have := congrFun (congrArg (fun p => p.2.1) heq) ⟨j, by omega⟩
      exact this
    have h3 : F₁.encode.2.2 = F₂.encode.2.2 := by
      refine List.ext_getElem (by omega) fun j hj₁ hj₂ => ?_
      have := congrFun (congrArg (fun p => p.2.2) heq) ⟨j, by omega⟩
      exact this
    have hpair : F₁.encode = F₂.encode := Prod.ext h1 (Prod.ext h2 h3)
    exact Subtype.ext (encode_injective hpair)
  have : Finite {F : DMFormula n // F.leafSize = k} := Finite.of_injective enc hinj
  calc Nat.card {F : DMFormula n // F.leafSize = k}
      ≤ Nat.card ((Fin (2 * k - 1) → Bool) × (Fin k → Fin n × Bool) × (Fin (k - 1) → Bool)) :=
        Nat.card_le_card_of_injective enc hinj
    _ = 2 ^ (2 * k - 1) * (2 * n) ^ k * 2 ^ (k - 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
        ring

private theorem finite_exact_leafSize (n k : ℕ) :
    Finite {F : DMFormula n // F.leafSize = k} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact @Finite.of_fintype _ ⟨∅, fun ⟨F, hF⟩ => False.elim (by have := F.leafSize_pos; omega)⟩
  · let enc : {F : DMFormula n // F.leafSize = k} →
        (Fin (2 * k - 1) → Bool) × (Fin k → Fin n × Bool) × (Fin (k - 1) → Bool) := fun ⟨F, hF⟩ =>
      let len := F.encode_lengths
      (fun j => F.encode.1[j.val]'(by omega),
       fun j => F.encode.2.1[j.val]'(by omega),
       fun j => F.encode.2.2[j.val]'(by omega))
    refine Finite.of_injective enc ?_
    rintro ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ heq
    have hlen₁ := F₁.encode_lengths
    have hlen₂ := F₂.encode_lengths
    have h1 : F₁.encode.1 = F₂.encode.1 := List.ext_getElem (by omega) fun j _ _ =>
      congrFun (congrArg Prod.fst heq) ⟨j, by omega⟩
    have h2 : F₁.encode.2.1 = F₂.encode.2.1 := List.ext_getElem (by omega) fun j _ _ =>
      congrFun (congrArg (fun p => p.2.1) heq) ⟨j, by omega⟩
    have h3 : F₁.encode.2.2 = F₂.encode.2.2 := List.ext_getElem (by omega) fun j _ _ =>
      congrFun (congrArg (fun p => p.2.2) heq) ⟨j, by omega⟩
    exact Subtype.ext (encode_injective (Prod.ext h1 (Prod.ext h2 h3)))

end DMFormula

/-- **Lemma `\eqref{eq:totalformulas}` (`inverse-andreev.tex:412-427`)**:
For all `l ≥ 1` (and in particular all `l ≥ 71`), the number of constant-free NNF De Morgan
formulas over `n` variables with at most `l` leaves is at most `(17 * n) ^ l`. -/
theorem card_deMorganFormulas_le (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    Nat.card {F : Formula Boolean.signature n //
      F.IsConstantFree ∧ F.IsNNF ∧ F.leafSize ≤ l} ≤ (17 * n) ^ l := by
  let S := {F : Formula Boolean.signature n // F.IsConstantFree ∧ F.IsNNF ∧ F.leafSize ≤ l}
  let T := (k : Fin l) × {F : DMFormula n // F.leafSize = k.val + 1}
  let φ : S → T := fun ⟨F, hcf, hnnf, hle⟩ =>
    let D := (DMFormula.exists_toFormula_eq hcf hnnf).choose
    have hD_eq : D.toFormula = F := (DMFormula.exists_toFormula_eq hcf hnnf).choose_spec
    have hD_leaf : D.leafSize = F.leafSize := by
      rw [← DMFormula.toFormula_leafSize, hD_eq]
    have hD_pos : 1 ≤ D.leafSize := D.leafSize_pos
    let idx : Fin l := ⟨D.leafSize - 1, by omega⟩
    ⟨idx, ⟨D, by change D.leafSize = (D.leafSize - 1) + 1; omega⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨F₁, hcf₁, hnnf₁, hle₁⟩ ⟨F₂, hcf₂, hnnf₂, hle₂⟩ heq
    have hD : (DMFormula.exists_toFormula_eq hcf₁ hnnf₁).choose =
        (DMFormula.exists_toFormula_eq hcf₂ hnnf₂).choose :=
      congrArg (fun x : T => x.2.1) heq
    have hF := congrArg DMFormula.toFormula hD
    rw [(DMFormula.exists_toFormula_eq hcf₁ hnnf₁).choose_spec,
      (DMFormula.exists_toFormula_eq hcf₂ hnnf₂).choose_spec] at hF
    exact Subtype.ext hF
  have _ : ∀ k : Fin l, Finite {F : DMFormula n // F.leafSize = k.val + 1} := fun k =>
    DMFormula.finite_exact_leafSize n (k.val + 1)
  have _ : Finite T := Finite.instSigma
  have _ : Finite S := Finite.of_injective φ hφ_inj
  have hsum_card : Nat.card T = ∑ k : Fin l, Nat.card {F : DMFormula n // F.leafSize =
    k.val + 1} := by
    let _ (k : Fin l) := Fintype.ofFinite {F : DMFormula n // F.leafSize = k.val + 1}
    simp only [T, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm (k : Fin l) :
      4 * Nat.card {F : DMFormula n // F.leafSize = k.val + 1} ≤ (16 * n) ^ (k.val + 1) := by
    have h1 := DMFormula.ncard_exact_leafSize (n := n) (k := k.val + 1) (by omega)
    have h2k : 2 * (k.val + 1) - 1 = 2 * k.val + 1 := by omega
    have hk1 : k.val + 1 - 1 = k.val := by omega
    rw [h2k, hk1] at h1
    have hpow : 4 * (2 ^ (2 * k.val + 1) * (2 * n) ^ (k.val + 1) * 2 ^ k.val) =
        (16 * n) ^ (k.val + 1) := by
      rw [mul_pow, mul_pow, pow_succ (16 : ℕ) k.val, pow_succ n k.val]
      have h16 : (16 : ℕ) ^ k.val = 2 ^ (4 * k.val) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
      rw [h16]
      ring_nf
    calc 4 * Nat.card {F : DMFormula n // F.leafSize = k.val + 1}
        ≤ 4 * (2 ^ (2 * k.val + 1) * (2 * n) ^ (k.val + 1) * 2 ^ k.val) :=
          Nat.mul_le_mul_left 4 h1
      _ = (16 * n) ^ (k.val + 1) := hpow
  have hgeom : ∑ k : Fin l, (16 * n) ^ (k.val + 1) ≤ 4 * (17 * n) ^ l := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [zero_pow (by omega : l ≠ 0)]
    have hgeo_direct : ∀ m : ℕ, 15 * ∑ k ∈ range m, (16 * n) ^ (k + 1) ≤
        16 * (16 * n) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, mul_add, pow_succ (16 * n) m]
        have hge : 16 ≤ 16 * n := by omega
        have hmul := Nat.mul_le_mul_left ((16 * n) ^ m) hge
        linarith
    rw [Fin.sum_univ_eq_sum_range (fun k => (16 * n) ^ (k + 1)) l]
    have hmul15 : 15 * ∑ k ∈ range l, (16 * n) ^ (k + 1) ≤ 15 * (4 * (17 * n) ^ l) := by
      calc 15 * ∑ k ∈ range l, (16 * n) ^ (k + 1)
          ≤ 16 * (16 * n) ^ l := hgeo_direct l
        _ ≤ 60 * (17 * n) ^ l := Nat.mul_le_mul (by norm_num)
            (Nat.pow_le_pow_left (by omega) l)
        _ = 15 * (4 * (17 * n) ^ l) := by ring
    exact Nat.le_of_mul_le_mul_left hmul15 (by norm_num)
  have hmul4 : 4 * Nat.card S ≤ 4 * (17 * n) ^ l := by
    calc 4 * Nat.card S ≤ 4 * Nat.card T :=
      Nat.mul_le_mul_left 4 (Nat.card_le_card_of_injective φ hφ_inj)
      _ = ∑ k : Fin l, 4 * Nat.card {F : DMFormula n // F.leafSize = k.val + 1} := by
          rw [hsum_card, mul_sum]
      _ ≤ ∑ k : Fin l, (16 * n) ^ (k.val + 1) := sum_le_sum fun k _ => hterm k
      _ ≤ 4 * (17 * n) ^ l := hgeom
  exact Nat.le_of_mul_le_mul_left hmul4 (by norm_num)

/-! ### Lemma `lemma:balanced_hard`: random functions are balanced and hard to approximate -/

/-- The number of `n`-bit Boolean functions `3/4`-approximated by a single fixed function `g`
satisfies `#{f | |{x | f x = g x}| ≥ (3/4)*2^n} ≤ 2^(2^n) * exp(-2^n / 8)`. -/
private theorem card_approx_ball_le (n : ℕ) (g : BooleanFunction n) :
    ((univ.filter fun f : BooleanFunction n =>
        (3 / 4 : ℝ) * (2 ^ n : ℝ) ≤
          ((univ.filter fun x => g x = f x).card : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ (2 ^ n) * Real.exp (-((2 ^ n : ℝ) / 8)) := by
  classical
  set Q := 2 ^ n
  have hQ_eq : Fintype.card (BitString n) = Q := by simp [Q]
  -- Partition `f` by the number `k` of inputs where `f x ≠ g x`.
  let ball := univ.filter fun f : BooleanFunction n =>
    (3 / 4 : ℝ) * (Q : ℝ) ≤ ((univ.filter fun x => g x = f x).card : ℝ)
  let diffSet (f : BooleanFunction n) : Finset (BitString n) :=
    univ.filter fun x => g x ≠ f x
  have hball_iff (f : BooleanFunction n) :
      f ∈ ball ↔ ((diffSet f).card : ℝ) ≤ (Q : ℝ) / 4 := by
    simp only [ball, mem_filter, mem_univ, true_and, diffSet]
    have hsum : (univ.filter fun x => g x = f x).card +
        (univ.filter fun x => g x ≠ f x).card = Q := by
      simpa [hQ_eq] using card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
        fun x => g x = f x
    have hsumR : ((univ.filter fun x => g x = f x).card : ℝ) +
        ((univ.filter fun x => g x ≠ f x).card : ℝ) = (Q : ℝ) := by exact_mod_cast hsum
    constructor <;> intro h <;> linarith
  -- Map `f ↦ diffSet f`, which is injective (`f x = if x ∈ diffSet f then !g x else g x`).
  have hinj : Function.Injective diffSet := by
    intro f₁ f₂ h
    funext x
    have hx : (x ∈ diffSet f₁) ↔ (x ∈ diffSet f₂) := by rw [h]
    simp only [diffSet, mem_filter, mem_univ, true_and] at hx
    cases hg : g x <;> cases h1 : f₁ x <;> cases h2 : f₂ x <;> simp_all
  have hcard_ball :
      ball.card = ∑ k ∈ (range (Q + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (Q : ℝ) / 4),
        Q.choose k := by
    have h1 : ball.card = (ball.image diffSet).card := (card_image_of_injective ball hinj).symm
    have h2 : ball.image diffSet =
        ((range (Q + 1)).filter fun k : ℕ => (k : ℝ) ≤ (Q : ℝ) / 4).biUnion
          (fun k => (univ : Finset (BitString n)).powersetCard k) := by
      ext S
      simp only [mem_image, mem_biUnion, mem_filter, mem_range, mem_powersetCard,
        subset_univ, true_and]
      constructor
      · rintro ⟨f, hf, rfl⟩
        refine ⟨(diffSet f).card, ⟨?_, (hball_iff f).1 hf⟩, rfl⟩
        have : (diffSet f).card ≤ Q := by
          calc (diffSet f).card ≤ (univ : Finset (BitString n)).card := card_filter_le _ _
            _ = Q := by simp [Q]
        omega
      · rintro ⟨k, ⟨_, hk⟩, hScard⟩
        let f : BooleanFunction n := fun x => if x ∈ S then !g x else g x
        have hdiff : diffSet f = S := by
          ext x
          simp only [diffSet, mem_filter, mem_univ, true_and, f]
          by_cases hx : x ∈ S <;> simp [hx]
        refine ⟨f, (hball_iff f).2 (by rw [hdiff, hScard]; exact hk), hdiff⟩
    rw [h1, h2, card_biUnion]
    · refine sum_congr rfl fun k _ => ?_
      rw [card_powersetCard, card_univ, hQ_eq]
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      exact hne ((mem_powersetCard.1 hS₁).2.symm.trans (mem_powersetCard.1 hS₂).2)
  -- Elementary Chernoff bound with tilt `p = 1/4` via `(1 + 3)^Q` / `add_pow`:
  -- For `k ≤ Q / 4`, `(1 / 3) ^ (Q / 4) ≤ (1 / 3) ^ k`, so `(1/4)^k * (3/4)^(Q-k) ≥ (3^(3/4)/4)^Q`.
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 27 / 16 := by
    have h1 : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
    have h2 : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 15 / 16) h1
      rw [← Real.exp_neg, neg_neg] at hinv
      norm_num at hinv
      exact hinv
    have hpow : Real.exp (1 / 2 : ℝ) = (Real.exp (1 / 16 : ℝ)) ^ (8 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc (Real.exp (1 / 16 : ℝ)) ^ (8 : ℕ) ≤ (16 / 15 : ℝ) ^ (8 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos _).le h2 8
      _ ≤ 27 / 16 := by norm_num
  have hbase_le : (2 : ℝ) / (3 : ℝ) ^ (3 / 4 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    have hposL : 0 < (2 : ℝ) / (3 : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have hposR : 0 < Real.exp (-(1 / 8 : ℝ)) := Real.exp_pos _
    have hpow4 : ((2 : ℝ) / (3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤
        (Real.exp (-(1 / 8 : ℝ))) ^ (4 : ℕ) := by
      rw [div_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (3 / 4 : ℝ)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.exp_nat_mul]
      norm_num
      have h1627 : (16 / 27 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have hinv := inv_anti₀ (Real.exp_pos (1 / 2 : ℝ)) hexp_half
        rw [← Real.exp_neg] at hinv
        norm_num at hinv
        exact hinv
      simpa [Real.rpow_ofNat] using h1627
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hposR.le hpow4
  have hsum_tilt :
      (ball.card : ℝ) * ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) ^ Q ≤ 1 := by
    rw [hcard_ball, Nat.cast_sum, sum_mul]
    calc ∑ k ∈ (range (Q + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (Q : ℝ) / 4),
            (Q.choose k : ℝ) * ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) ^ Q
        ≤ ∑ k ∈ (range (Q + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (Q : ℝ) / 4),
            (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (Q - k) * (Q.choose k : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have hkQ : k ≤ Q := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hk).1)
          have hk4 : (k : ℝ) ≤ (Q : ℝ) / 4 := (mem_filter.1 hk).2
          have hterm : ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) ^ Q ≤
            (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (Q - k) := by
            have hL : ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) ^ Q =
                (3 : ℝ) ^ ((3 / 4 : ℝ) * (Q : ℝ)) / (4 : ℝ) ^ Q := by
              rw [div_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (3 / 4 : ℝ)),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
            have hR : (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (Q - k) =
                (3 : ℝ) ^ ((Q - k : ℕ) : ℝ) / (4 : ℝ) ^ Q := by
              rw [one_div, inv_pow, div_pow, Real.rpow_natCast,
                ← div_eq_inv_mul, div_div, ← pow_add, Nat.sub_add_cancel hkQ]
            rw [hL, hR]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            rw [Nat.cast_sub hkQ]
            linarith
          have := mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg (Q.choose k))
          linarith
      _ ≤ ∑ k ∈ range (Q + 1), (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (Q - k) * (Q.choose k : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = ((1 / 4 : ℝ) + (3 / 4 : ℝ)) ^ Q := (add_pow (1 / 4 : ℝ) (3 / 4 : ℝ) Q).symm
      _ = 1 := by norm_num
  have hball_le_pow : (ball.card : ℝ) ≤ (2 : ℝ) ^ Q * ((2 : ℝ) / (3 : ℝ) ^ (3 / 4 : ℝ)) ^ Q := by
    have hfactor_pos : (0 : ℝ) < ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) ^ Q := by positivity
    have h1 : (ball.card : ℝ) ≤ (((3 : ℝ) ^ (3 / 4 : ℝ) / 4) ^ Q)⁻¹ := by
      rw [← one_div, le_div_iff₀ hfactor_pos]
      exact hsum_tilt
    have heq : (((3 : ℝ) ^ (3 / 4 : ℝ) / 4) ^ Q)⁻¹ =
        (2 : ℝ) ^ Q * ((2 : ℝ) / (3 : ℝ) ^ (3 / 4 : ℝ)) ^ Q := by
      rw [← inv_pow, ← mul_pow, inv_div]
      congr 1
      have hne : (3 : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      norm_num
    rwa [heq] at h1
  have hQ_R : (Q : ℝ) = (2 ^ n : ℝ) := by simp [Q]
  have hball_eq : ball = univ.filter (fun f : BooleanFunction n =>
      (3 / 4 : ℝ) * (2 ^ n : ℝ) ≤ ((univ.filter fun x => g x = f x).card : ℝ)) := by
    simp only [ball, hQ_R]
  rw [← hball_eq, ← hQ_R]
  calc (ball.card : ℝ) ≤ (2 : ℝ) ^ Q * ((2 : ℝ) / (3 : ℝ) ^ (3 / 4 : ℝ)) ^ Q := hball_le_pow
    _ ≤ (2 : ℝ) ^ Q * (Real.exp (-(1 / 8 : ℝ))) ^ Q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le Q) (by positivity)
    _ = (2 : ℝ) ^ Q * Real.exp (-((Q : ℝ) / 8)) := by
        rw [← Real.exp_nat_mul]; congr 2; ring

/-- Elementary symmetric Chernoff bound for `Bin(Q, 1/2)`: for `0 < u < 1/4`, the fraction of
`n`-bit Boolean functions that are NOT `(1/2 - 2u)`-balanced is at most
`2 * ((1 - u^2) * (1 + 4 * u^2))⁻¹ ^ (2^n)`. -/
private theorem card_not_alphaBalanced_le (n : ℕ) {α : ℝ}
    [DecidablePred fun f : BooleanFunction n => ¬IsAlphaBalanced α f]
    (hα_lo : 0 < α) (hα_hi : α < 1 / 2) :
    let u := (1 / 2 - α) / 2
    ((univ.filter fun f : BooleanFunction n => ¬IsAlphaBalanced α f).card : ℝ) ≤
      2 * (2 : ℝ) ^ (2 ^ n) * (((1 - u ^ 2) * (1 + 4 * u ^ 2))⁻¹) ^ (2 ^ n) := by
  classical
  intro u
  set Q := 2 ^ n
  have hQ_eq : Fintype.card (BitString n) = Q := by simp [Q]
  have hu_pos : 0 < u := by simp only [u]; linarith
  have hu_lt : u < 1 / 4 := by simp only [u]; linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  have h1pu_pos : 0 < 1 + u := by linarith
  have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith
  have h1p4u2_pos : 0 < 1 + 4 * u ^ 2 := by positivity
  -- MGF bound: `(exp u + exp (-u)) / 2 ≤ (1 - u^2)⁻¹`.
  have hcosh_le : (Real.exp u + Real.exp (-u)) / 2 ≤ (1 - u ^ 2)⁻¹ := by
    have hA : Real.exp u ≤ (1 - u)⁻¹ := by
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have := inv_anti₀ h1mu_pos h1
      rwa [← Real.exp_neg, neg_neg] at this
    have hB : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have := inv_anti₀ h1pu_pos h1
      rwa [← Real.exp_neg] at this
    have hsum : (1 - u)⁻¹ + (1 + u)⁻¹ = 2 * (1 - u ^ 2)⁻¹ := by
      field_simp [h1mu_pos.ne', h1pu_pos.ne', h1mu2_pos.ne']
      ring
    linarith
  have hexp_ge : 1 + 4 * u ^ 2 ≤ Real.exp (4 * u ^ 2) := by
    linarith [Real.add_one_le_exp (4 * u ^ 2)]
  -- One-sided binomial tail bound (same algebra for both `k - Q/2 ≥ 2u Q` and `Q/2 - k ≥ 2u Q`).
  let S_hi := (range (Q + 1)).filter fun k : ℕ => (1 / 2 - α) * (Q : ℝ) ≤ (k : ℝ) - (Q : ℝ) / 2
  let S_lo := (range (Q + 1)).filter fun k : ℕ => (1 / 2 - α) * (Q : ℝ) ≤ (Q : ℝ) / 2 - (k : ℝ)
  have htail_upper :
      (∑ k ∈ S_hi, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹ ≤
      (((1 - u ^ 2) * (1 + 4 * u ^ 2))⁻¹) ^ Q := by
    have hstep :
        (1 + 4 * u ^ 2) ^ Q * ((∑ k ∈ S_hi, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹) ≤
        ((1 - u ^ 2)⁻¹) ^ Q := by
      calc (1 + 4 * u ^ 2) ^ Q * ((∑ k ∈ S_hi, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹)
          ≤ (Real.exp (4 * u ^ 2)) ^ Q *
              ((∑ k ∈ S_hi, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1p4u2_pos.le hexp_ge Q) (by positivity)
        _ = ∑ k ∈ S_hi,
              (Q.choose k : ℝ) * ((2 : ℝ) ^ Q)⁻¹ * Real.exp (4 * u ^ 2 * (Q : ℝ)) := by
            rw [← Real.exp_nat_mul, sum_mul, mul_sum]
            refine sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ k ∈ S_hi,
              (Real.exp u / 2) ^ k * (Real.exp (-u) / 2) ^ (Q - k) * (Q.choose k : ℝ) := by
            refine sum_le_sum fun k hk => ?_
            have hkQ : k ≤ Q := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hk).1)
            have hkt : (1 / 2 - α) * (Q : ℝ) ≤ (k : ℝ) - (Q : ℝ) / 2 := (mem_filter.1 hk).2
            have hexp_k : (Real.exp u / 2) ^ k * (Real.exp (-u) / 2) ^ (Q - k) =
                ((2 : ℝ) ^ Q)⁻¹ * Real.exp (2 * u * ((k : ℝ) - (Q : ℝ) / 2)) := by
              rw [div_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
                div_mul_div_comm, ← Real.exp_add, ← pow_add, Nat.add_sub_of_le hkQ,
                div_eq_inv_mul]
              congr 2
              rw [Nat.cast_sub hkQ]
              ring
            rw [hexp_k, mul_comm (((2 : ℝ) ^ Q)⁻¹ * _), ← mul_assoc]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            have : 4 * u ^ 2 * (Q : ℝ) = 2 * u * ((1 / 2 - α) * (Q : ℝ)) := by simp only [u]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hkt (by positivity)
        _ ≤ ∑ k ∈ range (Q + 1),
              (Real.exp u / 2) ^ k * (Real.exp (-u) / 2) ^ (Q - k) * (Q.choose k : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (Real.exp u / 2 + Real.exp (-u) / 2) ^ Q :=
            (add_pow (Real.exp u / 2) (Real.exp (-u) / 2) Q).symm
        _ = ((Real.exp u + Real.exp (-u)) / 2) ^ Q := by rw [add_div]
        _ ≤ ((1 - u ^ 2)⁻¹) ^ Q := pow_le_pow_left₀ (by positivity) hcosh_le Q
    calc (∑ k ∈ S_hi, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹
        ≤ ((1 + 4 * u ^ 2) ^ Q)⁻¹ * ((1 - u ^ 2)⁻¹) ^ Q :=
          (le_inv_mul_iff₀ (pow_pos h1p4u2_pos Q)).2 hstep
      _ = (((1 - u ^ 2) * (1 + 4 * u ^ 2))⁻¹) ^ Q := by
          rw [← inv_pow, ← mul_pow, ← mul_inv, mul_comm]
  have htail_lower :
      (∑ k ∈ S_lo, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹ ≤
      (((1 - u ^ 2) * (1 + 4 * u ^ 2))⁻¹) ^ Q := by
    have hstep :
        (1 + 4 * u ^ 2) ^ Q * ((∑ k ∈ S_lo, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹) ≤
        ((1 - u ^ 2)⁻¹) ^ Q := by
      calc (1 + 4 * u ^ 2) ^ Q * ((∑ k ∈ S_lo, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹)
          ≤ (Real.exp (4 * u ^ 2)) ^ Q *
              ((∑ k ∈ S_lo, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1p4u2_pos.le hexp_ge Q) (by positivity)
        _ = ∑ k ∈ S_lo,
              (Q.choose k : ℝ) * ((2 : ℝ) ^ Q)⁻¹ * Real.exp (4 * u ^ 2 * (Q : ℝ)) := by
            rw [← Real.exp_nat_mul, sum_mul, mul_sum]
            refine sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ k ∈ S_lo,
              (Real.exp (-u) / 2) ^ k * (Real.exp u / 2) ^ (Q - k) * (Q.choose k : ℝ) := by
            refine sum_le_sum fun k hk => ?_
            have hkQ : k ≤ Q := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hk).1)
            have hkt : (1 / 2 - α) * (Q : ℝ) ≤ (Q : ℝ) / 2 - (k : ℝ) := (mem_filter.1 hk).2
            have hexp_k : (Real.exp (-u) / 2) ^ k * (Real.exp u / 2) ^ (Q - k) =
                ((2 : ℝ) ^ Q)⁻¹ * Real.exp (2 * u * ((Q : ℝ) / 2 - (k : ℝ))) := by
              rw [div_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
                div_mul_div_comm, ← Real.exp_add, ← pow_add, Nat.add_sub_of_le hkQ,
                div_eq_inv_mul]
              congr 2
              rw [Nat.cast_sub hkQ]
              ring
            rw [hexp_k, mul_comm (((2 : ℝ) ^ Q)⁻¹ * _), ← mul_assoc]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            have : 4 * u ^ 2 * (Q : ℝ) = 2 * u * ((1 / 2 - α) * (Q : ℝ)) := by simp only [u]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hkt (by positivity)
        _ ≤ ∑ k ∈ range (Q + 1),
              (Real.exp (-u) / 2) ^ k * (Real.exp u / 2) ^ (Q - k) * (Q.choose k : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (Real.exp (-u) / 2 + Real.exp u / 2) ^ Q :=
            (add_pow (Real.exp (-u) / 2) (Real.exp u / 2) Q).symm
        _ = ((Real.exp u + Real.exp (-u)) / 2) ^ Q := by rw [add_div, add_comm]
        _ ≤ ((1 - u ^ 2)⁻¹) ^ Q := pow_le_pow_left₀ (by positivity) hcosh_le Q
    calc (∑ k ∈ S_lo, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹
        ≤ ((1 + 4 * u ^ 2) ^ Q)⁻¹ * ((1 - u ^ 2)⁻¹) ^ Q :=
          (le_inv_mul_iff₀ (pow_pos h1p4u2_pos Q)).2 hstep
      _ = (((1 - u ^ 2) * (1 + 4 * u ^ 2))⁻¹) ^ Q := by
          rw [← inv_pow, ← mul_pow, ← mul_inv, mul_comm]
  -- Now map unbalanced functions to `supp f` and union-bound the two tails.
  let bad := univ.filter fun f : BooleanFunction n => ¬IsAlphaBalanced α f
  let supp (f : BooleanFunction n) : Finset (BitString n) := univ.filter fun x => f x = true
  have hinj : Function.Injective supp := by
    intro f₁ f₂ h
    funext x
    have hx : x ∈ supp f₁ ↔ x ∈ supp f₂ := by rw [h]
    simp only [supp, mem_filter, mem_univ, true_and] at hx
    cases h1 : f₁ x <;> cases h2 : f₂ x <;> simp_all
  have hbad_sub : bad.image supp ⊆
      (S_hi ∪ S_lo).biUnion (fun k => (univ : Finset (BitString n)).powersetCard k) := by
    intro S hS
    rcases mem_image.1 hS with ⟨f, hf, rfl⟩
    simp only [bad, mem_filter, mem_univ, true_and] at hf
    rw [isAlphaBalanced_iff_abs_sub] at hf
    have hsum : (univ.filter fun x => f x = false).card + (supp f).card = Q := by
      simpa [supp, hQ_eq] using card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
        fun x => f x = false
    have hsumR : ((univ.filter fun x => f x = false).card : ℝ) + ((supp f).card : ℝ) = (Q : ℝ) := by
      exact_mod_cast hsum
    have hcard_le : (supp f).card ≤ Q := by omega
    rw [mem_biUnion]
    refine ⟨(supp f).card, ?_, mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
    have hdiff : ((univ.filter fun x => f x = false).card : ℝ) - ((supp f).card : ℝ) =
        -2 * (((supp f).card : ℝ) - (Q : ℝ) / 2) := by linarith
    have hQ_R : (Q : ℝ) = (2 ^ n : ℝ) := by simp [Q]
    rw [hdiff, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, ← hQ_R] at hf
    have habs : (1 / 2 - α) * (Q : ℝ) ≤ |((supp f).card : ℝ) - (Q : ℝ) / 2| := by linarith
    rw [mem_union]
    rcases le_abs.1 habs with h1 | h2
    · exact Or.inl (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hcard_le), h1⟩)
    · exact Or.inr (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hcard_le), by linarith⟩)
  have hcard_le :
      (bad.card : ℝ) ≤ (∑ k ∈ S_hi, (Q.choose k : ℝ)) + ∑ k ∈ S_lo, (Q.choose k : ℝ) := by
    have h1 : bad.card = (bad.image supp).card := (card_image_of_injective bad hinj).symm
    have h2 : (bad.image supp).card ≤ (∑ k ∈ S_hi, Q.choose k) + ∑ k ∈ S_lo, Q.choose k := by
      refine (card_le_card hbad_sub).trans ?_
      calc ((S_hi ∪ S_lo).biUnion (fun k => (univ : Finset (BitString n)).powersetCard k)).card
          ≤ ∑ k ∈ S_hi ∪ S_lo, ((univ : Finset (BitString n)).powersetCard k).card :=
            card_biUnion_le
        _ = ∑ k ∈ S_hi ∪ S_lo, Q.choose k :=
            sum_congr rfl fun k _ => by rw [card_powersetCard, card_univ, hQ_eq]
        _ ≤ (∑ k ∈ S_hi, Q.choose k) + ∑ k ∈ S_lo, Q.choose k := by
            have := Finset.sum_union_inter (s₁ := S_hi) (s₂ := S_lo) (f := fun k => Q.choose k)
            omega
    rw [h1]
    exact_mod_cast h2
  have hsum_cast :
      (bad.card : ℝ) * ((2 : ℝ) ^ Q)⁻¹ ≤ 2 * (((1 - u ^ 2) * (1 + 4 * u ^ 2))⁻¹) ^ Q := by
    calc (bad.card : ℝ) * ((2 : ℝ) ^ Q)⁻¹
        ≤ ((∑ k ∈ S_hi, (Q.choose k : ℝ)) + ∑ k ∈ S_lo, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (∑ k ∈ S_hi, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹ +
            (∑ k ∈ S_lo, (Q.choose k : ℝ)) * ((2 : ℝ) ^ Q)⁻¹ := add_mul _ _ _
      _ ≤ (((1 - u ^ 2) * (1 + 4 * u ^ 2))⁻¹) ^ Q +
            (((1 - u ^ 2) * (1 + 4 * u ^ 2))⁻¹) ^ Q := add_le_add htail_upper htail_lower
      _ = 2 * (((1 - u ^ 2) * (1 + 4 * u ^ 2))⁻¹) ^ Q := by ring
  have hmul := mul_le_mul_of_nonneg_left hsum_cast (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Q)
  have hL : (2 : ℝ) ^ Q * ((bad.card : ℝ) * ((2 : ℝ) ^ Q)⁻¹) = (bad.card : ℝ) := by
    have hne : ((2 : ℝ) ^ Q) ≠ 0 := by positivity
    field_simp [hne]
  have hbad_eq : bad = univ.filter fun f : BooleanFunction n => ¬IsAlphaBalanced α f := by
    ext f; simp [bad]
  rw [← hbad_eq]
  linarith

/-- Fraction of `n`-bit Boolean functions satisfying a predicate `P`. -/
noncomputable def uniformProb {n : ℕ} (P : BooleanFunction n → Prop) : ℝ := by
  classical
  exact ((univ.filter P).card : ℝ) / (Fintype.card (BooleanFunction n) : ℝ)

theorem uniformProb_mono {n : ℕ} {P Q : BooleanFunction n → Prop}
    (h : ∀ f, P f → Q f) : uniformProb P ≤ uniformProb Q := by
  classical
  simp only [uniformProb]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.2 (card_le_card fun f hf =>
    mem_filter.2 ⟨mem_univ _, h f (mem_filter.1 hf).2⟩)

theorem uniformProb_le_one {n : ℕ} (P : BooleanFunction n → Prop) :
    uniformProb P ≤ 1 := by
  classical
  simp only [uniformProb]
  rw [div_le_one (Nat.cast_pos.2 Fintype.card_pos)]
  exact_mod_cast card_filter_le (univ : Finset (BooleanFunction n)) _

/-- **Lemma `lemma:balanced_hard` (`inverse-andreev.tex:435-457`)**:
For any constant `α ∈ (3 / 8, 1 / 2)`, with probability `1 - o(1)` as `n → ∞`, a uniformly
random Boolean function `f ∈ B_n` is `α`-balanced and satisfies
`L_{3/4}(f) ≥ (1 / 10) * 2^n / log₂ n` (i.e., `L_{3/4}(f) = Ω(2^n / log₂ n)`). -/
theorem balanced_hard_random_function {α : ℝ} (hα_lo : (3 / 8 : ℝ) < α) (hα_hi : α < 1 / 2) :
    Tendsto
      (fun n : ℕ =>
        uniformProb (n := n) fun f =>
          IsAlphaBalanced α f ∧
            (1 / 10 : ℝ) * ((2 ^ n : ℝ) / Real.logb 2 n) ≤
              (approxFormulaSize (3 / 4) f : ℝ))
      atTop (nhds 1) := by
  classical
  simp only [uniformProb]
  -- We bound the failure fraction by `2 * ρ ^ (2^n) + exp(-2^n / 20)` where `ρ < 1`,
  -- with `l = ⌊(1 / 10) * 2^n / log₂ n⌋`, and show both terms tend to `0`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u := (1 / 2 - α) / 2
  set ρ := ((1 - u ^ 2) * (1 + 4 * u ^ 2))⁻¹
  have hu_pos : 0 < u := by simp only [u]; linarith
  have hu_lt : u < 1 / 4 := by simp only [u]; linarith
  have hρ_nonneg : 0 ≤ ρ := by
    have h1 : 0 < 1 - u ^ 2 := by nlinarith
    have h2 : 0 < 1 + 4 * u ^ 2 := by positivity
    simp only [ρ]
    positivity
  have hρ_lt_one : ρ < 1 := by
    have hgt : 1 < (1 - u ^ 2) * (1 + 4 * u ^ 2) := by
      have hdiff : (1 - u ^ 2) * (1 + 4 * u ^ 2) - 1 = u ^ 2 * (3 - 4 * u ^ 2) := by ring
      have hpos : 0 < u ^ 2 * (3 - 4 * u ^ 2) := mul_pos (sq_pos_of_pos hu_pos) (by nlinarith)
      linarith
    exact inv_lt_one_of_one_lt₀ hgt
  have hterm1 : Tendsto (fun n : ℕ => 2 * ρ ^ (2 ^ n)) atTop (nhds 0) := by
    have hpow_nat : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.lt_two_pow_self.le) tendsto_id
    have hgeom : Tendsto (fun k : ℕ => ρ ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one
    simpa [Function.comp_def] using (hgeom.comp hpow_nat).const_mul 2
  have hterm2 : Tendsto (fun n : ℕ => Real.exp (-(2 ^ n : ℝ) / 20)) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hmul : Tendsto (fun n : ℕ => (1 / 20 : ℝ) * (2 : ℝ) ^ n) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) hpow
    have hneg : Tendsto (fun n : ℕ => -(2 : ℝ) ^ n / 20) atTop atBot := by
      have := Filter.tendsto_neg_atTop_atBot.comp hmul
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm, neg_mul] using this
    exact Real.tendsto_exp_atBot.comp hneg
  have hsum_zero :
      Tendsto (fun n : ℕ =>
        1 - (2 * ρ ^ (2 ^ n) + Real.exp (-(2 ^ n : ℝ) / 20))) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hterm1.add hterm2)
  -- For `n ≥ 10000`, `17 * n ≤ n ^ (3 / 2)`? Actually `log(17*n) / log₂ n ≤ 1.5 * log 2` for `n ≥
  -- 289`!
  -- Wait: `17 * n ≤ n ^ (11/10)`? Even simpler: `(1 / 10) * log(17*n) / log₂ n ≤ (1/10) * (1.05 *
  -- log 2) < 1/8 - 1/20 = 3/40`!
  -- Check: `log 2 < 0.7`, so `(1/10) * (1.05 * 0.7) = 0.0735 < 0.075 = 3/40`!!
  -- Even cleaner: for `n ≥ 289` (`17 ^ 2 = 289`), `17 * n ≤ n * n^(1/2)`? Wait: `log(17n) = log 17
  -- + log n`,
  -- so for `17 ≤ n^(1/20)` we need `n ≥ 17^20`, or just check `(1/10) * log 2 < 0.07 < 3/40 =
  -- 0.075`!
  -- Specifically, `log 2 < 0.7` (`Real.log_two_lt_d9`!), and for `n ≥ 2 ^ 100`: `log 17 / log n ≤ 5
  -- / 100 = 0.05`!
  -- Then `(1 / 10) * (log (17 * n) / log₂ n) = (1 / 10) * log 2 * (1 + log 17 / log n) ≤ 0.1 *
  -- 0.6932 * 1.05 < 0.073 < 0.075 = 1/8 - 1/20`!
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum_zero tendsto_const_nhds ?_ ?_
  · rw [eventually_atTop]
    refine ⟨2 ^ 100, fun n hn => ?_⟩
    set Q := 2 ^ n
    have hcard_univ : (Fintype.card (BooleanFunction n) : ℝ) = (2 : ℝ) ^ Q := by
      have hcard_nat : Fintype.card (BooleanFunction n) = 2 ^ Q := by
        change Fintype.card ((Fin n → Bool) → Bool) = 2 ^ Q
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Q]
      rw [hcard_nat]
      push_cast
      rfl
    have h2Q_pos : (0 : ℝ) < (2 : ℝ) ^ Q := by positivity
    have hn_ge2 : 2 ≤ n := by
      have : 2 ≤ 2 ^ 100 := by norm_num
      omega
    have hn_R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    have hlog2n_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by linarith)
    set l : ℕ := Nat.floor ((1 / 10 : ℝ) * ((Q : ℝ) / Real.logb 2 n))
    have hl_le : (l : ℝ) ≤ (1 / 10 : ℝ) * ((Q : ℝ) / Real.logb 2 n) :=
      Nat.floor_le (by positivity)
    have hl_ge1 : 1 ≤ l := by
      refine Nat.le_floor ?_
      have hlogn_le : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
        exact_mod_cast Nat.lt_two_pow_self.le
      have h10n : 10 * n ≤ 2 ^ n := by
        have h1 : ∀ k : ℕ, 6 ≤ k → 10 * k ≤ 2 ^ k := by
          intro k hk6
          induction k, hk6 using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            have h2m : 10 ≤ 2 ^ m := (by norm_num : 10 ≤ 2 ^ 6).trans
              (Nat.pow_le_pow_right (by norm_num) hm)
            rw [pow_succ]; omega
        exact h1 n ((by norm_num : 6 ≤ 2 ^ 100).trans hn)
      have h10nR : 10 * (n : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h10n
      have hdiv : (10 : ℝ) ≤ (Q : ℝ) / Real.logb 2 n := by
        rw [le_div_iff₀ hlog2n_pos]
        nlinarith
      linarith
    -- Every `f` that IS `α`-balanced and has `L_{3/4}(f) < (1/10) * 2^n / log₂ n`
    -- is `3/4`-approximated by a constant-free NNF formula of leaf size `≤ l`!
    let badBal := univ.filter fun f : BooleanFunction n => ¬IsAlphaBalanced α f
    let badApp := univ.filter fun f : BooleanFunction n =>
      IsAlphaBalanced α f ∧
        (approxFormulaSize (3 / 4) f : ℝ) < (1 / 10 : ℝ) * ((Q : ℝ) / Real.logb 2 n)
    let good := univ.filter fun f : BooleanFunction n =>
      IsAlphaBalanced α f ∧
        (1 / 10 : ℝ) * ((Q : ℝ) / Real.logb 2 n) ≤ (approxFormulaSize (3 / 4) f : ℝ)
    have hcover : (univ : Finset (BooleanFunction n)).card ≤
        good.card + badBal.card + badApp.card := by
      have hsub : (univ : Finset (BooleanFunction n)) ⊆ good ∪ badBal ∪ badApp := by
        intro f _
        simp only [mem_union, good, badBal, badApp, mem_filter, mem_univ, true_and]
        by_cases hb : IsAlphaBalanced α f
        · by_cases ha : (1 / 10 : ℝ) * ((Q : ℝ) / Real.logb 2 n) ≤ (approxFormulaSize (3 / 4) f : ℝ)
          · exact Or.inl (Or.inl ⟨hb, ha⟩)
          · exact Or.inr ⟨hb, not_le.1 ha⟩
        · exact Or.inl (Or.inr hb)
      exact (card_le_card hsub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    -- Bound `badApp.card` by union bound over constant-free NNF formulas of leaf size `≤ l`.
    let Fset := {F : Formula Boolean.signature n // F.IsConstantFree ∧ F.IsNNF ∧ F.leafSize ≤ l}
    have hFset_card : Nat.card Fset ≤ (17 * n) ^ l := card_deMorganFormulas_le n hl_ge1
    have hFset_fin : Finite Fset := by
      have _ (k : Fin (l + 1)) : Finite {F : DMFormula n // F.leafSize = k.val} :=
        DMFormula.finite_exact_leafSize n k.val
      have _ : Finite {F : DMFormula n // F.leafSize ≤ l} := by
        refine Finite.of_injective (f := fun ⟨F, hF⟩ =>
            (⟨⟨F.leafSize, Nat.lt_succ_of_le hF⟩, ⟨F, rfl⟩⟩ :
              (k : Fin (l + 1)) × {F : DMFormula n // F.leafSize = k.val})) ?_
        rintro ⟨F₁, h₁⟩ ⟨F₂, h₂⟩ heq
        exact Subtype.ext (congrArg
          (fun x : (k : Fin (l + 1)) × {F : DMFormula n // F.leafSize = k.val} => x.2.1) heq)
      refine Finite.of_injective (f := fun ⟨F, hcf, hnnf, hle⟩ =>
        (⟨(DMFormula.exists_toFormula_eq hcf hnnf).choose, by
          rwa [← DMFormula.toFormula_leafSize,
            (DMFormula.exists_toFormula_eq hcf hnnf).choose_spec]⟩ :
          {F : DMFormula n // F.leafSize ≤ l})) ?_
      rintro ⟨F₁, hcf₁, hnnf₁, _⟩ ⟨F₂, hcf₂, hnnf₂, _⟩ heq
      have hD : (DMFormula.exists_toFormula_eq hcf₁ hnnf₁).choose =
          (DMFormula.exists_toFormula_eq hcf₂ hnnf₂).choose :=
        congrArg Subtype.val heq
      have hF := congrArg DMFormula.toFormula hD
      rw [(DMFormula.exists_toFormula_eq hcf₁ hnnf₁).choose_spec,
        (DMFormula.exists_toFormula_eq hcf₂ hnnf₂).choose_spec] at hF
      exact Subtype.ext hF
    let _ : Fintype Fset := Fintype.ofFinite Fset
    have hbadApp_sub : badApp ⊆
        (univ : Finset Fset).biUnion fun F =>
          univ.filter fun f : BooleanFunction n =>
            (3 / 4 : ℝ) * (Q : ℝ) ≤
              ((univ.filter fun x => F.1.eval Boolean.interpretation x = f x).card : ℝ) := by
      intro f hf
      simp only [badApp, mem_filter, mem_univ, true_and] at hf
      obtain ⟨hbal, hlt⟩ := hf
      obtain ⟨F₀, hF₀_app, hF₀_leaf⟩ := exists_approximates_leafSize_eq (q := 3 / 4) (by norm_num) f
      have hF₀_le_l : F₀.leafSize ≤ l := by
        rw [hF₀_leaf]
        exact Nat.le_floor hlt.le
      -- Simplify constants and convert to NNF: cannot collapse to a constant because `f` is
      -- `α`-balanced (`α > 3/8`).
      let H₀ := F₀.restrict BitString.PartialAssignment.empty
      have hH₀_eval : ∀ x, H₀.eval Boolean.interpretation x = F₀.eval Boolean.interpretation x :=
        fun x => by simp [H₀]
      have hH₀_leaf : H₀.leafSize ≤ F₀.leafSize := by
        simpa only [H₀, BitString.PartialAssignment.free_empty, Formula.leafSizeIn_univ] using
          Formula.leafSize_restrict_le BitString.PartialAssignment.empty F₀
      rcases Formula.restrict_eq_const_or_isSimplified BitString.PartialAssignment.empty F₀ with
        ⟨c, hc⟩ | hsimp
      · exfalso
        have hconst : ∀ x, F₀.eval Boolean.interpretation x = c := fun x => by
          rw [← hH₀_eval x, show H₀ = Formula.const c from hc, Formula.eval_const]
        have hfilt : (univ.filter fun x => F₀.eval Boolean.interpretation x = f x) =
            univ.filter fun x => f x = c := by ext x; simp [hconst x, eq_comm]
        rw [approximates_iff, hfilt] at hF₀_app
        have hup := isAlphaBalanced_upper hbal
        have hQ_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
        cases c
        · nlinarith [hup.1, hQ_pos, hα_lo]
        · nlinarith [hup.2, hQ_pos, hα_lo]
      · let G := H₀.nnf false
        have hG_mem : G.IsConstantFree ∧ G.IsNNF ∧ G.leafSize ≤ l :=
          ⟨hsimp.isConstantFree.nnf false, H₀.isNNF_nnf false,
            by simpa [G, Formula.leafSize_nnf] using hH₀_leaf.trans hF₀_le_l⟩
        rw [mem_biUnion]
        refine ⟨⟨G, hG_mem⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        have hevalG : ∀ x, G.eval Boolean.interpretation x = F₀.eval Boolean.interpretation x :=
          fun x => by simpa [G] using hH₀_eval x
        rw [approximates_iff] at hF₀_app
        have hQ_R : (Q : ℝ) = (2 ^ n : ℝ) := by simp [Q]
        simpa only [hevalG, hQ_R] using hF₀_app
    have hbadApp_card : (badApp.card : ℝ) ≤ (2 : ℝ) ^ Q * Real.exp (-(Q : ℝ) / 20) := by
      have hQ_R : (Q : ℝ) = (2 ^ n : ℝ) := by simp [Q]
      have h1 : (badApp.card : ℝ) ≤
          ((Fintype.card Fset : ℕ) : ℝ) * ((2 : ℝ) ^ Q * Real.exp (-((Q : ℝ) / 8))) := by
        have hnat : badApp.card ≤
            ∑ F : Fset, (univ.filter fun f : BooleanFunction n =>
              (3 / 4 : ℝ) * (Q : ℝ) ≤
                ((univ.filter fun x => F.1.eval Boolean.interpretation x = f x).card : ℝ)).card :=
          (card_le_card hbadApp_sub).trans card_biUnion_le
        calc (badApp.card : ℝ)
            ≤ ∑ F : Fset, ((univ.filter fun f : BooleanFunction n =>
                (3 / 4 : ℝ) * (Q : ℝ) ≤
                  ((univ.filter fun x => F.1.eval Boolean.interpretation x =
                    f x).card : ℝ)).card : ℝ) := by
              exact_mod_cast hnat
          _ ≤ ∑ _F : Fset, ((2 : ℝ) ^ Q * Real.exp (-((Q : ℝ) / 8))) :=
              sum_le_sum fun F _ => by
                simpa only [Q, hQ_R] using card_approx_ball_le n (F.1.eval Boolean.interpretation)
          _ = ((Fintype.card Fset : ℕ) : ℝ) * ((2 : ℝ) ^ Q * Real.exp (-((Q : ℝ) / 8))) := by
              simp [nsmul_eq_mul]
      have hFset_R : ((Fintype.card Fset : ℕ) : ℝ) ≤ ((17 * n : ℝ)) ^ l := by
        rw [← Nat.card_eq_fintype_card]
        exact_mod_cast hFset_card
      have h17_exp : ((17 * n : ℝ)) ^ l ≤ Real.exp ((3 / 40 : ℝ) * (Q : ℝ)) := by
        have h17n_pos : (0 : ℝ) < 17 * (n : ℝ) := by positivity
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos h17n_pos]
        refine Real.exp_le_exp.2 ?_
        -- `Real.log (17 * n) * l ≤ Real.log (17 * n) * ((1 / 10) * Q / logb 2 n)`.
        -- And `log(17 * n) / logb 2 n = log 2 * (1 + log 17 / log n)`.
        -- Since `n ≥ 2 ^ 100`, `17 ≤ 2 ^ 5 ≤ n ^ (1 / 20)` so `log 17 / log n ≤ 1 / 20`.
        have hlog17_le : Real.log 17 ≤ (1 / 20 : ℝ) * Real.log n := by
          have h17_le : (17 : ℝ) ^ 20 ≤ (n : ℝ) := by
            have h17 : (17 : ℕ) ^ 20 ≤ 2 ^ 100 := by
              have : 17 ≤ 2 ^ 5 := by norm_num
              calc (17 : ℕ) ^ 20 ≤ (2 ^ 5) ^ 20 := Nat.pow_le_pow_left this 20
                _ = 2 ^ 100 := by norm_num
            exact_mod_cast h17.trans hn
          have hlog := Real.log_le_log (by positivity) h17_le
          rw [Real.log_pow] at hlog
          push_cast at hlog
          linarith
        have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
        have hlog17n : Real.log (17 * (n : ℝ)) ≤ (21 / 20 : ℝ) * Real.log n := by
          rw [Real.log_mul (by norm_num) (by linarith)]
          linarith
        have hlog2_lt : Real.log 2 ≤ 7 / 10 := by
          -- `exp (7 / 10) > 2` via `Real.exp_one_gt_d9` or `add_one_lt_exp`:
          -- `(1 + 7/10 + (7/10)^2/2 + (7/10)^3/6) > 2`: `1 + 0.7 + 0.245 + 0.057 = 2.002 > 2`!
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have hsum := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 4
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
            Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at hsum
          norm_num [Nat.factorial] at hsum
          linarith
        have hratio : Real.log (17 * (n : ℝ)) / Real.logb 2 (n : ℝ) ≤
          (21 / 20 : ℝ) * (7 / 10 : ℝ) := by
          rw [Real.logb, div_div_eq_mul_div, div_le_iff₀ hlogn_pos]
          calc Real.log (17 * (n : ℝ)) * Real.log 2
              ≤ ((21 / 20 : ℝ) * Real.log n) * (7 / 10 : ℝ) :=
                mul_le_mul hlog17n hlog2_lt hlog2_pos.le (by positivity)
            _ = (21 / 20 : ℝ) * (7 / 10 : ℝ) * Real.log n := by ring
        calc Real.log (17 * (n : ℝ)) * (l : ℝ)
            ≤ Real.log (17 * (n : ℝ)) * ((1 / 10 : ℝ) * ((Q : ℝ) / Real.logb 2 n)) :=
              mul_le_mul_of_nonneg_left hl_le (Real.log_nonneg (by linarith))
          _ = (1 / 10 : ℝ) * (Real.log (17 * (n : ℝ)) / Real.logb 2 (n : ℝ)) * (Q : ℝ) := by ring
          _ ≤ (1 / 10 : ℝ) * ((21 / 20 : ℝ) * (7 / 10 : ℝ)) * (Q : ℝ) := by
              gcongr
          _ ≤ (3 / 40 : ℝ) * (Q : ℝ) := by
              nlinarith [show (0 : ℝ) ≤ (Q : ℝ) by positivity]
      calc (badApp.card : ℝ)
          ≤ ((17 * n : ℝ)) ^ l * ((2 : ℝ) ^ Q * Real.exp (-((Q : ℝ) / 8))) :=
            h1.trans (mul_le_mul_of_nonneg_right hFset_R (by positivity))
        _ ≤ Real.exp ((3 / 40 : ℝ) * (Q : ℝ)) * ((2 : ℝ) ^ Q * Real.exp (-((Q : ℝ) / 8))) :=
            mul_le_mul_of_nonneg_right h17_exp (by positivity)
        _ = (2 : ℝ) ^ Q * (Real.exp ((3 / 40 : ℝ) * (Q : ℝ)) * Real.exp (-((Q : ℝ) / 8))) := by ring
        _ = (2 : ℝ) ^ Q * Real.exp (-(Q : ℝ) / 20) := by
            rw [← Real.exp_add]
            congr 2
            ring
    have hbadBal_card : (badBal.card : ℝ) ≤ 2 * (2 : ℝ) ^ Q * ρ ^ Q := by
      simpa only [u, ρ, Q] using card_not_alphaBalanced_le n (by linarith) hα_hi
    have hcoverR : (2 : ℝ) ^ Q ≤ (good.card : ℝ) + (badBal.card : ℝ) + (badApp.card : ℝ) := by
      have h1 : (2 ^ Q : ℕ) ≤ good.card + badBal.card + badApp.card := by
        simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Q] using hcover
      exact_mod_cast h1
    have hQ_R : (Q : ℝ) = (2 ^ n : ℝ) := by simp [Q]
    rw [hcard_univ, le_div_iff₀ h2Q_pos]
    refine (?_ : (1 - (2 * ρ ^ Q + Real.exp (-(2 ^ n : ℝ) / 20))) * (2 : ℝ) ^ Q ≤
        (good.card : ℝ)).trans ?_
    · rw [← hQ_R]; nlinarith
    · exact_mod_cast card_le_card fun f hf => by
        simp only [good, mem_filter, mem_univ, true_and, hQ_R, Nat.cast_pow,
          Nat.cast_ofNat] at hf ⊢
        exact hf
  · refine Eventually.of_forall fun n => ?_
    rw [div_le_one (Nat.cast_pos.2 Fintype.card_pos)]
    exact_mod_cast card_filter_le (univ : Finset (BooleanFunction n)) _

end Papers.arxiv_2410_10189
