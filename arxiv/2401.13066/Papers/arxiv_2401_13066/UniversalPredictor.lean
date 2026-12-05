module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenhart K. Schubert, "Predictability and
   Randomness", arXiv:2401.13066 (v1), https://arxiv.org/abs/2401.13066v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13066.Defs

import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Computability.Enumeration.Domain

/-!
# Section 3 (Part II): Enumeration of Incrementable Predictors and Universal Optimality

Formalizes Lemma 1, Theorem 8, and Theorem 9 of Lenhart K. Schubert, *Predictability and
Randomness* (`arXiv:2401.13066v1`), Section 3:

- **Lemma 1** (`exists_subadditive_enum_incrementablePredictors`): effective enumeration
  `{h_i : List Bool × ℕ → ℚ | i ∈ ℕ}` of subadditive rational approximations underlying every
  incrementable predictor `P_i`.
- **Theorem 8** (`exists_optimalUniversalPredictor`): existence of an optimal universal predictor
  `p(x) = ∑' i, 2 ^ (-i - 1) * P_i(x)`.
- **Theorem 9** (`computable_iff_exists_two_inv_pow_le_of_optimalUniversalPredictor`,
  `computable_iff_tendsto_pos_of_optimalUniversalPredictor`): an infinite binary sequence `z` is
  computable iff `p(z(n)) ≥ 2 ^ (-c)` for all `n`, equivalently iff `lim_{n → ∞} p(z(n)) > 0`.

## Source correspondence

- `main.tex`:
  - Lemma 1 (`main.tex:1027-1091`)
  - Theorem 8 (`main.tex:1103-1126`)
  - Theorem 9 (`main.tex:1154-1188`)
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology

/-! ### Basic Predictor Helpers -/

private lemma predictor_nonneg {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool) :
    0 ≤ p x :=
  (isPredictor_iff.mp hp).1 x |>.1

private lemma predictor_le_one {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool) :
    p x ≤ 1 :=
  (isPredictor_iff.mp hp).1 x |>.2

private lemma predictor_children_sum_le {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool) :
    p (x ++ [false]) + p (x ++ [true]) ≤ p x :=
  (isPredictor_iff.mp hp).2 x

private lemma predictor_append_singleton_le {p : List Bool → ℝ} (hp : IsPredictor p)
    (x : List Bool) (b : Bool) : p (x ++ [b]) ≤ p x := by
  cases b
  · linarith [predictor_children_sum_le hp x, predictor_nonneg hp (x ++ [true])]
  · linarith [predictor_children_sum_le hp x, predictor_nonneg hp (x ++ [false])]

private lemma predictor_mono_prefix {p : List Bool → ℝ} (hp : IsPredictor p) {u v : List Bool}
    (huv : u <+: v) : p v ≤ p u := by
  obtain ⟨t, rfl⟩ := huv
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [← List.append_assoc]
    exact (predictor_append_singleton_le hp (u ++ t) b).trans ih

/-! ### Computability Combinators on Rationals, Words, and Lists -/

private def encodeRat (q : ℚ) : ℕ :=
  @Encodable.encode ℚ Primcodable.toEncodable q

private lemma ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private lemma computable_encodeRat : Computable encodeRat :=
  Primrec.encode.to_comp.of_eq fun _ ↦ rfl

private lemma computable_ofNatRat : Computable (Denumerable.ofNat ℚ) :=
  (Primrec.ofNat ℚ).to_comp

private def zeroRatCode : ℕ := encodeRat 0

attribute [local irreducible] encodeRat

private def encodeWordNat (xn : List Bool × ℕ) : ℕ :=
  Encodable.encode xn

private def decodeWordNat (u : ℕ) : List Bool × ℕ :=
  (Encodable.decode (α := List Bool × ℕ) u).getD ([], 0)

private lemma decodeWordNat_encodeWordNat (xn : List Bool × ℕ) :
    decodeWordNat (encodeWordNat xn) = xn := by
  simp [decodeWordNat, encodeWordNat, Encodable.encodek]

private lemma computable_encodeWordNat : Computable encodeWordNat :=
  Primrec.encode.to_comp

private lemma computable_decodeWordNat : Computable decodeWordNat :=
  (Primrec.option_getD.comp (Primrec.decode (α := List Bool × ℕ))
    (Primrec.const ([], 0))).to_comp

private lemma computable_rat_ite_le (φ : ℚ × ℚ → ℚ)
    (h1 : ∀ p : ℚ × ℚ, p.1 ≤ p.2 → φ p = p.1) (h2 : ∀ p : ℚ × ℚ, ¬ p.1 ≤ p.2 → φ p = p.2) :
    Computable₂ fun a b : ℚ ↦ φ (a, b) := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp Computability.computablePred_rat_le
  refine Computable₂.mk ((Computable.cond (hf.comp Computable.id)
    Computable.fst Computable.snd).of_eq fun p ↦ ?_)
  have hiff : f p = true ↔ p.1 ≤ p.2 := by
    have := congrArg (fun pred : ℚ × ℚ → Prop ↦ pred p) hfeq
    exact (by simpa using this : p.1 ≤ p.2 ↔ f p = true).symm
  by_cases h : p.1 ≤ p.2
  · simp [hiff.mpr h, h1 p h]
  · simp [Bool.eq_false_iff.mpr fun ht ↦ h (hiff.mp ht), h2 p h]

private lemma computable_rat_max : Computable₂ (Max.max : ℚ → ℚ → ℚ) := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp Computability.computablePred_rat_le
  refine Computable₂.mk <| (Computable.cond hf Computable.snd Computable.fst).of_eq fun p ↦ ?_
  have hiff : f p = true ↔ p.1 ≤ p.2 := by
    have := congrArg (fun pred : ℚ × ℚ → Prop ↦ pred p) hfeq
    exact (by simpa using this : p.1 ≤ p.2 ↔ f p = true).symm
  by_cases h : p.1 ≤ p.2
  · simp [hiff.mpr h, max_eq_right h]
  · simp [Bool.eq_false_iff.mpr fun ht ↦ h (hiff.mp ht), max_eq_left (le_of_not_ge h)]

private lemma computable_rat_min : Computable₂ (Min.min : ℚ → ℚ → ℚ) :=
  computable_rat_ite_le (fun p ↦ min p.1 p.2) (fun _ h ↦ min_eq_left h)
    (fun _ h ↦ min_eq_right (le_of_not_ge h))

private def clampUnitRat (q : ℚ) : ℚ :=
  min 1 (max 0 q)

private lemma computable_clampUnitRat : Computable clampUnitRat :=
  computable_rat_min.comp (Computable.const 1)
    (computable_rat_max.comp (Computable.const 0) Computable.id)

private lemma computable_rat_range_sum {α : Type*} [Primcodable α] {f : α → ℕ}
    {g : α → ℕ → ℚ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ ∑ j ∈ Finset.range (f a), g a j := by
  refine (Computable.nat_rec hf (Computable.const 0)
    (Computability.computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a ↦ ?_
  induction f a with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, ← ih]

/-! ### Lemma 1: Uniform Enumeration of Subadditive Underlying Functions -/

/-- Bounded simulation of code `c` on `(x, k)` for `n` steps, clamped to `[0, 1] ∩ ℚ`. -/
private def simCodeRat (c : Nat.Partrec.Code) (x : List Bool) (n k : ℕ) : ℚ :=
  match Nat.Partrec.Code.evaln n c (encodeWordNat (x, k)) with
  | none => 0
  | some m => clampUnitRat (Denumerable.ofNat ℚ m)

private lemma simCodeRat_bounds (c : Nat.Partrec.Code) (x : List Bool) (n k : ℕ) :
    0 ≤ simCodeRat c x n k ∧ simCodeRat c x n k ≤ 1 := by
  unfold simCodeRat clampUnitRat
  cases Nat.Partrec.Code.evaln n c (encodeWordNat (x, k)) with
  | none => norm_num
  | some m =>
    exact ⟨le_min (by norm_num) (le_max_left 0 _), min_le_left 1 _⟩

private lemma simCodeRat_mono_steps {c : Nat.Partrec.Code} {x : List Bool} {n₁ n₂ k : ℕ}
    (hn : n₁ ≤ n₂) : simCodeRat c x n₁ k ≤ simCodeRat c x n₂ k := by
  unfold simCodeRat
  cases h : Nat.Partrec.Code.evaln n₁ c (encodeWordNat (x, k)) with
  | none =>
    simp only
    exact (simCodeRat_bounds c x n₂ k).1
  | some m =>
    have h₂ : m ∈ Nat.Partrec.Code.evaln n₂ c (encodeWordNat (x, k)) :=
      Nat.Partrec.Code.evaln_mono hn h
    rw [Option.mem_def] at h₂
    simp [h₂]

private lemma computable_simCodeRat_of {α : Type*} [Primcodable α]
    {fc : α → Nat.Partrec.Code} {fx : α → List Bool} {fn fk : α → ℕ}
    (hfc : Computable fc) (hfx : Computable fx) (hfn : Computable fn) (hfk : Computable fk) :
    Computable fun a ↦ simCodeRat (fc a) (fx a) (fn a) (fk a) := by
  have heval : Computable fun a ↦
      Nat.Partrec.Code.evaln (fn a) (fc a) (encodeWordNat (fx a, fk a)) :=
    Nat.Partrec.Code.primrec_evaln.to_comp.comp
      ((hfn.pair hfc).pair (computable_encodeWordNat.comp (hfx.pair hfk)))
  have hsome : Computable₂ fun (_ : α) (m : ℕ) ↦
      clampUnitRat (Denumerable.ofNat ℚ m) :=
    Computable₂.mk
      (computable_clampUnitRat.comp ((Primrec.ofNat ℚ).to_comp.comp Computable.snd))
  refine (Computable.option_casesOn heval (Computable.const (0 : ℚ)) hsome).of_eq fun a ↦ ?_
  unfold simCodeRat
  cases Nat.Partrec.Code.evaln (fn a) (fc a) (encodeWordNat (fx a, fk a)) <;> rfl

/-- Running maximum of `simCodeRat c x n k` over `k ∈ {0, ..., m}`. -/
private def maxSimUpTo (c : Nat.Partrec.Code) (x : List Bool) (n : ℕ) : ℕ → ℚ
  | 0 => simCodeRat c x n 0
  | m + 1 => max (maxSimUpTo c x n m) (simCodeRat c x n (m + 1))

private lemma maxSimUpTo_bounds (c : Nat.Partrec.Code) (x : List Bool) (n m : ℕ) :
    0 ≤ maxSimUpTo c x n m ∧ maxSimUpTo c x n m ≤ 1 := by
  induction m with
  | zero => exact simCodeRat_bounds c x n 0
  | succ m ih =>
    unfold maxSimUpTo
    exact ⟨le_max_of_le_left ih.1, max_le ih.2 (simCodeRat_bounds c x n (m + 1)).2⟩

private lemma le_maxSimUpTo_of_le {c : Nat.Partrec.Code} {x : List Bool} {n k m : ℕ}
    (hkm : k ≤ m) : simCodeRat c x n k ≤ maxSimUpTo c x n m := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm
    exact le_rfl
  | succ m ih =>
    unfold maxSimUpTo
    rcases Nat.of_le_succ hkm with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

private lemma maxSimUpTo_le_of_forall {c : Nat.Partrec.Code} {x : List Bool} {n m : ℕ} {q : ℚ}
    (hq : ∀ k ≤ m, simCodeRat c x n k ≤ q) : maxSimUpTo c x n m ≤ q := by
  induction m with
  | zero => exact hq 0 le_rfl
  | succ m ih =>
    unfold maxSimUpTo
    exact max_le (ih fun k hk ↦ hq k (Nat.le_succ_of_le hk)) (hq (m + 1) le_rfl)

private lemma maxSimUpTo_mono_steps {c : Nat.Partrec.Code} {x : List Bool} {n₁ n₂ m : ℕ}
    (hn : n₁ ≤ n₂) : maxSimUpTo c x n₁ m ≤ maxSimUpTo c x n₂ m := by
  induction m with
  | zero => exact simCodeRat_mono_steps hn
  | succ m ih =>
    unfold maxSimUpTo
    exact max_le_max ih (simCodeRat_mono_steps hn)

private lemma maxSimUpTo_mono_idx {c : Nat.Partrec.Code} {x : List Bool} {n m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) : maxSimUpTo c x n m₁ ≤ maxSimUpTo c x n m₂ := by
  induction hm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

private lemma computable_maxSimUpTo_of {α : Type*} [Primcodable α]
    {fc : α → Nat.Partrec.Code} {fx : α → List Bool} {fn fm : α → ℕ}
    (hfc : Computable fc) (hfx : Computable fx) (hfn : Computable fn) (hfm : Computable fm) :
    Computable fun a ↦ maxSimUpTo (fc a) (fx a) (fn a) (fm a) := by
  have hbase : Computable fun a ↦ simCodeRat (fc a) (fx a) (fn a) 0 :=
    computable_simCodeRat_of hfc hfx hfn (Computable.const 0)
  have hstep : Computable₂ fun (a : α) (ih : ℕ × ℚ) ↦
      max ih.2 (simCodeRat (fc a) (fx a) (fn a) (ih.1 + 1)) :=
    Computable₂.mk <|
      computable_rat_max.comp (Computable.snd.comp Computable.snd) <|
        computable_simCodeRat_of
          (hfc.comp Computable.fst) (hfx.comp Computable.fst) (hfn.comp Computable.fst)
          (Computable.succ.comp (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hfm hbase hstep).of_eq fun a ↦ ?_
  induction fm a with
  | zero => rfl
  | succ m ih => simp [maxSimUpTo, ← ih]

/-- Effective enumeration `g_i : List Bool × ℕ → ℚ` of `[0, 1]`-valued incrementable functions. -/
private def enumIncFn (i : ℕ) (xn : List Bool × ℕ) : ℚ :=
  maxSimUpTo (Denumerable.ofNat Nat.Partrec.Code i) xn.1 xn.2 xn.2

private lemma computable_enumIncFn :
    Computable fun ixn : ℕ × (List Bool × ℕ) ↦ enumIncFn ixn.1 ixn.2 :=
  computable_maxSimUpTo_of
    ((Primrec.ofNat Nat.Partrec.Code).to_comp.comp Computable.fst)
    (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd)
    (Computable.snd.comp Computable.snd)

private lemma enumIncFn_bounds (i : ℕ) (x : List Bool) (n : ℕ) :
    0 ≤ enumIncFn i (x, n) ∧ enumIncFn i (x, n) ≤ 1 :=
  maxSimUpTo_bounds _ x n n

private lemma enumIncFn_mono (i : ℕ) (x : List Bool) :
    Monotone fun n : ℕ ↦ enumIncFn i (x, n) := by
  intro n₁ n₂ hn
  exact (maxSimUpTo_mono_steps hn).trans (maxSimUpTo_mono_idx hn)

private lemma enumIncFn_recovers {g : List Bool × ℕ → ℚ} {f : List Bool → ℝ}
    (hg : Underlies g f) :
    ∃ i : ℕ, ∀ x : List Bool,
      Tendsto (fun n : ℕ ↦ (enumIncFn i (x, n) : ℝ)) atTop (𝓝 (f x)) := by
  obtain ⟨hg_comp, hg_bnds, hg_mono, hg_tend⟩ := underlies_iff.mp hg
  let φ : ℕ →. ℕ := fun u ↦ Part.some (encodeRat (g (decodeWordNat u)))
  have hφ_comp : Computable fun u : ℕ ↦ encodeRat (g (decodeWordNat u)) :=
    computable_encodeRat.comp (hg_comp.comp computable_decodeWordNat)
  have hφ : Nat.Partrec φ := Partrec.nat_iff.mp (Partrec.some.comp hφ_comp)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hφ
  refine ⟨Encodable.encode c, fun x ↦ ?_⟩
  have hcode : Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c) = c :=
    Denumerable.ofNat_encode c
  have hle : ∀ n : ℕ, (enumIncFn (Encodable.encode c) (x, n) : ℝ) ≤ (g (x, n) : ℝ) := by
    intro n
    have hq : enumIncFn (Encodable.encode c) (x, n) ≤ g (x, n) := by
      simp only [enumIncFn, hcode]
      refine maxSimUpTo_le_of_forall fun k hk ↦ ?_
      simp only [simCodeRat]
      cases hev : Nat.Partrec.Code.evaln n c (encodeWordNat (x, k)) with
      | none => exact (hg_bnds x n).1
      | some m =>
        have hmem : m ∈ c.eval (encodeWordNat (x, k)) := Nat.Partrec.Code.evaln_sound hev
        rw [hc] at hmem
        simp only [φ, Part.mem_some_iff, decodeWordNat_encodeWordNat] at hmem
        subst hmem
        simp only [ofNat_encodeRat, clampUnitRat]
        rw [max_eq_right (hg_bnds x k).1, min_eq_right (hg_bnds x k).2]
        exact hg_mono x hk
    exact Rat.cast_le (K := ℝ).mpr hq
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := ((hg_tend x).eventually (lt_mem_nhds (sub_lt_self (f x) hε))).exists
  have hmem_k : encodeRat (g (x, k)) ∈ c.eval (encodeWordNat (x, k)) := by
    rw [hc]
    simp [φ, decodeWordNat_encodeWordNat]
  obtain ⟨N₀, hN₀⟩ := Nat.Partrec.Code.evaln_complete.mp hmem_k
  refine ⟨max N₀ k, fun n hn ↦ ?_⟩
  have hge : (g (x, k) : ℝ) ≤ (enumIncFn (Encodable.encode c) (x, n) : ℝ) := by
    have hev_n : Nat.Partrec.Code.evaln n c (encodeWordNat (x, k)) =
        some (encodeRat (g (x, k))) :=
      Nat.Partrec.Code.evaln_mono (le_trans (le_max_left N₀ k) hn) hN₀
    have hsim : simCodeRat c x n k = g (x, k) := by
      simp only [simCodeRat, hev_n, ofNat_encodeRat, clampUnitRat]
      rw [max_eq_right (hg_bnds x k).1, min_eq_right (hg_bnds x k).2]
    have hkn : k ≤ n := le_trans (le_max_right N₀ k) hn
    have hle_q := le_maxSimUpTo_of_le (c := c) (x := x) (n := n) hkn
    rw [hsim] at hle_q
    exact Rat.cast_le (K := ℝ).mpr (by simpa [enumIncFn, hcode] using hle_q)
  have hup : (enumIncFn (Encodable.encode c) (x, n) : ℝ) ≤ f x :=
    (hle n).trans (ge_of_tendsto (hg_tend x)
      (eventually_atTop.mpr ⟨n, fun _ hnm ↦ by exact_mod_cast hg_mono x hnm⟩))
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hup), neg_sub]
  linarith

/-- One-step spatial recursion `(2)–(4)` (`main.tex:1056-1059`) transforming `h(·, n)` into
`h(·, n + 1)`. -/
private def subaddStep (g : List Bool × ℕ → ℚ) (n : ℕ) (prev : List Bool → ℚ)
    (x : List Bool) : ℚ :=
  if h : x = [] then g ([], n + 1)
  else
    have : x.dropLast.length < x.length := by
      rw [List.length_dropLast]
      exact Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos
    let p := subaddStep g n prev x.dropLast
    let v0 := min (g (x.dropLast ++ [false], n + 1)) (p - prev (x.dropLast ++ [true]))
    if x.getLast h then min (g (x.dropLast ++ [true], n + 1)) (p - v0)
    else v0
termination_by x.length

private lemma subaddStep_nil (g : List Bool × ℕ → ℚ) (n : ℕ) (prev : List Bool → ℚ) :
    subaddStep g n prev [] = g ([], n + 1) := by
  simp [subaddStep]

private lemma subaddStep_append_false (g : List Bool × ℕ → ℚ) (n : ℕ) (prev : List Bool → ℚ)
    (x : List Bool) :
    subaddStep g n prev (x ++ [false]) =
      min (g (x ++ [false], n + 1)) (subaddStep g n prev x - prev (x ++ [true])) := by
  rw [subaddStep]; simp

private lemma subaddStep_append_true (g : List Bool × ℕ → ℚ) (n : ℕ) (prev : List Bool → ℚ)
    (x : List Bool) :
    subaddStep g n prev (x ++ [true]) =
      min (g (x ++ [true], n + 1))
        (subaddStep g n prev x - subaddStep g n prev (x ++ [false])) := by
  rw [subaddStep]; simp [subaddStep_append_false]

/-- Tree subadditivity filter `(1)–(4)` (`main.tex:1055-1059`). -/
private def subaddFilter (g : List Bool × ℕ → ℚ) : List Bool → ℕ → ℚ
  | _, 0 => 0
  | x, n + 1 => subaddStep g n (fun y ↦ subaddFilter g y n) x

private lemma subaddFilter_zero (g : List Bool × ℕ → ℚ) (x : List Bool) :
    subaddFilter g x 0 = 0 := rfl

private lemma subaddFilter_nil_succ (g : List Bool × ℕ → ℚ) (n : ℕ) :
    subaddFilter g [] (n + 1) = g ([], n + 1) :=
  subaddStep_nil g n _

private lemma subaddFilter_append_false_succ (g : List Bool × ℕ → ℚ) (x : List Bool) (n : ℕ) :
    subaddFilter g (x ++ [false]) (n + 1) =
      min (g (x ++ [false], n + 1))
        (subaddFilter g x (n + 1) - subaddFilter g (x ++ [true]) n) :=
  subaddStep_append_false g n _ x

private lemma subaddFilter_append_true_succ (g : List Bool × ℕ → ℚ) (x : List Bool) (n : ℕ) :
    subaddFilter g (x ++ [true]) (n + 1) =
      min (g (x ++ [true], n + 1))
        (subaddFilter g x (n + 1) - subaddFilter g (x ++ [false]) (n + 1)) :=
  subaddStep_append_true g n _ x

private lemma subaddFilter_le_self {g : List Bool × ℕ → ℚ}
    (hg0 : ∀ x n, 0 ≤ g (x, n)) (x : List Bool) (n : ℕ) :
    subaddFilter g x n ≤ g (x, n) := by
  cases n with
  | zero => exact hg0 x 0
  | succ n =>
    induction x using List.reverseRecOn with
    | nil => simp [subaddFilter_nil_succ]
    | append_singleton x b _ =>
      cases b
      · rw [subaddFilter_append_false_succ]; exact min_le_left _ _
      · rw [subaddFilter_append_true_succ]; exact min_le_left _ _

private lemma subaddFilter_children_sum_le (g : List Bool × ℕ → ℚ) (x : List Bool) (n : ℕ) :
    subaddFilter g (x ++ [false]) n + subaddFilter g (x ++ [true]) n ≤ subaddFilter g x n := by
  cases n with
  | zero => simp [subaddFilter_zero]
  | succ n =>
    have hle : subaddFilter g (x ++ [true]) (n + 1) ≤
        subaddFilter g x (n + 1) - subaddFilter g (x ++ [false]) (n + 1) := by
      rw [subaddFilter_append_true_succ]; exact min_le_right _ _
    linarith

private lemma subaddFilter_nonneg_and_succ_mono {g : List Bool × ℕ → ℚ}
    (hg0 : ∀ x n, 0 ≤ g (x, n)) (hg_mono : ∀ x, Monotone fun n ↦ g (x, n)) (x : List Bool) :
    (∀ n : ℕ, 0 ≤ subaddFilter g x n) ∧
      ∀ n : ℕ, subaddFilter g x n ≤ subaddFilter g x (n + 1) := by
  suffices hstep : ∀ y : List Bool, ∀ n : ℕ, subaddFilter g y n ≤ subaddFilter g y (n + 1) from
    ⟨fun n ↦ by
      induction n with
      | zero => simp [subaddFilter_zero]
      | succ n ih => exact ih.trans (hstep x n), hstep x⟩
  intro y
  induction y using List.reverseRecOn with
  | nil =>
    intro n
    cases n with
    | zero => simp [subaddFilter_zero, subaddFilter_nil_succ, hg0]
    | succ n => simp [subaddFilter_nil_succ, hg_mono [] (Nat.le_succ (n + 1))]
  | append_singleton y b ihy =>
    have hy0 : ∀ n : ℕ, 0 ≤ subaddFilter g y n := fun n ↦ by
      induction n with
      | zero => simp [subaddFilter_zero]
      | succ n ih => exact ih.trans (ihy n)
    have h0_one : 0 ≤ subaddFilter g (y ++ [false]) 1 := by
      rw [subaddFilter_append_false_succ, subaddFilter_zero, sub_zero]
      exact le_min (hg0 _ _) (hy0 1)
    have h1_one : 0 ≤ subaddFilter g (y ++ [true]) 1 := by
      rw [subaddFilter_append_true_succ]
      have h0le : subaddFilter g (y ++ [false]) 1 ≤ subaddFilter g y 1 := by
        rw [subaddFilter_append_false_succ, subaddFilter_zero, sub_zero]; exact min_le_right _ _
      exact le_min (hg0 _ _) (sub_nonneg.mpr h0le)
    cases b
    · intro n
      cases n with
      | zero => simpa [subaddFilter_zero] using h0_one
      | succ n =>
        conv_rhs => rw [subaddFilter_append_false_succ]
        refine le_min ((subaddFilter_le_self hg0 _ _).trans (hg_mono _ (Nat.le_succ (n + 1)))) ?_
        have hsum := subaddFilter_children_sum_le g y (n + 1)
        linarith [ihy (n + 1)]
    · intro n
      cases n with
      | zero => simpa [subaddFilter_zero] using h1_one
      | succ n =>
        conv_rhs => rw [subaddFilter_append_true_succ]
        refine le_min ((subaddFilter_le_self hg0 _ _).trans (hg_mono _ (Nat.le_succ (n + 1)))) ?_
        have h0le : subaddFilter g (y ++ [false]) (n + 2) ≤
            subaddFilter g y (n + 2) - subaddFilter g (y ++ [true]) (n + 1) := by
          rw [subaddFilter_append_false_succ]; exact min_le_right _ _
        linarith

private lemma subaddFilter_mono {g : List Bool × ℕ → ℚ}
    (hg0 : ∀ x n, 0 ≤ g (x, n)) (hg_mono : ∀ x, Monotone fun n ↦ g (x, n)) (x : List Bool) :
    Monotone fun n : ℕ ↦ subaddFilter g x n :=
  monotone_nat_of_le_succ (subaddFilter_nonneg_and_succ_mono hg0 hg_mono x).2

private lemma subaddFilter_tendsto_of_underlies {g : List Bool × ℕ → ℚ} {p : List Bool → ℝ}
    (hg : Underlies g p) (hp : IsPredictor p) (x : List Bool) :
    Tendsto (fun n : ℕ ↦ (subaddFilter g x n : ℝ)) atTop (𝓝 (p x)) := by
  obtain ⟨_, hg_bnds, hg_mono, hg_tend⟩ := underlies_iff.mp hg
  have hg0 : ∀ y n, 0 ≤ g (y, n) := fun y n ↦ (hg_bnds y n).1
  have hle_p : ∀ (y : List Bool) (n : ℕ), (subaddFilter g y n : ℝ) ≤ p y := fun y n ↦ by
    have h1 : (subaddFilter g y n : ℝ) ≤ (g (y, n) : ℝ) :=
      Rat.cast_le (K := ℝ).mpr (subaddFilter_le_self hg0 y n)
    have h2 : (g (y, n) : ℝ) ≤ p y :=
      ge_of_tendsto (hg_tend y)
        (eventually_atTop.mpr ⟨n, fun _ hnm ↦ by exact_mod_cast hg_mono y hnm⟩)
    exact h1.trans h2
  have hex : ∀ (y : List Bool) (r : ℚ), (r : ℝ) < p y → ∃ n : ℕ, r < subaddFilter g y n := by
    intro y
    induction y using List.reverseRecOn with
    | nil =>
      intro r hr
      obtain ⟨n, hn⟩ := ((hg_tend []).eventually (lt_mem_nhds hr)).exists
      refine ⟨n + 1, ?_⟩
      rw [subaddFilter_nil_succ]
      exact Rat.cast_lt (K := ℝ).mp (hn.trans_le (by exact_mod_cast hg_mono [] (Nat.le_succ n)))
    | append_singleton y b ihy =>
      cases b
      · intro r hr
        have hr_sum : (r : ℝ) + p (y ++ [true]) < p y := by
          linarith [predictor_children_sum_le hp y]
        obtain ⟨q, _, hq2⟩ := exists_rat_btwn hr_sum
        obtain ⟨n₁, hn₁⟩ := ihy q hq2
        obtain ⟨n₂, hn₂⟩ := ((hg_tend (y ++ [false])).eventually (lt_mem_nhds hr)).exists
        refine ⟨max n₁ n₂ + 1, ?_⟩
        rw [subaddFilter_append_false_succ]
        refine lt_min ?_ ?_
        · exact (Rat.cast_lt (K := ℝ).mp hn₂).trans_le
            (hg_mono _ (le_trans (le_max_right n₁ n₂) (Nat.le_succ _)))
        · have hyN : (q : ℝ) < (subaddFilter g y (max n₁ n₂ + 1) : ℝ) :=
            Rat.cast_lt (K := ℝ).mpr (hn₁.trans_le (subaddFilter_mono hg0 hg_mono y
              (le_trans (le_max_left n₁ n₂) (Nat.le_succ _))))
          have hy1 := hle_p (y ++ [true]) (max n₁ n₂)
          exact Rat.cast_lt (K := ℝ).mp (by push_cast; linarith)
      · intro r hr
        have hr_sum : (r : ℝ) + p (y ++ [false]) < p y := by
          linarith [predictor_children_sum_le hp y]
        obtain ⟨q, _, hq2⟩ := exists_rat_btwn hr_sum
        obtain ⟨n₁, hn₁⟩ := ihy q hq2
        obtain ⟨n₂, hn₂⟩ := ((hg_tend (y ++ [true])).eventually (lt_mem_nhds hr)).exists
        refine ⟨max n₁ n₂ + 1, ?_⟩
        rw [subaddFilter_append_true_succ]
        refine lt_min ?_ ?_
        · exact (Rat.cast_lt (K := ℝ).mp hn₂).trans_le
            (hg_mono _ (le_trans (le_max_right n₁ n₂) (Nat.le_succ _)))
        · have hyN : (q : ℝ) < (subaddFilter g y (max n₁ n₂ + 1) : ℝ) :=
            Rat.cast_lt (K := ℝ).mpr (hn₁.trans_le (subaddFilter_mono hg0 hg_mono y
              (le_trans (le_max_left n₁ n₂) (Nat.le_succ _))))
          have hy0 := hle_p (y ++ [false]) (max n₁ n₂ + 1)
          exact Rat.cast_lt (K := ℝ).mp (by push_cast; linarith)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (sub_lt_self (p x) hε)
  obtain ⟨N, hN⟩ := hex x r hr2
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlow : (r : ℝ) < (subaddFilter g x n : ℝ) :=
    Rat.cast_lt (K := ℝ).mpr (hN.trans_le (subaddFilter_mono hg0 hg_mono x hn))
  have hup := hle_p x n
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hup), neg_sub]
  linarith

/-! ### Uniform Computability of `subaddFilter` -/

private lemma binaryWordEquiv_symm_lt_two_pow (w : List Bool) :
    Computability.binaryWordEquiv.symm w < 2 ^ (w.length + 1) := by
  suffices h : Computability.binaryWordEquiv.symm w + 1 < 2 ^ (w.length + 1) by omega
  induction w with
  | nil => simp [Computability.binaryWordEquiv_symm_nil]
  | cons b ws ih =>
    have hpow : 2 ^ ((b :: ws).length + 1) = 2 ^ (ws.length + 1) + 2 ^ (ws.length + 1) := by
      simp only [List.length_cons]
      ring
    rw [hpow]
    cases b
    · simp only [Computability.binaryWordEquiv_symm_cons, Bool.false_eq_true, ↓reduceIte]
      linarith
    · simp only [Computability.binaryWordEquiv_symm_cons, ↓reduceIte]
      linarith

private def encodeNatList (l : List ℕ) : ℕ :=
  Encodable.encode l

private lemma encodeNatList_nil : encodeNatList [] = 0 := rfl

attribute [local irreducible] encodeNatList

private def lookupTabCode (tabCode idx : ℕ) : ℕ :=
  ((Encodable.decode (α := List ℕ) tabCode).getD []).getD idx (encodeRat 0)

private lemma lookupTabCode_encode (l : List ℕ) (idx : ℕ) :
    lookupTabCode (encodeNatList l) idx = l.getD idx (encodeRat 0) := by
  simp [lookupTabCode, encodeNatList]

private def appendTabCode (tabCode v : ℕ) : ℕ :=
  encodeNatList (((Encodable.decode (α := List ℕ) tabCode).getD []) ++ [v])

private lemma appendTabCode_encode (l : List ℕ) (v : ℕ) :
    appendTabCode (encodeNatList l) v = encodeNatList (l ++ [v]) := by
  simp [appendTabCode, encodeNatList]

private def subaddTabStep (g : ℕ → List Bool × ℕ → ℚ) (i n prevTab : ℕ)
    (x : List Bool) (k : ℕ) (acc : ℚ) : ℚ :=
  let pre := x.take k
  let prevTrue := Denumerable.ofNat ℚ
    (lookupTabCode prevTab (Computability.binaryWordEquiv.symm (pre ++ [true])))
  let v0 := min (g i (pre ++ [false], n + 1)) (acc - prevTrue)
  if x.getD k false then min (g i (pre ++ [true], n + 1)) (acc - v0)
  else v0

private def subaddEvalFromTab (g : ℕ → List Bool × ℕ → ℚ) (i n prevTab : ℕ)
    (x : List Bool) : ℚ :=
  Denumerable.ofNat ℚ
    (@Nat.rec (fun _ ↦ ℕ) (encodeRat (g i ([], n + 1)))
      (fun k acc ↦ encodeRat (subaddTabStep g i n prevTab x k (Denumerable.ofNat ℚ acc)))
      x.length)

private lemma ofNat_natRec_encodeRat (q₀ : ℚ) (step : ℕ → ℚ → ℚ) (m : ℕ) :
    Denumerable.ofNat ℚ
      (@Nat.rec (fun _ ↦ ℕ) (encodeRat q₀)
        (fun k acc ↦ encodeRat (step k (Denumerable.ofNat ℚ acc))) m) =
      @Nat.rec (fun _ ↦ ℚ) q₀ step m := by
  induction m with
  | zero => exact ofNat_encodeRat q₀
  | succ k ih =>
    change Denumerable.ofNat ℚ (encodeRat (step k (Denumerable.ofNat ℚ _))) = step k _
    rw [ofNat_encodeRat, ih]

private lemma subaddEvalFromTab_eq_subaddStep (g : ℕ → List Bool × ℕ → ℚ) (i n prevTab : ℕ)
    (x : List Bool) :
    subaddEvalFromTab g i n prevTab x =
      subaddStep (g i) n
        (fun y ↦ Denumerable.ofNat ℚ
          (lookupTabCode prevTab (Computability.binaryWordEquiv.symm y))) x := by
  have heval : ∀ z : List Bool,
      subaddEvalFromTab g i n prevTab z =
        @Nat.rec (fun _ ↦ ℚ) (g i ([], n + 1))
          (fun k acc ↦ subaddTabStep g i n prevTab z k acc) z.length :=
    fun z ↦ ofNat_natRec_encodeRat _ _ z.length
  rw [heval]
  induction x using List.reverseRecOn with
  | nil => simp [subaddStep_nil]
  | append_singleton x b ih =>
    have hrec : ∀ k ≤ x.length,
        @Nat.rec (fun _ ↦ ℚ) (g i ([], n + 1))
          (fun j acc ↦ subaddTabStep g i n prevTab (x ++ [b]) j acc) k =
        @Nat.rec (fun _ ↦ ℚ) (g i ([], n + 1))
          (fun j acc ↦ subaddTabStep g i n prevTab x j acc) k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hk
        have hj : j < x.length := hk
        have htake : (x ++ [b]).take j = x.take j := List.take_append_of_le_length hj.le
        have hget : (x ++ [b]).getD j false = x.getD j false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
        change subaddTabStep g i n prevTab (x ++ [b]) j
            (@Nat.rec (fun _ ↦ ℚ) (g i ([], n + 1))
              (fun j acc ↦ subaddTabStep g i n prevTab (x ++ [b]) j acc) j) =
          subaddTabStep g i n prevTab x j
            (@Nat.rec (fun _ ↦ ℚ) (g i ([], n + 1))
              (fun j acc ↦ subaddTabStep g i n prevTab x j acc) j)
        rw [ihj hj.le]
        simp only [subaddTabStep, htake, hget]
    rw [List.length_append, List.length_singleton]
    change subaddTabStep g i n prevTab (x ++ [b]) x.length
        (@Nat.rec (fun _ ↦ ℚ) (g i ([], n + 1))
          (fun j acc ↦ subaddTabStep g i n prevTab (x ++ [b]) j acc) x.length) = _
    rw [hrec x.length le_rfl]
    change subaddTabStep g i n prevTab (x ++ [b]) x.length
        (@Nat.rec (fun _ ↦ ℚ) (g i ([], n + 1))
          (fun j acc ↦ subaddTabStep g i n prevTab x j acc) x.length) = _
    rw [ih]
    simp only [subaddTabStep, List.take_append_of_le_length le_rfl, List.take_length]
    have hget : (x ++ [b]).getD x.length false = b := by simp [List.getD_eq_getElem?_getD]
    rw [hget]
    cases b
    · simp [subaddStep_append_false]
    · simp only [↓reduceIte, subaddStep_append_true]
      rw [← subaddStep_append_false]

private def subaddTableList (g : ℕ → List Bool × ℕ → ℚ) (i : ℕ) : ℕ → ℕ → List ℕ
  | 0, B => List.replicate B (encodeRat 0)
  | n + 1, B => (List.range B).map fun m ↦
      encodeRat (subaddEvalFromTab g i n (encodeNatList (subaddTableList g i n B))
        (Computability.binaryWordEquiv m))

private def subaddTable (g : ℕ → List Bool × ℕ → ℚ) (i n B : ℕ) : ℕ :=
  encodeNatList (subaddTableList g i n B)

private lemma getD_subaddTable_eq {g : ℕ → List Bool × ℕ → ℚ} {i L n : ℕ} {y : List Bool}
    (hy : y.length ≤ L + 1) :
    Denumerable.ofNat ℚ
      (lookupTabCode (subaddTable g i n (2 ^ (L + 2)))
        (Computability.binaryWordEquiv.symm y)) =
      subaddFilter (g i) y n := by
  unfold subaddTable
  rw [lookupTabCode_encode]
  induction n generalizing y with
  | zero =>
    simp only [subaddTableList, subaddFilter_zero, List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    split_ifs <;> exact ofNat_encodeRat 0
  | succ n ih =>
    have hm : Computability.binaryWordEquiv.symm y < 2 ^ (L + 2) :=
      (binaryWordEquiv_symm_lt_two_pow y).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp only [subaddTableList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hm, Option.map_some, Option.getD_some, Equiv.apply_symm_apply,
      ofNat_encodeRat]
    clear hm
    rw [subaddEvalFromTab_eq_subaddStep]
    simp only [lookupTabCode_encode]
    change subaddStep (g i) n
        (fun z ↦ Denumerable.ofNat ℚ
          ((subaddTableList g i n (2 ^ (L + 2))).getD
            (Computability.binaryWordEquiv.symm z) (encodeRat 0))) y =
      subaddStep (g i) n (fun z ↦ subaddFilter (g i) z n) y
    induction y using List.reverseRecOn with
    | nil => simp [subaddStep_nil]
    | append_singleton y b ihy =>
      have hy_len : y.length ≤ L + 1 := by simp at hy; omega
      have hy1_len : (y ++ [true]).length ≤ L + 1 := by simpa using hy
      cases b
      · rw [subaddStep_append_false, subaddStep_append_false, ihy hy_len, ih hy1_len]
      · rw [subaddStep_append_true, subaddStep_append_true, ihy hy_len,
          subaddStep_append_false, subaddStep_append_false, ihy hy_len, ih hy1_len]

private lemma computable_rat_min_of {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ min (f a) (g a) :=
  computable_rat_min.comp hf hg

private lemma computable_rat_sub_of {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a - g a :=
  Computability.computable_rat_sub.comp hf hg

private lemma computable_list_getD_nat :
    Computable fun p : List ℕ × ℕ ↦ p.1.getD p.2 (encodeRat 0) :=
  (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const (encodeRat 0))).to_comp

private lemma computable_lookupTabCode :
    Computable fun p : ℕ × ℕ ↦ lookupTabCode p.1 p.2 := by
  have hdec : Computable fun p : ℕ × ℕ ↦ (Encodable.decode (α := List ℕ) p.1).getD [] :=
    (Primrec.option_getD.comp
      ((Primrec.decode (α := List ℕ)).comp Primrec.fst)
      (Primrec.const ([] : List ℕ))).to_comp
  exact computable_list_getD_nat.comp (hdec.pair Computable.snd)

private lemma computable_appendTabCode : Computable₂ appendTabCode := by
  have hdec : Primrec fun p : ℕ × ℕ ↦ (Encodable.decode (α := List ℕ) p.1).getD [] :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := List ℕ)).comp Primrec.fst)
      (Primrec.const ([] : List ℕ))
  have hcat : Primrec fun p : ℕ × ℕ ↦
      ((Encodable.decode (α := List ℕ) p.1).getD []) ++ [p.2] :=
    (Primrec.list_concat (α := ℕ)).comp hdec Primrec.snd
  exact Computable₂.mk <| ((Primrec.encode (α := List ℕ)).comp hcat).to_comp.of_eq fun _ ↦ by
    simp [appendTabCode, encodeNatList]

attribute [local irreducible] appendTabCode

private lemma computable_list_getD_bool :
    Computable fun p : List Bool × ℕ ↦ p.1.getD p.2 false :=
  (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const false)).to_comp

private lemma computable_list_take_bool :
    Computable fun p : ℕ × List Bool ↦ p.2.take p.1 :=
  (Primrec₂.to_comp (Primrec.list_take (α := Bool))).comp Computable.fst Computable.snd

private lemma computable_append_false :
    Computable fun l : List Bool ↦ l ++ [false] :=
  ((Primrec.list_concat (α := Bool)).comp Primrec.id (Primrec.const false)).to_comp.of_eq fun _ ↦
    rfl

private lemma computable_append_true :
    Computable fun l : List Bool ↦ l ++ [true] :=
  ((Primrec.list_concat (α := Bool)).comp Primrec.id (Primrec.const true)).to_comp.of_eq fun _ ↦
    rfl

private def subaddTabStepCore (g0 g1 prevTrue : ℚ) (bit : Bool) (acc : ℚ) : ℚ :=
  let v0 := min g0 (acc - prevTrue)
  if bit then min g1 (acc - v0) else v0

private lemma subaddTabStep_eq_core (g : ℕ → List Bool × ℕ → ℚ) (i n prevTab : ℕ)
    (x : List Bool) (k : ℕ) (acc : ℚ) :
    subaddTabStep g i n prevTab x k acc =
      subaddTabStepCore
        (g i (x.take k ++ [false], n + 1))
        (g i (x.take k ++ [true], n + 1))
        (Denumerable.ofNat ℚ
          (lookupTabCode prevTab (Computability.binaryWordEquiv.symm (x.take k ++ [true]))))
        (x.getD k false) acc :=
  rfl

private lemma computable_subaddTabStepCore :
    Computable fun p : (ℚ × ℚ × ℚ) × (Bool × ℚ) ↦
      subaddTabStepCore p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 := by
  have hg0 : Computable fun p : (ℚ × ℚ × ℚ) × (Bool × ℚ) ↦ p.1.1 :=
    Computable.fst.comp Computable.fst
  have hg1 : Computable fun p : (ℚ × ℚ × ℚ) × (Bool × ℚ) ↦ p.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hprev : Computable fun p : (ℚ × ℚ × ℚ) × (Bool × ℚ) ↦ p.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hbit : Computable fun p : (ℚ × ℚ × ℚ) × (Bool × ℚ) ↦ p.2.1 :=
    Computable.fst.comp Computable.snd
  have hacc : Computable fun p : (ℚ × ℚ × ℚ) × (Bool × ℚ) ↦ p.2.2 :=
    Computable.snd.comp Computable.snd
  have hv0 : Computable fun p : (ℚ × ℚ × ℚ) × (Bool × ℚ) ↦ p.1.1 ⊓ (p.2.2 - p.1.2.2) :=
    computable_rat_min_of hg0 (computable_rat_sub_of hacc hprev)
  have hv1 : Computable fun p : (ℚ × ℚ × ℚ) × (Bool × ℚ) ↦
      p.1.2.1 ⊓ (p.2.2 - (p.1.1 ⊓ (p.2.2 - p.1.2.2))) :=
    computable_rat_min_of hg1 (computable_rat_sub_of hacc hv0)
  refine (Computable.cond hbit hv1 hv0).of_eq fun p ↦ ?_
  unfold subaddTabStepCore
  cases p.2.1 <;> rfl

private lemma computable_g_shift {g : ℕ → List Bool × ℕ → ℚ}
    (hg : Computable fun ixn : ℕ × (List Bool × ℕ) ↦ g ixn.1 ixn.2) (b : Bool) :
    Computable fun p : (ℕ × ℕ) × (List Bool × ℕ) ↦
      g p.1.1 ((p.2.1).take p.2.2 ++ [b], p.1.2 + 1) := by
  have hpre : Computable fun p : (ℕ × ℕ) × (List Bool × ℕ) ↦ (p.2.1).take p.2.2 :=
    computable_list_take_bool.comp
      ((Computable.snd.comp Computable.snd).pair (Computable.fst.comp Computable.snd))
  have happ : Computable fun p : (ℕ × ℕ) × (List Bool × ℕ) ↦ (p.2.1).take p.2.2 ++ [b] :=
    ((Primrec₂.to_comp (Primrec.list_concat (α := Bool))).comp
      hpre (Computable.const b)).of_eq fun _ ↦ rfl
  refine (hg.comp ((Computable.fst.comp Computable.fst).pair
    (happ.pair (Computable.succ.comp (Computable.snd.comp Computable.fst))))).of_eq fun _ ↦ rfl

private lemma computable_word_true_idx :
    Computable fun xk : List Bool × ℕ ↦
      Computability.binaryWordEquiv.symm (xk.1.take xk.2 ++ [true]) := by
  have hpre : Computable fun xk : List Bool × ℕ ↦ xk.1.take xk.2 :=
    computable_list_take_bool.comp (Computable.snd.pair Computable.fst)
  exact Computability.computable_binaryWordEquiv_symm.comp (computable_append_true.comp hpre)

private lemma computable_lookup_word :
    Computable fun p : ℕ × (List Bool × ℕ) ↦
      Denumerable.ofNat ℚ
        (lookupTabCode p.1
          (Computability.binaryWordEquiv.symm ((p.2.1).take p.2.2 ++ [true]))) :=
  ((Primrec.ofNat ℚ).to_comp.comp
    (computable_lookupTabCode.comp
      (Computable.fst.pair (computable_word_true_idx.comp Computable.snd)))).of_eq fun _ ↦ rfl

private lemma computable_subaddTabStep {g : ℕ → List Bool × ℕ → ℚ}
    (hg : Computable fun ixn : ℕ × (List Bool × ℕ) ↦ g ixn.1 ixn.2) :
    Computable fun p : (ℕ × ℕ × ℕ) × (List Bool × ℕ × ℚ) ↦
      subaddTabStep g p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2 := by
  let P := (ℕ × ℕ × ℕ) × (List Bool × ℕ × ℚ)
  have hin : Computable fun p : P ↦ (p.1.1, p.1.2.1) :=
    (Computable.fst.comp Computable.fst).pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
  have hxk : Computable fun p : P ↦ (p.2.1, p.2.2.1) :=
    (Computable.fst.comp Computable.snd).pair
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have htab : Computable fun p : P ↦ p.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hfacc : Computable fun p : P ↦ p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  refine (computable_subaddTabStepCore.comp
    ((((computable_g_shift hg false).comp (hin.pair hxk)).pair
      (((computable_g_shift hg true).comp (hin.pair hxk)).pair
        (computable_lookup_word.comp (htab.pair hxk)))).pair
      ((computable_list_getD_bool.comp hxk).pair hfacc))).of_eq fun p ↦
    (subaddTabStep_eq_core g _ _ _ _ _ _).symm

private lemma computable_nat_rec_of_step {α σ : Type*} [Primcodable α] [Primcodable σ]
    {n : α → ℕ} (hn : Computable n) {z : α → σ} (hz : Computable z)
    {step : α → ℕ → σ → σ} (hstep : Computable fun p : α × (ℕ × σ) ↦ step p.1 p.2.1 p.2.2) :
    Computable fun a ↦ @Nat.rec (fun _ ↦ σ) (z a) (fun k ih ↦ step a k ih) (n a) :=
  Computable.nat_rec (h := fun a p ↦ step a p.1 p.2) hn hz (Computable₂.mk hstep)

private lemma computable_subaddEvalFromTab {g : ℕ → List Bool × ℕ → ℚ}
    (hg : Computable fun ixn : ℕ × (List Bool × ℕ) ↦ g ixn.1 ixn.2) :
    Computable fun p : (ℕ × ℕ × ℕ) × List Bool ↦
      subaddEvalFromTab g p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  let Q := ℕ × ℕ
  let P := (ℕ × ℕ × ℕ) × List Bool
  let S := P × (ℕ × ℕ)
  have hbase0 := computable_encodeRat.comp (hg.comp
    ((Computable.fst (α := ℕ) (β := ℕ)).pair
      ((Computable.const (α := Q) ([] : List Bool)).pair
        (Computable.succ.comp (Computable.snd (α := ℕ) (β := ℕ))))))
  have hbase := hbase0.comp
    ((Computable.fst.comp (Computable.fst (α := ℕ × ℕ × ℕ) (β := List Bool))).pair
      (Computable.fst.comp
        (Computable.snd.comp (Computable.fst (α := ℕ × ℕ × ℕ) (β := List Bool)))))
  have hstep := computable_encodeRat.comp ((computable_subaddTabStep hg).comp
    ((Computable.fst.comp (Computable.fst (α := P) (β := ℕ × ℕ))).pair
      ((Computable.snd.comp (Computable.fst (α := P) (β := ℕ × ℕ))).pair
        ((Computable.fst.comp (Computable.snd (α := P) (β := ℕ × ℕ))).pair
          (computable_ofNatRat.comp
            (Computable.snd.comp (Computable.snd (α := P) (β := ℕ × ℕ))))))))
  exact computable_ofNatRat.comp
    (computable_nat_rec_of_step
      ((Primrec.list_length (α := Bool)).to_comp.comp
        (Computable.snd (α := ℕ × ℕ × ℕ) (β := List Bool)))
      hbase hstep)

private lemma computable_list_map_nat {α : Type*} [Primcodable α] {n : α → ℕ} (hn : Computable n)
    {f : α → ℕ → ℕ} (hf : Computable₂ f) :
    Computable fun a ↦ encodeNatList ((List.range (n a)).map (f a)) := by
  have hstep : Computable₂ fun a (ih : ℕ × ℕ) ↦ appendTabCode ih.2 (f a ih.1) :=
    Computable₂.mk <| computable_appendTabCode.comp
      (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hn (Computable.const 0) hstep).of_eq fun a ↦ ?_
  induction n a with
  | zero => exact encodeNatList_nil.symm
  | succ k ih =>
    change appendTabCode (@Nat.rec (fun _ ↦ ℕ) 0 (fun y IH ↦ appendTabCode IH (f a y)) k) (f a k)
      = _
    rw [ih, appendTabCode_encode, List.range_succ, List.map_append, List.map_singleton]

attribute [local irreducible] subaddEvalFromTab

private lemma computable_subaddEvalCell {g : ℕ → List Bool × ℕ → ℚ}
    (hg : Computable fun ixn : ℕ × (List Bool × ℕ) ↦ g ixn.1 ixn.2) :
    Computable fun q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦
      encodeRat (subaddEvalFromTab g q.1.1.1 q.1.2.1 q.1.2.2
        (Computability.binaryWordEquiv q.2)) :=
  (computable_encodeRat.comp ((computable_subaddEvalFromTab hg).comp
    (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair
      (Computability.computable_binaryWordEquiv.comp Computable.snd)))).of_eq fun _ ↦ rfl

private lemma computable_subaddTable {g : ℕ → List Bool × ℕ → ℚ}
    (hg : Computable fun ixn : ℕ × (List Bool × ℕ) ↦ g ixn.1 ixn.2) :
    Computable fun p : ℕ × ℕ × ℕ ↦ subaddTable g p.1 p.2.1 p.2.2 := by
  have hbase_raw : Computable fun p : ℕ × ℕ × ℕ ↦
      encodeNatList ((List.range p.2.2).map fun _ ↦ zeroRatCode) :=
    computable_list_map_nat (Computable.snd.comp Computable.snd)
      (Computable₂.mk (Computable.const zeroRatCode))
  have hbase : Computable fun p : ℕ × ℕ × ℕ ↦
      encodeNatList (List.replicate p.2.2 zeroRatCode) :=
    hbase_raw.of_eq fun p ↦ by simp [List.map_const']
  have hstep_fn : Computable₂ fun (p : ℕ × ℕ × ℕ) (ih : ℕ × ℕ) ↦
      encodeNatList ((List.range p.2.2).map fun m ↦
        encodeRat (subaddEvalFromTab g p.1 ih.1 ih.2 (Computability.binaryWordEquiv m))) :=
    Computable₂.mk <| computable_list_map_nat
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Computable₂.mk (computable_subaddEvalCell hg))
  refine (Computable.nat_rec (Computable.fst.comp Computable.snd) hbase hstep_fn).of_eq fun p ↦ ?_
  induction p.2.1 with
  | zero => simp [subaddTable, subaddTableList, zeroRatCode]
  | succ n ih =>
    change encodeNatList ((List.range p.2.2).map fun m ↦
      encodeRat (subaddEvalFromTab g p.1 n (@Nat.rec (fun _ ↦ ℕ) _ _ n)
        (Computability.binaryWordEquiv m))) = _
    rw [subaddTable, subaddTableList, ih]
    rfl

private lemma computable_subaddFilter_of {g : ℕ → List Bool × ℕ → ℚ}
    (hg : Computable fun ixn : ℕ × (List Bool × ℕ) ↦ g ixn.1 ixn.2) :
    Computable fun ixn : ℕ × (List Bool × ℕ) ↦
      subaddFilter (g ixn.1) ixn.2.1 ixn.2.2 := by
  have hB : Computable fun ixn : ℕ × (List Bool × ℕ) ↦ 2 ^ (ixn.2.1.length + 2) := by
    have hit := Primrec.nat_iterate (Primrec.snd (α := Unit) (β := ℕ))
      (Primrec.const 1)
      (Primrec₂.comp Primrec.nat_mul (Primrec.const 2) Primrec.snd).to₂
    have hexp : Computable fun ixn : ℕ × (List Bool × ℕ) ↦ ixn.2.1.length + 2 :=
      Computable.succ.comp (Computable.succ.comp
        ((Primrec.list_length (α := Bool)).to_comp.comp (Computable.fst.comp Computable.snd)))
    refine (hit.to_comp.comp ((Computable.const ()).pair hexp)).of_eq fun ixn ↦ ?_
    induction ixn.2.1.length + 2 with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ']
  have htab := (computable_subaddTable hg).comp
    ((Computable.fst (α := ℕ) (β := List Bool × ℕ)).pair
      ((Computable.snd.comp (Computable.snd (α := ℕ) (β := List Bool × ℕ))).pair hB))
  exact (computable_ofNatRat.comp (computable_lookupTabCode.comp (htab.pair
    (Computability.computable_binaryWordEquiv_symm.comp
      (Computable.fst.comp (Computable.snd (α := ℕ) (β := List Bool × ℕ))))))).of_eq
    fun _ ↦ getD_subaddTable_eq (Nat.le_succ _)

attribute [local irreducible] subaddFilter enumIncFn

/-- **Lemma 1** (`main.tex:1027-1091`): There exists a uniformly computable sequence
`{h_i : List Bool × ℕ → ℚ | i ∈ ℕ}` of subadditive rational approximations such that each `h_i`
underlies a predictor `P_i`, and `{P_i | i ∈ ℕ}` enumerates all incrementable predictors. -/
theorem exists_subadditive_enum_incrementablePredictors :
    ∃ (h : ℕ → List Bool × ℕ → ℚ) (P : ℕ → List Bool → ℝ),
      Computable (fun ixn : ℕ × (List Bool × ℕ) ↦ h ixn.1 ixn.2) ∧
      (∀ (i : ℕ) (x : List Bool) (n : ℕ),
        h i (x ++ [false], n) + h i (x ++ [true], n) ≤ h i (x, n)) ∧
      (∀ i : ℕ, Underlies (h i) (P i) ∧ IsPredictor (P i)) ∧
      ∀ p : List Bool → ℝ, IsIncrementablePredictor p → ∃ i : ℕ, P i = p := by
  have hh_comp : Computable fun ixn : ℕ × (List Bool × ℕ) ↦
      subaddFilter (enumIncFn ixn.1) ixn.2.1 ixn.2.2 :=
    computable_subaddFilter_of computable_enumIncFn
  have hh_comp_i : ∀ i : ℕ, Computable fun xn : List Bool × ℕ ↦
      subaddFilter (enumIncFn i) xn.1 xn.2 := fun i ↦
    (hh_comp.comp ((Computable.const (α := List Bool × ℕ) i).pair
      (Computable.id (α := List Bool × ℕ)))).of_eq fun _ ↦ rfl
  have hh_bnds : ∀ (i : ℕ) (x : List Bool) (n : ℕ),
      0 ≤ subaddFilter (enumIncFn i) x n ∧ subaddFilter (enumIncFn i) x n ≤ 1 := fun i x n ↦
    ⟨(subaddFilter_nonneg_and_succ_mono (fun y m ↦ (enumIncFn_bounds i y m).1)
      (enumIncFn_mono i) x).1 n,
     (subaddFilter_le_self (fun y m ↦ (enumIncFn_bounds i y m).1) x n).trans
      (enumIncFn_bounds i x n).2⟩
  have hh_mono : ∀ (i : ℕ) (x : List Bool),
      Monotone fun n : ℕ ↦ subaddFilter (enumIncFn i) x n := fun i x ↦
    subaddFilter_mono (fun y m ↦ (enumIncFn_bounds i y m).1) (enumIncFn_mono i) x
  have hh_cauchy : ∀ (i : ℕ) (x : List Bool),
      ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (subaddFilter (enumIncFn i) x n : ℝ)) atTop (𝓝 L) :=
    fun i x ↦ ⟨_, tendsto_atTop_ciSup
      (fun _ _ hn ↦ Rat.cast_le (K := ℝ).mpr (hh_mono i x hn))
      ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; exact_mod_cast (hh_bnds i x n).2⟩⟩
  obtain ⟨P, hP_tend⟩ : ∃ P : ℕ → List Bool → ℝ, ∀ (i : ℕ) (x : List Bool),
      Tendsto (fun n : ℕ ↦ (subaddFilter (enumIncFn i) x n : ℝ)) atTop (𝓝 (P i x)) :=
    ⟨fun i x ↦ Classical.choose (hh_cauchy i x), fun i x ↦ Classical.choose_spec (hh_cauchy i x)⟩
  have hP_pred : ∀ i : ℕ, IsPredictor (P i) := fun i ↦
    isPredictor_iff.mpr ⟨fun x ↦ ⟨
      ge_of_tendsto' (hP_tend i x) fun n ↦ by exact_mod_cast (hh_bnds i x n).1,
      le_of_tendsto' (hP_tend i x) fun n ↦ by exact_mod_cast (hh_bnds i x n).2⟩,
      fun x ↦ le_of_tendsto_of_tendsto' ((hP_tend i (x ++ [false])).add (hP_tend i (x ++ [true])))
        (hP_tend i x) fun n ↦ by exact_mod_cast subaddFilter_children_sum_le (enumIncFn i) x n⟩
  refine ⟨fun i xn ↦ subaddFilter (enumIncFn i) xn.1 xn.2, P, hh_comp,
    fun i x n ↦ subaddFilter_children_sum_le (enumIncFn i) x n,
    fun i ↦ ⟨underlies_iff.mpr ⟨hh_comp_i i, hh_bnds i, hh_mono i, hP_tend i⟩, hP_pred i⟩,
    fun p hp ↦ ?_⟩
  obtain ⟨hp_pred, hp_inc⟩ := isIncrementablePredictor_iff.mp hp
  obtain ⟨g, hg⟩ := isIncrementable_iff.mp hp_inc
  obtain ⟨i, hi_rec⟩ := enumIncFn_recovers hg
  have hi_under : Underlies (enumIncFn i) p :=
    underlies_iff.mpr ⟨(computable_enumIncFn.comp ((Computable.const (α := List Bool × ℕ) i).pair
      (Computable.id (α := List Bool × ℕ)))).of_eq fun _ ↦ rfl,
      enumIncFn_bounds i, enumIncFn_mono i, hi_rec⟩
  exact ⟨i, funext fun x ↦
    tendsto_nhds_unique (hP_tend i x) (subaddFilter_tendsto_of_underlies hi_under hp_pred x)⟩

/-! ### Theorem 8: Optimal Universal Predictor -/

private lemma summable_two_inv_pow_succ : Summable fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1) :=
  ((summable_geometric_of_lt_one (by positivity) (by norm_num) :
    Summable fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ i).mul_left (2 : ℝ)⁻¹).congr
    fun _ ↦ (pow_succ' _ _).symm

private lemma tsum_two_inv_pow_succ : ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) = 1 := by
  have h0 : ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i = 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  rw [show (∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1)) = (2 : ℝ)⁻¹ * ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i by
    simp only [pow_succ']; exact tsum_mul_left, h0]; norm_num

private lemma finset_sum_two_inv_pow_succ_le_one (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 : ℚ)⁻¹ ^ (i + 1) ≤ 1 :=
  Rat.cast_le (K := ℝ).mp <| by
    push_cast; rw [← tsum_two_inv_pow_succ]
    exact summable_two_inv_pow_succ.sum_le_tsum (Finset.range n) fun i _ ↦ by positivity

private lemma computable_weighted_enum_sum {h_enum : ℕ → List Bool × ℕ → ℚ}
    (hh_comp : Computable fun ixn : ℕ × (List Bool × ℕ) ↦ h_enum ixn.1 ixn.2) :
    Computable fun xn : List Bool × ℕ ↦
      ∑ i ∈ Finset.range xn.2, (2 : ℚ)⁻¹ ^ (i + 1) * h_enum i (xn.1, xn.2) := by
  have hterm : Computable₂ fun (xn : List Bool × ℕ) (i : ℕ) ↦
      (2 : ℚ)⁻¹ ^ (i + 1) * h_enum i (xn.1, xn.2) :=
    Computable₂.mk <|
      (Computable.comp Computability.computable_rat_mul
        ((Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
          (Computable.succ.comp Computable.snd)).pair
        (hh_comp.comp (Computable.snd.pair
          ((Computable.fst.comp Computable.fst).pair
            (Computable.snd.comp Computable.fst)))))).of_eq fun _ ↦ rfl
  exact computable_rat_range_sum Computable.snd hterm

private lemma tendsto_finset_sum_range (f : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hf : ∀ i, Tendsto (fun n ↦ f i n) atTop (𝓝 (L i))) (N : ℕ) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range N, f i n) atTop (𝓝 (∑ i ∈ Finset.range N, L i)) := by
  induction N with
  | zero => simp
  | succ N ih => simp only [Finset.sum_range_succ]; exact ih.add (hf N)

/-- **Theorem 8** (`main.tex:1103-1126`, Levin): There exists an optimal universal predictor `p`. -/
theorem exists_optimalUniversalPredictor :
    ∃ p : List Bool → ℝ, IsOptimalUniversalPredictor p := by
  obtain ⟨h_enum, P, hh_comp, _, hP_spec, hP_surj⟩ :=
    exists_subadditive_enum_incrementablePredictors
  let p : List Bool → ℝ := fun x ↦ ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) * P i x
  let h : List Bool × ℕ → ℚ := fun xn ↦
    ∑ i ∈ Finset.range xn.2, (2 : ℚ)⁻¹ ^ (i + 1) * h_enum i (xn.1, xn.2)
  have hP_bnds : ∀ (i : ℕ) (x : List Bool), 0 ≤ P i x ∧ P i x ≤ 1 :=
    fun i x ↦ (isPredictor_iff.mp (hP_spec i).2).1 x
  have hsum : ∀ x : List Bool, Summable fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1) * P i x := fun x ↦
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (by positivity) (hP_bnds i x).1)
      (fun i ↦ mul_le_of_le_one_right (by positivity) (hP_bnds i x).2)
      summable_two_inv_pow_succ
  have hp_pred : IsPredictor p := by
    refine isPredictor_iff.mpr ⟨fun x ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
    · exact tsum_nonneg fun i ↦ mul_nonneg (by positivity) (hP_bnds i x).1
    · rw [← tsum_two_inv_pow_succ]
      exact (hsum x).tsum_le_tsum
        (fun i ↦ mul_le_of_le_one_right (by positivity) (hP_bnds i x).2)
        summable_two_inv_pow_succ
    · rw [← (hsum (x ++ [false])).tsum_add (hsum (x ++ [true]))]
      refine ((hsum (x ++ [false])).add (hsum (x ++ [true]))).tsum_le_tsum (fun i ↦ ?_) (hsum x)
      have hsub := predictor_children_sum_le (hP_spec i).2 x
      have hw : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (i + 1) := by positivity
      nlinarith
  have hh_enum_bnds : ∀ (i : ℕ) (x : List Bool) (n : ℕ),
      0 ≤ h_enum i (x, n) ∧ h_enum i (x, n) ≤ 1 :=
    fun i x n ↦ (underlies_iff.mp (hP_spec i).1).2.1 x n
  have hh_enum_mono : ∀ (i : ℕ) (x : List Bool), Monotone fun n : ℕ ↦ h_enum i (x, n) :=
    fun i x ↦ (underlies_iff.mp (hP_spec i).1).2.2.1 x
  have hh_enum_tend : ∀ (i : ℕ) (x : List Bool),
      Tendsto (fun n : ℕ ↦ (h_enum i (x, n) : ℝ)) atTop (𝓝 (P i x)) :=
    fun i x ↦ (underlies_iff.mp (hP_spec i).1).2.2.2 x
  have hh_comp_u : Computable h := computable_weighted_enum_sum hh_comp
  have hh_bnds : ∀ (x : List Bool) (n : ℕ), 0 ≤ h (x, n) ∧ h (x, n) ≤ 1 := by
    intro x n
    refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hh_enum_bnds i x n).1, ?_⟩
    exact (Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (by positivity) (hh_enum_bnds i x n).2).trans
      (finset_sum_two_inv_pow_succ_le_one n)
  have hh_mono : ∀ x : List Bool, Monotone fun n : ℕ ↦ h (x, n) := by
    intro x n m hnm
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
      (fun i _ _ ↦ mul_nonneg (by positivity) (hh_enum_bnds i x m).1) |>.trans' ?_
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hh_enum_mono i x hnm) (by positivity)
  have hh_tend : ∀ x : List Bool, Tendsto (fun n : ℕ ↦ (h (x, n) : ℝ)) atTop (𝓝 (p x)) := by
    intro x
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have htail : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (i + 1) * P i x)
        atTop (𝓝 (p x)) :=
      (hsum x).hasSum.tendsto_sum_nat
    obtain ⟨N₁, hN₁⟩ :=
      (htail.eventually (lt_mem_nhds (sub_lt_self (p x) (half_pos hε)))).exists
    have hfin_tend : Tendsto (fun n : ℕ ↦
        ∑ i ∈ Finset.range N₁, (2 : ℝ)⁻¹ ^ (i + 1) * (h_enum i (x, n) : ℝ)) atTop
        (𝓝 (∑ i ∈ Finset.range N₁, (2 : ℝ)⁻¹ ^ (i + 1) * P i x)) :=
      tendsto_finset_sum_range _ _ (fun i ↦ tendsto_const_nhds.mul (hh_enum_tend i x)) N₁
    obtain ⟨N₂, hN₂⟩ :=
      (hfin_tend.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).exists
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
    have h_le_p : (h (x, n) : ℝ) ≤ p x := by
      simp only [h, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
        ((hsum x).sum_le_tsum (Finset.range n) fun i _ ↦ mul_nonneg (by positivity) (hP_bnds i x).1)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact ge_of_tendsto (hh_enum_tend i x)
        (eventually_atTop.mpr ⟨n, fun _ hnm ↦ by exact_mod_cast hh_enum_mono i x hnm⟩)
    have h_ge_N1 : ∑ i ∈ Finset.range N₁, (2 : ℝ)⁻¹ ^ (i + 1) * (h_enum i (x, n) : ℝ) ≤
        (h (x, n) : ℝ) := by
      simp only [h, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn1)
        fun i _ _ ↦ mul_nonneg (by positivity) (Rat.cast_nonneg (K := ℝ).mpr (hh_enum_bnds i x n).1)
    have hN₂_le_n : ∑ i ∈ Finset.range N₁, (2 : ℝ)⁻¹ ^ (i + 1) * (h_enum i (x, N₂) : ℝ) ≤
        ∑ i ∈ Finset.range N₁, (2 : ℝ)⁻¹ ^ (i + 1) * (h_enum i (x, n) : ℝ) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (by exact_mod_cast hh_enum_mono i x hn2) (by positivity)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h_le_p), neg_sub]
    linarith
  refine ⟨p, isOptimalUniversalPredictor_iff.mpr ⟨isIncrementablePredictor_iff.mpr
    ⟨hp_pred, isIncrementable_iff.mpr
      ⟨h, underlies_iff.mpr ⟨hh_comp_u, hh_bnds, hh_mono, hh_tend⟩⟩⟩,
    fun p' hp' ↦ ?_⟩⟩
  obtain ⟨i, rfl⟩ := hP_surj p' hp'
  refine ⟨(i + 1 : ℕ), fun x ↦ ?_⟩
  rw [wordRedundancyEReal_def, wordRedundancyEReal_def]
  by_cases h0 : P i x ≤ 0
  · simp [h0]
  · push Not at h0
    have hdom : (2 : ℝ)⁻¹ ^ (i + 1) * P i x ≤ p x :=
      (hsum x).le_tsum i fun j _ ↦ mul_nonneg (by positivity) (hP_bnds j x).1
    have hpx_pos : 0 < p x := lt_of_lt_of_le (mul_pos (by positivity) h0) hdom
    have hpx_not_le : ¬ p x ≤ 0 := not_le.mpr hpx_pos
    simp only [hpx_not_le, not_le.mpr h0, ↓reduceIte]
    norm_cast
    have hmul : P i x ≤ (2 : ℝ) ^ (i + 1) * p x := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hdom hpow_pos.le
      have hcancel : (2 : ℝ) ^ (i + 1) * ((2 : ℝ)⁻¹ ^ (i + 1) * P i x) = P i x := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      linarith
    have hlog : Real.logb 2 (P i x) ≤ Real.logb 2 ((2 : ℝ) ^ (i + 1) * p x) :=
      (Real.logb_le_logb (by norm_num) h0 (by positivity)).mpr hmul
    rw [Real.logb_mul (by positivity) hpx_pos.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    linarith

/-! ### Theorem 9: Computability Characterization via Optimal Universal Predictors -/

private lemma predictor_prefixWord_add_flipped_le {p : List Bool → ℝ} (hp : IsPredictor p)
    (z : ℕ → Bool) (N : ℕ) :
    p (Computability.prefixWord z N) +
      ∑ j ∈ Finset.range N, p (Computability.prefixWord z j ++ [!z j]) ≤ p [] := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Computability.prefixWord_succ]
    have hsplit : p (Computability.prefixWord z N ++ [z N]) +
        p (Computability.prefixWord z N ++ [!z N]) ≤ p (Computability.prefixWord z N) := by
      cases z N
      · simpa using predictor_children_sum_le hp (Computability.prefixWord z N)
      · simp only [Bool.not_true]
        linarith [predictor_children_sum_le hp (Computability.prefixWord z N)]
    linarith

private lemma exists_distinguishing_prefix_of_two_inv_pow_le {p : List Bool → ℝ}
    (hp : IsPredictor p) {z : ℕ → Bool} {c : ℕ}
    (hc : ∀ n : ℕ, (2 : ℝ)⁻¹ ^ c ≤ p (Computability.prefixWord z n)) :
    ∃ m : ℕ, ∀ (n : ℕ) (w : List Bool), m ≤ n →
      w.length = n → Computability.prefixWord z m <+: w →
      (2 : ℝ)⁻¹ ^ (c + 1) < p w → w = Computability.prefixWord z n := by
  let θ : ℝ := (2 : ℝ)⁻¹ ^ (c + 1)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : ∀ n : ℕ, θ < p (Computability.prefixWord z n) := fun n ↦
    (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self c)).trans_le
      (hc n)
  have hfin_bad : ∃ m : ℕ, ∀ j ≥ m, p (Computability.prefixWord z j ++ [!z j]) ≤ θ := by
    by_contra h
    push Not at h
    let idx : ℕ → ℕ := Nat.rec (Classical.choose (h 0)) fun _ prev ↦ Classical.choose (h (prev + 1))
    have hidx_gt : ∀ k : ℕ, θ < p (Computability.prefixWord z (idx k) ++ [!z (idx k)]) := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (h 0)).2
      | succ k => exact (Classical.choose_spec (h (idx k + 1))).2
    have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (h (idx k + 1))).1
    let K := 2 ^ (c + 1) + 1
    let N := idx K + 1
    have hsub : (Finset.range K).image idx ⊆ Finset.range N := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_range] at hk ⊢
      exact Nat.lt_succ_of_lt (hidx_strict hk)
    have hsum1 : ((Finset.range K).image idx).card * θ ≤
        ∑ j ∈ (Finset.range K).image idx, p (Computability.prefixWord z j ++ [!z j]) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      exact (hidx_gt k).le
    rw [Finset.card_image_of_injective _ hidx_strict.injective, Finset.card_range] at hsum1
    have hsum2 : ∑ j ∈ (Finset.range K).image idx, p (Computability.prefixWord z j ++ [!z j]) ≤
        ∑ j ∈ Finset.range N, p (Computability.prefixWord z j ++ [!z j]) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ predictor_nonneg hp _
    have hsum3 : ∑ j ∈ Finset.range N, p (Computability.prefixWord z j ++ [!z j]) ≤ 1 := by
      have htot := predictor_prefixWord_add_flipped_le hp z N
      have hpos := predictor_nonneg hp (Computability.prefixWord z N)
      have h1 := predictor_le_one hp []
      linarith
    have hcontr : (K : ℝ) * θ ≤ 1 := hsum1.trans (hsum2.trans hsum3)
    have hmul := mul_le_mul_of_nonneg_right hcontr (by positivity : (0 : ℝ) ≤ 2 ^ (c + 1))
    have hcancel : (K : ℝ) * θ * 2 ^ (c + 1) = (K : ℝ) := by
      simp only [θ]
      rw [mul_assoc, ← mul_pow]
      norm_num
    rw [hcancel, one_mul] at hmul
    have hnat : K ≤ 2 ^ (c + 1) := by exact_mod_cast hmul
    dsimp only [K] at hnat
    omega
  obtain ⟨m, hm⟩ := hfin_bad
  refine ⟨m, fun n w hmn hlen hpref hw ↦ ?_⟩
  by_contra hne
  have hex_diff : ∃ i : ℕ, ∃ hi : i < w.length, w[i] ≠ z i := by
    by_contra hall
    push Not at hall
    exact hne (Computability.prefixWord_eq_iff.mpr ⟨hlen, fun i hi ↦ (hall i hi).symm⟩).symm
  classical
  let j := Nat.find hex_diff
  have hj_spec : ∃ hj : j < w.length, w[j] ≠ z j := Nat.find_spec hex_diff
  obtain ⟨hj_lt, hj_ne⟩ := hj_spec
  have hj_min : ∀ r : ℕ, r < j → ∀ hr_lt : r < w.length, w[r]'hr_lt = z r := by
    intro r hr hr_lt
    by_contra hneq
    exact Nat.find_min hex_diff hr ⟨hr_lt, hneq⟩
  have hmj : m ≤ j := by
    by_contra hjm
    push Not at hjm
    obtain ⟨t, rfl⟩ := hpref
    have hr_len : j < (Computability.prefixWord z m).length := by
      simpa [Computability.length_prefixWord] using hjm
    have heq : (Computability.prefixWord z m ++ t)[j] = z j := by
      rw [List.getElem_append_left hr_len, Computability.getElem_prefixWord]
    exact hj_ne heq
  have htake : w.take (j + 1) = Computability.prefixWord z j ++ [!z j] := by
    refine List.ext_getElem (by simp [Nat.min_eq_left (Nat.succ_le_of_lt hj_lt)])
      fun r hr1 hr2 ↦ ?_
    rw [List.getElem_take]
    by_cases hrj : r < j
    · have hrw : r < w.length := lt_trans hrj hj_lt
      rw [hj_min r hrj hrw, List.getElem_append_left (by simp [hrj]),
        Computability.getElem_prefixWord]
    · have r_eq : r = j := by simp at hr1; omega
      subst r_eq
      rw [List.getElem_append_right (by simp)]
      simp only [Computability.length_prefixWord, Nat.sub_self, List.getElem_singleton]
      cases hzr : z j <;> cases hwr : w[j] <;> simp_all
  have hp_le : p w ≤ p (Computability.prefixWord z j ++ [!z j]) := by
    rw [← htake]
    exact predictor_mono_prefix hp (List.take_prefix (j + 1) w)
  exact not_lt.mpr (hm j hmj) (hw.trans_le hp_le)

private lemma computablePred_eq_of {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a = g a := by
  obtain ⟨inst, hprim⟩ := Primrec.eq (α := β)
  refine ComputablePred.computable_iff.mpr
    ⟨fun a ↦ @decide (f a = g a) (inst (f a, g a)), hprim.to_comp.comp (hf.pair hg), ?_⟩
  funext a
  exact propext (@decide_eq_true_iff (f a = g a) (inst (f a, g a))).symm

private lemma computablePred_and_of {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred fun a ↦ P a ∧ Q a := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hP
  obtain ⟨g, hg, hgeq⟩ := ComputablePred.computable_iff.mp hQ
  refine ComputablePred.computable_iff.mpr
    ⟨fun a ↦ f a && g a,
      (Primrec₂.to_comp Primrec.and).comp hf hg, ?_⟩
  funext a
  have hPa : P a ↔ f a = true := by
    have := congrArg (fun pred : α → Prop ↦ pred a) hfeq
    simpa using this
  have hQa : Q a ↔ g a = true := by
    have := congrArg (fun pred : α → Prop ↦ pred a) hgeq
    simpa using this
  simp [hPa, hQa, Bool.and_eq_true]

/-- **Theorem 9 (lower-bound form)** (`main.tex:1183-1188`): For any optimal universal predictor
`p`, an infinite binary sequence `z` is computable iff `p(z(n)) ≥ 2 ^ (-c)` for some `c : ℕ` and
all `n : ℕ`. -/
theorem computable_iff_exists_two_inv_pow_le_of_optimalUniversalPredictor
    {p : List Bool → ℝ} (hp : IsOptimalUniversalPredictor p) (z : ℕ → Bool) :
    Computable z ↔ ∃ c : ℕ, ∀ n : ℕ, (2 : ℝ)⁻¹ ^ c ≤ p (Computability.prefixWord z n) := by
  obtain ⟨hp_inc_pred, hp_opt⟩ := isOptimalUniversalPredictor_iff.mp hp
  obtain ⟨hp_pred, hp_inc⟩ := isIncrementablePredictor_iff.mp hp_inc_pred
  constructor
  · intro hz
    let p' : List Bool → ℝ := fun x ↦ if x <+: Computability.prefixWord z x.length then 1 else 0
    let g' : List Bool × ℕ → ℚ := fun xn ↦
      if xn.1 <+: Computability.prefixWord z xn.1.length then 1 else 0
    have hp'_pred : IsPredictor p' := by
      refine isPredictor_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · dsimp only [p']; split_ifs <;> norm_num
      · dsimp only [p']
        have hnot_both : ¬ ((x ++ [false]) <+: Computability.prefixWord z (x ++ [false]).length ∧
            (x ++ [true]) <+: Computability.prefixWord z (x ++ [true]).length) := by
          rintro ⟨⟨t0, ht0⟩, ⟨t1, ht1⟩⟩
          simp only [List.length_append, List.length_singleton] at ht0 ht1
          have h0 : (Computability.prefixWord z (x.length + 1))[x.length]'(by simp) = false := by
            simp [← ht0]
          have h1 : (Computability.prefixWord z (x.length + 1))[x.length]'(by simp) = true := by
            simp [← ht1]
          rw [h0] at h1
          exact Bool.false_ne_true h1
        have hpar : ∀ b : Bool,
            (x ++ [b]) <+: Computability.prefixWord z (x ++ [b]).length →
            x <+: Computability.prefixWord z x.length := by
          intro b ⟨t, ht⟩
          simp only [List.length_append, List.length_singleton] at ht
          have htake := congrArg (List.take x.length) ht
          rw [Computability.take_prefixWord z (Nat.le_succ x.length),
            List.append_assoc, List.take_left] at htake
          exact ⟨[], by simpa [eq_comm] using htake⟩
        by_cases h0 : (x ++ [false]) <+: Computability.prefixWord z (x ++ [false]).length
        · have h1 : ¬(x ++ [true]) <+: Computability.prefixWord z (x ++ [true]).length :=
            fun h1 ↦ hnot_both ⟨h0, h1⟩
          simp only [h0, h1, hpar false h0, ↓reduceIte, add_zero, le_refl]
        · by_cases h1 : (x ++ [true]) <+: Computability.prefixWord z (x ++ [true]).length
          · simp only [h0, h1, hpar true h1, ↓reduceIte, zero_add, le_refl]
          · simp only [h0, h1, ↓reduceIte, add_zero]
            split_ifs <;> norm_num
    have hg'_comp : Computable g' := by
      have hpz : Computable (Computability.prefixWord z) := Computability.computable_prefixWord hz
      have hpred : ComputablePred fun xn : List Bool × ℕ ↦
          xn.1.take xn.1.length = Computability.prefixWord z xn.1.length :=
        computablePred_eq_of
          (Primrec₂.to_comp Primrec.list_take |>.comp
            (Primrec.list_length.to_comp.comp Computable.fst) Computable.fst)
          (hpz.comp (Primrec.list_length.to_comp.comp Computable.fst))
      obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hpred
      refine (Computable.cond hf (Computable.const 1) (Computable.const 0)).of_eq fun xn ↦ ?_
      have hiff : f xn = true ↔ xn.1 <+: Computability.prefixWord z xn.1.length := by
        have h1 : f xn = true ↔ xn.1.take xn.1.length = Computability.prefixWord z xn.1.length := by
          have := congrArg (fun pred : List Bool × ℕ → Prop ↦ pred xn) hfeq
          exact (by simpa using this : _ ↔ f xn = true).symm
        simp only [List.take_length] at h1
        have htake_pw : List.take xn.1.length (Computability.prefixWord z xn.1.length) =
            Computability.prefixWord z xn.1.length :=
          List.take_of_length_le (le_of_eq (Computability.length_prefixWord z xn.1.length))
        rw [h1, List.prefix_iff_eq_take, htake_pw]
      dsimp only [g']
      by_cases h : xn.1 <+: Computability.prefixWord z xn.1.length
      · simp [hiff.mpr h, h]
      · simp [Bool.eq_false_iff.mpr fun ht ↦ h (hiff.mp ht), h]
    have hp'_inc : IsIncrementable p' :=
      isIncrementable_iff.mpr ⟨g', underlies_iff.mpr ⟨hg'_comp,
        fun x n ↦ by dsimp only [g']; split_ifs <;> norm_num,
        fun x n m _ ↦ le_rfl,
        fun x ↦ tendsto_const_nhds.congr fun _ ↦ by dsimp only [g', p']; split_ifs <;> simp⟩⟩
    obtain ⟨c₀, hc₀⟩ := hp_opt p' (isIncrementablePredictor_iff.mpr ⟨hp'_pred, hp'_inc⟩)
    obtain ⟨c, hc⟩ := exists_nat_ge c₀
    refine ⟨c, fun n ↦ ?_⟩
    have hspec := hc₀ (Computability.prefixWord z n)
    have hp'_one : p' (Computability.prefixWord z n) = 1 := by
      simp [p', Computability.length_prefixWord]
    rw [wordRedundancyEReal_def, wordRedundancyEReal_def] at hspec
    simp only [hp'_one, not_le.mpr (zero_lt_one : (0 : ℝ) < 1), ↓reduceIte,
      Computability.length_prefixWord, Real.logb_one] at hspec
    by_cases hp0 : p (Computability.prefixWord z n) ≤ 0
    · simp [hp0] at hspec
    · push Not at hp0
      simp only [not_le.mpr hp0, ↓reduceIte] at hspec
      norm_cast at hspec
      push_cast at hspec
      have hlog : -(c : ℝ) ≤ Real.logb 2 (p (Computability.prefixWord z n)) := by linarith
      have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hp0, Real.rpow_neg (by norm_num),
        Real.rpow_natCast, ← inv_pow] at hrpow
  · rintro ⟨c, hc⟩
    obtain ⟨g, hg⟩ := isIncrementable_iff.mp hp_inc
    obtain ⟨hg_comp, _, _, hg_tend⟩ := underlies_iff.mp hg
    obtain ⟨m, hm⟩ := exists_distinguishing_prefix_of_two_inv_pow_le hp_pred hc
    let w₀ : List Bool := Computability.prefixWord z m
    let θ_q : ℚ := (2 : ℚ)⁻¹ ^ (c + 1)
    let Q : ℕ → ℕ → Prop := fun n u ↦
      (decodeWordNat u).1.length = max (n + 1) m ∧
        w₀ <+: (decodeWordNat u).1 ∧ θ_q < g (decodeWordNat u)
    have hex : ∀ n : ℕ, ∃ u : ℕ, Q n u := by
      intro n
      let N := max (n + 1) m
      have hθ_lt : (θ_q : ℝ) < p (Computability.prefixWord z N) := by
        have hlt : (2 : ℝ)⁻¹ ^ (c + 1) < (2 : ℝ)⁻¹ ^ c :=
          pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self c)
        have hcast : (θ_q : ℝ) = (2 : ℝ)⁻¹ ^ (c + 1) := by simp [θ_q]
        rw [hcast]
        exact hlt.trans_le (hc N)
      obtain ⟨t, ht⟩ :=
        ((hg_tend (Computability.prefixWord z N)).eventually (lt_mem_nhds hθ_lt)).exists
      refine ⟨encodeWordNat (Computability.prefixWord z N, t), ?_⟩
      simp only [Q, decodeWordNat_encodeWordNat, Computability.length_prefixWord]
      exact ⟨rfl, Computability.prefixWord_isPrefix_iff.mpr (le_max_right (n + 1) m),
        Rat.cast_lt (K := ℝ).mp ht⟩
    have hQ_comp : ComputablePred fun nu : ℕ × ℕ ↦ Q nu.1 nu.2 := by
      have hdec : Computable fun nu : ℕ × ℕ ↦ decodeWordNat nu.2 :=
        computable_decodeWordNat.comp Computable.snd
      have hp1 : ComputablePred fun nu : ℕ × ℕ ↦
          (decodeWordNat nu.2).1.length = max (nu.1 + 1) m :=
        computablePred_eq_of
          (Primrec.list_length.to_comp.comp (Computable.fst.comp hdec))
          (Primrec₂.to_comp Primrec.nat_max |>.comp
            (Computable.succ.comp Computable.fst) (Computable.const m))
      have hp2_take : ComputablePred fun nu : ℕ × ℕ ↦
          (decodeWordNat nu.2).1.take w₀.length = w₀ :=
        computablePred_eq_of
          (Primrec₂.to_comp Primrec.list_take |>.comp (Computable.const w₀.length)
            (Computable.fst.comp hdec))
          (Computable.const w₀)
      have hp2 : ComputablePred fun nu : ℕ × ℕ ↦ w₀ <+: (decodeWordNat nu.2).1 :=
        hp2_take.of_eq fun nu ↦ by
          rw [List.prefix_iff_eq_take]
          exact eq_comm
      have hp3 : ComputablePred fun nu : ℕ × ℕ ↦ θ_q < g (decodeWordNat nu.2) := by
        obtain ⟨f, hf, hfeq⟩ :=
          ComputablePred.computable_iff.mp Computability.computablePred_rat_lt
        refine ComputablePred.computable_iff.mpr
          ⟨fun nu ↦ f (θ_q, g (decodeWordNat nu.2)),
            hf.comp ((Computable.const θ_q).pair (hg_comp.comp hdec)), ?_⟩
        funext nu
        exact congrArg (fun pred : ℚ × ℚ → Prop ↦ pred (θ_q, g (decodeWordNat nu.2))) hfeq
      exact computablePred_and_of hp1 (computablePred_and_of hp2 hp3)
    let findIdx : ℕ → ℕ := fun n ↦ Nat.find (hex n)
    have hfind_comp : Computable findIdx := Computable.find hQ_comp hex
    refine (computable_list_getD_bool.comp
      ((Computable.fst.comp (computable_decodeWordNat.comp hfind_comp)).pair
        Computable.id)).of_eq fun n ↦ ?_
    obtain ⟨hlen, hpref, hg_gt⟩ := Nat.find_spec (hex n)
    have hp_gt : (2 : ℝ)⁻¹ ^ (c + 1) < p (decodeWordNat (findIdx n)).1 := by
      have hg_le_p : (g (decodeWordNat (findIdx n)) : ℝ) ≤ p (decodeWordNat (findIdx n)).1 :=
        ge_of_tendsto (hg_tend _)
          (eventually_atTop.mpr ⟨(decodeWordNat (findIdx n)).2,
            fun _ htm ↦ by exact_mod_cast (underlies_iff.mp hg).2.2.1 _ htm⟩)
      have hcast : (θ_q : ℝ) = (2 : ℝ)⁻¹ ^ (c + 1) := by simp [θ_q]
      rw [← hcast]
      exact (Rat.cast_lt (K := ℝ).mpr hg_gt).trans_le hg_le_p
    have hw_eq : (decodeWordNat (findIdx n)).1 = Computability.prefixWord z (max (n + 1) m) :=
      hm (max (n + 1) m) (decodeWordNat (findIdx n)).1 (le_max_right (n + 1) m) hlen hpref hp_gt
    dsimp only
    rw [hw_eq]
    exact Computability.getD_prefixWord z
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left (n + 1) m)) false

/-- **Theorem 9** (`main.tex:1154-1181`, de Leeuw et al., Levin): If `p` is an optimal universal
predictor, then `z : ℕ → Bool` is computable iff `lim_{n → ∞} p(z(n)) > 0`. -/
theorem computable_iff_tendsto_pos_of_optimalUniversalPredictor
    {p : List Bool → ℝ} (hp : IsOptimalUniversalPredictor p) (z : ℕ → Bool) :
    Computable z ↔ ∃ L : ℝ, 0 < L ∧
      Tendsto (fun n : ℕ ↦ p (Computability.prefixWord z n)) atTop (𝓝 L) := by
  have hp_pred : IsPredictor p :=
    (isIncrementablePredictor_iff.mp (isOptimalUniversalPredictor_iff.mp hp).1).1
  have hanti : Antitone fun n : ℕ ↦ p (Computability.prefixWord z n) := fun _ _ hmn ↦
    predictor_mono_prefix hp_pred (Computability.prefixWord_isPrefix_iff.mpr hmn)
  rw [computable_iff_exists_two_inv_pow_le_of_optimalUniversalPredictor hp z]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨⨅ n : ℕ, p (Computability.prefixWord z n),
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ c) (le_ciInf fun n ↦ hc n),
      tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact predictor_nonneg hp_pred _⟩⟩,
    fun ⟨L, hL_pos, ht⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one hL_pos (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact ⟨c, fun n ↦ hc.le.trans (hanti.le_of_tendsto ht n)⟩

end Papers.arxiv_2401_13066
