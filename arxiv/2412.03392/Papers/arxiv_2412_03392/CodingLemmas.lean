module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Zimand, "On one-way functions and
   the average time complexity of almost-optimal compression", arXiv:2412.03392,
   https://arxiv.org/abs/2412.03392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03392.Defs
import CslibFrontier.Computability.Kolmogorov.LevinCoding
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Coding Upper and Lower Bounds for Prefix-Free Kolmogorov Complexity

Formalizes Lemma 1 (`l:coding-upperbound`, `main.tex:104-112`) and Lemma 2
(`l:coding-lowerbound`, `main.tex:113-126`) of Marius Zimand, *On one-way functions and the
average time complexity of almost-optimal compression* (`arXiv:2412.03392`), together with the
combined high-probability approximation bound (`main.tex:201-204`).

## Main results

* `Papers.arxiv_2412_03392.coding_upper_bound`: Lemma 1 (`l:coding-upperbound`), showing that
  for any samplable ensemble `D`, there is a constant `C` such that every `x` in the support of
  `D_|x|` satisfies `K(x) ≤ log₂(1 / D(x)) + 3 log₂(|x|) + C`.
* `Papers.arxiv_2412_03392.coding_lower_bound`: Lemma 2 (`l:coding-lowerbound`), showing that
  for every distribution `D` on binary strings and every `Δ ≥ 0`,
  `Prob_{x ← D}[K(x) ≥ log₂(1 / D(x)) - Δ] ≥ 1 - 2^(-Δ)`.
* `Papers.arxiv_2412_03392.coding_two_sided_bound`: combined high-probability bound
  (`main.tex:201-204`) for samplable ensembles.
-/

public section

namespace Papers.arxiv_2412_03392

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
open scoped ENNReal

/-- Recursive enumeration of all binary strings of length `m` (without duplicates). -/
private def allBitStrings : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 =>
    (allBitStrings m).map (fun s => false :: s) ++ (allBitStrings m).map (fun s => true :: s)

private theorem length_allBitStrings (m : ℕ) : (allBitStrings m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [allBitStrings, ih, pow_succ, mul_two]

private theorem mem_allBitStrings_iff {m : ℕ} {s : List Bool} :
    s ∈ allBitStrings m ↔ s.length = m := by
  induction m generalizing s with
  | zero =>
    simp [allBitStrings]
  | succ m ih =>
    cases s with
    | nil =>
      simp [allBitStrings]
    | cons b t =>
      cases b <;> simp [allBitStrings, ih]

private theorem nodup_allBitStrings (m : ℕ) : (allBitStrings m).Nodup := by
  induction m with
  | zero => simp [allBitStrings]
  | succ m ih =>
    rw [allBitStrings, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    cases hab

private theorem primrec_allBitStrings : Primrec allBitStrings := by
  have hstep : Primrec₂ fun (_ : ℕ) (acc : List (List Bool)) =>
      acc.map (fun s => false :: s) ++ acc.map (fun s => true :: s) := by
    have hfalse : Primrec fun p : (ℕ × List (List Bool)) × List Bool => false :: p.2 :=
      Primrec.list_cons.comp (Primrec.const false) Primrec.snd
    have htrue : Primrec fun p : (ℕ × List (List Bool)) × List Bool => true :: p.2 :=
      Primrec.list_cons.comp (Primrec.const true) Primrec.snd
    exact Primrec.list_append.comp
      (Primrec.list_map Primrec.snd hfalse)
      (Primrec.list_map Primrec.snd htrue)
  exact (Primrec.nat_rec₁ [[]] hstep).of_eq fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [allBitStrings, ← ih]

private theorem uniformList_map_toReal_eq_count {m : ℕ} (f : List Bool → List Bool)
    (x : List Bool) :
    (((BitString.uniformList m).map f) x).toReal =
      (((allBitStrings m).filter fun r => decide (f r = x)).length : ℝ) / (2 : ℝ) ^ m := by
  classical
  rw [BitString.uniformList_map_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  congr 1
  have hbij : (Finset.univ.filter fun r : Fin m → Bool => f (List.ofFn r) = x).card =
      ((allBitStrings m).toFinset.filter fun r => f r = x).card := by
    refine Finset.card_bij (fun r _ => List.ofFn r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp [List.mem_toFinset, mem_allBitStrings_iff, hr]
    · intro r₁ _ r₂ _ h
      exact List.ofFn_injective h
    · intro s hs
      simp only [Finset.mem_filter, List.mem_toFinset, mem_allBitStrings_iff] at hs
      refine ⟨fun i => s[i.1]'(by omega), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hof : List.ofFn (fun i : Fin m => s[i.1]'(by omega)) = s := by
          apply List.ext_getElem (by simp [hs.1])
          intro i hi₁ hi₂
          simp
        rw [hof, hs.2]
      · apply List.ext_getElem (by simp [hs.1])
        intro i hi₁ hi₂
        simp
  have hcard : ((allBitStrings m).toFinset.filter fun r => f r = x).card =
      ((allBitStrings m).filter fun r => decide (f r = x)).length := by
    rw [← List.toFinset_card_of_nodup ((nodup_allBitStrings m).filter _)]
    congr 1
    ext r
    simp
  exact_mod_cast hbij.trans hcard

/-- Elementary telescoping partial-sum bound `∑ n < N, 1 / (2 * (n + 1)^2) ≤ 1`. -/
private theorem sum_range_inv_two_mul_sq_le_one (N : ℕ) :
    (∑ n ∈ Finset.range N, (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 := by
  cases N with
  | zero => norm_num
  | succ M =>
    have htele : (∑ k ∈ Finset.range M,
        ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ))) =
        1 - 1 / ((M + 1 : ℕ) : ℝ) := by
      induction M with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    have hbound : ∑ n ∈ Finset.range (M + 1), (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
      rw [Finset.sum_range_succ']
      have h0 : (1 : ℝ) / (((0 + 1 : ℕ) : ℝ) ^ 2) = 1 := by norm_num
      have hsum_le : (∑ k ∈ Finset.range M, (1 : ℝ) / (((k + 1 + 1 : ℕ) : ℝ) ^ 2)) ≤
          ∑ k ∈ Finset.range M,
            ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
        rw [div_sub_div _ _ hk1.ne' hk2.ne']
        have hsub : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [one_mul, mul_one, hsub]
        gcongr
        push_cast
        linarith
      have hpos : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
      rw [h0]
      linarith [htele, hsum_le, hpos]
    have hmul : (∑ n ∈ Finset.range (M + 1), (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) =
        (1 / 2 : ℝ) * ∑ n ∈ Finset.range (M + 1), (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hmul]
    linarith

/-- Helper: a distribution supported on length-`n` strings has real mass sum `1` over
`{x // x.length = n}`. -/
private theorem sum_length_eq_toReal {D : PMF (List Bool)} {n : ℕ}
    (hD : ∀ x ∈ D.support, x.length = n) :
    (∑ x ∈ (allBitStrings n).toFinset, (D x).toReal) = 1 := by
  have htsum : (∑' x : List Bool, D x) = 1 := D.tsum_coe
  have hfin : (∑' x : List Bool, D x) = ∑ x ∈ (allBitStrings n).toFinset, D x := by
    refine tsum_eq_sum fun x hx => ?_
    by_contra hne
    have hlen : x.length = n := hD x ((D.mem_support_iff x).mpr hne)
    exact hx (List.mem_toFinset.mpr (mem_allBitStrings_iff.mpr hlen))
  rw [hfin] at htsum
  have hreal := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top D x), ENNReal.toReal_one] at hreal
  exact hreal

/-- **Lemma 1** (`l:coding-upperbound`, `main.tex:104-112`): if `D = (D_n)` is a samplable ensemble
of distributions on `{0, 1}^n`, then there exists a constant `C : ℕ` such that for every `x` in the
support of `D_|x|`,
`K(x) ≤ log₂ (1 / D(x)) + 3 * log₂ (|x|) + C`. -/
theorem coding_upper_bound {D : ℕ → PMF (List Bool)} (hD : IsSamplable D) :
    ∃ C : ℕ, ∀ x : List Bool, x ∈ (D x.length).support →
      (K x : ℝ) ≤ Real.logb 2 (1 / (D x.length x).toReal) + 3 * Real.logb 2 x.length + C := by
  obtain ⟨hens, coinLen, eval, hcoin, heval, hlaw⟩ := hD
  let w : ℕ → ℝ := fun n => (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)
  let μ : List Bool → ℝ := fun x => (D x.length x).toReal * w x.length
  have hnonneg : ∀ x, 0 ≤ μ x := fun x => mul_nonneg ENNReal.toReal_nonneg (by positivity)
  have hsum_finset : ∀ s : Finset (List Bool), (∑ x ∈ s, μ x) ≤ 1 := by
    intro s
    let N := s.sup List.length + 1
    let B : Finset (List Bool) := (Finset.range N).biUnion fun n => (allBitStrings n).toFinset
    have hsB : s ⊆ B := by
      intro x hx
      refine Finset.mem_biUnion.mpr ⟨x.length, Finset.mem_range.mpr ?_,
        List.mem_toFinset.mpr (mem_allBitStrings_iff.mpr rfl)⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hx)
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) fun n =>
        (allBitStrings n).toFinset := by
      intro n₁ _ n₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := mem_allBitStrings_iff.mp (List.mem_toFinset.mp hx₁)
      have h2 := mem_allBitStrings_iff.mp (List.mem_toFinset.mp hx₂)
      exact hne (h1.symm.trans h2)
    calc ∑ x ∈ s, μ x
        ≤ ∑ x ∈ B, μ x := Finset.sum_le_sum_of_subset_of_nonneg hsB fun x _ _ => hnonneg x
      _ = ∑ n ∈ Finset.range N, ∑ x ∈ (allBitStrings n).toFinset, μ x :=
          Finset.sum_biUnion hdisj
      _ = ∑ n ∈ Finset.range N, w n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hterm : ∀ x ∈ (allBitStrings n).toFinset, μ x = (D n x).toReal * w n := by
            intro x hx
            simp [μ, mem_allBitStrings_iff.mp (List.mem_toFinset.mp hx)]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_length_eq_toReal (hens n),
            one_mul]
      _ ≤ 1 := sum_range_inv_two_mul_sq_le_one N
  have hsummable : Summable μ := summable_of_sum_le (fun _ => hnonneg _) hsum_finset
  have hle_one : (∑' x : List Bool, μ x) ≤ 1 :=
    le_of_tendsto hsummable.hasSum (Filter.Eventually.of_forall hsum_finset)
  have hlsc : IsLowerSemicomputable μ := by
    -- Realize `eval` by a `Nat.Partrec.Code` so we can approximate `count` monotonically from below
    -- using `Code.evaln t` (primitive recursive in `t`), avoiding any `rfind`!
    obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp heval
    let countAt : List Bool → ℕ → ℕ := fun x t =>
      ((allBitStrings (coinLen x.length)).filter fun r =>
        decide (Nat.Partrec.Code.evaln t code (Encodable.encode (x.length, r)) =
          some (Encodable.encode x))).length
    let den : List Bool → ℕ → ℕ := fun x _ =>
      2 ^ coinLen x.length * (2 * (x.length + 1) ^ 2)
    have hcountAt_comp : Computable₂ countAt := by
      have hevaln_eq : Primrec fun q : ((ℕ × List Bool) × ℕ) × List Bool =>
          decide (Nat.Partrec.Code.evaln q.1.2 code (Encodable.encode (q.1.1.1, q.2)) =
            some (Encodable.encode q.1.1.2)) := by
        have hstep : Primrec fun q : ((ℕ × List Bool) × ℕ) × List Bool =>
            Nat.Partrec.Code.evaln q.1.2 code (Encodable.encode (q.1.1.1, q.2)) :=
          Nat.Partrec.Code.primrec_evaln.comp
            (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.const code))
              (Primrec.encode.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
                Primrec.snd)))
        have hrhs : Primrec fun q : ((ℕ × List Bool) × ℕ) × List Bool =>
            some (Encodable.encode q.1.1.2) :=
          Primrec.option_some.comp (Primrec.encode.comp
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        exact (Primrec.eq.comp hstep hrhs).decide
      have hcount_list : Primrec fun p : ((ℕ × List Bool) × ℕ) × List (List Bool) =>
          (p.2.filter fun r =>
            decide (Nat.Partrec.Code.evaln p.1.2 code (Encodable.encode (p.1.1.1, r)) =
              some (Encodable.encode p.1.1.2))).length := by
        have hmap : Primrec fun p : ((ℕ × List Bool) × ℕ) × List (List Bool) =>
            p.2.map fun r =>
              bif decide (Nat.Partrec.Code.evaln p.1.2 code (Encodable.encode (p.1.1.1, r)) =
                  some (Encodable.encode p.1.1.2)) then 1 else 0 :=
          Primrec.list_map Primrec.snd
            (Primrec.cond (hevaln_eq.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
              (Primrec.const 1) (Primrec.const 0))
        have hsum : Primrec fun l : List ℕ => l.sum := by
          have hstep_sum : Primrec₂ fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 + p.2 :=
            Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
          refine (Primrec.list_foldl Primrec.id (Primrec.const 0) hstep_sum).of_eq ?_
          intro l
          have hfold : ∀ (a : ℕ) (xs : List ℕ), xs.foldl (· + ·) a = a + xs.sum := by
            intro a xs
            induction xs generalizing a with
            | nil => simp
            | cons y ys ih => simp [ih, add_assoc]
          simpa using hfold 0 l
        have hsum_bif : ∀ (f : List Bool → Bool) (L : List (List Bool)),
            (L.map fun r => bif f r then 1 else 0).sum = (L.filter f).length := by
          intro f L
          induction L with
          | nil => simp
          | cons r rs ih =>
            cases hfr : f r
            · simp only [List.map_cons, List.sum_cons, List.filter_cons, hfr, Bool.cond_false,
                Bool.false_eq_true, ↓reduceIte, zero_add, ih]
            · simp only [List.map_cons, List.sum_cons, List.filter_cons, hfr, Bool.cond_true,
                ↓reduceIte, List.length_cons, ih]
              omega
        exact (hsum.comp hmap).of_eq fun ⟨⟨⟨n, x⟩, t⟩, L⟩ => hsum_bif _ L
      have harg : Computable fun p : List Bool × ℕ =>
          (((p.1.length, p.1), p.2), allBitStrings (coinLen p.1.length)) :=
        Computable.pair
          (Computable.pair
            (Computable.pair (Primrec.list_length.to_comp.comp Computable.fst) Computable.fst)
            Computable.snd)
          (primrec_allBitStrings.to_comp.comp
            (hcoin.comp (Primrec.list_length.to_comp.comp Computable.fst)))
      exact hcount_list.to_comp.comp harg
    have hpow2 : Primrec fun k : ℕ => 2 ^ k := by
      have : Primrec (Nat.rec 1 (fun (_ : ℕ) (acc : ℕ) => 2 * acc)) :=
        Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      exact this.of_eq fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ, mul_comm, ← ih]
    have hden_comp : Computable₂ den := by
      have hsq : Primrec fun n : ℕ => 2 * (n + 1) ^ 2 := by
        have h1 : Primrec fun n : ℕ => n + 1 := Primrec.nat_add.comp Primrec.id (Primrec.const 1)
        exact (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp h1 h1)).of_eq fun n =>
          by ring
      exact Primrec.nat_mul.to_comp.comp
        (hpow2.to_comp.comp (hcoin.comp (Primrec.list_length.to_comp.comp Computable.fst)))
        (hsq.to_comp.comp (Primrec.list_length.to_comp.comp Computable.fst))
    have hcode_eval : ∀ n r,
        Nat.Partrec.Code.eval code (Encodable.encode (n, r)) =
          Part.some (Encodable.encode (eval n r)) := by
      intro n r
      have h1 := congrFun hcode (Encodable.encode (n, r))
      simpa [Encodable.encodek] using h1
    have hevaln_iff : ∀ n r t y,
        Nat.Partrec.Code.evaln t code (Encodable.encode (n, r)) = some y →
          y = Encodable.encode (eval n r) := by
      intro n r t y hy
      have hmem : y ∈ Nat.Partrec.Code.eval code (Encodable.encode (n, r)) :=
        Nat.Partrec.Code.evaln_sound hy
      rw [hcode_eval] at hmem
      exact Part.mem_some_iff.mp hmem
    have hevaln_mono : ∀ (n : ℕ) (r : List Bool) {t₁ t₂ y : ℕ}, t₁ ≤ t₂ →
        Nat.Partrec.Code.evaln t₁ code (Encodable.encode (n, r)) = some y →
          Nat.Partrec.Code.evaln t₂ code (Encodable.encode (n, r)) = some y :=
      fun _ _ _ _ _ hle hy => Nat.Partrec.Code.evaln_mono hle hy
    have hcount_mono : ∀ x, Monotone fun t => (countAt x t : ℝ) / (den x t : ℝ) := by
      intro x t₁ t₂ hle
      dsimp only [countAt, den]
      gcongr
      have hfilter_sub : ∀ (p q : List Bool → Bool),
          (∀ r, p r = true → q r = true) →
          ∀ L : List (List Bool), (L.filter p).Sublist (L.filter q) := by
        intro p q hpq L
        induction L with
        | nil => simp
        | cons r rs ih =>
          cases hp : p r
          · cases hq : q r
            · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, ih]
            · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte]
              exact ih.cons _
          · have hq := hpq r hp
            simp only [List.filter_cons, hp, hq, ↓reduceIte]
            exact ih.cons_cons _
      exact_mod_cast (hfilter_sub _ _ (fun r hr => by
        rw [decide_eq_true_eq] at hr ⊢
        exact hevaln_mono x.length r hle hr) _).length_le
    have htend : ∀ x, Filter.Tendsto (fun t => (countAt x t : ℝ) / (den x t : ℝ))
        Filter.atTop (nhds (μ x)) := by
      intro x
      have hex : ∀ r ∈ allBitStrings (coinLen x.length),
          ∃ t, Nat.Partrec.Code.evaln t code (Encodable.encode (x.length, r)) =
            some (Encodable.encode (eval x.length r)) := by
        intro r _
        have hmem : Encodable.encode (eval x.length r) ∈
            Nat.Partrec.Code.eval code (Encodable.encode (x.length, r)) := by
          rw [hcode_eval]
          exact Part.mem_some _
        exact Nat.Partrec.Code.evaln_complete.mp hmem
      have hfin_max : ∃ T : ℕ, ∀ r ∈ allBitStrings (coinLen x.length),
          Nat.Partrec.Code.evaln T code (Encodable.encode (x.length, r)) =
            some (Encodable.encode (eval x.length r)) := by
        have hgen : ∀ L : List (List Bool),
            (∀ r ∈ L, ∃ t, Nat.Partrec.Code.evaln t code (Encodable.encode (x.length, r)) =
              some (Encodable.encode (eval x.length r))) →
            ∃ T : ℕ, ∀ r ∈ L, Nat.Partrec.Code.evaln T code (Encodable.encode (x.length, r)) =
              some (Encodable.encode (eval x.length r)) := by
          intro L hL
          induction L with
          | nil => exact ⟨0, by simp⟩
          | cons r rs ih =>
            obtain ⟨t₁, ht₁⟩ := hL r (List.mem_cons_self ..)
            obtain ⟨T₂, hT₂⟩ := ih fun s hs => hL s (List.mem_cons_of_mem r hs)
            refine ⟨max t₁ T₂, fun s hs => ?_⟩
            rcases List.mem_cons.mp hs with rfl | hs
            · exact hevaln_mono x.length s (le_max_left _ _) ht₁
            · exact hevaln_mono x.length s (le_max_right _ _) (hT₂ s hs)
        exact hgen _ hex
      obtain ⟨T, hT⟩ := hfin_max
      refine tendsto_atTop_of_eventually_const (i₀ := T) fun t ht => ?_
      have hfilt_eq : (allBitStrings (coinLen x.length)).filter
          (fun r => decide (Nat.Partrec.Code.evaln t code (Encodable.encode (x.length, r)) =
            some (Encodable.encode x))) =
          (allBitStrings (coinLen x.length)).filter fun r => decide (eval x.length r = x) := by
        refine List.filter_congr fun r hr => ?_
        have htr := hevaln_mono x.length r ht (hT r hr)
        rw [htr]
        simp [Encodable.encode_inj]
      dsimp only [countAt, den, μ, w]
      rw [hfilt_eq, hlaw x.length, uniformList_map_toReal_eq_count]
      push_cast
      field_simp
    exact isLowerSemicomputable_of_computable_monotone_tendsto
      hcountAt_comp hden_comp (fun x _ => by dsimp only [den]; positivity) hcount_mono htend
  obtain ⟨c₀, hc₀⟩ := exists_complexity_universalPrefixBits_le_neg_logb_of_isLowerSemicomputable
    hnonneg hsummable hle_one hlsc
  let cSmall := max (K []) (max (K [false]) (K [true]))
  refine ⟨c₀ + 3 + cSmall, fun x hx => ?_⟩
  have hDpos : 0 < (D x.length x).toReal :=
    ENNReal.toReal_pos (((D x.length).mem_support_iff x).mp hx) (PMF.apply_ne_top _ _)
  have hDle1 : (D x.length x).toReal ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one _ _
  have hlogD_nonneg : 0 ≤ Real.logb 2 (1 / (D x.length x).toReal) := by
    apply Real.logb_nonneg one_lt_two
    rwa [one_le_div hDpos]
  by_cases hlen : x.length ≤ 1
  · have hKx : K x ≤ cSmall := by
      rcases x with _ | ⟨b, _ | _⟩
      · exact le_max_left _ _
      · cases b
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      · simp at hlen
    have hlogx : Real.logb 2 (x.length : ℝ) = 0 := by
      interval_cases h : x.length <;> simp
    rw [hlogx]
    have hKxR : (K x : ℝ) ≤ cSmall := by exact_mod_cast hKx
    push_cast
    linarith
  · push Not at hlen
    have hμpos : 0 < μ x := mul_pos hDpos (by positivity)
    have hbound := hc₀ x hμpos
    have hneg_log : -Real.logb 2 (μ x) =
        Real.logb 2 (1 / (D x.length x).toReal) + 1 + 2 * Real.logb 2 ((x.length + 1 : ℕ) : ℝ) := by
      have hwpos : 0 < w x.length := by positivity
      have hx1pos : (0 : ℝ) < ((x.length + 1 : ℕ) : ℝ) := by positivity
      have hlogw : Real.logb 2 (w x.length) =
          -(1 + 2 * Real.logb 2 ((x.length + 1 : ℕ) : ℝ)) := by
        dsimp only [w]
        rw [one_div, Real.logb_inv, Real.logb_mul (by norm_num) (pow_ne_zero 2 hx1pos.ne'),
          Real.logb_self_eq_one one_lt_two, Real.logb_pow]
        norm_num
      dsimp only [μ]
      rw [Real.logb_mul hDpos.ne' hwpos.ne', hlogw, one_div, Real.logb_inv]
      ring
    have hx_pos : (0 : ℝ) < (x.length : ℝ) := by
      have : 2 ≤ x.length := hlen
      positivity
    have hlog_step : Real.logb 2 ((x.length + 1 : ℕ) : ℝ) ≤ Real.logb 2 (x.length : ℝ) + 1 := by
      have hle2 : ((x.length + 1 : ℕ) : ℝ) ≤ 2 * (x.length : ℝ) := by
        have h2 : (2 : ℝ) ≤ (x.length : ℝ) := by exact_mod_cast (show 2 ≤ x.length by omega)
        push_cast
        linarith
      calc Real.logb 2 ((x.length + 1 : ℕ) : ℝ)
          ≤ Real.logb 2 (2 * (x.length : ℝ)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hle2
        _ = 1 + Real.logb 2 (x.length : ℝ) := by
            rw [Real.logb_mul (by norm_num) hx_pos.ne', Real.logb_self_eq_one one_lt_two]
        _ = Real.logb 2 (x.length : ℝ) + 1 := add_comm _ _
    have hlogx_nonneg : 0 ≤ Real.logb 2 (x.length : ℝ) := by
      apply Real.logb_nonneg one_lt_two
      exact_mod_cast (by omega : 1 ≤ x.length)
    change (K x : ℝ) ≤ -Real.logb 2 (μ x) + c₀ at hbound
    rw [hneg_log] at hbound
    push_cast
    linarith

/-- **Lemma 2** (`l:coding-lowerbound`, `main.tex:113-126`): for every probability distribution `D`
on binary strings and every `Δ ≥ 0`,
`Prob_{x ← D}[K(x) ≥ log₂(1 / D(x)) - Δ] ≥ 1 - 2^(-Δ)`. -/
theorem coding_lower_bound (D : PMF (List Bool)) {Δ : ℝ} (_hΔ : 0 ≤ Δ) :
    1 - (2 : ℝ) ^ (-Δ) ≤
      (D.toOuterMeasure {x | Real.logb 2 (1 / (D x).toReal) - Δ ≤ (K x : ℝ)}).toReal := by
  let E : Set (List Bool) := {x | (K x : ℝ) < Real.logb 2 (1 / (D x).toReal) - Δ}
  have hcompl : {x | Real.logb 2 (1 / (D x).toReal) - Δ ≤ (K x : ℝ)} = Eᶜ := by
    ext x
    simp [E]
  rw [hcompl]
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl D E
  suffices hE : (D.toOuterMeasure E).toReal ≤ (2 : ℝ) ^ (-Δ) by linarith
  have hmeas : (D.toOuterMeasure E).toReal = ∑' x : List Bool, (D x * E.indicator 1 x).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    rw [ENNReal.tsum_toReal_eq fun x => by
      by_cases hx : x ∈ E
      · simp [Set.indicator_of_mem hx, PMF.apply_ne_top]
      · simp [Set.indicator_of_notMem hx]]
  rw [hmeas]
  have hpoint : ∀ x : List Bool,
      (D x * E.indicator 1 x).toReal ≤ (2 : ℝ) ^ (-Δ) * universalPrefixBits.universalProb x := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      by_cases hsupp : x ∈ D.support
      · have hpos : 0 < (D x).toReal :=
          ENNReal.toReal_pos ((D.mem_support_iff x).mp hsupp) (PMF.apply_ne_top _ _)
        have hlt : (K x : ℝ) + Δ < Real.logb 2 (1 / (D x).toReal) := by
          have : (K x : ℝ) < Real.logb 2 (1 / (D x).toReal) - Δ := hx
          linarith
        have hrpow : (2 : ℝ) ^ ((K x : ℝ) + Δ) ≤ 1 / (D x).toReal := by
          have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two hlt.le
          rwa [Real.rpow_logb two_pos (by norm_num) (one_div_pos.mpr hpos)] at h1
        have hDle : (D x).toReal ≤ (2 : ℝ) ^ (-Δ) * (2 : ℝ)⁻¹ ^ K x := by
          rw [le_div_iff₀ hpos] at hrpow
          have hpow_eq : (2 : ℝ) ^ (-Δ) * (2 : ℝ)⁻¹ ^ K x = 1 / (2 : ℝ) ^ ((K x : ℝ) + Δ) := by
            rw [Real.rpow_add two_pos, Real.rpow_natCast, one_div, mul_inv, inv_pow,
              Real.rpow_neg zero_le_two, mul_comm]
          rw [hpow_eq, le_div_iff₀ (by positivity)]
          linarith
        exact hDle.trans (mul_le_mul_of_nonneg_left
          (two_inv_pow_complexity_universalPrefixBits_le x) (by positivity))
      · have hzero : D x = 0 := (D.apply_eq_zero_iff x).mpr hsupp
        rw [hzero, ENNReal.toReal_zero]
        exact mul_nonneg (by positivity) (universalProb_nonneg _ _)
    · rw [Set.indicator_of_notMem hx, mul_zero, ENNReal.toReal_zero]
      exact mul_nonneg (by positivity) (universalProb_nonneg _ _)
  have hsum_rhs : Summable fun x : List Bool =>
      (2 : ℝ) ^ (-Δ) * universalPrefixBits.universalProb x :=
    (isPrefixFree_universalPrefixBits.summable_universalProb).mul_left _
  have hsum_lhs : Summable fun x : List Bool => (D x * E.indicator 1 x).toReal :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hpoint hsum_rhs
  calc (∑' x : List Bool, (D x * E.indicator 1 x).toReal)
      ≤ ∑' x : List Bool, (2 : ℝ) ^ (-Δ) * universalPrefixBits.universalProb x :=
        hsum_lhs.tsum_le_tsum hpoint hsum_rhs
    _ = (2 : ℝ) ^ (-Δ) * ∑' x : List Bool, universalPrefixBits.universalProb x := tsum_mul_left
    _ = (2 : ℝ) ^ (-Δ) * universalPrefixBits.chaitinOmega := by
        rw [isPrefixFree_universalPrefixBits.tsum_universalProb_eq_chaitinOmega]
    _ ≤ (2 : ℝ) ^ (-Δ) * 1 := by
        gcongr
        exact isPrefixFree_universalPrefixBits.chaitinOmega_le_one
    _ = (2 : ℝ) ^ (-Δ) := mul_one _

/-- Combined high-probability two-sided coding bound (`main.tex:201-204`): for any samplable
ensemble `D`, there is a constant `c : ℕ` such that for every `n ≥ 2`,
`Prob_{x ← D_n}[log₂(1 / D_n(x)) - c log₂ n ≤ K(x) ≤ log₂(1 / D_n(x)) + c log₂ n] ≥ 1 - 1 / n`. -/
theorem coding_two_sided_bound {D : ℕ → PMF (List Bool)} (hD : IsSamplable D) :
    ∃ c : ℕ, ∀ n : ℕ, 2 ≤ n →
      1 - (1 : ℝ) / n ≤
        ((D n).toOuterMeasure
          {x | Real.logb 2 (1 / (D n x).toReal) - c * Real.logb 2 n ≤ (K x : ℝ) ∧
            (K x : ℝ) ≤ Real.logb 2 (1 / (D n x).toReal) + c * Real.logb 2 n}).toReal := by
  obtain ⟨C, hC⟩ := coding_upper_bound hD
  refine ⟨C + 3, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_ge_one : 1 ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le one_lt_two two_pos (by exact_mod_cast hn)
  have hlow := coding_lower_bound (D n) (Δ := Real.logb 2 n) (by linarith)
  have h2pow : (2 : ℝ) ^ (-(Real.logb 2 n)) = (1 : ℝ) / n := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hn_pos, one_div]
  rw [h2pow] at hlow
  refine hlow.trans ?_
  let S : Set (List Bool) :=
    {x | Real.logb 2 (1 / (D n x).toReal) - Real.logb 2 n ≤ (K x : ℝ)}
  have hsub : S ∩ (D n).support ⊆
      {x | Real.logb 2 (1 / (D n x).toReal) - ((C + 3 : ℕ) : ℝ) * Real.logb 2 n ≤ (K x : ℝ) ∧
        (K x : ℝ) ≤ Real.logb 2 (1 / (D n x).toReal) + ((C + 3 : ℕ) : ℝ) * Real.logb 2 n} := by
    rintro x ⟨hlo, hsupp⟩
    have hlo' : Real.logb 2 (1 / (D n x).toReal) - Real.logb 2 n ≤ (K x : ℝ) := hlo
    have hlen : x.length = n := hD.1 n x hsupp
    have hup := hC x (hlen.symm ▸ hsupp)
    rw [hlen] at hup
    constructor
    · have hc1 : (1 : ℝ) ≤ ((C + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ C + 3)
      nlinarith
    · have hC_le : (C : ℝ) ≤ (C : ℝ) * Real.logb 2 n := by nlinarith
      push_cast
      linarith
  have hmeas_inter : (D n).toOuterMeasure (S ∩ (D n).support) = (D n).toOuterMeasure S := by
    simp only [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_congr fun x => ?_
    by_cases hsupp : x ∈ (D n).support
    · by_cases hp : x ∈ S
      · rw [Set.indicator_of_mem (s := S ∩ (D n).support) ⟨hp, hsupp⟩,
          Set.indicator_of_mem (s := S) hp]
      · rw [Set.indicator_of_notMem (s := S ∩ (D n).support) (fun h => hp h.1),
          Set.indicator_of_notMem (s := S) hp]
    · have hzero : D n x = 0 := ((D n).apply_eq_zero_iff x).mpr hsupp
      simp [hzero]
  rw [← hmeas_inter]
  exact Cslib.Probability.PMF.toOuterMeasure_toReal_mono (D n) hsub

end Papers.arxiv_2412_03392
