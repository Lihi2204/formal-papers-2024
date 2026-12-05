module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.OracleSepQCMAVerifier

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Row-Avoidance, Prefix Queries, and Markov Extraction for `prop:OracleSep`

Helper machinery for the diagonalization argument in `OracleSepQCMA`:

* Syntactic prefix extraction (`nthExtQueryPrefix`) matching `extQuerySteps` independently of the
  oracle `O`.
* Candidate `NP^O` languages (`npCandLang`) and single-row avoidance languages (`npAvoidLang`),
  together with the row-hit multiplicity bound (`card_row_hits_le`) and averaged query-projection
  bound (`sum_norm_sq_queryProj_avoid_diff_le`).
* Asymptotic dominance (`exists_large_n_poly_over_sqrt_two_pow_sq`) and Markov extraction of a
  promise-valid defeating table (`exists_defeat_table_of_expect_diff_lt`).

## Main definitions

* `Papers.arxiv_2411_00946.nthExtQueryPrefix`
* `Papers.arxiv_2411_00946.npCandLang`
* `Papers.arxiv_2411_00946.npAvoidLang`

## Main results

* `Papers.arxiv_2411_00946.nthExtQueryPrefix_spec`
* `Papers.arxiv_2411_00946.sum_norm_sq_queryProj_avoid_diff_le`
* `Papers.arxiv_2411_00946.exists_defeat_table_of_expect_diff_lt`
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Circuits
open Cslib.Circuits.Boolean Turing.MultiTapeTM
open scoped BigOperators

/-! ### Elementary Helpers: Polynomials, Query Projections, and Prefix Steps -/

/-- `Polynomial ℕ` is countable via its coefficient list. -/
theorem countable_polynomial_nat : Countable (Polynomial ℕ) := by
  let emb : Polynomial ℕ → List ℕ := fun p =>
    (List.range (p.natDegree + 1)).map fun i => p.coeff i
  refine Function.Injective.countable (f := emb) fun p q h => ?_
  have hlen : p.natDegree + 1 = q.natDegree + 1 := by
    simpa [emb] using congrArg List.length h
  ext i
  by_cases hi : i < p.natDegree + 1
  · have hgi := congrArg (fun l => l[i]?) h
    simp only [emb, List.getElem?_map, List.getElem?_range hi,
      List.getElem?_range (by omega : i < q.natDegree + 1), Option.map_some, Option.some.injEq]
      at hgi
    exact hgi
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Natural-number polynomial evaluation is monotone. -/
theorem poly_eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Every polynomial `p : Polynomial ℕ` is bounded by `A * (n + 1) ^ D`. -/
theorem poly_eval_le_const_pow (p : Polynomial ℕ) :
    ∃ A D : ℕ, ∀ n : ℕ, p.eval n ≤ A * (n + 1) ^ D := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i, p.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) hi'))

/-- Candidate clock functions are monotone in input length. -/
theorem clock_mono (M : BakerGillSolovay.Candidate) {a b : ℕ} (h : a ≤ b) :
    M.clock a ≤ M.clock b := by
  unfold BakerGillSolovay.Candidate.clock
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Triangle inequality for the orthogonal query projection `queryProj`. -/
theorem queryProj_sub_le (W : ℕ) (as : List ℕ) (S : Set (List Bool)) (ψ φ : Qubits W) :
    ‖queryProj W as S ψ‖ ≤ ‖queryProj W as S φ‖ + ‖ψ - φ‖ := by
  classical
  have hsub : queryProj W as S ψ - queryProj W as S φ = queryProj W as S (ψ - φ) :=
    queryProj_sub W as S ψ φ
  have hle : ‖queryProj W as S (ψ - φ)‖ ≤ ‖ψ - φ‖ := by
    have hsq : ‖queryProj W as S (ψ - φ)‖ ^ 2 ≤ ‖ψ - φ‖ ^ 2 := by
      rw [norm_sq_queryProj_eq_sum, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun z _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  calc ‖queryProj W as S ψ‖
      ≤ ‖queryProj W as S φ‖ + ‖queryProj W as S ψ - queryProj W as S φ‖ :=
        norm_le_insert' _ _
    _ = ‖queryProj W as S φ‖ + ‖queryProj W as S (ψ - φ)‖ := by rw [hsub]
    _ ≤ ‖queryProj W as S φ‖ + ‖ψ - φ‖ := by linarith

/-- Purely syntactic `(pref, as)` extractor for the `i`-th external query in `cs`, independent of
the oracle `O` and initial state `ψ₀`. -/
@[expose] def nthExtQueryPrefix :
    List DualOracleGateCode → ℕ → List DualOracleGateCode × List ℕ
  | [], _ => ([], [])
  | .extQuery as _ :: _, 0 => ([], as)
  | .extQuery as t :: cs, i + 1 =>
    let r := nthExtQueryPrefix cs i
    (.extQuery as t :: r.1, r.2)
  | g :: cs, i =>
    let r := nthExtQueryPrefix cs i
    (g :: r.1, r.2)

/-- Specification of `nthExtQueryPrefix`: its prefix is a prefix of `cs`, its address width is
bounded by `maxExtAddrLen cs`, and evaluating the prefix reproduces the `i`-th entry of
`extQuerySteps`. -/
theorem nthExtQueryPrefix_spec (W : ℕ) (O : Set (List Bool)) (y : List Bool)
    (cs : List DualOracleGateCode) (ψ₀ : Qubits W) :
    ∀ i (hi : i < (extQuerySteps W O y cs ψ₀).length),
      (nthExtQueryPrefix cs i).1 <+: cs ∧
      (nthExtQueryPrefix cs i).2.length ≤ maxExtAddrLen cs ∧
      (extQuerySteps W O y cs ψ₀)[i]'hi =
        ((nthExtQueryPrefix cs i).2,
          Circuit.eval (DualOracleGateCode.toCircuit W O y (nthExtQueryPrefix cs i).1) ψ₀) := by
  have hfold_ge : ∀ (l : List DualOracleGateCode) (a : ℕ),
      a ≤ l.foldl
        (fun acc g => match g with | .extQuery as _ => max acc as.length | _ => acc) a := by
    intro l
    induction l with
    | nil => intro a; exact le_rfl
    | cons g l ih =>
      intro a; simp only [List.foldl_cons]
      cases g with
      | elem _ => exact ih a
      | proofQuery _ _ => exact ih a
      | extQuery as _ => exact (le_max_left a as.length).trans (ih _)
  have hfold_mono : ∀ (l : List DualOracleGateCode) (a b : ℕ), a ≤ b →
      l.foldl (fun acc g => match g with | .extQuery as _ => max acc as.length | _ => acc) a ≤
      l.foldl (fun acc g => match g with | .extQuery as _ => max acc as.length | _ => acc) b := by
    intro l
    induction l with
    | nil => intro a b hab; exact hab
    | cons g l ih =>
      intro a b hab; simp only [List.foldl_cons]
      cases g with
      | elem _ => exact ih a b hab
      | proofQuery _ _ => exact ih a b hab
      | extQuery as _ => exact ih _ _ (max_le_max_right _ hab)
  have hmax_cons (g : DualOracleGateCode) (l : List DualOracleGateCode) :
      maxExtAddrLen l ≤ maxExtAddrLen (g :: l) := by
    simp only [maxExtAddrLen_eq_foldl, List.foldl_cons]
    cases g with
    | elem _ => exact le_rfl
    | proofQuery _ _ => exact le_rfl
    | extQuery as _ => exact hfold_mono l 0 (max 0 as.length) (Nat.zero_le _)
  induction cs generalizing ψ₀ with
  | nil => intro i hi; rw [extQuerySteps_nil] at hi; simp at hi
  | cons g cs ih =>
    intro i hi
    let ψ₁ := Circuit.eval (DualOracleGateCode.toCircuit W O y [g]) ψ₀
    cases g with
    | elem c =>
      have hi' : i < (extQuerySteps W O y cs ψ₁).length := by
        rwa [extQuerySteps_cons_elem] at hi
      obtain ⟨hpref, hlen, heq⟩ := ih ψ₁ i hi'
      refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, hlen.trans (hmax_cons _ _), ?_⟩
      simp only [nthExtQueryPrefix]
      rw [DualOracleGateCode.toCircuit_cons, Quantum.Circuit.eval_append]
      simpa only [extQuerySteps_cons_elem, ψ₁] using heq
    | proofQuery as' t =>
      have hi' : i < (extQuerySteps W O y cs ψ₁).length := by
        rwa [extQuerySteps_cons_proofQuery] at hi
      obtain ⟨hpref, hlen, heq⟩ := ih ψ₁ i hi'
      refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, hlen.trans (hmax_cons _ _), ?_⟩
      simp only [nthExtQueryPrefix]
      rw [DualOracleGateCode.toCircuit_cons, Quantum.Circuit.eval_append]
      simpa only [extQuerySteps_cons_proofQuery, ψ₁] using heq
    | extQuery as0 t =>
      cases i with
      | zero =>
        refine ⟨List.nil_prefix, ?_, ?_⟩
        · simp only [nthExtQueryPrefix, maxExtAddrLen_eq_foldl, List.foldl_cons]
          exact (le_max_right 0 as0.length).trans (hfold_ge cs _)
        · simp only [nthExtQueryPrefix, extQuerySteps_cons_extQuery, List.getElem_cons_zero,
            DualOracleGateCode.toCircuit_nil, Quantum.Circuit.eval_nil]
      | succ j =>
        have hj : j < (extQuerySteps W O y cs ψ₁).length := by
          rw [extQuerySteps_cons_extQuery, List.length_cons] at hi
          dsimp only [ψ₁]
          omega
        obtain ⟨hpref, hlen, heq⟩ := ih ψ₁ j hj
        refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, hlen.trans (hmax_cons _ _), ?_⟩
        simp only [nthExtQueryPrefix]
        rw [DualOracleGateCode.toCircuit_cons, Quantum.Circuit.eval_append]
        simpa only [extQuerySteps_cons_extQuery, List.getElem_cons_succ, ψ₁] using heq

/-- External query count is monotone under list prefixes. -/
theorem extQueryCount_of_prefix {pref cs : List DualOracleGateCode} (h : pref <+: cs) :
    DualOracleGateCode.extQueryCount pref ≤ DualOracleGateCode.extQueryCount cs := by
  obtain ⟨suf, rfl⟩ := h
  rw [DualOracleGateCode.extQueryCount_append]; omega

/-- Maximum external query address length is monotone under list prefixes. -/
theorem maxExtAddrLen_of_prefix {pref cs : List DualOracleGateCode} (h : pref <+: cs) :
    maxExtAddrLen pref ≤ maxExtAddrLen cs := by
  obtain ⟨suf, rfl⟩ := h
  have hfold_ge : ∀ (l : List DualOracleGateCode) (a : ℕ),
      a ≤ l.foldl
        (fun acc g => match g with | .extQuery as _ => max acc as.length | _ => acc) a := by
    intro l
    induction l with
    | nil => intro a; exact le_rfl
    | cons g l ih =>
      intro a; simp only [List.foldl_cons]
      cases g with
      | elem _ => exact ih a
      | proofQuery _ _ => exact ih a
      | extQuery as _ => exact (le_max_left a as.length).trans (ih _)
  simp only [maxExtAddrLen_eq_foldl, List.foldl_append]
  exact hfold_ge suf _

/-! ### Candidate `NP^O` Languages and Single-Row Avoidance -/

/-- Candidate `NP^O` language decided by polynomial witness length `p_NP` and deterministic oracle
PTM `M : BakerGillSolovay.Candidate`. -/
@[expose] def npCandLang (p_NP : Polynomial ℕ) (M : BakerGillSolovay.Candidate)
    (O : Set (List Bool)) : Set (List Bool) :=
  {w | ∃ c : List Bool, c.length = p_NP.eval w.length ∧
    OracleComp.interpret (m := Id) (languageOracle O)
      (detRun M (encPair encBits encBits (w, c))) = [true]}

/-- Membership characterization for `npCandLang`. -/
theorem mem_npCandLang_iff {p_NP : Polynomial ℕ} {M : BakerGillSolovay.Candidate}
    {O : Set (List Bool)} {w : List Bool} :
    w ∈ npCandLang p_NP M O ↔
      ∃ c : List Bool, c.length = p_NP.eval w.length ∧
        OracleComp.interpret (m := Id) (languageOracle O)
          (detRun M (encPair encBits encBits (w, c))) = [true] := Iff.rfl

/-- Every language in `NPWithOracle O encBits` is realized by `npCandLang p_NP M O` for some
polynomial `p_NP` and deterministic candidate machine `M`. -/
theorem exists_npCandLang_of_mem_NPWithOracle {O : Set (List Bool)} {L : Set (List Bool)}
    (hL : L ∈ NPWithOracle O encBits) :
    ∃ (p_NP : Polynomial ℕ) (M : BakerGillSolovay.Candidate), L = npCandLang p_NP M O := by
  obtain ⟨p_NP, V, ⟨program, hcert, hprog⟩, hver⟩ := hL
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  refine ⟨p_NP, ⟨k, m, machine, c, d⟩, ?_⟩
  ext w
  rw [hver w]
  simp only [npCandLang, Set.mem_ofPred_eq, encBits_apply]
  refine exists_congr fun cw => and_congr_right fun _ => ?_
  have hr := hrun (w, cw) (languageOracle O)
  rw [hprog (w, cw), encBool_apply] at hr
  change V (w, cw) = true ↔
    OracleComp.interpret (m := Id) (languageOracle O)
      (detRun ⟨k, m, machine, c, d⟩ (encPair encBits encBits (w, cw))) = [true]
  have hdet : detRun ⟨k, m, machine, c, d⟩ (encPair encBits encBits (w, cw)) =
      machine.run (pure false) (fun op word => OracleComp.query (op, word))
        (c * ((encPair encBits encBits (w, cw)).length + 1) ^ d)
        (encPair encBits encBits (w, cw)) := rfl
  rw [hdet, hr]
  change V (w, cw) = true ↔ ([V (w, cw)] : List Bool) = [true]
  simp

/-- Words in `npCandLang p_NP M (oracleWithTable O_prev n X)` having a witness `c` whose run never
queries row `x_star` of the length-`(2 * n^2)` region. -/
@[expose] def npAvoidLang (p_NP : Polynomial ℕ) (M : BakerGillSolovay.Candidate)
    (O_prev : Set (List Bool)) (n : ℕ) (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) :
    Set (List Bool) :=
  {w | ∃ c : List Bool, c.length = p_NP.eval w.length ∧
    OracleComp.interpret (m := Id) (languageOracle (oracleWithTable O_prev n X))
      (detRun M (encPair encBits encBits (w, c))) = [true] ∧
    ∀ q ∈ OracleComp.queriesWith (languageOracle (oracleWithTable O_prev n X))
      (detRun M (encPair encBits encBits (w, c))),
      ¬ (q.2.length = 2 * n ^ 2 ∧ q.2.take (n ^ 2) = List.ofFn x_star)}

private theorem mem_oracleWithTable_update_iff_of_not_row {O_prev : Set (List Bool)} {n : ℕ}
    (hprev : ∀ v ∈ O_prev, v.length < 2 * n ^ 2) (X : OrForrTable n)
    (x_star : Fin (n ^ 2) → Bool) (z : BitString (2 ^ (n ^ 2))) {q : List Bool}
    (hnot : ¬ (q.length = 2 * n ^ 2 ∧ q.take (n ^ 2) = List.ofFn x_star)) :
    q ∈ oracleWithTable O_prev n (Function.update X x_star z) ↔ q ∈ oracleWithTable O_prev n X := by
  by_cases hlen : q.length = 2 * n ^ 2
  · let row : Fin (n ^ 2) → Bool := fun i => q[i.1]'(by omega)
    have htake : q.take (n ^ 2) = List.ofFn row :=
      List.ext_getElem (by simp [hlen]; omega) fun i hi _ => by simp [row]
    have hne : row ≠ x_star := fun h => hnot ⟨hlen, by rw [htake, h]⟩
    let yIdx : Fin (2 ^ (n ^ 2)) :=
      ⟨binaryValue (q.drop (n ^ 2)), by
        have hdl : (q.drop (n ^ 2)).length = n ^ 2 := by rw [List.length_drop, hlen]; omega
        exact lt_of_lt_of_eq (binaryValue_lt_two_pow (q.drop (n ^ 2))) (congrArg (2 ^ ·) hdl)⟩
    have hq_eq : q = List.ofFn row ++ binaryWord (n ^ 2) yIdx.1 := by
      have hdl : (q.drop (n ^ 2)).length = n ^ 2 := by rw [List.length_drop, hlen]; omega
      have hbw : binaryWord (n ^ 2) yIdx.1 = q.drop (n ^ 2) :=
        binaryValue_injective_of_length_eq (by rw [length_binaryWord yIdx.2, hdl]) (by simp [yIdx])
      rw [hbw, ← htake, List.take_append_drop]
    rw [hq_eq, mem_oracleWithTable_row hprev, mem_oracleWithTable_row hprev,
      Function.update_of_ne hne]
  · rw [mem_oracleWithTable_of_length_ne hlen, mem_oracleWithTable_of_length_ne hlen]

/-- Updating row `x_star` of `X` leaves `npAvoidLang` invariant. -/
theorem npAvoidLang_update (p_NP : Polynomial ℕ) (M : BakerGillSolovay.Candidate)
    {O_prev : Set (List Bool)} {n : ℕ} (hprev : ∀ v ∈ O_prev, v.length < 2 * n ^ 2)
    (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) (z : BitString (2 ^ (n ^ 2))) :
    npAvoidLang p_NP M O_prev n (Function.update X x_star z) x_star =
      npAvoidLang p_NP M O_prev n X x_star := by
  ext w
  simp only [npAvoidLang, Set.mem_ofPred_eq]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hacc, hq⟩
    have hag : ∀ q ∈ OracleComp.queriesWith
        (languageOracle (oracleWithTable O_prev n (Function.update X x_star z)))
        (detRun M (encPair encBits encBits (w, c))),
        q.2 ∈ oracleWithTable O_prev n X ↔
          q.2 ∈ oracleWithTable O_prev n (Function.update X x_star z) := fun q hm =>
      (mem_oracleWithTable_update_iff_of_not_row hprev X x_star z (hq q hm)).symm
    have hcongr := interpret_languageOracle_congr (detRun M (encPair encBits encBits (w, c))) hag
    exact ⟨hcongr.1.trans hacc, fun q hm => hq q (hcongr.2 ▸ hm)⟩
  · rintro ⟨hacc, hq⟩
    have hag : ∀ q ∈ OracleComp.queriesWith
        (languageOracle (oracleWithTable O_prev n X))
        (detRun M (encPair encBits encBits (w, c))),
        q.2 ∈ oracleWithTable O_prev n (Function.update X x_star z) ↔
          q.2 ∈ oracleWithTable O_prev n X := fun q hm =>
      mem_oracleWithTable_update_iff_of_not_row hprev X x_star z (hq q hm)
    have hcongr := interpret_languageOracle_congr (detRun M (encPair encBits encBits (w, c))) hag
    exact ⟨hcongr.1.trans hacc, fun q hm => hq q (hcongr.2 ▸ hm)⟩

/-- `npAvoidLang` is always a subset of `npCandLang`. -/
theorem npAvoidLang_subset (p_NP : Polynomial ℕ) (M : BakerGillSolovay.Candidate)
    (O_prev : Set (List Bool)) (n : ℕ) (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) :
    npAvoidLang p_NP M O_prev n X x_star ⊆
      npCandLang p_NP M (oracleWithTable O_prev n X) :=
  fun _ ⟨c, hclen, hacc, _⟩ => ⟨c, hclen, hacc⟩

/-- Symmetric difference reduces to set difference when `B ⊆ A`. -/
theorem symmDiff_of_subset_right {α : Type*} {A B : Set α} (h : B ⊆ A) :
    symmDiff A B = A \ B := by
  ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]
  exact ⟨fun hx => hx.elim id fun ⟨hb, ha⟩ => absurd (h hb) ha, Or.inl⟩

/-- Symmetric difference reduces to set difference when `A ⊆ B`. -/
private theorem symmDiff_of_subset_left {α : Type*} {A B : Set α} (h : A ⊆ B) :
    symmDiff A B = B \ A := by
  rw [symmDiff_comm, symmDiff_of_subset_right h]

/-! ### Row-Hit Multiplicity and Averaged BBBV Bounds -/

private theorem card_filter_le_length_of_inj_mem {α β γ : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (f : α → β) (hf : Function.Injective f)
    (L : List γ) (g : γ → β) (h : ∀ a, P a → ∃ c ∈ L, g c = f a) :
    (Finset.univ.filter P).card ≤ L.length := by
  classical
  have hsub : (Finset.univ.filter P).map ⟨f, hf⟩ ⊆ L.toFinset.image g := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c, hc, hgc⟩ := h a (Finset.mem_filter.mp ha).2
    exact Finset.mem_image.mpr ⟨c, List.mem_toFinset.mpr hc, hgc⟩
  calc (Finset.univ.filter P).card
      = ((Finset.univ.filter P).map ⟨f, hf⟩).card := (Finset.card_map _).symm
    _ ≤ (L.toFinset.image g).card := Finset.card_le_card hsub
    _ ≤ L.toFinset.card := Finset.card_image_le
    _ ≤ L.length := List.toFinset_card_le L

private theorem card_row_hits_le (p_NP : Polynomial ℕ) (M : BakerGillSolovay.Candidate)
    (O_prev : Set (List Bool)) (n ℓ : ℕ) (X : OrForrTable n) {w : List Bool} (hw : w.length ≤ ℓ)
    [DecidablePred fun x_star : Fin (n ^ 2) → Bool =>
      w ∈ npCandLang p_NP M (oracleWithTable O_prev n X) \
        npAvoidLang p_NP M O_prev n X x_star] :
    (Finset.univ.filter fun x_star : Fin (n ^ 2) → Bool =>
      w ∈ npCandLang p_NP M (oracleWithTable O_prev n X) \
        npAvoidLang p_NP M O_prev n X x_star).card ≤
      M.clock (2 * ℓ + 1 + p_NP.eval ℓ) := by
  by_cases hmem : w ∈ npCandLang p_NP M (oracleWithTable O_prev n X)
  · obtain ⟨c, hclen, hacc⟩ := hmem
    let Q := OracleComp.queriesWith (languageOracle (oracleWithTable O_prev n X))
      (detRun M (encPair encBits encBits (w, c)))
    have hQlen : Q.length ≤ M.clock (2 * ℓ + 1 + p_NP.eval ℓ) := by
      refine (length_queriesWith_detRun_le M _ _).trans ?_
      have hlen : (encPair encBits encBits (w, c)).length ≤ 2 * ℓ + 1 + p_NP.eval ℓ := by
        rw [length_encPair, encBits_apply, encBits_apply, hclen]
        dsimp only
        have := poly_eval_mono_nat p_NP hw; omega
      exact clock_mono M hlen
    refine (card_filter_le_length_of_inj_mem _ List.ofFn List.ofFn_injective Q
      (fun q => q.2.take (n ^ 2)) fun x_star hx => ?_).trans hQlen
    have hnot : w ∉ npAvoidLang p_NP M O_prev n X x_star := hx.2
    have hex : ∃ q ∈ Q, q.2.length = 2 * n ^ 2 ∧ q.2.take (n ^ 2) = List.ofFn x_star := by
      by_contra hall; push Not at hall
      exact hnot ⟨c, hclen, hacc, fun q hq h1 => hall q hq h1.1 h1.2⟩
    obtain ⟨q, hqQ, _, htake⟩ := hex
    exact ⟨q, hqQ, htake⟩
  · have hemp : (Finset.univ.filter fun x_star : Fin (n ^ 2) → Bool =>
        w ∈ npCandLang p_NP M (oracleWithTable O_prev n X) \
          npAvoidLang p_NP M O_prev n X x_star) = ∅ := by
      ext x_star; simp [hmem]
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-- Summed over all `2^(n^2)` candidate rows `x_star`, the squared projection weight of any unit
state `ψ` onto `L_X \ L_avoid(X, x_star)` is bounded by the `NP` verifier clock bound `R_w`. -/
theorem sum_norm_sq_queryProj_avoid_diff_le (p_NP : Polynomial ℕ)
    (M : BakerGillSolovay.Candidate) (O_prev : Set (List Bool)) (n W ℓ : ℕ) (X : OrForrTable n)
    (as : List ℕ) (has : as.length ≤ ℓ) (ψ : Qubits W) (hψ : ‖ψ‖ = 1) :
    ∑ x_star : Fin (n ^ 2) → Bool,
      ‖queryProj W as
        (npCandLang p_NP M (oracleWithTable O_prev n X) \
          npAvoidLang p_NP M O_prev n X x_star) ψ‖ ^ 2 ≤
      (M.clock (2 * ℓ + 1 + p_NP.eval ℓ) : ℝ) := by
  classical
  simp_rw [norm_sq_queryProj_eq_sum]
  rw [Finset.sum_comm]
  calc ∑ z : Fin W → Bool, ∑ x_star : Fin (n ^ 2) → Bool,
        (if as.map (readBit z) ∈ npCandLang p_NP M (oracleWithTable O_prev n X) \
            npAvoidLang p_NP M O_prev n X x_star then ‖ψ.ofLp z‖ ^ 2 else 0)
      = ∑ z : Fin W → Bool,
          ((Finset.univ.filter fun x_star : Fin (n ^ 2) → Bool =>
            as.map (readBit z) ∈ npCandLang p_NP M (oracleWithTable O_prev n X) \
              npAvoidLang p_NP M O_prev n X x_star).card : ℝ) * ‖ψ.ofLp z‖ ^ 2 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ z : Fin W → Bool, (M.clock (2 * ℓ + 1 + p_NP.eval ℓ) : ℝ) * ‖ψ.ofLp z‖ ^ 2 := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hlen : (as.map (readBit z)).length ≤ ℓ := by simpa using has
        exact_mod_cast card_row_hits_le p_NP M O_prev n ℓ X hlen
    _ = (M.clock (2 * ℓ + 1 + p_NP.eval ℓ) : ℝ) * ‖ψ‖ ^ 2 := by
        rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    _ = (M.clock (2 * ℓ + 1 + p_NP.eval ℓ) : ℝ) := by rw [hψ, one_pow, mul_one]

/-- Weighted Cauchy–Schwarz over a finite probability measure:
`∑ a, w a * g a ≤ √(∑ a, w a * g a ^ 2)` whenever `w a ≥ 0`, `∑ a, w a = 1`, `g a ≥ 0`. -/
theorem sum_mul_le_sqrt_sum_mul_sq {ι : Type*} [Fintype ι] (w g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ∑ i, w i * g i ≤ Real.sqrt (∑ i, w i * g i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * g i)
  have hlhs : ∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * g i) = ∑ i, w i * g i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have hrhs1 : ∑ i : ι, Real.sqrt (w i) ^ 2 = 1 := by
    rw [← hsum]; exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hw i)
  have hrhs2 : ∑ i : ι, (Real.sqrt (w i) * g i) ^ 2 = ∑ i, w i * g i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw i)]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-! ### Asymptotic Dominance and Markov Extraction of a Defeating Table -/

private theorem two_pow_ge_succ (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

/-- For any polynomial `A * (n + 1) ^ B` and previous bound `prevBound`, there exists `n ≥ 15`
with `prevBound < 2 * n^2` and `A * (n + 1)^B / √(2^(n^2)) < 1 / 10000`. -/
theorem exists_large_n_poly_over_sqrt_two_pow_sq (prevBound A B : ℕ) :
    ∃ n : ℕ, 15 ≤ n ∧ prevBound < 2 * n ^ 2 ∧
      (A : ℝ) * ((n + 1 : ℝ) ^ B) / Real.sqrt ((2 : ℝ) ^ (n ^ 2)) < 1 / 10000 := by
  let n : ℕ := max 15 (max prevBound (2 * A + 2 * B + 60))
  have hn15 : 15 ≤ n := le_max_left _ _
  have hnprev : prevBound ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hnbig : 2 * A + 2 * B + 60 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨n, hn15, by nlinarith, ?_⟩
  have h2_ge : (2 : ℝ) ^ (n ^ 2 / 2) ≤ Real.sqrt ((2 : ℝ) ^ (n ^ 2)) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hexp : A + 15 + B * n ≤ n ^ 2 / 2 := by
    have h2 : 2 * (A + 15 + B * n) ≤ n ^ 2 := by nlinarith
    omega
  have hnat_gt : 10000 * A * (n + 1) ^ B < 2 ^ (n ^ 2 / 2) := by
    have h1 : 10000 < 2 ^ 15 := by norm_num
    have h2 : A < 2 ^ A := Nat.lt_two_pow_self
    have h3 : (n + 1) ^ B ≤ (2 ^ n) ^ B := Nat.pow_le_pow_left (two_pow_ge_succ n) B
    have h4 : 2 ^ (A + 15 + B * n) ≤ 2 ^ (n ^ 2 / 2) := Nat.pow_le_pow_right (by omega) hexp
    have hmul : 10000 * A * (n + 1) ^ B < 2 ^ (A + 15 + B * n) := by
      rw [pow_add, pow_add, pow_mul, mul_comm (2 ^ A)]
      have h12 : 10000 * A < 2 ^ 15 * 2 ^ A := by
        by_cases hA : A = 0
        · subst hA; positivity
        · exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
      have hpos : 0 < (2 ^ n) ^ B := by positivity
      calc 10000 * A * (n + 1) ^ B
          ≤ 10000 * A * (2 ^ n) ^ B := Nat.mul_le_mul_left _ h3
        _ < 2 ^ 15 * 2 ^ A * (2 ^ n) ^ B := Nat.mul_lt_mul_of_pos_right h12 hpos
        _ = 2 ^ 15 * 2 ^ A * (2 ^ B) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm n B]
    omega
  have hR_lt : (10000 : ℝ) * ((A : ℝ) * ((n + 1 : ℝ) ^ B)) < (2 : ℝ) ^ (n ^ 2 / 2) := by
    have : ((10000 * A * (n + 1) ^ B : ℕ) : ℝ) < ((2 ^ (n ^ 2 / 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat_gt
    push_cast at this; linarith
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (n ^ 2)) := by positivity
  rw [div_lt_div_iff₀ hsqrt_pos (by norm_num), one_mul]
  linarith

/-- Markov-style extraction: given any acceptance probability function `accF : OrForrTable n → ℝ`
bounded in `[0, 1]` with `𝔼_{Y ~ YES}[accF Y] - 𝔼_{X ~ NO}[accF X] < 1 / 12` at `n ≥ 15`, there
exists a promise-valid table `X_star : OrForrTable n` that defeats `accF`. -/
private theorem forrMultiBlockAcceptProb_nonneg {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N)
    (x : BitString N) : 0 ≤ forrMultiBlockAcceptProb hN x := by
  rw [forrMultiBlockAcceptProb_eq hN x]
  refine Finset.sum_nonneg fun p _ => mul_nonneg (Finset.prod_nonneg fun b _ => ?_)
    (by split_ifs <;> norm_num)
  have h1 := abs_forrPhi_le_one (forrBlockDim (Nat.log 2 N)) (extractForrBlock hN x b)
  have hsq : forrPhi (forrBlockDim (Nat.log 2 N)) (extractForrBlock hN x b) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2; simpa [sq_abs] using this
  cases p b <;> simp <;>
    linarith [sq_nonneg (forrPhi (forrBlockDim (Nat.log 2 N)) (extractForrBlock hN x b))]

private theorem sum_prod_bernoulli_eq_one {K : ℕ} (a : Fin K → ℝ) :
    (∑ p : Fin K → Bool, ∏ b : Fin K, if p b then a b else 1 - a b) = 1 :=
  (Fintype.prod_sum (fun (b : Fin K) (v : Bool) => if v then a b else 1 - a b)).symm.trans
    (Finset.prod_eq_one fun b _ => by rw [Fintype.sum_bool]; simp)

private theorem forrMultiBlockAcceptProb_le_one {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N)
    (x : BitString N) : forrMultiBlockAcceptProb hN x ≤ 1 := by
  rw [forrMultiBlockAcceptProb_eq hN x]
  let a (b : Fin (forrNumBlocks (Nat.log 2 N))) : ℝ :=
    forrPhi (forrBlockDim (Nat.log 2 N)) (extractForrBlock hN x b) ^ 2
  have ha : ∀ b, 0 ≤ a b ∧ a b ≤ 1 := fun b => by
    have h1 := abs_forrPhi_le_one (forrBlockDim (Nat.log 2 N)) (extractForrBlock hN x b)
    have hsq : a b ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2; simpa [a, sq_abs] using this
    exact ⟨sq_nonneg _, hsq⟩
  calc _ ≤ ∑ p : Fin (forrNumBlocks (Nat.log 2 N)) → Bool,
        ∏ b : Fin (forrNumBlocks (Nat.log 2 N)), if p b then a b else 1 - a b := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hnn : 0 ≤ ∏ b : Fin (forrNumBlocks (Nat.log 2 N)),
            if p b then a b else 1 - a b :=
          Finset.prod_nonneg fun b _ => by
            cases p b <;> simp <;> linarith [(ha b).1, (ha b).2]
        split_ifs <;> linarith
    _ = 1 := sum_prod_bernoulli_eq_one a

theorem exists_defeat_table_of_expect_diff_lt {n : ℕ} (hn15 : 15 ≤ n)
    (accF : OrForrTable n → ℝ) (h0 : ∀ X, 0 ≤ accF X) (h1 : ∀ X, accF X ≤ 1)
    (hdiff : (∑ Y : OrForrTable n, (orForrTableDistYes hn15 Y).toReal * accF Y) -
      (Finset.univ.expect accF) < 1 / 12) :
    ∃ X_star : OrForrTable n,
      ((∀ row : Fin (n ^ 2) → Bool,
          forrMultiBlockAcceptProb (orForr_hN hn15) (X_star row) ≤ 1 / 3) ∧
        1 / 3 < accF X_star) ∨
      ((∃ row : Fin (n ^ 2) → Bool,
          2 / 3 ≤ forrMultiBlockAcceptProb (orForr_hN hn15) (X_star row)) ∧
        accF X_star < 2 / 3) := by
  classical
  let N := 2 ^ (n ^ 2)
  have hN_ge : 2 ^ forrMinLogN ≤ N := orForr_hN hn15
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let isGoodNo (X : OrForrTable n) : Prop :=
    ∀ row : Fin (n ^ 2) → Bool, forrMultiBlockAcceptProb (orForr_hN hn15) (X row) ≤ 1 / 3
  let isGoodYes (X : OrForrTable n) : Prop :=
    ∃ row : Fin (n ^ 2) → Bool, 2 / 3 ≤ forrMultiBlockAcceptProb (orForr_hN hn15) (X row)
  have h100_N : (150 : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ 8 ≤ N := Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hR : (2 ^ 8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  by_contra hall
  push Not at hall
  have hNo_ok : ∀ X, isGoodNo X → accF X ≤ 1 / 3 := fun X hX => (hall X).1 hX
  have hYes_ok : ∀ X, isGoodYes X → 2 / 3 ≤ accF X := fun X hX => (hall X).2 hX
  -- Upper bound `𝔼_{NO}[accF] ≤ 1/3 + 1/100`.
  have hbadNo_le :
      ((Finset.univ.filter fun X : OrForrTable n => ¬ isGoodNo X).card : ℝ) /
        (Fintype.card (OrForrTable n) : ℝ) ≤ 1 / 100 := by
    have hunion :
        ((Finset.univ.filter fun X : OrForrTable n => ¬ isGoodNo X).card : ℝ) /
          (Fintype.card (OrForrTable n) : ℝ) ≤
        ∑ row : Fin (n ^ 2) → Bool,
          ((Finset.univ.filter fun X : OrForrTable n =>
            1 / 3 < forrMultiBlockAcceptProb (orForr_hN hn15) (X row)).card : ℝ) /
            (Fintype.card (OrForrTable n) : ℝ) := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsub : (Finset.univ.filter fun X : OrForrTable n => ¬ isGoodNo X) ⊆
          Finset.univ.biUnion (fun row : Fin (n ^ 2) → Bool =>
            Finset.univ.filter fun X : OrForrTable n =>
              1 / 3 < forrMultiBlockAcceptProb (orForr_hN hn15) (X row)) := by
        intro X hX
        have hnot := (Finset.mem_filter.mp hX).2
        simp only [isGoodNo, not_forall, not_le] at hnot
        obtain ⟨row, hrow⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨row, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow⟩⟩
      have hnat := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hrow_markov (row : Fin (n ^ 2) → Bool) :
        ((Finset.univ.filter fun X : OrForrTable n =>
            1 / 3 < forrMultiBlockAcceptProb (orForr_hN hn15) (X row)).card : ℝ) /
          (Fintype.card (OrForrTable n) : ℝ) ≤ 3 / (2 * (N : ℝ) ^ 2) := by
      let splitR : OrForrTable n ≃ BitString N × ({r : Fin (n ^ 2) → Bool // r ≠ row} →
          BitString N) :=
        { toFun := fun X => (X row, fun r => X r.1)
          invFun := fun p r => if hr : r = row then p.1 else p.2 ⟨r, hr⟩
          left_inv := fun X => funext fun r => by by_cases hr : r = row <;> simp [hr]
          right_inv := fun ⟨z, rest⟩ => Prod.ext (by simp) (funext fun ⟨r, hr⟩ => by simp [hr]) }
      have hmarg :
          Finset.univ.expect (fun X : OrForrTable n =>
            forrMultiBlockAcceptProb (orForr_hN hn15) (X row)) =
          Finset.univ.expect (fun z : BitString N =>
            forrMultiBlockAcceptProb (orForr_hN hn15) z) := by
        simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
        rw [← Equiv.sum_comp splitR.symm, Fintype.sum_prod_type, Fintype.card_congr splitR,
          Fintype.card_prod, Nat.cast_mul]
        have hpt : ∀ (z : BitString N) (rest : {r : Fin (n ^ 2) → Bool // r ≠ row} → BitString N),
            (splitR.symm (z, rest)) row = z := fun z rest => by simp [splitR]
        simp_rw [hpt]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.mul_sum, mul_comm (Fintype.card (BitString N) : ℝ)]
        have hne : (Fintype.card ({r : Fin (n ^ 2) → Bool // r ≠ row} → BitString N) : ℝ) ≠ 0 := by
          positivity
        rw [mul_div_mul_left _ _ hne]
      have hmark :
          (1 / 3 : ℝ) * ((Finset.univ.filter fun X : OrForrTable n =>
            1 / 3 < forrMultiBlockAcceptProb (orForr_hN hn15) (X row)).card : ℝ) /
            (Fintype.card (OrForrTable n) : ℝ) ≤
          Finset.univ.expect (fun X : OrForrTable n =>
            forrMultiBlockAcceptProb (orForr_hN hn15) (X row)) := by
        rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc (1 / 3 : ℝ) * ((Finset.univ.filter fun X : OrForrTable n =>
                1 / 3 < forrMultiBlockAcceptProb (orForr_hN hn15) (X row)).card : ℝ)
            = ∑ _X ∈ Finset.univ.filter (fun X : OrForrTable n =>
                1 / 3 < forrMultiBlockAcceptProb (orForr_hN hn15) (X row)), (1 / 3 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ X ∈ Finset.univ.filter (fun X : OrForrTable n =>
                1 / 3 < forrMultiBlockAcceptProb (orForr_hN hn15) (X row)),
                forrMultiBlockAcceptProb (orForr_hN hn15) (X row) :=
              Finset.sum_le_sum fun X hX => (Finset.mem_filter.mp hX).2.le
          _ ≤ ∑ X : OrForrTable n, forrMultiBlockAcceptProb (orForr_hN hn15) (X row) :=
              Finset.sum_le_univ_sum_of_nonneg fun X => forrMultiBlockAcceptProb_nonneg _ (X row)
      have hu := expect_uniform_forrMultiBlockAcceptProb_le hN_ge
      rw [hmarg] at hmark
      have hthis : (1 / 3 : ℝ) * (((Finset.univ.filter fun X : OrForrTable n =>
          1 / 3 < forrMultiBlockAcceptProb (orForr_hN hn15) (X row)).card : ℝ) /
          (Fintype.card (OrForrTable n) : ℝ)) ≤ 1 / (2 * (N : ℝ) ^ 2) := by
        rw [← mul_div_assoc]; exact hmark.trans hu
      have h3 : (3 : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) = 3 / (2 * (N : ℝ) ^ 2) := by ring
      linarith
    calc ((Finset.univ.filter fun X : OrForrTable n => ¬ isGoodNo X).card : ℝ) /
          (Fintype.card (OrForrTable n) : ℝ)
        ≤ ∑ _row : Fin (n ^ 2) → Bool, 3 / (2 * (N : ℝ) ^ 2) :=
          hunion.trans (Finset.sum_le_sum fun row _ => hrow_markov row)
      _ = 3 / (2 * (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          change ((N : ℕ) : ℝ) * (3 / (2 * (N : ℝ) ^ 2)) = 3 / (2 * (N : ℝ))
          field_simp [hN_pos.ne']
      _ ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hNO_ub : Finset.univ.expect accF ≤ 1 / 3 + 1 / 100 := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (OrForrTable n))
      isGoodNo accF
    have h1a : ∑ X ∈ Finset.univ.filter isGoodNo, accF X ≤
        ((Fintype.card (OrForrTable n) : ℝ)) * (1 / 3) := by
      calc ∑ X ∈ Finset.univ.filter isGoodNo, accF X
          ≤ ∑ _X ∈ Finset.univ.filter isGoodNo, (1 / 3 : ℝ) :=
            Finset.sum_le_sum fun X hX => hNo_ok X (Finset.mem_filter.mp hX).2
        _ = ((Finset.univ.filter isGoodNo).card : ℝ) * (1 / 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (OrForrTable n) : ℝ) * (1 / 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            exact_mod_cast Finset.card_filter_le _ _
    have h2a : ∑ X ∈ Finset.univ.filter (fun X => ¬ isGoodNo X), accF X ≤
        ((Finset.univ.filter fun X => ¬ isGoodNo X).card : ℝ) := by
      calc ∑ X ∈ Finset.univ.filter (fun X => ¬ isGoodNo X), accF X
          ≤ ∑ _X ∈ Finset.univ.filter (fun X => ¬ isGoodNo X), (1 : ℝ) :=
            Finset.sum_le_sum fun X _ => h1 X
        _ = ((Finset.univ.filter fun X => ¬ isGoodNo X).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_pos : (0 : ℝ) < (Fintype.card (OrForrTable n) : ℝ) := by positivity
    calc (∑ X : OrForrTable n, accF X) / (Fintype.card (OrForrTable n) : ℝ)
        = (∑ X ∈ Finset.univ.filter isGoodNo, accF X +
            ∑ X ∈ Finset.univ.filter (fun X => ¬ isGoodNo X), accF X) /
            (Fintype.card (OrForrTable n) : ℝ) := by rw [hsplit]
      _ ≤ ((Fintype.card (OrForrTable n) : ℝ) * (1 / 3) +
            ((Finset.univ.filter fun X => ¬ isGoodNo X).card : ℝ)) /
            (Fintype.card (OrForrTable n) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hcard_pos.le
      _ = 1 / 3 + ((Finset.univ.filter fun X => ¬ isGoodNo X).card : ℝ) /
            (Fintype.card (OrForrTable n) : ℝ) := by
          rw [add_div, mul_div_cancel_left₀ _ hcard_pos.ne']
      _ ≤ 1 / 3 + 1 / 100 := by linarith
  -- Lower bound `𝔼_{YES}[accF] ≥ (2/3) * (1 - 1/100)`.
  have hsum_forr1 : ∑ z : BitString N, (forrDist hN_ge z).toReal = 1 := by
    have h1f := (forrDist hN_ge).tsum_coe; rw [tsum_fintype] at h1f
    have h2f := congrArg ENNReal.toReal h1f
    rwa [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h2f
  have hbadYes_le :
      ∑ z : BitString N, (forrDist hN_ge z).toReal *
        (if forrMultiBlockAcceptProb (orForr_hN hn15) z < 2 / 3 then (1 : ℝ) else 0) ≤
      1 / 100 := by
    have hmark :
        (1 / 3 : ℝ) * (∑ z : BitString N, (forrDist hN_ge z).toReal *
          (if forrMultiBlockAcceptProb (orForr_hN hn15) z < 2 / 3 then (1 : ℝ) else 0)) ≤
        1 - ∑ z : BitString N, (forrDist hN_ge z).toReal *
          forrMultiBlockAcceptProb (orForr_hN hn15) z := by
      have hre : 1 - ∑ z : BitString N, (forrDist hN_ge z).toReal *
            forrMultiBlockAcceptProb (orForr_hN hn15) z =
          ∑ z : BitString N, (forrDist hN_ge z).toReal *
            (1 - forrMultiBlockAcceptProb (orForr_hN hn15) z) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_forr1]
      rw [hre, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hle1 : forrMultiBlockAcceptProb (orForr_hN hn15) z ≤ 1 :=
        forrMultiBlockAcceptProb_le_one (orForr_hN hn15) z
      by_cases hlt : forrMultiBlockAcceptProb (orForr_hN hn15) z < 2 / 3
      · rw [ite_eq_left hlt, mul_one]
        have hnn : 0 ≤ (forrDist hN_ge z).toReal := ENNReal.toReal_nonneg
        nlinarith
      · rw [ite_eq_right hlt, mul_zero, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (by linarith)
    have hge := expect_forrDist_forrMultiBlockAcceptProb_ge hN_ge
    have h32 : 3 / (2 * (N : ℝ) ^ 2) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h3 : (3 : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) = 3 / (2 * (N : ℝ) ^ 2) := by ring
    linarith
  have hYES_lb : (2 / 3 : ℝ) * (1 - 1 / 100) ≤
      ∑ Y : OrForrTable n, (orForrTableDistYes hn15 Y).toReal * accF Y := by
    have hYES_eq :
        ∑ Y : OrForrTable n, (orForrTableDistYes hn15 Y).toReal * accF Y =
          Finset.univ.expect fun X : OrForrTable n =>
            Finset.univ.expect fun x_star : Fin (n ^ 2) → Bool =>
              ∑ z : BitString N, (forrDist hN_ge z).toReal *
                accF (Function.update X x_star z) :=
      sum_orForrTableDistYes_mul hn15 accF
    rw [hYES_eq]
    have hpt (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) :
        (2 / 3 : ℝ) * (1 - 1 / 100) ≤
          ∑ z : BitString N, (forrDist hN_ge z).toReal * accF (Function.update X x_star z) := by
      have hstep :
          (2 / 3 : ℝ) * (1 - ∑ z : BitString N, (forrDist hN_ge z).toReal *
            (if forrMultiBlockAcceptProb (orForr_hN hn15) z < 2 / 3 then (1 : ℝ) else 0)) ≤
          ∑ z : BitString N, (forrDist hN_ge z).toReal * accF (Function.update X x_star z) := by
        have hre : (2 / 3 : ℝ) * (1 - ∑ z : BitString N, (forrDist hN_ge z).toReal *
              (if forrMultiBlockAcceptProb (orForr_hN hn15) z < 2 / 3 then (1 : ℝ) else 0)) =
            ∑ z : BitString N, (forrDist hN_ge z).toReal *
              (if forrMultiBlockAcceptProb (orForr_hN hn15) z < 2 / 3 then 0 else 2 / 3) := by
          have hsub : (1 : ℝ) - ∑ z : BitString N, (forrDist hN_ge z).toReal *
                (if forrMultiBlockAcceptProb (orForr_hN hn15) z < 2 / 3 then (1 : ℝ) else 0) =
              ∑ z : BitString N, ((forrDist hN_ge z).toReal - (forrDist hN_ge z).toReal *
                (if forrMultiBlockAcceptProb (orForr_hN hn15) z < 2 / 3 then (1 : ℝ) else 0)) := by
            rw [Finset.sum_sub_distrib, hsum_forr1]
          rw [hsub, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        rw [hre]
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hlt : forrMultiBlockAcceptProb (orForr_hN hn15) z < 2 / 3
        · rw [ite_eq_left hlt]; exact h0 _
        · rw [ite_eq_right hlt]
          exact hYes_ok (Function.update X x_star z)
            ⟨x_star, by rw [Function.update_self]; exact not_lt.mp hlt⟩
      linarith
    have hle := Finset.expect_le_expect (s := (Finset.univ : Finset (OrForrTable n))) fun X _ =>
      (Finset.expect_const Finset.univ_nonempty ((2 / 3 : ℝ) * (1 - 1 / 100))).symm.trans_le
        (Finset.expect_le_expect fun x_star _ => hpt X x_star)
    rwa [Finset.expect_const Finset.univ_nonempty] at hle
  linarith

end Papers.arxiv_2411_00946
