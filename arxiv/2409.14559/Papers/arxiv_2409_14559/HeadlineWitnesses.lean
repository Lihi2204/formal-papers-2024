module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14559.CoverArrayDS
public import Papers.arxiv_2409_14559.FibonacciCovers
public import Papers.arxiv_2409_14559.PackedBoolTransform
public import Papers.arxiv_2409_14559.PillarLowerBound
public import Papers.arxiv_2409_14559.SublinearCovers
import Mathlib.Tactic.NormNum

/-!
# Unconditional Non-Degenerate Joint Witnesses (`arXiv:2409.14559`)

Instantiates every headline theorem of the formalization of Jakub Radoszewski and Wiktor Zuba,
*"Computing String Covers in Sublinear Time"* (`arXiv:2409.14559`) on concrete, non-degenerate
intended-domain inputs to certify joint satisfiability of all hypotheses and non-vacuity of all
custom models (`Program .standard`, `FreeM PillarOp`, `ArithProg`, `coverArray`):

* `headline_wordRAM_witness`: instantiates `all_covers_sublinear_time`,
  `short_covers_sublinear_time`, `long_covers_sublinear_time`, `covers_to_packed_bool_array`
  (`main.tex:113`), `cover_array_sublinear_ds`, and `sublinear_nat_le_real_logb` on `T = [0, 1,
  0, 0, 1, 0, 1, 0]`
  (`abaababa`, length `8`, alphabet size `2`, machine word width `10`, with proper cover `aba`).
* `headline_pillar_witness`: constructs a concrete `FreeM PillarOp` algorithm (`pillarReadAll`)
  satisfying the exact correctness hypotheses of `pillar_superprimitive_lower_bound`,
  `pillar_prefix_cover_lower_bound`, and `pillar_shortest_cover_lower_bound`,
  together with a non-degenerate instantiation of `pillar_longCovers_upper_bound`
  (`main.tex:331-333`).
* `headline_fibonacci_witness`: instantiates `fib_coverArray_theorem`,
  `fib_coverArray_distinct_and_superprimitive_theta`, and `fib_coverArray_no_consecutive` on
  `Fib_7` (length `21`, matching Figure 1 of `main.tex:115-141`).
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib (FreeM)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray (readPacked)
open Cslib.WordRAM (Program State Runs step Executes)

private def pillarReadAll.go (n : ℕ) : ℕ → List Bool → FreeM PillarOp (List Bool)
  | 0, acc => pure acc
  | k + 1, acc =>
    FreeM.lift (PillarOp.access ⟨0, 0, n⟩ k) >>= fun b ↦
      pillarReadAll.go n k (b.getD false :: acc)

private def pillarReadAll (n : ℕ) : FreeM PillarOp (List Bool) :=
  pillarReadAll.go n n []

private theorem eval_pillarReadAll_go (T : List Bool) :
    ∀ k, k ≤ T.length → ∀ (acc : List Bool),
      (pillarReadAll.go T.length k acc).eval (pillarOracle [T]) = T.take k ++ acc := by
  intro k
  induction k with
  | zero => intro _ acc; simp [pillarReadAll.go]
  | succ k ih =>
    intro hk acc
    simp only [pillarReadAll.go, FreeM.eval_liftBind]
    have hacc : pillarOracle [T] (PillarOp.access ⟨0, 0, T.length⟩ k) = some (T[k]'(by omega)) := by
      rw [pillarOracle_access, evalFrag_singleton_of_eq_zero T rfl, subword_self,
        List.getElem?_eq_getElem (by omega)]
    rw [hacc, Option.getD_some, ih (by omega), List.take_add_one,
      List.getElem?_eq_getElem (show k < T.length by omega), Option.toList_some, List.append_assoc]
    rfl

private theorem eval_pillarReadAll (T : List Bool) :
    (pillarReadAll T.length).eval (pillarOracle [T]) = T := by
  simpa [pillarReadAll] using eval_pillarReadAll_go T T.length le_rfl []

/-- Joint non-vacuity witness for all Word RAM headline theorems (`\label{thm:main1}`,
`main.tex:113`, and `\label{thm:online}`) on the
non-degenerate binary string `T = [0, 1, 0, 0, 1, 0, 1, 0]` (`abaababa`, `n = 8`, `σ = 2`,
`w = 10`, with proper cover `[0, 1, 0]`). -/
theorem headline_wordRAM_witness :
    let T : List ℕ := [0, 1, 0, 0, 1, 0, 1, 0]
    IsProperCover (T.take 3) T ∧
    coverArray T 8 = 3 ∧
    (∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∃ y steps outPtr, ∃ aps : List ArithProg,
        Runs 10 prog (State.init (encodePackedText 2 10 T)) ⟨pc, y⟩ steps ∧
        step 10 prog ⟨pc, y⟩ = .halt outPtr ∧
        RepresentsSet (coverLengths T) aps ∧
        aps.length ≤ Nat.log 2 8 + 1 ∧
        steps + 1 ≤ C * (8 * charBits 2 / max 1 (Nat.log 2 8) + 1)) ∧
    (∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∃ y steps outPtr, ∃ aps : List ArithProg,
        Runs 10 prog (State.init (encodePackedText 2 10 T)) ⟨pc, y⟩ steps ∧
        step 10 prog ⟨pc, y⟩ = .halt outPtr ∧
        RepresentsSet (shortCoverLengths T (Nat.log 2 8 / 6)) aps ∧
        steps + 1 ≤ C * (8 * charBits 2 / max 1 (Nat.log 2 8) + 1)) ∧
    (∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∃ y steps outPtr, ∃ aps : List ArithProg,
        Runs 10 prog (State.init (encodePackedText 2 10 T)) ⟨pc, y⟩ steps ∧
        step 10 prog ⟨pc, y⟩ = .halt outPtr ∧
        RepresentsSet (longCoverLengths T (Nat.log 2 8 / 6)) aps ∧
        steps + 1 ≤ C * (8 * charBits 2 / max 1 (Nat.log 2 8) + 1)) ∧
    (∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∃ y steps outPtr,
        Runs 10 prog (State.init ([8, 10, 2] ++ encodeArithProgs [⟨3, 0, 1⟩, ⟨8, 0, 1⟩]))
          ⟨pc, y⟩ steps ∧
        step 10 prog ⟨pc, y⟩ = .halt outPtr ∧
        readPacked outPtr 1 10 y.mem 2 = 1 ∧ readPacked outPtr 1 10 y.mem 7 = 1 ∧
        steps + 1 ≤ C * (8 / max 1 (Nat.log 2 8) + 1)) ∧
    (∃ r Q_time C_space : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∃ ds : List ℕ,
        ds.length ≤ C_space * 8 * (charBits 2 + Nat.log 2 (Nat.log 2 8 + 2) + 1) /
          max 1 (Nat.log 2 8) + 20 ∧
        ∃ t, Executes 10 prog (State.init (8 :: ds)) 3 t ∧ t ≤ Q_time) ∧
    ((8 * charBits 2 / max 1 (Nat.log 2 8) : ℕ) : ℝ) ≤
      4 * ((8 : ℝ) / Real.logb (2 : ℝ) (8 : ℝ)) := by
  let T : List ℕ := [0, 1, 0, 0, 1, 0, 1, 0]
  have hT_lt : ∀ a ∈ T, a < 2 := by intro a ha; simp [T] at ha; omega
  have hw : Nat.log 2 T.length + 6 ≤ 10 := by decide
  have hσw : 2 ≤ 2 ^ (10 - 1) := by decide
  have hcov3 : IsProperCover (T.take 3) T := ⟨by decide, by decide⟩
  have hca8 : coverArray T 8 = 3 := by decide
  refine ⟨hcov3, hca8, ?_, ?_, ?_, ?_, ?_, sublinear_nat_le_real_logb (by decide) (by decide)⟩
  · obtain ⟨r, C, pc, prog, hnw, h⟩ := all_covers_sublinear_time
    obtain ⟨y, steps, outPtr, aps, hruns, hhalt, hrep, hlen, _, _, hst⟩ :=
      h T 2 10 (by decide) (by decide) hT_lt hw hσw
    exact ⟨r, C, pc, prog, hnw, y, steps, outPtr, aps, hruns, hhalt, hrep, hlen, hst⟩
  · obtain ⟨r, C, pc, prog, hnw, h⟩ := short_covers_sublinear_time
    obtain ⟨y, steps, outPtr, aps, hruns, hhalt, hrep, _, _, _, hst⟩ :=
      h T 2 10 (by decide) (by decide) hT_lt hw hσw
    exact ⟨r, C, pc, prog, hnw, y, steps, outPtr, aps, hruns, hhalt, hrep, hst⟩
  · obtain ⟨r, C, pc, prog, hnw, h⟩ := long_covers_sublinear_time
    obtain ⟨y, steps, outPtr, aps, hruns, hhalt, hrep, _, _, _, hst⟩ :=
      h T 2 10 (by decide) (by decide) hT_lt hw hσw
    exact ⟨r, C, pc, prog, hnw, y, steps, outPtr, aps, hruns, hhalt, hrep, hst⟩
  · obtain ⟨r, C, pc, prog, hnw, h⟩ := covers_to_packed_bool_array
    let aps : List ArithProg := [⟨3, 0, 1⟩, ⟨8, 0, 1⟩]
    obtain ⟨y, steps, outPtr, hruns, hhalt, hbits, hst⟩ :=
      h 8 10 aps (by decide) (by decide) (by decide)
        (by
          intro ap hap
          simp only [aps, List.mem_cons, List.not_mem_nil, or_false] at hap
          rcases hap with rfl | rfl <;> decide)
        (by decide)
    have hb3 : readPacked outPtr 1 10 y.mem 2 = 1 :=
      (hbits 3 (by decide) (by decide)).mpr ⟨⟨3, 0, 1⟩, by simp [aps], by decide⟩
    have hb8 : readPacked outPtr 1 10 y.mem 7 = 1 :=
      (hbits 8 (by decide) (by decide)).mpr ⟨⟨8, 0, 1⟩, by simp [aps], by decide⟩
    exact ⟨r, C, pc, prog, hnw, y, steps, outPtr, hruns, hhalt, hb3, hb8, hst⟩
  · obtain ⟨r, Q_time, C_space, prog, hnw, h⟩ := cover_array_sublinear_ds
    obtain ⟨ds, hlen, hq⟩ := h T 2 10 (by decide) hw
    obtain ⟨t, hexec, ht⟩ := hq 8 (by decide) (by decide)
    rw [hca8] at hexec
    exact ⟨r, Q_time, C_space, prog, hnw, ds, hlen, t, hexec, ht⟩

/-- Joint non-vacuity witness for all PILLAR headline theorems (`\label{thm:main2}` and
`main.tex:331-333`): exhibits concrete `FreeM PillarOp` algorithms satisfying the exact correctness
hypotheses of `pillar_superprimitive_lower_bound`, `pillar_prefix_cover_lower_bound`, and
`pillar_shortest_cover_lower_bound`, plus a concrete instantiation of
`pillar_longCovers_upper_bound`. -/
theorem headline_pillar_witness :
    (∃ alg : ℕ → FreeM PillarOp Bool,
      (∀ T : List Bool, 0 < T.length →
        (alg T.length).eval (pillarOracle [T]) = decide (IsSuperprimitive T)) ∧
      ∃ n ≥ 100, ∃ T : List Bool, T.length = n ∧
        (n : ℝ) / (540 * Real.log (n : ℝ)) ≤ ((alg n).countQueries (pillarOracle [T]) : ℝ)) ∧
    (∃ alg : ℕ → ℕ → FreeM PillarOp Bool,
      (∀ (T : List Bool) (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ T.length →
        (alg T.length ℓ).eval (pillarOracle [T]) = decide (IsCover (T.take ℓ) T)) ∧
      ∃ n ≥ 100, ∃ T : List Bool, T.length = n ∧ ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ n ∧
        (n : ℝ) / (540 * Real.log (n : ℝ)) ≤ ((alg n ℓ).countQueries (pillarOracle [T]) : ℝ)) ∧
    (∃ alg : ℕ → FreeM PillarOp ℕ,
      (∀ T : List Bool, 0 < T.length →
        (alg T.length).eval (pillarOracle [T]) = shortestCoverLen T) ∧
      ∃ n ≥ 100, ∃ T : List Bool, T.length = n ∧
        (n : ℝ) / (540 * Real.log (n : ℝ)) ≤ ((alg n).countQueries (pillarOracle [T]) : ℝ)) ∧
    (([3, 5, 10].map fun ℓ ↦ (pillarFindOccs 16 ℓ).countQueries (pillarOracle [])).sum ≤
      8 * 16 / 2 + 2 * (Nat.log 2 16 + 1)) := by
  let algSp : ℕ → FreeM PillarOp Bool := fun n ↦ (fun T ↦ decide (IsSuperprimitive T)) <$>
    pillarReadAll n
  let algCov : ℕ → ℕ → FreeM PillarOp Bool := fun n ℓ ↦
    (fun T ↦ decide (IsCover (T.take ℓ) T)) <$> pillarReadAll n
  let algSc : ℕ → FreeM PillarOp ℕ := fun n ↦ shortestCoverLen <$> pillarReadAll n
  have hSp : ∀ T : List Bool, 0 < T.length →
      (algSp T.length).eval (pillarOracle [T]) = decide (IsSuperprimitive T) := fun T _ ↦ by
    simp [algSp, FreeM.eval_map, eval_pillarReadAll]
  have hCov : ∀ (T : List Bool) (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ T.length →
      (algCov T.length ℓ).eval (pillarOracle [T]) = decide (IsCover (T.take ℓ) T) :=
    fun T ℓ _ _ ↦ by simp [algCov, FreeM.eval_map, eval_pillarReadAll]
  have hSc : ∀ T : List Bool, 0 < T.length →
      (algSc T.length).eval (pillarOracle [T]) = shortestCoverLen T := fun T _ ↦ by
    simp [algSc, FreeM.eval_map, eval_pillarReadAll]
  refine ⟨⟨algSp, hSp, pillar_superprimitive_lower_bound algSp hSp 100⟩,
    ⟨algCov, hCov, pillar_prefix_cover_lower_bound algCov hCov 100⟩,
    ⟨algSc, hSc, pillar_shortest_cover_lower_bound algSc hSc 100⟩, ?_⟩
  refine pillar_longCovers_upper_bound (n := 16) (c := 2) (by decide) [3, 5, 10] ?_ ?_ ?_
  · intro j
    by_cases hj : j ≤ 4
    · interval_cases j <;> decide
    · have h16 : 16 < 2 ^ j :=
        lt_of_lt_of_le (show 16 < 2 ^ 5 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      have hnil :
          ([3, 5, 10].filter fun ℓ ↦ decide (2 ^ j ≤ ℓ) && decide (ℓ < 2 ^ (j + 1))) = [] := by
        simp [List.filter_eq_nil_iff]; omega
      simp [hnil]
  · intro ℓ hℓ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with rfl | rfl | rfl <;> omega
  · intro ℓ hℓ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with rfl | rfl | rfl <;> omega

/-- Concrete witness for the Fibonacci cover-array results (`\label{thm:fib}`, and
Figure 1 of `main.tex:115-141`) on `Fib_7` (`|Fib_7| = 21`). -/
theorem headline_fibonacci_witness :
    fibLen 7 = 21 ∧
    coverArray (fibWord 7) 21 = 3 ∧
    coverArray (fibWord 7) 20 = 20 ∧
    coverArray (fibWord 7) 17 = 9 ∧
    coverArray (fibWord 7) 18 = 5 ∧
    coverArray (fibWord 7) 18 + 1 ≠ coverArray (fibWord 7) 19 ∧
    7 ≤ ((Finset.Icc 1 (fibLen 7)).image (coverArray (fibWord 7))).card ∧
    ((Finset.Icc 1 (fibLen 7)).image (coverArray (fibWord 7))).card ≤ 14 := by
  obtain ⟨_, hodd, _, hsub, _, hrec⟩ := fib_coverArray_theorem
  obtain ⟨_, hlo, hhi⟩ := fib_coverArray_distinct_and_superprimitive_theta (m := 7) (by decide)
  have hnc := fib_coverArray_no_consecutive (m := 7) (ℓ := 18) (by decide) (by decide) (by decide)
  refine ⟨by decide, ?_, ?_, ?_, ?_, hnc, hlo, hhi⟩
  · rw [show (21 : ℕ) = fibLen 7 by decide, coverArray_fibWord_eq (by decide) le_rfl]
    exact hodd 7 (by decide) (by decide)
  · rw [coverArray_fibWord_eq (by decide) (by decide)]
    exact hsub 7 (by decide)
  · rw [coverArray_fibWord_eq (by decide) (by decide)]
    rw [hrec 6 17 (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [coverArray_fibWord_eq (by decide) (by decide)]
    rw [hrec 6 18 (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide

end Papers.arxiv_2409_14559

end
