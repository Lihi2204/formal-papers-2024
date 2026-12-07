module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Kees van Berkel, "Proof Theory
   and Decision Procedures for Deontic STIT Logics", arXiv:2402.03148 (v2),
   https://arxiv.org/abs/2402.03148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03148.StabilityModel

/-!
# Unguarded Proof-Search Loop and Literal Algorithm Counterexamples

Formalizes three results on Section 5 (`proofsearch_new.tex`) of Lyon and van Berkel
(`arXiv:2402.03148v2`), under standard Lean axioms:

1. **Unguarded non-termination (`fig:loop`)**: explicit unbounded proof-search threads for
   `◇[0]p ∨ ◇[1]q` in `G3DS_2^2` without loop checking.
2. **Literal `Prove_n^k` non-termination**: faithful transition system `LitProveStep` for literal
   `alg:ProveDSk-logical` (`proofsearch_new.tex:502-628`) together with an infinite step-by-step
   execution on `◇[0]p ∨ ◇[1]q` (`n = 2, k = 0`) with unboundedly many labels, `stitlc` steps,
   and `IoaOp` steps, refuting literal `lem:termination-label-intro` (4–5) and
   `thm:termination-prove`.
3. **Literal Truth Lemma counterexample**: an explicit `n = 1, k = 0` thread to a literally
   stable sequent whose literal stability model satisfies `(1, [0]¬p) ∈ Γ` and the root formula
   `◇[0]¬p ∨ ◇[0]q ∨ □[0]q`, refuting the literal Truth Lemma of `thm:correctness-prove` (ii).

## Main declarations
- `Papers.arxiv_2402_03148.loopFormula`, `unguardedLoopThread`, `unguardedLoop_unbounded`.
- `Papers.arxiv_2402_03148.LitSearchState`, `LitProveStep`, `litProve_nonterminating`.
- `Papers.arxiv_2402_03148.litCounterFormula`, `litCounterThread`, `litCounter_isStable`,
  `litCounter_falsifies_truth_lemma`.

## Source correspondence
- `proofsearch_new.tex` (`alg:ProveDSk-logical`, `thm:correctness-prove`,
  `lem:termination-label-intro`, `thm:termination-prove`, `fig:loop`, lines 498–988).
-/

namespace Papers.arxiv_2402_03148

public section

/-! ### Part 1: `fig:loop` — Unguarded Proof-Search Non-Termination -/

/-- The formula `◇[0]p ∨ ◇[1]q` (`◇[1]p ∨ ◇[2]q` in 1-indexed source notation) used in
`fig:loop` (`proofsearch_new.tex:893`) and in the literal `Prove_2^0` non-termination proof. -/
def loopFormula : Formula 2 :=
  .or (.dia (.agBox 0 (.var 0))) (.dia (.agBox 1 (.var 1)))

theorem loopFormula_def :
    loopFormula = .or (.dia (.agBox 0 (.var 0))) (.dia (.agBox 1 (.var 1))) := by rfl

private abbrev box0p : Formula 2 := .agBox 0 (.var 0)
private abbrev box1q : Formula 2 := .agBox 1 (.var 1)
private abbrev dia0p : Formula 2 := .dia box0p
private abbrev dia1q : Formula 2 := .dia box1q

private structure UnguardedStage (m : ℕ) where
  seq : Sequent 2
  thread : Thread 2 2 (Sequent.singleton 2 0 loopFormula) seq ∅
  labels_eq : seq.labels = Finset.range (m + 3)
  ref_all : ∀ x < m + 3, ∀ i : Fin 2, (i, x, x) ∈ seq.rel
  dia0_mem : (0, dia0p) ∈ seq.gamma
  dia1_mem : (0, dia1q) ∈ seq.gamma
  boxes_mem : ∀ x < m + 3, (x, box0p) ∈ seq.gamma ∧ (x, box1q) ∈ seq.gamma
  height_ge : m ≤ thread.height

private def unguardedTip (m : ℕ) : ℕ := if m = 0 then 1 else m + 2

private theorem unguardedTip_lt (m : ℕ) : unguardedTip m < m + 3 := by
  unfold unguardedTip; split_ifs <;> omega

private def unguardedBase : UnguardedStage 0 := by
  let s0 : Sequent 2 := Sequent.singleton 2 0 loopFormula
  have h0_0 : 0 ∈ s0.labels :=
    Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨loopFormula, by simp [s0]⟩)))
  let s1 : Sequent 2 := ⟨insert (0, 0, 0) s0.rel, s0.ideal, s0.gamma⟩
  let t1 : Thread 2 2 s0 s1 ∅ :=
    Thread.nil.snoc .nonGen (.nonGen (.ref 0 0 h0_0))
  have h0_1 : 0 ∈ s1.labels := Sequent.labels_mono t1.subset h0_0
  let s2 : Sequent 2 := ⟨insert (1, 0, 0) s1.rel, s1.ideal, s1.gamma⟩
  let t2 : Thread 2 2 s0 s2 ∅ :=
    t1.snoc .nonGen (.nonGen (.ref 1 0 h0_1))
  have hloop2 : (0, loopFormula) ∈ s2.gamma := Sequent.subset_gamma t2.subset (by simp [s0])
  let s3 : Sequent 2 := ⟨s2.rel, s2.ideal, insert (0, dia0p) (insert (0, dia1q) s2.gamma)⟩
  let t3 : Thread 2 2 s0 s3 ∅ :=
    t2.snoc .nonGen (.nonGen (.disR 0 dia0p dia1q hloop2))
  have hdia0_3 : (0, dia0p) ∈ s3.gamma := Finset.mem_insert_self _ _
  have h0_3 : 0 ∈ s3.labels := Sequent.labels_mono t3.subset h0_0
  let s4 : Sequent 2 := ⟨s3.rel, s3.ideal, insert (0, box0p) s3.gamma⟩
  let t4 : Thread 2 2 s0 s4 ∅ :=
    t3.snoc .nonGen (.nonGen (.diaR 0 0 box0p hdia0_3 h0_3))
  have hdia1_4 : (0, dia1q) ∈ s4.gamma :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h0_4 : 0 ∈ s4.labels := Sequent.labels_mono t4.subset h0_0
  let s5 : Sequent 2 := ⟨s4.rel, s4.ideal, insert (0, box1q) s4.gamma⟩
  let t5 : Thread 2 2 s0 s5 ∅ :=
    t4.snoc .nonGen (.nonGen (.diaR 0 0 box1q hdia1_4 h0_4))
  have hlab5 : ∀ x, x ∈ s5.labels ↔ x = 0 := by
    intro x
    rw [(NonGenStep.diaR (k := 2) 0 0 box1q hdia1_4 h0_4).labels_eq,
        (NonGenStep.diaR (k := 2) 0 0 box0p hdia0_3 h0_3).labels_eq,
        (NonGenStep.disR (k := 2) 0 dia0p dia1q hloop2).labels_eq,
        (NonGenStep.ref (k := 2) 1 0 h0_1).labels_eq,
        (NonGenStep.ref (k := 2) 0 0 h0_0).labels_eq,
        Sequent.mem_labels_iff]
    simp [s0]
  have h1_n5 : 1 ∉ s5.labels := by rw [hlab5]; omega
  have hbox0_5 : (0, box0p) ∈ s5.gamma := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let s6 : Sequent 2 := ⟨insert (0, 0, 1) s5.rel, s5.ideal, insert (1, .var 0) s5.gamma⟩
  let t6 : Thread 2 2 s0 s6 ∅ :=
    t5.snoc (.agBoxR 0 0 1 (.var 0))
      (.agBoxR 0 0 1 (.var 0) hbox0_5 (by simp) h1_n5 (by simp))
  have h1_6 : 1 ∈ s6.labels := mem_labels_insert_gamma.mpr (Or.inl rfl)
  let s7 : Sequent 2 := ⟨insert (0, 1, 1) s6.rel, s6.ideal, s6.gamma⟩
  let t7 : Thread 2 2 s0 s7 ∅ := t6.snoc .nonGen (.nonGen (.ref 0 1 h1_6))
  have h1_7 : 1 ∈ s7.labels :=
    Sequent.labels_mono (NonGenStep.ref (k := 2) 0 1 h1_6).subset h1_6
  let s8 : Sequent 2 := ⟨insert (1, 1, 1) s7.rel, s7.ideal, s7.gamma⟩
  let t8 : Thread 2 2 s0 s8 ∅ := t7.snoc .nonGen (.nonGen (.ref 1 1 h1_7))
  have h01_8 : ((0 : Fin 2), 0, 1) ∈ s8.rel := by simp [s8, s7, s6]
  have h00_8 : ((0 : Fin 2), 0, 0) ∈ s8.rel := by simp [s8, s7, s6, s5, s4, s3, s2, s1]
  let s9 : Sequent 2 := ⟨insert (0, 1, 0) s8.rel, s8.ideal, s8.gamma⟩
  let t9 : Thread 2 2 s0 s9 ∅ := t8.snoc .nonGen (.nonGen (.euc 0 0 1 0 h01_8 h00_8))
  have hdia0_9 : (0, dia0p) ∈ s9.gamma := by simp [s9, s8, s7, s6, s5, s4, s3]
  have h1_9 : 1 ∈ s9.labels := Sequent.labels_mono
    (Sequent.subset_trans (NonGenStep.ref (k := 2) 1 1 h1_7).subset
      (NonGenStep.euc (k := 2) 0 0 1 0 h01_8 h00_8).subset) h1_7
  let s10 : Sequent 2 := ⟨s9.rel, s9.ideal, insert (1, box0p) s9.gamma⟩
  let t10 : Thread 2 2 s0 s10 ∅ := t9.snoc .nonGen (.nonGen (.diaR 0 1 box0p hdia0_9 h1_9))
  have hdia1_10 : (0, dia1q) ∈ s10.gamma := by simp [s10, s9, s8, s7, s6, s5, s4, s3]
  have h1_10 : 1 ∈ s10.labels :=
    Sequent.labels_mono (NonGenStep.diaR (k := 2) 0 1 box0p hdia0_9 h1_9).subset h1_9
  let s11 : Sequent 2 := ⟨s10.rel, s10.ideal, insert (1, box1q) s10.gamma⟩
  let t11 : Thread 2 2 s0 s11 ∅ := t10.snoc .nonGen (.nonGen (.diaR 0 1 box1q hdia1_10 h1_10))
  have hlab11 : ∀ x, x ∈ s11.labels ↔ x = 0 ∨ x = 1 := by
    intro x
    rw [(NonGenStep.diaR (k := 2) 0 1 box1q hdia1_10 h1_10).labels_eq,
        (NonGenStep.diaR (k := 2) 0 1 box0p hdia0_9 h1_9).labels_eq,
        (NonGenStep.euc (k := 2) 0 0 1 0 h01_8 h00_8).labels_eq,
        (NonGenStep.ref (k := 2) 1 1 h1_7).labels_eq,
        (NonGenStep.ref (k := 2) 0 1 h1_6).labels_eq,
        mem_labels_insert_gamma, mem_labels_insert_rel, hlab5]
    omega
  have h2_n11 : 2 ∉ s11.labels := by rw [hlab11]; omega
  have hbox1_11 : (0, box1q) ∈ s11.gamma := by simp [s11, s10, s9, s8, s7, s6, s5]
  let s12 : Sequent 2 := ⟨insert (1, 0, 2) s11.rel, s11.ideal, insert (2, .var 1) s11.gamma⟩
  let t12 : Thread 2 2 s0 s12 ∅ :=
    t11.snoc (.agBoxR 1 0 2 (.var 1))
      (.agBoxR 1 0 2 (.var 1) hbox1_11 (by simp) h2_n11 (by simp))
  have h2_12 : 2 ∈ s12.labels := mem_labels_insert_gamma.mpr (Or.inl rfl)
  let s13 : Sequent 2 := ⟨insert (0, 2, 2) s12.rel, s12.ideal, s12.gamma⟩
  let t13 : Thread 2 2 s0 s13 ∅ := t12.snoc .nonGen (.nonGen (.ref 0 2 h2_12))
  have h2_13 : 2 ∈ s13.labels :=
    Sequent.labels_mono (NonGenStep.ref (k := 2) 0 2 h2_12).subset h2_12
  let s14 : Sequent 2 := ⟨insert (1, 2, 2) s13.rel, s13.ideal, s13.gamma⟩
  let t14 : Thread 2 2 s0 s14 ∅ := t13.snoc .nonGen (.nonGen (.ref 1 2 h2_13))
  have h02_14 : ((1 : Fin 2), 0, 2) ∈ s14.rel := by simp [s14, s13, s12]
  have h00_14 : ((1 : Fin 2), 0, 0) ∈ s14.rel := by
    simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2]
  let s15 : Sequent 2 := ⟨insert (1, 2, 0) s14.rel, s14.ideal, s14.gamma⟩
  let t15 : Thread 2 2 s0 s15 ∅ := t14.snoc .nonGen (.nonGen (.euc 1 0 2 0 h02_14 h00_14))
  have hdia0_15 : (0, dia0p) ∈ s15.gamma := by
    simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]
  have h2_15 : 2 ∈ s15.labels := Sequent.labels_mono
    (Sequent.subset_trans (NonGenStep.ref (k := 2) 1 2 h2_13).subset
      (NonGenStep.euc (k := 2) 1 0 2 0 h02_14 h00_14).subset) h2_13
  let s16 : Sequent 2 := ⟨s15.rel, s15.ideal, insert (2, box0p) s15.gamma⟩
  let t16 : Thread 2 2 s0 s16 ∅ := t15.snoc .nonGen (.nonGen (.diaR 0 2 box0p hdia0_15 h2_15))
  have hdia1_16 : (0, dia1q) ∈ s16.gamma := by
    simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]
  have h2_16 : 2 ∈ s16.labels :=
    Sequent.labels_mono (NonGenStep.diaR (k := 2) 0 2 box0p hdia0_15 h2_15).subset h2_15
  let s17 : Sequent 2 := ⟨s16.rel, s16.ideal, insert (2, box1q) s16.gamma⟩
  let t17 : Thread 2 2 s0 s17 ∅ := t16.snoc .nonGen (.nonGen (.diaR 0 2 box1q hdia1_16 h2_16))
  refine ⟨s17, t17, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _⟩
  · ext x
    rw [(NonGenStep.diaR (k := 2) 0 2 box1q hdia1_16 h2_16).labels_eq,
        (NonGenStep.diaR (k := 2) 0 2 box0p hdia0_15 h2_15).labels_eq,
        (NonGenStep.euc (k := 2) 1 0 2 0 h02_14 h00_14).labels_eq,
        (NonGenStep.ref (k := 2) 1 2 h2_13).labels_eq,
        (NonGenStep.ref (k := 2) 0 2 h2_12).labels_eq,
        mem_labels_insert_gamma, mem_labels_insert_rel, hlab11, Finset.mem_range]
    omega
  · intro x hx i
    match i with
    | ⟨0, _⟩ =>
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
        simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    | ⟨1, _⟩ =>
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
        simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
  · simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]
  · simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]
  · intro x hx
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
      simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]

private def unguardedStep {m : ℕ} (st : UnguardedStage m) : UnguardedStage (m + 1) := by
  let tip := unguardedTip m
  have htip_lt : tip < m + 3 := unguardedTip_lt m
  let ag : Fin 2 := if m % 2 = 0 then 1 else 0
  let otherAg : Fin 2 := if m % 2 = 0 then 0 else 1
  let atom : Formula 2 := if m % 2 = 0 then .var 1 else .var 0
  have htip_box : (tip, .agBox ag atom) ∈ st.seq.gamma := by
    by_cases h : m % 2 = 0
    · simp only [ag, atom, h, ↓reduceIte]; exact (st.boxes_mem tip htip_lt).2
    · simp only [ag, atom, h, ↓reduceIte]; exact (st.boxes_mem tip htip_lt).1
  have hfresh : m + 3 ∉ st.seq.labels := by rw [st.labels_eq, Finset.mem_range]; omega
  let s1 : Sequent 2 :=
    ⟨insert (ag, tip, m + 3) st.seq.rel, st.seq.ideal, insert (m + 3, atom) st.seq.gamma⟩
  let t1 : Thread 2 2 (Sequent.singleton 2 0 loopFormula) s1 ∅ :=
    st.thread.snoc (.agBoxR ag tip (m + 3) atom)
      (.agBoxR ag tip (m + 3) atom htip_box (by simp) hfresh (by simp))
  have hnew1 : m + 3 ∈ s1.labels := mem_labels_insert_gamma.mpr (Or.inl rfl)
  let s2 : Sequent 2 := ⟨insert (0, m + 3, m + 3) s1.rel, s1.ideal, s1.gamma⟩
  let t2 : Thread 2 2 _ s2 ∅ := t1.snoc .nonGen (.nonGen (.ref 0 (m + 3) hnew1))
  have hnew2 : m + 3 ∈ s2.labels :=
    Sequent.labels_mono (NonGenStep.ref (k := 2) 0 (m + 3) hnew1).subset hnew1
  let s3 : Sequent 2 := ⟨insert (1, m + 3, m + 3) s2.rel, s2.ideal, s2.gamma⟩
  let t3 : Thread 2 2 _ s3 ∅ := t2.snoc .nonGen (.nonGen (.ref 1 (m + 3) hnew2))
  have htip_new3 : (ag, tip, m + 3) ∈ s3.rel := by simp [s3, s2, s1]
  have htip_ref3 : (ag, tip, tip) ∈ s3.rel :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (st.ref_all tip htip_lt ag)))
  let s4 : Sequent 2 := ⟨insert (ag, m + 3, tip) s3.rel, s3.ideal, s3.gamma⟩
  let t4 : Thread 2 2 _ s4 ∅ :=
    t3.snoc .nonGen (.nonGen (.euc ag tip (m + 3) tip htip_new3 htip_ref3))
  have hlab4 : ∀ x, x ∈ s4.labels ↔ x < m + 4 := by
    intro x
    rw [(NonGenStep.euc (k := 2) ag tip (m + 3) tip htip_new3 htip_ref3).labels_eq,
        (NonGenStep.ref (k := 2) 1 (m + 3) hnew2).labels_eq,
        (NonGenStep.ref (k := 2) 0 (m + 3) hnew1).labels_eq,
        mem_labels_insert_gamma, mem_labels_insert_rel, st.labels_eq, Finset.mem_range]
    omega
  let tup : Fin 3 → ℕ := fun r ↦
    match r with
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => tip
    | ⟨2, _⟩ => m + 3
  have htup_mem : ∀ r : Fin 3, tup r ∈ s4.labels := by
    intro r; rw [hlab4]
    match r with
    | ⟨0, _⟩ => dsimp [tup]; omega
    | ⟨1, _⟩ => dsimp [tup]; omega
    | ⟨2, _⟩ => dsimp [tup]; omega
  let s5 : Sequent 2 := ⟨insert (otherAg, tup 0, tup 1) s4.rel, s4.ideal, s4.gamma⟩
  let t5 : Thread 2 2 _ s5 ∅ :=
    t4.snoc .nonGen (.nonGen (.apc (by omega : 0 < 2) otherAg tup htup_mem 0 1 (by decide)))
  have h2tip5 : (otherAg, 2, tip) ∈ s5.rel := Finset.mem_insert_self _ _
  have h22_5 : (otherAg, 2, 2) ∈ s5.rel :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (st.ref_all 2 (by omega) otherAg)))))
  let s6 : Sequent 2 := ⟨insert (otherAg, tip, 2) s5.rel, s5.ideal, s5.gamma⟩
  let t6 : Thread 2 2 _ s6 ∅ :=
    t5.snoc .nonGen (.nonGen (.euc otherAg 2 tip 2 h2tip5 h22_5))
  have hdia0_6 : (0, dia0p) ∈ s6.gamma := Finset.mem_insert_of_mem st.dia0_mem
  have hnew6 : m + 3 ∈ s6.labels := by
    rw [(NonGenStep.euc (k := 2) otherAg 2 tip 2 h2tip5 h22_5).labels_eq,
        (NonGenStep.apc (k := 2) (by omega) otherAg tup htup_mem 0 1 (by decide)).labels_eq,
        hlab4]
    omega
  let s7 : Sequent 2 := ⟨s6.rel, s6.ideal, insert (m + 3, box0p) s6.gamma⟩
  let t7 : Thread 2 2 _ s7 ∅ := t6.snoc .nonGen (.nonGen (.diaR 0 (m + 3) box0p hdia0_6 hnew6))
  have hdia1_7 : (0, dia1q) ∈ s7.gamma :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem st.dia1_mem)
  have hnew7 : m + 3 ∈ s7.labels :=
    Sequent.labels_mono (NonGenStep.diaR (k := 2) 0 (m + 3) box0p hdia0_6 hnew6).subset hnew6
  let s8 : Sequent 2 := ⟨s7.rel, s7.ideal, insert (m + 3, box1q) s7.gamma⟩
  let t8 : Thread 2 2 _ s8 ∅ := t7.snoc .nonGen (.nonGen (.diaR 0 (m + 3) box1q hdia1_7 hnew7))
  refine ⟨s8, t8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [(NonGenStep.diaR (k := 2) 0 (m + 3) box1q hdia1_7 hnew7).labels_eq,
        (NonGenStep.diaR (k := 2) 0 (m + 3) box0p hdia0_6 hnew6).labels_eq,
        (NonGenStep.euc (k := 2) otherAg 2 tip 2 h2tip5 h22_5).labels_eq,
        (NonGenStep.apc (k := 2) (by omega) otherAg tup htup_mem 0 1 (by decide)).labels_eq,
        hlab4, Finset.mem_range]
  · intro x hx i
    by_cases hxm : x = m + 3
    · subst hxm
      match i with
      | ⟨0, _⟩ => simp [s8, s7, s6, s5, s4, s3, s2]
      | ⟨1, _⟩ => simp [s8, s7, s6, s5, s4, s3]
    · have hlt : x < m + 3 := by omega
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (st.ref_all x hlt i))))))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem st.dia0_mem))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem st.dia1_mem))
  · intro x hx
    by_cases hxm : x = m + 3
    · subst hxm
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩
    · have hlt : x < m + 3 := by omega
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (st.boxes_mem x hlt).1)),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (st.boxes_mem x hlt).2))⟩
  · have hge := st.height_ge
    simp only [t8, t7, t6, t5, t4, t3, t2, t1, Thread.height_snoc]
    omega

private def unguardedLoopStage : (m : ℕ) → UnguardedStage m
  | 0 => unguardedBase
  | m + 1 => unguardedStep (unguardedLoopStage m)

/-- Explicit unguarded proof-search thread family for `◇[0]p ∨ ◇[1]q` in `G3DS_2^2`
(`fig:loop`, `proofsearch_new.tex:822-988`). -/
def unguardedLoopThread (m : ℕ) :
    Σ (Λ : Sequent 2) (ioa : Finset ℕ), Thread 2 2 (Sequent.singleton 2 0 loopFormula) Λ ioa :=
  ⟨(unguardedLoopStage m).seq, ∅, (unguardedLoopStage m).thread⟩

theorem unguardedLoopThread_labels (m : ℕ) :
    (unguardedLoopThread m).1.labels = Finset.range (m + 3) :=
  (unguardedLoopStage m).labels_eq

theorem unguardedLoopThread_graph_card (m : ℕ) :
    (unguardedLoopThread m).1.toGraph.vertices.card = m + 3 := by
  rw [Sequent.toGraph_vertices, unguardedLoopThread_labels, Finset.card_range]

/-- Unguarded proof search for `◇[0]p ∨ ◇[1]q` in `G3DS_2^2` produces threads of unbounded
height and unboundedly many labels (`fig:loop`, `proofsearch_new.tex:889-988`). -/
theorem unguardedLoop_unbounded :
    ∀ M : ℕ, ∃ (Λ : Sequent 2) (ioa : Finset ℕ)
      (t : Thread 2 2 (Sequent.singleton 2 0 loopFormula) Λ ioa),
      M ≤ t.height ∧ M ≤ Λ.labels.card := by
  intro M
  refine ⟨(unguardedLoopStage M).seq, ∅, (unguardedLoopStage M).thread,
    (unguardedLoopStage M).height_ge, ?_⟩
  rw [(unguardedLoopStage M).labels_eq, Finset.card_range]
  omega

/-! ### Part 3: Literal Truth Lemma Counterexample (`n = 1, k = 0`) -/

/-- The formula `◇[0]¬p ∨ (◇[0]q ∨ □[0]q)` witnessing that literal `IsStable` and
`litStabilityModel` violate the Truth Lemma of `thm:correctness-prove` (ii)
(`proofsearch_new.tex:719-760`) when an indirectly blocked label (`5`) supplies the sole
relational witness to an unblocked label's `[0]¬p` obligation. -/
def litCounterFormula : Formula 1 :=
  .or (.dia (.agBox 0 (.nvar 0))) (.or (.dia (.agBox 0 (.var 1))) (.box (.agBox 0 (.var 1))))

theorem litCounterFormula_def :
    litCounterFormula =
      .or (.dia (.agBox 0 (.nvar 0))) (.or (.dia (.agBox 0 (.var 1))) (.box (.agBox 0 (.var 1)))) :=
  by rfl

private abbrev ceNP : Formula 1 := .nvar 0
private abbrev ceQ : Formula 1 := .var 1
private abbrev ceBNP : Formula 1 := .agBox 0 ceNP
private abbrev ceBQ : Formula 1 := .agBox 0 ceQ
private abbrev ceDNP : Formula 1 := .dia ceBNP
private abbrev ceDQ : Formula 1 := .dia ceBQ
private abbrev ceBBQ : Formula 1 := .box ceBQ
private abbrev ceSubOr : Formula 1 := .or ceDQ ceBBQ

private def ceC0 : Finset ℕ := {0, 4, 6, 7}
private def ceC1 : Finset ℕ := {1, 2, 3, 5, 8}
private def ceC2 : Finset ℕ := {9, 10, 11, 12}

private structure CeStepPack (w₀ : ℕ) (φ₀ : Formula 1) (Λ₀ : Sequent 1) (ioa : Finset ℕ)
    (T₀ : GenTree) (P_rel : Fin 1 × ℕ × ℕ → Prop) (P_gamma : ℕ × Formula 1 → Prop) where
  seq : Sequent 1
  thread : Thread 1 0 (Sequent.singleton 1 w₀ φ₀) seq ioa
  rel_iff : ∀ e, e ∈ seq.rel ↔ e ∈ Λ₀.rel ∨ P_rel e
  ideal_eq : seq.ideal = Λ₀.ideal
  gamma_iff : ∀ p, p ∈ seq.gamma ↔ p ∈ Λ₀.gamma ∨ P_gamma p
  tree_eq : thread.genTree = T₀

private def addEucList {w₀ : ℕ} {φ₀ : Formula 1} {Λ : Sequent 1} {ioa : Finset ℕ}
    (t : Thread 1 0 (Sequent.singleton 1 w₀ φ₀) Λ ioa) (c : ℕ) :
    (ps : List (ℕ × ℕ)) →
    (∀ p ∈ ps, ((0 : Fin 1), c, p.1) ∈ Λ.rel ∧ ((0 : Fin 1), c, p.2) ∈ Λ.rel) →
    CeStepPack w₀ φ₀ Λ ioa t.genTree
      (fun e ↦ ∃ p ∈ ps, e = ((0 : Fin 1), p.1, p.2)) (fun _ ↦ False)
  | [], _ =>
    ⟨Λ, t, fun e ↦ by simp, rfl, fun p ↦ by simp, rfl⟩
  | p :: ps, hps => by
    have hp := hps p (by simp)
    let Λ1 : Sequent 1 := ⟨insert ((0 : Fin 1), p.1, p.2) Λ.rel, Λ.ideal, Λ.gamma⟩
    let t1 : Thread 1 0 (Sequent.singleton 1 w₀ φ₀) Λ1 ioa :=
      t.snoc .nonGen (.nonGen (.euc 0 c p.1 p.2 hp.1 hp.2))
    have hps' : ∀ q ∈ ps, ((0 : Fin 1), c, q.1) ∈ Λ1.rel ∧ ((0 : Fin 1), c, q.2) ∈ Λ1.rel :=
      fun q hq ↦ ⟨Finset.mem_insert_of_mem (hps q (by simp [hq])).1,
        Finset.mem_insert_of_mem (hps q (by simp [hq])).2⟩
    let r := addEucList t1 c ps hps'
    refine ⟨r.seq, r.thread, fun e ↦ ?_, r.ideal_eq, fun x ↦ ?_, ?_⟩
    · rw [r.rel_iff]; simp only [Λ1, Finset.mem_insert, List.mem_cons, exists_eq_or_imp]; tauto
    · rw [r.gamma_iff]
    · rw [r.tree_eq, Thread.genTree_snoc_nonGen]

private def addDiaList {w₀ : ℕ} {φ₀ : Formula 1} {Λ : Sequent 1} {ioa : Finset ℕ}
    (t : Thread 1 0 (Sequent.singleton 1 w₀ φ₀) Λ ioa) (w : ℕ) (φ : Formula 1)
    (hw : (w, .dia φ) ∈ Λ.gamma) :
    (us : List ℕ) → (∀ u ∈ us, u ∈ Λ.labels) →
    CeStepPack w₀ φ₀ Λ ioa t.genTree (fun _ ↦ False) (fun p ↦ ∃ u ∈ us, p = (u, φ))
  | [], _ =>
    ⟨Λ, t, fun e ↦ by simp, rfl, fun p ↦ by simp, rfl⟩
  | u :: us, hus => by
    have hu := hus u (by simp)
    let Λ1 : Sequent 1 := ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩
    let t1 : Thread 1 0 (Sequent.singleton 1 w₀ φ₀) Λ1 ioa :=
      t.snoc .nonGen (.nonGen (.diaR w u φ hw hu))
    have hw1 : (w, .dia φ) ∈ Λ1.gamma := Finset.mem_insert_of_mem hw
    have hus1 : ∀ x ∈ us, x ∈ Λ1.labels := fun x hx ↦
      Sequent.labels_mono (NonGenStep.diaR (k := 0) w u φ hw hu).subset (hus x (by simp [hx]))
    let r := addDiaList t1 w φ hw1 us hus1
    refine ⟨r.seq, r.thread, fun e ↦ ?_, r.ideal_eq, fun p ↦ ?_, ?_⟩
    · rw [r.rel_iff]
    · rw [r.gamma_iff]; simp only [Λ1, Finset.mem_insert, List.mem_cons, exists_eq_or_imp]; tauto
    · rw [r.tree_eq, Thread.genTree_snoc_nonGen]

private def ceParentFn (x : ℕ) : Option ℕ :=
  match x with
  | 1 => some 0 | 2 => some 1 | 3 => some 2 | 5 => some 3
  | 4 => some 0 | 6 => some 0 | 9 => some 0 | 10 => some 9 | 11 => some 9
  | _ => none

private def allPairs (xs : List ℕ) : List (ℕ × ℕ) :=
  xs.flatMap (fun a ↦ xs.map (fun b ↦ (a, b)))

private theorem mem_allPairs_iff {xs : List ℕ} {p : ℕ × ℕ} :
    p ∈ allPairs xs ↔ p.1 ∈ xs ∧ p.2 ∈ xs := by
  simp only [allPairs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, rfl⟩

private structure CeSkeleton where
  seq : Sequent 1
  thread : Thread 1 0 (Sequent.singleton 1 0 litCounterFormula) seq ∅
  labels_iff : ∀ x, x ∈ seq.labels ↔ x ≤ 6 ∨ x = 9 ∨ x = 10 ∨ x = 11
  rel_sub : ∀ x y, ((0 : Fin 1), x, y) ∈ seq.rel →
    (x ∈ ceC0 ∧ y ∈ ceC0) ∨ (x ∈ ceC1 ∧ y ∈ ceC1) ∨ (x ∈ ceC2 ∧ y ∈ ceC2)
  rel_edges : ((0 : Fin 1), 0, 4) ∈ seq.rel ∧ ((0 : Fin 1), 0, 6) ∈ seq.rel ∧
    ((0 : Fin 1), 1, 2) ∈ seq.rel ∧ ((0 : Fin 1), 2, 3) ∈ seq.rel ∧
    ((0 : Fin 1), 3, 5) ∈ seq.rel ∧ ((0 : Fin 1), 9, 10) ∈ seq.rel ∧
    ((0 : Fin 1), 9, 11) ∈ seq.rel
  ideal_iff : ∀ x, ((0 : Fin 1), x) ∈ seq.ideal ↔ x = 9
  gamma_sub : ∀ x φ, (x, φ) ∈ seq.gamma →
    (x = 0 ∧ (φ = litCounterFormula ∨ φ = ceSubOr ∨ φ = ceDNP ∨ φ = ceDQ ∨ φ = ceBBQ)) ∨
    (x ≤ 12 ∧ (φ = ceBNP ∨ φ = ceBQ)) ∨
    ((x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 11) ∧ φ = ceQ) ∨
    ((x = 4 ∨ x = 5 ∨ x = 10) ∧ φ = ceNP)
  gamma_has : (0, litCounterFormula) ∈ seq.gamma ∧ (0, ceSubOr) ∈ seq.gamma ∧
    (0, ceDNP) ∈ seq.gamma ∧ (0, ceDQ) ∈ seq.gamma ∧ (0, ceBBQ) ∈ seq.gamma ∧
    (2, ceQ) ∈ seq.gamma ∧ (3, ceQ) ∈ seq.gamma ∧ (6, ceQ) ∈ seq.gamma ∧
    (11, ceQ) ∈ seq.gamma ∧ (4, ceNP) ∈ seq.gamma ∧ (5, ceNP) ∈ seq.gamma ∧
    (10, ceNP) ∈ seq.gamma
  tree_parent : ∀ x, thread.genTree.parent x = ceParentFn x

private def ceBuildSkeleton : CeSkeleton := by
  let s0 : Sequent 1 := Sequent.singleton 1 0 litCounterFormula
  have h0_0 : 0 ∈ s0.labels :=
    Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨litCounterFormula, by simp [s0]⟩)))
  have hcf0 : (0, litCounterFormula) ∈ s0.gamma := by simp [s0]
  let s1 : Sequent 1 := ⟨s0.rel, s0.ideal, insert (0, ceDNP) (insert (0, ceSubOr) s0.gamma)⟩
  let t1 : Thread 1 0 s0 s1 ∅ := Thread.nil.snoc .nonGen (.nonGen (.disR 0 ceDNP ceSubOr hcf0))
  have hsub1 : (0, ceSubOr) ∈ s1.gamma := by simp [s1]
  let s2 : Sequent 1 := ⟨s1.rel, s1.ideal, insert (0, ceDQ) (insert (0, ceBBQ) s1.gamma)⟩
  let t2 : Thread 1 0 s0 s2 ∅ := t1.snoc .nonGen (.nonGen (.disR 0 ceDQ ceBBQ hsub1))
  have hdnp2 : (0, ceDNP) ∈ s2.gamma := by simp [s2, s1]
  have h0_2 : 0 ∈ s2.labels := Sequent.labels_mono t2.subset h0_0
  let s3 : Sequent 1 := ⟨s2.rel, s2.ideal, insert (0, ceBNP) s2.gamma⟩
  let t3 : Thread 1 0 s0 s3 ∅ := t2.snoc .nonGen (.nonGen (.diaR 0 0 ceBNP hdnp2 h0_2))
  have hdq3 : (0, ceDQ) ∈ s3.gamma := by simp [s3, s2]
  have h0_3 : 0 ∈ s3.labels := Sequent.labels_mono t3.subset h0_0
  let s4 : Sequent 1 := ⟨s3.rel, s3.ideal, insert (0, ceBQ) s3.gamma⟩
  let t4 : Thread 1 0 s0 s4 ∅ := t3.snoc .nonGen (.nonGen (.diaR 0 0 ceBQ hdq3 h0_3))
  have hlab4 : ∀ x, x ∈ s4.labels ↔ x = 0 := fun x ↦ by
    rw [(NonGenStep.diaR (k := 0) 0 0 ceBQ hdq3 h0_3).labels_eq,
        (NonGenStep.diaR (k := 0) 0 0 ceBNP hdnp2 h0_2).labels_eq,
        (NonGenStep.disR (k := 0) 0 ceDQ ceBBQ hsub1).labels_eq,
        (NonGenStep.disR (k := 0) 0 ceDNP ceSubOr hcf0).labels_eq, Sequent.mem_labels_iff]
    simp [s0]
  have hbbq4 : (0, ceBBQ) ∈ s4.gamma := by simp [s4, s3, s2]
  let s5 : Sequent 1 := ⟨s4.rel, s4.ideal, insert (1, ceBQ) s4.gamma⟩
  let t5 : Thread 1 0 s0 s5 ∅ :=
    t4.snoc (.boxR 0 1 ceBQ) (.boxR 0 1 ceBQ hbbq4 (by rw [hlab4]; omega) (by simp))
  have hlab5 : ∀ x, x ∈ s5.labels ↔ x = 0 ∨ x = 1 := fun x ↦ by
    rw [mem_labels_insert_gamma, hlab4]; tauto
  have hdnp5 : (0, ceDNP) ∈ s5.gamma := by simp [s5, s4, s3, s2, s1]
  have h1_5 : 1 ∈ s5.labels := (hlab5 1).mpr (Or.inr rfl)
  let s6 : Sequent 1 := ⟨s5.rel, s5.ideal, insert (1, ceBNP) s5.gamma⟩
  let t6 : Thread 1 0 s0 s6 ∅ := t5.snoc .nonGen (.nonGen (.diaR 0 1 ceBNP hdnp5 h1_5))
  have hlab6 : ∀ x, x ∈ s6.labels ↔ x = 0 ∨ x = 1 := fun x ↦ by
    rw [(NonGenStep.diaR (k := 0) 0 1 ceBNP hdnp5 h1_5).labels_eq, hlab5]
  let s7 : Sequent 1 := ⟨insert (0, 1, 2) s6.rel, s6.ideal, insert (2, ceQ) s6.gamma⟩
  let t7 : Thread 1 0 s0 s7 ∅ := t6.snoc (.agBoxR 0 1 2 ceQ)
    (.agBoxR 0 1 2 ceQ (by simp [s6, s5]) (by simp) (by rw [hlab6]; omega) (by simp))
  have hlab7 : ∀ x, x ∈ s7.labels ↔ x ≤ 2 := fun x ↦ by
    rw [mem_labels_insert_gamma, mem_labels_insert_rel, hlab6]; omega
  have hdq7 : (0, ceDQ) ∈ s7.gamma := by simp [s7, s6, s5, s4, s3, s2]
  have h2_7 : 2 ∈ s7.labels := (hlab7 2).mpr (by omega)
  let s8 : Sequent 1 := ⟨s7.rel, s7.ideal, insert (2, ceBQ) s7.gamma⟩
  let t8 : Thread 1 0 s0 s8 ∅ := t7.snoc .nonGen (.nonGen (.diaR 0 2 ceBQ hdq7 h2_7))
  have hlab8 : ∀ x, x ∈ s8.labels ↔ x ≤ 2 := fun x ↦ by
    rw [(NonGenStep.diaR (k := 0) 0 2 ceBQ hdq7 h2_7).labels_eq, hlab7]
  let s9 : Sequent 1 := ⟨insert (0, 2, 3) s8.rel, s8.ideal, insert (3, ceQ) s8.gamma⟩
  let t9 : Thread 1 0 s0 s9 ∅ := t8.snoc (.agBoxR 0 2 3 ceQ)
    (.agBoxR 0 2 3 ceQ (by simp [s8]) (by simp) (by rw [hlab8]; omega) (by simp))
  have hlab9 : ∀ x, x ∈ s9.labels ↔ x ≤ 3 := fun x ↦ by
    rw [mem_labels_insert_gamma, mem_labels_insert_rel, hlab8]; omega
  have hdnp9 : (0, ceDNP) ∈ s9.gamma := by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1]
  have h3_9 : 3 ∈ s9.labels := (hlab9 3).mpr (by omega)
  let s10 : Sequent 1 := ⟨s9.rel, s9.ideal, insert (3, ceBNP) s9.gamma⟩
  let t10 : Thread 1 0 s0 s10 ∅ := t9.snoc .nonGen (.nonGen (.diaR 0 3 ceBNP hdnp9 h3_9))
  have hlab10 : ∀ x, x ∈ s10.labels ↔ x ≤ 3 := fun x ↦ by
    rw [(NonGenStep.diaR (k := 0) 0 3 ceBNP hdnp9 h3_9).labels_eq, hlab9]
  let s11 : Sequent 1 := ⟨insert (0, 0, 4) s10.rel, s10.ideal, insert (4, ceNP) s10.gamma⟩
  let t11 : Thread 1 0 s0 s11 ∅ := t10.snoc (.agBoxR 0 0 4 ceNP)
    (.agBoxR 0 0 4 ceNP (by simp [s10, s9, s8, s7, s6, s5, s4, s3]) (by simp)
      (by rw [hlab10]; omega) (by simp))
  have hlab11 : ∀ x, x ∈ s11.labels ↔ x ≤ 4 := fun x ↦ by
    rw [mem_labels_insert_gamma, mem_labels_insert_rel, hlab10]; omega
  let s12 : Sequent 1 := ⟨insert (0, 3, 5) s11.rel, s11.ideal, insert (5, ceNP) s11.gamma⟩
  let t12 : Thread 1 0 s0 s12 ∅ := t11.snoc (.agBoxR 0 3 5 ceNP)
    (.agBoxR 0 3 5 ceNP (by simp [s11, s10]) (by simp) (by rw [hlab11]; omega) (by simp))
  have hlab12 : ∀ x, x ∈ s12.labels ↔ x ≤ 5 := fun x ↦ by
    rw [mem_labels_insert_gamma, mem_labels_insert_rel, hlab11]; omega
  let s13 : Sequent 1 := ⟨insert (0, 0, 6) s12.rel, s12.ideal, insert (6, ceQ) s12.gamma⟩
  let t13 : Thread 1 0 s0 s13 ∅ := t12.snoc (.agBoxR 0 0 6 ceQ)
    (.agBoxR 0 0 6 ceQ (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4]) (by simp)
      (by rw [hlab12]; omega) (by simp))
  have hlab13 : ∀ x, x ∈ s13.labels ↔ x ≤ 6 := fun x ↦ by
    rw [mem_labels_insert_gamma, mem_labels_insert_rel, hlab12]; omega
  let s14 : Sequent 1 := ⟨s13.rel, insert (0, 9) s13.ideal, s13.gamma⟩
  let t14 : Thread 1 0 s0 s14 ∅ := t13.snoc (.d2 0 9) (.d2 0 9 (by rw [hlab13]; omega) (by simp))
  have hlab14 : ∀ x, x ∈ s14.labels ↔ x ≤ 6 ∨ x = 9 := fun x ↦ by
    rw [mem_labels_insert_ideal, hlab13]; omega
  have hdnp14 : (0, ceDNP) ∈ s14.gamma := by
    simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
  have h9_14 : 9 ∈ s14.labels := (hlab14 9).mpr (Or.inr rfl)
  let s15 : Sequent 1 := ⟨s14.rel, s14.ideal, insert (9, ceBNP) s14.gamma⟩
  let t15 : Thread 1 0 s0 s15 ∅ := t14.snoc .nonGen (.nonGen (.diaR 0 9 ceBNP hdnp14 h9_14))
  have hdq15 : (0, ceDQ) ∈ s15.gamma := by
    simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2]
  have h9_15 : 9 ∈ s15.labels :=
    Sequent.labels_mono (NonGenStep.diaR (k := 0) 0 9 ceBNP hdnp14 h9_14).subset h9_14
  let s16 : Sequent 1 := ⟨s15.rel, s15.ideal, insert (9, ceBQ) s15.gamma⟩
  let t16 : Thread 1 0 s0 s16 ∅ := t15.snoc .nonGen (.nonGen (.diaR 0 9 ceBQ hdq15 h9_15))
  have hlab16 : ∀ x, x ∈ s16.labels ↔ x ≤ 6 ∨ x = 9 := fun x ↦ by
    rw [(NonGenStep.diaR (k := 0) 0 9 ceBQ hdq15 h9_15).labels_eq,
        (NonGenStep.diaR (k := 0) 0 9 ceBNP hdnp14 h9_14).labels_eq, hlab14]
  let s17 : Sequent 1 := ⟨insert (0, 9, 10) s16.rel, s16.ideal, insert (10, ceNP) s16.gamma⟩
  let t17 : Thread 1 0 s0 s17 ∅ := t16.snoc (.agBoxR 0 9 10 ceNP)
    (.agBoxR 0 9 10 ceNP (by simp [s16, s15]) (by simp) (by rw [hlab16]; omega) (by simp))
  have hlab17 : ∀ x, x ∈ s17.labels ↔ x ≤ 6 ∨ x = 9 ∨ x = 10 := fun x ↦ by
    rw [mem_labels_insert_gamma, mem_labels_insert_rel, hlab16]; omega
  let s18 : Sequent 1 := ⟨insert (0, 9, 11) s17.rel, s17.ideal, insert (11, ceQ) s17.gamma⟩
  let t18 : Thread 1 0 s0 s18 ∅ := t17.snoc (.agBoxR 0 9 11 ceQ)
    (.agBoxR 0 9 11 ceQ (by simp [s17, s16]) (by simp) (by rw [hlab17]; omega) (by simp))
  have hlab18 : ∀ x, x ∈ s18.labels ↔ x ≤ 6 ∨ x = 9 ∨ x = 10 ∨ x = 11 := fun x ↦ by
    rw [mem_labels_insert_gamma, mem_labels_insert_rel, hlab17]; omega
  refine ⟨s18, t18, hlab18, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0,
      Sequent.singleton_rel, Finset.mem_insert, Finset.notMem_empty, Prod.mk.injEq,
      true_and, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ceC0, ceC1, ceC2]
  · refine ⟨by simp [s18, s17, s16, s15, s14, s13, s12, s11],
      by simp [s18, s17, s16, s15, s14, s13],
      by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7],
      by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9],
      by simp [s18, s17, s16, s15, s14, s13, s12],
      by simp [s18, s17], by simp [s18]⟩
  · intro x
    simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  · intro x φ h
    simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0,
      Sequent.singleton_gamma, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp
  · refine ⟨by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2,
        s1, s0],
      by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1],
      by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1],
      by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2],
      by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2],
      by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7],
      by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9],
      by simp [s18, s17, s16, s15, s14, s13], by simp [s18],
      by simp [s18, s17, s16, s15, s14, s13, s12, s11],
      by simp [s18, s17, s16, s15, s14, s13, s12], by simp [s18, s17]⟩
  · have hpar_add : ∀ (T : GenTree) (p u x : ℕ), p ∈ T.vertices → u ∉ T.vertices →
        (T.addEdge p u).parent x = if x = u then some p else T.parent x := by
      intro T p u x hp hu
      by_cases h : x = u
      · subst h; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
        exact GenTree.addEdge_parent_self hp hu
      · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]
        exact GenTree.addEdge_parent_ne hp hu h
    have htree_eq : t18.genTree =
        (((((((((GenTree.singleton 0).addEdge 0 1).addEdge 1 2).addEdge 2 3).addEdge 0 4).addEdge
          3 5).addEdge 0 6).addEdge 0 9).addEdge 9 10).addEdge 9 11 := by
      simp [t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1]
    rw [htree_eq]
    have hv1 : ((GenTree.singleton 0).addEdge 0 1).vertices = {1, 0} := by
      rw [GenTree.addEdge_vertices (by simp) (by simp)]; simp
    have hv2 : (((GenTree.singleton 0).addEdge 0 1).addEdge 1 2).vertices = {2, 1, 0} := by
      rw [GenTree.addEdge_vertices (by rw [hv1]; simp) (by rw [hv1]; simp), hv1]
    have hv3 : ((((GenTree.singleton 0).addEdge 0 1).addEdge 1 2).addEdge 2 3).vertices =
        {3, 2, 1, 0} := by
      rw [GenTree.addEdge_vertices (by rw [hv2]; simp) (by rw [hv2]; simp), hv2]
    have hv4 : (((((GenTree.singleton 0).addEdge 0 1).addEdge 1 2).addEdge 2 3).addEdge
        0 4).vertices = {4, 3, 2, 1, 0} := by
      rw [GenTree.addEdge_vertices (by rw [hv3]; simp) (by rw [hv3]; simp), hv3]
    have hv5 : ((((((GenTree.singleton 0).addEdge 0 1).addEdge 1 2).addEdge 2 3).addEdge
        0 4).addEdge 3 5).vertices = {5, 4, 3, 2, 1, 0} := by
      rw [GenTree.addEdge_vertices (by rw [hv4]; simp) (by rw [hv4]; simp), hv4]
    have hv6 : (((((((GenTree.singleton 0).addEdge 0 1).addEdge 1 2).addEdge 2 3).addEdge
        0 4).addEdge 3 5).addEdge 0 6).vertices = {6, 5, 4, 3, 2, 1, 0} := by
      rw [GenTree.addEdge_vertices (by rw [hv5]; simp) (by rw [hv5]; simp), hv5]
    have hv9 : ((((((((GenTree.singleton 0).addEdge 0 1).addEdge 1 2).addEdge 2 3).addEdge
        0 4).addEdge 3 5).addEdge 0 6).addEdge 0 9).vertices = {9, 6, 5, 4, 3, 2, 1, 0} := by
      rw [GenTree.addEdge_vertices (by rw [hv6]; simp) (by rw [hv6]; simp), hv6]
    have hv10 : (((((((((GenTree.singleton 0).addEdge 0 1).addEdge 1 2).addEdge 2 3).addEdge
        0 4).addEdge 3 5).addEdge 0 6).addEdge 0 9).addEdge 9 10).vertices =
        {10, 9, 6, 5, 4, 3, 2, 1, 0} := by
      rw [GenTree.addEdge_vertices (by rw [hv9]; simp) (by rw [hv9]; simp), hv9]
    intro x
    rw [hpar_add _ 9 11 x (by rw [hv10]; simp) (by rw [hv10]; simp),
        hpar_add _ 9 10 x (by rw [hv9]; simp) (by rw [hv9]; simp),
        hpar_add _ 0 9 x (by rw [hv6]; simp) (by rw [hv6]; simp),
        hpar_add _ 0 6 x (by rw [hv5]; simp) (by rw [hv5]; simp),
        hpar_add _ 3 5 x (by rw [hv4]; simp) (by rw [hv4]; simp),
        hpar_add _ 0 4 x (by rw [hv3]; simp) (by rw [hv3]; simp),
        hpar_add _ 2 3 x (by rw [hv2]; simp) (by rw [hv2]; simp),
        hpar_add _ 1 2 x (by rw [hv1]; simp) (by rw [hv1]; simp),
        hpar_add _ 0 1 x (by simp) (by simp), GenTree.singleton_parent]
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [ceParentFn]

private structure CeBuilt where
  seq : Sequent 1
  thread : Thread 1 0 (Sequent.singleton 1 0 litCounterFormula) seq {7, 8, 12}
  labels_iff : ∀ x, x ∈ seq.labels ↔ x ≤ 12
  rel_iff : ∀ x y, ((0 : Fin 1), x, y) ∈ seq.rel ↔
    (x ∈ ceC0 ∧ y ∈ ceC0) ∨ (x ∈ ceC1 ∧ y ∈ ceC1) ∨ (x ∈ ceC2 ∧ y ∈ ceC2)
  ideal_iff : ∀ x, ((0 : Fin 1), x) ∈ seq.ideal ↔ x ∈ ceC2
  gamma_iff : ∀ x φ, (x, φ) ∈ seq.gamma ↔
    (x = 0 ∧ (φ = litCounterFormula ∨ φ = ceSubOr ∨ φ = ceDNP ∨ φ = ceDQ ∨ φ = ceBBQ)) ∨
    (x ≤ 12 ∧ (φ = ceBNP ∨ φ = ceBQ)) ∨
    ((x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 11) ∧ φ = ceQ) ∨
    ((x = 4 ∨ x = 5 ∨ x = 10) ∧ φ = ceNP)
  tree_parent : ∀ x, thread.genTree.parent x = ceParentFn x

private def ceBuilt : CeBuilt := by
  let sk := ceBuildSkeleton
  let s0 := Sequent.singleton 1 0 litCounterFormula
  have hstep19 : ThreadStep 1 0 sk.seq ∅ (.ioa (fun _ ↦ 9) 12)
      ⟨sk.seq.rel ∪ ioaAtoms (fun _ ↦ 9) 12, sk.seq.ideal, sk.seq.gamma⟩ {12} :=
    .ioa (fun _ ↦ 9) 12 (fun _ ↦ ⟨(sk.labels_iff 9).mpr (by omega), by simp⟩)
      (by rw [sk.labels_iff]; omega) (by simp)
  let s19 : Sequent 1 := ⟨sk.seq.rel ∪ ioaAtoms (fun _ ↦ 9) 12, sk.seq.ideal, sk.seq.gamma⟩
  let t19 : Thread 1 0 s0 s19 {12} := sk.thread.snoc (.ioa (fun _ ↦ 9) 12) hstep19
  have hlab19 : ∀ x, x ∈ s19.labels ↔ x ≤ 6 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := fun x ↦ by
    constructor
    · intro hx; rcases mem_labels_union_ioa hx with h' | ⟨_, rfl⟩ | rfl
      · have := (sk.labels_iff x).mp h'; omega
      · omega
      · omega
    · intro hx; rcases (by omega : x = 12 ∨ (x ≤ 6 ∨ x = 9 ∨ x = 10 ∨ x = 11)) with rfl | h'
      · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨0, 9,
          Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩)⟩))
      · exact Sequent.labels_mono hstep19.subset ((sk.labels_iff x).mpr h')
  have hstep20 : ThreadStep 1 0 s19 {12} (.ioa (fun _ ↦ 1) 8)
      ⟨s19.rel ∪ ioaAtoms (fun _ ↦ 1) 8, s19.ideal, s19.gamma⟩ {8, 12} :=
    .ioa (fun _ ↦ 1) 8 (fun _ ↦ ⟨(hlab19 1).mpr (by omega), by simp⟩)
      (by rw [hlab19]; omega) (by simp)
  let s20 : Sequent 1 := ⟨s19.rel ∪ ioaAtoms (fun _ ↦ 1) 8, s19.ideal, s19.gamma⟩
  let t20 : Thread 1 0 s0 s20 {8, 12} := t19.snoc (.ioa (fun _ ↦ 1) 8) hstep20
  have hlab20 : ∀ x, x ∈ s20.labels ↔ x ≤ 6 ∨ (8 ≤ x ∧ x ≤ 12) := fun x ↦ by
    constructor
    · intro hx; rcases mem_labels_union_ioa hx with h' | ⟨_, rfl⟩ | rfl
      · have := (hlab19 x).mp h'; omega
      · omega
      · omega
    · intro hx
      rcases (by omega : x = 8 ∨ (x ≤ 6 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12)) with rfl | h'
      · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨0, 1,
          Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩)⟩))
      · exact Sequent.labels_mono hstep20.subset ((hlab19 x).mpr h')
  have hstep21 : ThreadStep 1 0 s20 {8, 12} (.ioa (fun _ ↦ 0) 7)
      ⟨s20.rel ∪ ioaAtoms (fun _ ↦ 0) 7, s20.ideal, s20.gamma⟩ {7, 8, 12} :=
    .ioa (fun _ ↦ 0) 7 (fun _ ↦ ⟨(hlab20 0).mpr (by omega), by simp⟩)
      (by rw [hlab20]; omega) (by simp)
  let s21 : Sequent 1 := ⟨s20.rel ∪ ioaAtoms (fun _ ↦ 0) 7, s20.ideal, s20.gamma⟩
  let t21 : Thread 1 0 s0 s21 {7, 8, 12} := t20.snoc (.ioa (fun _ ↦ 0) 7) hstep21
  have hlab21 : ∀ x, x ∈ s21.labels ↔ x ≤ 12 := fun x ↦ by
    constructor
    · intro hx; rcases mem_labels_union_ioa hx with h' | ⟨_, rfl⟩ | rfl
      · have := (hlab20 x).mp h'; omega
      · omega
      · omega
    · intro hx; rcases (by omega : x = 7 ∨ (x ≤ 6 ∨ (8 ≤ x ∧ x ≤ 12))) with rfl | h'
      · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨0, 0,
          Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩)⟩))
      · exact Sequent.labels_mono hstep21.subset ((hlab20 x).mpr h')
  have h9i21 : ((0 : Fin 1), 9) ∈ s21.ideal := (sk.ideal_iff 9).mpr rfl
  have hsub_sk21 : sk.seq.rel ⊆ s21.rel :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have h910_21 : ((0 : Fin 1), 9, 10) ∈ s21.rel := hsub_sk21 sk.rel_edges.2.2.2.2.2.1
  let s22 : Sequent 1 := ⟨s21.rel, insert (0, 10) s21.ideal, s21.gamma⟩
  let t22 : Thread 1 0 s0 s22 {7, 8, 12} := t21.snoc .nonGen (.nonGen (.d3 0 9 10 h910_21 h9i21))
  have h9i22 : ((0 : Fin 1), 9) ∈ s22.ideal := Finset.mem_insert_of_mem h9i21
  have h911_22 : ((0 : Fin 1), 9, 11) ∈ s22.rel := hsub_sk21 sk.rel_edges.2.2.2.2.2.2
  let s23 : Sequent 1 := ⟨s22.rel, insert (0, 11) s22.ideal, s22.gamma⟩
  let t23 : Thread 1 0 s0 s23 {7, 8, 12} := t22.snoc .nonGen (.nonGen (.d3 0 9 11 h911_22 h9i22))
  have h9i23 : ((0 : Fin 1), 9) ∈ s23.ideal := Finset.mem_insert_of_mem h9i22
  have h912_23 : ((0 : Fin 1), 9, 12) ∈ s23.rel :=
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩)))
  let s24 : Sequent 1 := ⟨s23.rel, insert (0, 12) s23.ideal, s23.gamma⟩
  let t24 : Thread 1 0 s0 s24 {7, 8, 12} := t23.snoc .nonGen (.nonGen (.d3 0 9 12 h912_23 h9i23))
  have hlab24 : ∀ x, x ∈ s24.labels ↔ x ≤ 12 := fun x ↦ by
    rw [(NonGenStep.d3 (k := 0) 0 9 12 h912_23 h9i23).labels_eq,
        (NonGenStep.d3 (k := 0) 0 9 11 h911_22 h9i22).labels_eq,
        (NonGenStep.d3 (k := 0) 0 9 10 h910_21 h9i21).labels_eq, hlab21]
  let s25 : Sequent 1 := ⟨insert (0, 0, 0) s24.rel, s24.ideal, s24.gamma⟩
  let t25 : Thread 1 0 s0 s25 {7, 8, 12} :=
    t24.snoc .nonGen (.nonGen (.ref 0 0 ((hlab24 0).mpr (by omega))))
  have h1_25 : 1 ∈ s25.labels :=
    Sequent.labels_mono (NonGenStep.ref (k := 0) 0 0 ((hlab24 0).mpr (by omega))).subset
      ((hlab24 1).mpr (by omega))
  let s26 : Sequent 1 := ⟨insert (0, 1, 1) s25.rel, s25.ideal, s25.gamma⟩
  let t26 : Thread 1 0 s0 s26 {7, 8, 12} := t25.snoc .nonGen (.nonGen (.ref 0 1 h1_25))
  have h9_26 : 9 ∈ s26.labels := Sequent.labels_mono
    (Sequent.subset_trans (NonGenStep.ref (k := 0) 0 0 ((hlab24 0).mpr (by omega))).subset
      (NonGenStep.ref (k := 0) 0 1 h1_25).subset) ((hlab24 9).mpr (by omega))
  let s27 : Sequent 1 := ⟨insert (0, 9, 9) s26.rel, s26.ideal, s26.gamma⟩
  let t27 : Thread 1 0 s0 s27 {7, 8, 12} := t26.snoc .nonGen (.nonGen (.ref 0 9 h9_26))
  have hsub21_27 : s21.rel ⊆ s27.rel :=
    (Finset.subset_insert _ _).trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  have h12_27 : ((0 : Fin 1), 1, 2) ∈ s27.rel := hsub21_27 (hsub_sk21 sk.rel_edges.2.2.1)
  have h11_27 : ((0 : Fin 1), 1, 1) ∈ s27.rel := by simp [s27, s26]
  let s28 : Sequent 1 := ⟨insert (0, 2, 1) s27.rel, s27.ideal, s27.gamma⟩
  let t28 : Thread 1 0 s0 s28 {7, 8, 12} := t27.snoc .nonGen (.nonGen (.euc 0 1 2 1 h12_27 h11_27))
  have h23_28 : ((0 : Fin 1), 2, 3) ∈ s28.rel :=
    Finset.mem_insert_of_mem (hsub21_27 (hsub_sk21 sk.rel_edges.2.2.2.1))
  let s29 : Sequent 1 := ⟨insert (0, 1, 3) s28.rel, s28.ideal, s28.gamma⟩
  let t29 : Thread 1 0 s0 s29 {7, 8, 12} :=
    t28.snoc .nonGen (.nonGen (.euc 0 2 1 3 (Finset.mem_insert_self _ _) h23_28))
  let s30 : Sequent 1 := ⟨insert (0, 3, 1) s29.rel, s29.ideal, s29.gamma⟩
  let t30 : Thread 1 0 s0 s30 {7, 8, 12} :=
    t29.snoc .nonGen (.nonGen (.euc 0 1 3 1 (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h11_27))))
  have h35_30 : ((0 : Fin 1), 3, 5) ∈ s30.rel :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (hsub21_27 (hsub_sk21 sk.rel_edges.2.2.2.2.1))))
  let s31 : Sequent 1 := ⟨insert (0, 1, 5) s30.rel, s30.ideal, s30.gamma⟩
  let t31 : Thread 1 0 s0 s31 {7, 8, 12} :=
    t30.snoc .nonGen (.nonGen (.euc 0 3 1 5 (Finset.mem_insert_self _ _) h35_30))
  have hsub27_31 : s27.rel ⊆ s31.rel :=
    (Finset.subset_insert _ _).trans ((Finset.subset_insert _ _).trans
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
  have hstar0 : ∀ x ∈ ([0, 4, 6, 7] : List ℕ), ((0 : Fin 1), 0, x) ∈ s31.rel := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hsub27_31 (by simp [s27, s26, s25])
    · exact hsub27_31 (hsub21_27 (hsub_sk21 sk.rel_edges.1))
    · exact hsub27_31 (hsub21_27 (hsub_sk21 sk.rel_edges.2.1))
    · exact hsub27_31 (hsub21_27 (Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩)))
  let p0 := addEucList t31 0 (allPairs [0, 4, 6, 7]) fun p hp ↦
    ⟨hstar0 p.1 (mem_allPairs_iff.mp hp).1, hstar0 p.2 (mem_allPairs_iff.mp hp).2⟩
  have hstar1 : ∀ x ∈ ([1, 2, 3, 5, 8] : List ℕ), ((0 : Fin 1), 1, x) ∈ p0.seq.rel := by
    intro x hx; rw [p0.rel_iff]; left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hsub27_31 h11_27
    · exact hsub27_31 h12_27
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact Finset.mem_insert_self _ _
    · exact hsub27_31 (hsub21_27 (Finset.mem_union_left _
        (Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩))))
  let p1 := addEucList p0.thread 1 (allPairs [1, 2, 3, 5, 8]) fun p hp ↦
    ⟨hstar1 p.1 (mem_allPairs_iff.mp hp).1, hstar1 p.2 (mem_allPairs_iff.mp hp).2⟩
  have hstar2 : ∀ x ∈ ([9, 10, 11, 12] : List ℕ), ((0 : Fin 1), 9, x) ∈ p1.seq.rel := by
    intro x hx; rw [p1.rel_iff]; left; rw [p0.rel_iff]; left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hsub27_31 (by simp [s27])
    · exact hsub27_31 (hsub21_27 h910_21)
    · exact hsub27_31 (hsub21_27 h911_22)
    · exact hsub27_31 (hsub21_27 h912_23)
  let p2 := addEucList p1.thread 9 (allPairs [9, 10, 11, 12]) fun p hp ↦
    ⟨hstar2 p.1 (mem_allPairs_iff.mp hp).1, hstar2 p.2 (mem_allPairs_iff.mp hp).2⟩
  have hrel_s31_sub : ∀ x y, ((0 : Fin 1), x, y) ∈ s31.rel →
      (x ∈ ceC0 ∧ y ∈ ceC0) ∨ (x ∈ ceC1 ∧ y ∈ ceC1) ∨ (x ∈ ceC2 ∧ y ∈ ceC2) := by
    intro x y h
    simp only [s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19,
      Finset.mem_insert, Finset.mem_union, mem_ioaAtoms_iff, Prod.mk.injEq, true_and] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ((hsk | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨by simp [ceC1], by simp [ceC1]⟩)
    · exact Or.inr (Or.inl ⟨by simp [ceC1], by simp [ceC1]⟩)
    · exact Or.inr (Or.inl ⟨by simp [ceC1], by simp [ceC1]⟩)
    · exact Or.inr (Or.inl ⟨by simp [ceC1], by simp [ceC1]⟩)
    · exact Or.inr (Or.inr ⟨by simp [ceC2], by simp [ceC2]⟩)
    · exact Or.inr (Or.inl ⟨by simp [ceC1], by simp [ceC1]⟩)
    · exact Or.inl ⟨by simp [ceC0], by simp [ceC0]⟩
    · exact sk.rel_sub x y hsk
    · exact Or.inr (Or.inr ⟨by simp [ceC2], by simp [ceC2]⟩)
    · exact Or.inr (Or.inl ⟨by simp [ceC1], by simp [ceC1]⟩)
    · exact Or.inl ⟨by simp [ceC0], by simp [ceC0]⟩
  have hrel_p2 : ∀ x y, ((0 : Fin 1), x, y) ∈ p2.seq.rel ↔
      (x ∈ ceC0 ∧ y ∈ ceC0) ∨ (x ∈ ceC1 ∧ y ∈ ceC1) ∨ (x ∈ ceC2 ∧ y ∈ ceC2) := by
    intro x y; rw [p2.rel_iff, p1.rel_iff, p0.rel_iff]
    constructor
    · rintro (((hs31 | ⟨p, hp, he⟩) | ⟨p, hp, he⟩) | ⟨p, hp, he⟩)
      · exact hrel_s31_sub x y hs31
      · rcases Prod.mk.inj he with ⟨_, hxy⟩; rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        have ⟨h1, h2⟩ := mem_allPairs_iff.mp hp
        exact Or.inl ⟨by simpa [ceC0] using h1, by simpa [ceC0] using h2⟩
      · rcases Prod.mk.inj he with ⟨_, hxy⟩; rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        have ⟨h1, h2⟩ := mem_allPairs_iff.mp hp
        exact Or.inr (Or.inl ⟨by simpa [ceC1] using h1, by simpa [ceC1] using h2⟩)
      · rcases Prod.mk.inj he with ⟨_, hxy⟩; rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        have ⟨h1, h2⟩ := mem_allPairs_iff.mp hp
        exact Or.inr (Or.inr ⟨by simpa [ceC2] using h1, by simpa [ceC2] using h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨(x, y),
          mem_allPairs_iff.mpr ⟨by simpa [ceC0] using h1, by simpa [ceC0] using h2⟩, rfl⟩))
      · exact Or.inl (Or.inr ⟨(x, y),
          mem_allPairs_iff.mpr ⟨by simpa [ceC1] using h1, by simpa [ceC1] using h2⟩, rfl⟩)
      · exact Or.inr ⟨(x, y),
          mem_allPairs_iff.mpr ⟨by simpa [ceC2] using h1, by simpa [ceC2] using h2⟩, rfl⟩
  have hgamma_p2_eq : p2.seq.gamma = sk.seq.gamma := by
    ext p; rw [p2.gamma_iff, p1.gamma_iff, p0.gamma_iff]; simp [s31, s30, s29, s28, s27, s26, s25,
      s24, s23, s22, s21, s20, s19]
  have hlab_p2 : ∀ x, x ∈ p2.seq.labels ↔ x ≤ 12 := fun x ↦ by
    rw [Sequent.mem_labels_iff]; constructor
    · rintro (⟨i, y, h⟩ | ⟨i, y, h⟩ | ⟨i, h⟩ | ⟨φ, h⟩)
      · obtain rfl := Fin.eq_zero i; have := (hrel_p2 x y).mp h
        simp only [ceC0, ceC1, ceC2, Finset.mem_insert, Finset.mem_singleton] at this; omega
      · obtain rfl := Fin.eq_zero i; have := (hrel_p2 y x).mp h
        simp only [ceC0, ceC1, ceC2, Finset.mem_insert, Finset.mem_singleton] at this; omega
      · obtain rfl := Fin.eq_zero i
        rw [p2.ideal_eq, p1.ideal_eq, p0.ideal_eq] at h
        simp only [s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19,
          Finset.mem_insert, Prod.mk.injEq, true_and] at h
        rcases h with rfl | rfl | rfl | h'
        · omega
        · omega
        · omega
        · have := (sk.ideal_iff x).mp h'; omega
      · rw [hgamma_p2_eq] at h
        have := (sk.labels_iff x).mp (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, h⟩))))
        omega
    · intro hx; exact Or.inl ⟨0, x, by
        rw [hrel_p2]; simp only [ceC0, ceC1, ceC2, Finset.mem_insert, Finset.mem_singleton]; omega⟩
  have hdnp_p2 : (0, ceDNP) ∈ p2.seq.gamma := by rw [hgamma_p2_eq]; exact sk.gamma_has.2.2.1
  let p3 := addDiaList p2.thread 0 ceBNP hdnp_p2 (List.range 13) fun u hu ↦
    (hlab_p2 u).mpr (by rw [List.mem_range] at hu; omega)
  have hdq_p3 : (0, ceDQ) ∈ p3.seq.gamma := by
    rw [p3.gamma_iff, hgamma_p2_eq]; exact Or.inl sk.gamma_has.2.2.2.1
  have hlab_p3 : ∀ u ∈ List.range 13, u ∈ p3.seq.labels := fun u hu ↦
    Sequent.mem_labels_iff.mpr (Or.inl ⟨0, u, by
      rw [p3.rel_iff]; left; rw [hrel_p2]; rw [List.mem_range] at hu
      simp only [ceC0, ceC1, ceC2, Finset.mem_insert, Finset.mem_singleton]; omega⟩)
  let p4 := addDiaList p3.thread 0 ceBQ hdq_p3 (List.range 13) hlab_p3
  have hrel_p4 : ∀ x y, ((0 : Fin 1), x, y) ∈ p4.seq.rel ↔
      (x ∈ ceC0 ∧ y ∈ ceC0) ∨ (x ∈ ceC1 ∧ y ∈ ceC1) ∨ (x ∈ ceC2 ∧ y ∈ ceC2) := fun x y ↦ by
    rw [p4.rel_iff, p3.rel_iff]; simp [hrel_p2]
  have hideal_p4 : ∀ x, ((0 : Fin 1), x) ∈ p4.seq.ideal ↔ x ∈ ceC2 := fun x ↦ by
    rw [p4.ideal_eq, p3.ideal_eq, p2.ideal_eq, p1.ideal_eq, p0.ideal_eq]
    simp only [s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19,
      Finset.mem_insert, Prod.mk.injEq, true_and, sk.ideal_iff, ceC2, Finset.mem_singleton]
    omega
  have hgamma_p4 : ∀ x φ, (x, φ) ∈ p4.seq.gamma ↔
      (x = 0 ∧ (φ = litCounterFormula ∨ φ = ceSubOr ∨ φ = ceDNP ∨ φ = ceDQ ∨ φ = ceBBQ)) ∨
      (x ≤ 12 ∧ (φ = ceBNP ∨ φ = ceBQ)) ∨
      ((x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 11) ∧ φ = ceQ) ∨
      ((x = 4 ∨ x = 5 ∨ x = 10) ∧ φ = ceNP) := by
    intro x φ; rw [p4.gamma_iff, p3.gamma_iff, hgamma_p2_eq]
    simp only [List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ((hsk | ⟨u, hu, rfl, rfl⟩) | ⟨u, hu, rfl, rfl⟩)
      · exact sk.gamma_sub x φ hsk
      · exact Or.inr (Or.inl ⟨by omega, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨by omega, Or.inr rfl⟩)
    · rintro (⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ | ⟨hx, rfl | rfl⟩ |
        ⟨rfl | rfl | rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩)
      · exact Or.inl (Or.inl sk.gamma_has.1)
      · exact Or.inl (Or.inl sk.gamma_has.2.1)
      · exact Or.inl (Or.inl sk.gamma_has.2.2.1)
      · exact Or.inl (Or.inl sk.gamma_has.2.2.2.1)
      · exact Or.inl (Or.inl sk.gamma_has.2.2.2.2.1)
      · exact Or.inl (Or.inr ⟨x, by omega, rfl, rfl⟩)
      · exact Or.inr ⟨x, by omega, rfl, rfl⟩
      · exact Or.inl (Or.inl sk.gamma_has.2.2.2.2.2.1)
      · exact Or.inl (Or.inl sk.gamma_has.2.2.2.2.2.2.1)
      · exact Or.inl (Or.inl sk.gamma_has.2.2.2.2.2.2.2.1)
      · exact Or.inl (Or.inl sk.gamma_has.2.2.2.2.2.2.2.2.1)
      · exact Or.inl (Or.inl sk.gamma_has.2.2.2.2.2.2.2.2.2.1)
      · exact Or.inl (Or.inl sk.gamma_has.2.2.2.2.2.2.2.2.2.2.1)
      · exact Or.inl (Or.inl sk.gamma_has.2.2.2.2.2.2.2.2.2.2.2)
  have hlab_p4 : ∀ x, x ∈ p4.seq.labels ↔ x ≤ 12 := fun x ↦ by
    rw [Sequent.mem_labels_iff]; constructor
    · rintro (⟨i, y, h⟩ | ⟨i, y, h⟩ | ⟨i, h⟩ | ⟨φ, h⟩)
      · obtain rfl := Fin.eq_zero i; have := (hrel_p4 x y).mp h
        simp only [ceC0, ceC1, ceC2, Finset.mem_insert, Finset.mem_singleton] at this; omega
      · obtain rfl := Fin.eq_zero i; have := (hrel_p4 y x).mp h
        simp only [ceC0, ceC1, ceC2, Finset.mem_insert, Finset.mem_singleton] at this; omega
      · obtain rfl := Fin.eq_zero i; have := (hideal_p4 x).mp h
        simp only [ceC2, Finset.mem_insert, Finset.mem_singleton] at this; omega
      · rcases (hgamma_p4 x φ).mp h with ⟨rfl, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;> omega
    · intro hx; exact Or.inl ⟨0, x, by
        rw [hrel_p4]; simp only [ceC0, ceC1, ceC2, Finset.mem_insert, Finset.mem_singleton]; omega⟩
  have hpar : ∀ x, p4.thread.genTree.parent x = ceParentFn x := fun x ↦ by
    rw [p4.tree_eq, p3.tree_eq, p2.tree_eq, p1.tree_eq, p0.tree_eq]
    simp only [t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19,
      Thread.genTree_snoc_nonGen, Thread.genTree_snoc_ioa]
    exact sk.tree_parent x
  exact ⟨p4.seq, p4.thread, hlab_p4, hrel_p4, hideal_p4, hgamma_p4, hpar⟩

/-- Top sequent `Λ_ce` of the `n = 1, k = 0` literal Truth Lemma counterexample. -/
def litCounterSeq : Sequent 1 := ceBuilt.seq

/-- Concrete `Thread 1 0` from `∅ ⇒ 0 : litCounterFormula` to `litCounterSeq` with
`ioaLabels = {7, 8, 12}`. -/
def litCounterThread :
    Thread 1 0 (Sequent.singleton 1 0 litCounterFormula) litCounterSeq {7, 8, 12} :=
  ceBuilt.thread

private theorem litCounterSeq_labels (x : ℕ) : x ∈ litCounterSeq.labels ↔ x ≤ 12 :=
  ceBuilt.labels_iff x

private theorem litCounterSeq_rel (x y : ℕ) :
    ((0 : Fin 1), x, y) ∈ litCounterSeq.rel ↔
      (x ∈ ceC0 ∧ y ∈ ceC0) ∨ (x ∈ ceC1 ∧ y ∈ ceC1) ∨ (x ∈ ceC2 ∧ y ∈ ceC2) :=
  ceBuilt.rel_iff x y

private theorem litCounterSeq_ideal (x : ℕ) : ((0 : Fin 1), x) ∈ litCounterSeq.ideal ↔ x ∈ ceC2 :=
  ceBuilt.ideal_iff x

private theorem litCounterSeq_gamma (x : ℕ) (φ : Formula 1) :
    (x, φ) ∈ litCounterSeq.gamma ↔
      (x = 0 ∧ (φ = litCounterFormula ∨ φ = ceSubOr ∨ φ = ceDNP ∨ φ = ceDQ ∨ φ = ceBBQ)) ∨
      (x ≤ 12 ∧ (φ = ceBNP ∨ φ = ceBQ)) ∨
      ((x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 11) ∧ φ = ceQ) ∨
      ((x = 4 ∨ x = 5 ∨ x = 10) ∧ φ = ceNP) :=
  ceBuilt.gamma_iff x φ

private theorem litCounterThread_parent (x : ℕ) :
    litCounterThread.genTree.parent x = ceParentFn x :=
  ceBuilt.tree_parent x

theorem litCounter_disj :
    ∀ w ∈ litCounterThread.genTree.vertices, w ∉ ({7, 8, 12} : Finset ℕ) :=
  litCounterThread.genTree_invariants.2.2.2

private theorem litCounter_properAncestor_nonroot {u v : ℕ}
    (h : litCounterThread.genTree.ProperAncestor u v) (hu : u ≠ 0) :
    (v = 2 ∧ u = 1) ∨ (v = 3 ∧ (u = 2 ∨ u = 1)) ∨ (v = 5 ∧ (u = 3 ∨ u = 2 ∨ u = 1)) ∨
    (v = 10 ∧ u = 9) ∨ (v = 11 ∧ u = 9) := by
  rw [GenTree.properAncestor_iff] at h
  induction h with
  | @single v h1 =>
    rw [litCounterThread_parent] at h1
    rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      (dsimp only [ceParentFn] at h1; cases h1)
    all_goals omega
  | @tail b c _ h2 ih =>
    rw [litCounterThread_parent] at h2
    rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      (dsimp only [ceParentFn] at h2; cases h2)
    all_goals
      rcases ih with ⟨h', rfl⟩ | ⟨h', rfl | rfl⟩ | ⟨h', rfl | rfl | rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
        omega

private theorem litCounter_directlyBlockedBy_iff {v u : ℕ} :
    DirectlyBlockedBy litCounterSeq litCounterThread.genTree v u ↔ v = 3 ∧ u = 2 := by
  rw [directlyBlockedBy_iff, litCounterThread.genTree_root]
  constructor
  · rintro ⟨hanc, hu0, _, hres⟩
    have hcontra : ∀ (a b : ℕ) (ψ : Formula 1),
        litCounterSeq.restrict a = litCounterSeq.restrict b →
        ψ ∈ litCounterSeq.restrict a → ψ ∉ litCounterSeq.restrict b → False :=
      fun _ _ _ heq ha hb ↦ hb (heq ▸ ha)
    rcases litCounter_properAncestor_nonroot hanc hu0 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hcontra 2 1 ceQ hres
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma])
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma, ceQ, ceBNP, ceBQ, ceNP]))
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hcontra 3 1 ceQ hres
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma])
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma, ceQ, ceBNP, ceBQ, ceNP]))
    · exact False.elim (hcontra 5 3 ceNP hres
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma])
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma, ceQ, ceBNP, ceBQ, ceNP]))
    · exact False.elim (hcontra 5 2 ceNP hres
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma])
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma, ceQ, ceBNP, ceBQ, ceNP]))
    · exact False.elim (hcontra 5 1 ceNP hres
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma])
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma, ceQ, ceBNP, ceBQ, ceNP]))
    · exact False.elim (hcontra 10 9 ceNP hres
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma])
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma, ceQ, ceBNP, ceBQ, ceNP]))
    · exact False.elim (hcontra 11 9 ceQ hres
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma])
        (by simp [Sequent.mem_restrict_iff, litCounterSeq_gamma, ceQ, ceBNP, ceBQ, ceNP]))
  · rintro ⟨rfl, rfl⟩
    refine ⟨GenTree.properAncestor_single (by rw [litCounterThread_parent]; rfl), by omega, ?_, ?_⟩
    · intro i; obtain rfl := Fin.eq_zero i; simp [litCounterSeq_ideal, ceC2]
    · ext φ; simp [Sequent.mem_restrict_iff, litCounterSeq_gamma]

private theorem litCounter_unblocked_iff {v : ℕ} :
    Unblocked litCounterSeq litCounterThread.genTree v ↔ v ≠ 3 ∧ v ≠ 5 := by
  rw [unblocked_iff, blocked_iff, directlyBlocked_iff, indirectlyBlocked_iff]
  simp only [litCounter_directlyBlockedBy_iff, exists_eq_right, not_or]
  constructor
  · rintro ⟨h3, h5⟩
    refine ⟨h3, fun hv5 ↦ h5 ⟨3, ?_, (directlyBlocked_iff _ _ _).mpr ⟨2,
      litCounter_directlyBlockedBy_iff.mpr ⟨rfl, rfl⟩⟩⟩⟩
    subst hv5; exact GenTree.properAncestor_single (by rw [litCounterThread_parent]; rfl)
  · rintro ⟨h3, h5⟩
    refine ⟨h3, ?_⟩
    rintro ⟨w, hanc, hw⟩
    rcases (directlyBlocked_iff _ _ _).mp hw with ⟨u, hdb⟩
    rcases litCounter_directlyBlockedBy_iff.mp hdb with ⟨rfl, _⟩
    rcases litCounter_properAncestor_nonroot hanc (by omega) with
      ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | exact h5 rfl | omega

/-- `litCounterSeq` satisfies all 14 literal saturation conditions and `Ioa^T`-satisfiability
(`IsStable 0`). -/
theorem litCounter_isStable :
    IsStable 0 litCounterSeq litCounterThread.genTree {7, 8, 12} where
  id := by
    rw [satCId_iff]; intro w _ φ hφ hneg
    rcases (litCounterSeq_gamma w φ).mp hφ with
      ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    · rw [litCounterSeq_gamma] at hneg
      simp [litCounterFormula, ceSubOr, ceDNP, ceDQ, ceBBQ, ceBNP, ceBQ, ceQ, ceNP] at hneg
  dis := by
    rw [satCDis_iff]; intro w _ φ ψ h
    rcases (litCounterSeq_gamma w (.or φ ψ)).mp h with
      ⟨rfl, h' | h' | h' | h' | h'⟩ | ⟨_, h' | h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
    · injection h' with h1 h2; subst h1; subst h2
      exact ⟨(litCounterSeq_gamma 0 ceDNP).mpr (by simp),
        (litCounterSeq_gamma 0 ceSubOr).mpr (by simp)⟩
    · injection h' with h1 h2; subst h1; subst h2
      exact ⟨(litCounterSeq_gamma 0 ceDQ).mpr (by simp),
        (litCounterSeq_gamma 0 ceBBQ).mpr (by simp)⟩
    all_goals cases h'
  con := by
    rw [satCCon_iff]; intro w _ φ ψ h
    rcases (litCounterSeq_gamma w (.and φ ψ)).mp h with
      ⟨_, h' | h' | h' | h' | h'⟩ | ⟨_, h' | h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  dia := by
    rw [satCDia_iff]; intro w _ u hu φ h
    have hu' := (litCounterSeq_labels u).mp hu
    rcases (litCounterSeq_gamma w (.dia φ)).mp h with
      ⟨_, h' | h' | h' | h' | h'⟩ | ⟨_, h' | h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
    · cases h'
    · cases h'
    · injection h' with h1; subst h1
      exact (litCounterSeq_gamma u ceBNP).mpr (Or.inr (Or.inl ⟨hu', Or.inl rfl⟩))
    · injection h' with h1; subst h1
      exact (litCounterSeq_gamma u ceBQ).mpr (Or.inr (Or.inl ⟨hu', Or.inr rfl⟩))
    all_goals cases h'
  box := by
    rw [satCBox_iff]; intro w _ φ h
    rcases (litCounterSeq_gamma w (.box φ)).mp h with
      ⟨_, h' | h' | h' | h' | h'⟩ | ⟨_, h' | h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
    case inl.inr.inr.inr.inr h' =>
      injection h' with h1; subst h1
      exact ⟨1, (litCounterSeq_labels 1).mpr (by omega), litCounter_unblocked_iff.mpr (by omega),
        (litCounterSeq_gamma 1 ceBQ).mpr (Or.inr (Or.inl ⟨by omega, Or.inr rfl⟩))⟩
    all_goals cases h'
  agDia := by
    rw [satCAgDia_iff]; intro w _ u _ i φ h _
    rcases (litCounterSeq_gamma w (.agDia i φ)).mp h with
      ⟨_, h' | h' | h' | h' | h'⟩ | ⟨_, h' | h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  agBox := by
    rw [satCAgBox_iff]; intro w hw i φ h _
    obtain rfl := Fin.eq_zero i
    have hw' := (litCounterSeq_labels w).mp hw
    have hsplit : w ∈ ceC0 ∨ w ∈ ceC1 ∨ w ∈ ceC2 := by
      simp only [ceC0, ceC1, ceC2, Finset.mem_insert, Finset.mem_singleton]; omega
    rcases (litCounterSeq_gamma w (.agBox 0 φ)).mp h with
      ⟨_, h' | h' | h' | h' | h'⟩ | ⟨_, h' | h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
    case inr.inl.inl h' =>
      injection h' with _ h2; subst h2
      rcases hsplit with hc0 | hc1 | hc2
      · exact ⟨4, (litCounterSeq_labels 4).mpr (by omega),
          (litCounterSeq_rel w 4).mpr (Or.inl ⟨hc0, by simp [ceC0]⟩),
          (litCounterSeq_gamma 4 ceNP).mpr (by simp)⟩
      · exact ⟨5, (litCounterSeq_labels 5).mpr (by omega),
          (litCounterSeq_rel w 5).mpr (Or.inr (Or.inl ⟨hc1, by simp [ceC1]⟩)),
          (litCounterSeq_gamma 5 ceNP).mpr (by simp)⟩
      · exact ⟨10, (litCounterSeq_labels 10).mpr (by omega),
          (litCounterSeq_rel w 10).mpr (Or.inr (Or.inr ⟨hc2, by simp [ceC2]⟩)),
          (litCounterSeq_gamma 10 ceNP).mpr (by simp)⟩
    case inr.inl.inr h' =>
      injection h' with _ h2; subst h2
      rcases hsplit with hc0 | hc1 | hc2
      · exact ⟨6, (litCounterSeq_labels 6).mpr (by omega),
          (litCounterSeq_rel w 6).mpr (Or.inl ⟨hc0, by simp [ceC0]⟩),
          (litCounterSeq_gamma 6 ceQ).mpr (by simp)⟩
      · exact ⟨2, (litCounterSeq_labels 2).mpr (by omega),
          (litCounterSeq_rel w 2).mpr (Or.inr (Or.inl ⟨hc1, by simp [ceC1]⟩)),
          (litCounterSeq_gamma 2 ceQ).mpr (by simp)⟩
      · exact ⟨11, (litCounterSeq_labels 11).mpr (by omega),
          (litCounterSeq_rel w 11).mpr (Or.inr (Or.inr ⟨hc2, by simp [ceC2]⟩)),
          (litCounterSeq_gamma 11 ceQ).mpr (by simp)⟩
    all_goals cases h'
  ref := by
    rw [satCRef_iff]; intro w hw i; obtain rfl := Fin.eq_zero i
    have hw' := (litCounterSeq_labels w).mp hw
    rw [litCounterSeq_rel]; simp only [ceC0, ceC1, ceC2, Finset.mem_insert, Finset.mem_singleton]
    omega
  euc := by
    rw [satCEuc_iff]; intro w _ u _ v _ i hwu hwv; obtain rfl := Fin.eq_zero i
    rw [litCounterSeq_rel] at hwu hwv ⊢
    rcases hwu with ⟨hw0, hu0⟩ | ⟨hw1, hu1⟩ | ⟨hw2, hu2⟩ <;>
    rcases hwv with ⟨hw0', hv0⟩ | ⟨hw1', hv1⟩ | ⟨hw2', hv2⟩ <;>
      first | exact Or.inl ⟨hu0, hv0⟩ | exact Or.inr (Or.inl ⟨hu1, hv1⟩) |
        exact Or.inr (Or.inr ⟨hu2, hv2⟩) |
        (simp only [ceC0, ceC1, ceC2, Finset.mem_insert, Finset.mem_singleton] at *; omega)
  odi := by
    rw [satCODi_iff]; intro w _ u _ i φ h _
    rcases (litCounterSeq_gamma w (.perm i φ)).mp h with
      ⟨_, h' | h' | h' | h' | h'⟩ | ⟨_, h' | h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  oi := by
    rw [satCOi_iff]; intro w _ i φ h
    rcases (litCounterSeq_gamma w (.ought i φ)).mp h with
      ⟨_, h' | h' | h' | h' | h'⟩ | ⟨_, h' | h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  d2 := by
    rw [satCD2_iff]; intro i; obtain rfl := Fin.eq_zero i
    exact ⟨9, (litCounterSeq_labels 9).mpr (by omega), litCounter_unblocked_iff.mpr (by omega),
      (litCounterSeq_ideal 9).mpr (by simp [ceC2])⟩
  d3 := by
    rw [satCD3_iff]; intro w _ u _ i hw hwu; obtain rfl := Fin.eq_zero i
    rw [litCounterSeq_ideal] at hw ⊢; rw [litCounterSeq_rel] at hwu
    rcases hwu with ⟨hw0, _⟩ | ⟨hw1, _⟩ | ⟨_, hu2⟩
    · simp [ceC0, ceC2] at hw0 hw; omega
    · simp [ceC1, ceC2] at hw1 hw; omega
    · exact hu2
  apc := (satCAPC_iff 0 litCounterSeq).mpr (fun hk ↦ by omega)
  ioa := by
    rw [ioaSequentSatisfied_iff]; intro w hw; rw [ioaTupleSatisfied_iff]
    have h0 := (litCounterSeq_labels (w 0)).mp (hw 0)
    have hsplit : w 0 ∈ ceC0 ∨ w 0 ∈ ceC1 ∨ w 0 ∈ ceC2 := by
      simp only [ceC0, ceC1, ceC2, Finset.mem_insert, Finset.mem_singleton]; omega
    rcases hsplit with hc0 | hc1 | hc2
    · refine ⟨7, (litCounterSeq_labels 7).mpr (by omega), by simp, fun i ↦ ?_⟩
      obtain rfl := Fin.eq_zero i
      exact riPath_step ((litCounterSeq_rel (w 0) 7).mpr (Or.inl ⟨hc0, by simp [ceC0]⟩))
    · refine ⟨8, (litCounterSeq_labels 8).mpr (by omega), by simp, fun i ↦ ?_⟩
      obtain rfl := Fin.eq_zero i
      exact riPath_step ((litCounterSeq_rel (w 0) 8).mpr (Or.inr (Or.inl ⟨hc1, by simp [ceC1]⟩)))
    · refine ⟨12, (litCounterSeq_labels 12).mpr (by omega), by simp, fun i ↦ ?_⟩
      obtain rfl := Fin.eq_zero i
      exact riPath_step ((litCounterSeq_rel (w 0) 12).mpr (Or.inr (Or.inr ⟨hc2, by simp [ceC2]⟩)))

/-- Nonemptiness of the literal stability model carrier for `litCounterSeq` (witnessed by root
`0`). -/
theorem litCounter_root_world :
    Nonempty (stabilityWorlds litCounterSeq (Unblocked litCounterSeq litCounterThread.genTree)) :=
  ⟨⟨0, (litCounterSeq_labels 0).mpr (by omega), litCounter_unblocked_iff.mpr (by omega)⟩⟩

private theorem litCounter_stabilityRel_sub {w u :
    stabilityWorlds litCounterSeq (Unblocked litCounterSeq litCounterThread.genTree)}
    (h : stabilityRel litCounterSeq litCounterThread.genTree
      (Unblocked litCounterSeq litCounterThread.genTree) 0 w u) :
    ((0 : Fin 1), w.1, u.1) ∈ litCounterSeq.rel := by
  rw [stabilityRel_iff] at h
  induction h with
  | rel x y hxy =>
    rw [stabilitySRel_iff] at hxy
    rcases hxy with h' | ⟨v, hxv, hdb⟩
    · exact h'
    · rcases litCounter_directlyBlockedBy_iff.mp hdb with ⟨rfl, hu2⟩
      rw [litCounterSeq_rel] at hxv ⊢
      rcases hxv with ⟨_, h30⟩ | ⟨hx1, _⟩ | ⟨_, h32⟩
      · simp [ceC0] at h30
      · exact Or.inr (Or.inl ⟨hx1, by rw [hu2]; simp [ceC1]⟩)
      · simp [ceC2] at h32
  | refl x => exact (satCRef_iff _).mp litCounter_isStable.ref x.1 x.2.1 0
  | symm x y _ ih =>
    exact (satCEuc_iff _).mp litCounter_isStable.euc x.1 x.2.1 y.1 y.2.1 x.1 x.2.1 0 ih
      ((satCRef_iff _).mp litCounter_isStable.ref x.1 x.2.1 0)
  | trans x y z _ _ ih₁ ih₂ =>
    have hyx := (satCEuc_iff _).mp litCounter_isStable.euc x.1 x.2.1 y.1 y.2.1 x.1 x.2.1 0 ih₁
      ((satCRef_iff _).mp litCounter_isStable.ref x.1 x.2.1 0)
    exact (satCEuc_iff _).mp litCounter_isStable.euc y.1 y.2.1 x.1 x.2.1 z.1 z.2.1 0 hyx ih₂

/-- Refutation of the literal Truth Lemma in `thm:correctness-prove` (ii)
(`proofsearch_new.tex:719-760`): in the literal stability model `litStabilityModel` of the
literally stable sequent `litCounterSeq`, the unblocked world `1` satisfies `[0]¬p` despite
`(1, [0]¬p) ∈ Λ.gamma`, and consequently the root world `0` satisfies `litCounterFormula` despite
`(0, litCounterFormula) ∈ Λ.gamma`. -/
theorem litCounter_falsifies_truth_lemma :
    let M := litStabilityModel litCounter_isStable litCounter_disj litCounter_root_world
    (∃ (u : stabilityWorlds litCounterSeq (Unblocked litCounterSeq litCounterThread.genTree))
      (ψ : Formula 1), (u.1, ψ) ∈ litCounterSeq.gamma ∧ Satisfies M u ψ) ∧
    (∃ (w₀ : stabilityWorlds litCounterSeq (Unblocked litCounterSeq litCounterThread.genTree)),
      w₀.1 = 0 ∧ (w₀.1, litCounterFormula) ∈ litCounterSeq.gamma ∧
      Satisfies M w₀ litCounterFormula) := by
  intro M
  let u1 : stabilityWorlds litCounterSeq (Unblocked litCounterSeq litCounterThread.genTree) :=
    ⟨1, (litCounterSeq_labels 1).mpr (by omega), litCounter_unblocked_iff.mpr (by omega)⟩
  let u0 : stabilityWorlds litCounterSeq (Unblocked litCounterSeq litCounterThread.genTree) :=
    ⟨0, (litCounterSeq_labels 0).mpr (by omega), litCounter_unblocked_iff.mpr (by omega)⟩
  have hsat1 : Satisfies M u1 (.agBox 0 (.nvar 0)) := by
    rw [satisfies_agBox]; intro v hv
    rw [litStabilityModel_rel_iff] at hv
    have hrel := (litCounterSeq_rel u1.1 v.1).mp (litCounter_stabilityRel_sub hv)
    have hv1 : v.1 ∈ ceC1 := by
      rcases hrel with ⟨h10, _⟩ | ⟨_, hv1⟩ | ⟨h12, _⟩
      · simp [u1, ceC0] at h10
      · exact hv1
      · simp [u1, ceC2] at h12
    have hunb : v.1 ≠ 3 ∧ v.1 ≠ 5 := litCounter_unblocked_iff.mp v.2.2
    rw [satisfies_nvar, litStabilityModel_val_iff]; intro hmem
    rcases (litCounterSeq_gamma v.1 ceNP).mp hmem with
      ⟨_, h' | h' | h' | h' | h'⟩ | ⟨_, h' | h'⟩ | ⟨_, h'⟩ | ⟨hv45, _⟩
    case inr.inr.inr =>
      simp only [ceC1, Finset.mem_insert, Finset.mem_singleton] at hv1; omega
    all_goals cases h'
  refine ⟨⟨u1, .agBox 0 (.nvar 0), (litCounterSeq_gamma 1 ceBNP).mpr (by simp), hsat1⟩,
    ⟨u0, rfl, (litCounterSeq_gamma 0 litCounterFormula).mpr (by simp), ?_⟩⟩
  change Satisfies M u0
    (.or (.dia (.agBox 0 (.nvar 0))) (.or (.dia (.agBox 0 (.var 1))) (.box (.agBox 0 (.var 1)))))
  rw [satisfies_or, satisfies_dia]; exact Or.inl ⟨u1, hsat1⟩

end

end Papers.arxiv_2402_03148
