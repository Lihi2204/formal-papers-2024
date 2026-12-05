module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20341.Splitting

/-!
# The Atom Recognizer `R_irred` (Lemma 4) and Atomic Factor Transducer `AtomicF`

Formalizes the 26-state minimal atom recognizer `R_irred` (Table 3, Section 3.2), the algebraic
construction `R_irred = compl(R_split ∘ Mark) ∘ (Sink ∘ Audio)_filter` (Lemma 4), the atomic
factor transducer `AtomicF = R_irred_filter ∘ Scissors ∘ R_split_filter ∘ Multi` (Section 3.3),
the key identity `AtomicF ∘ Audio ≡ AtomicF ∘ Audio ∘ AtomicF`, and the Section 3.2 atom examples
(including infinitely many atoms `(332)^n`) of
*Conway's cosmological theorem and automata theory* (`arXiv:2409.20341`) by Pierre Lairez and
Aleksandr Storozhenko.

## Main definitions

- `atomCompactDFA`, `atomDFA`: exact 26-state minimal atom recognizer `R_irred` (Table 3).
- `complRecognizer`: complement recognizer obtained via Mathlib's `DFA` complement.
- `atomRecognizer`: `compl(R_split ∘ Mark) ∘ (Sink ∘ Audio)_filter`.
- `atomicFactorTransducer`: `R_irred_filter ∘ Scissors ∘ R_split_filter ∘ Multi`.

## Main results

- `atom_recognizer_correct` (**Lemma 4**): `atomRecognizer.inputLang = {x | x ∈ DayOne ∧ IsAtom x}`.
- `mem_atomDFA_accepts_iff`: `x ∈ atomDFA.accepts ↔ x ∈ DayOne ∧ IsAtom x`.
- `translates_atomicFactor_iff`: `atomicFactorTransducer.Translates u v ↔ u ∈ DayOne ∧
  IsAtomicFactor v u`.
- `atomicFactor_comp_audio_equiv`: `(AtomicF ∘ Audio) ≡ (AtomicF ∘ Audio) ∘ AtomicF`.
- `infinitely_many_atoms`: `(332)^n` is an atom in `DayOne` for all `n ≥ 1`.
-/

namespace Papers.arxiv_2409_20341

public section

/-! ### Exact 26-state Table 3 atom recognizer `R_irred` -/

/-- Exact 26-state minimal atom recognizer `R_irred` (Table 3, states `S, a..y`). -/
@[expose] def atomCompactDFA : CompactDFA where
  alphabetSize := 4
  numStates := 26
  start := 0
  deadCode := 31
  transDepth := 2
  transShift := 3
  transSlotMask := 7
  stateBits := 5
  stateMask := 31
  transTree :=
    .node
      (.node
        (.leaf 0xa2505ffcffb54c3a24e585c9f85c8385c8285f01)
        (.leaf 0x838818fffffbbff97fffa7ffffffff97fff8ffff))
      (.node (.leaf 0x87c8183c81ffd1fffdbffffe3fffeb9b98aa27e5) (.leaf 0xa2505a2725))
  acceptDepth := 0
  acceptTree :=
    .leaf 0x387c13e

/-- Table 3 minimal atom recognizer `R_irred` as a `PartialDFA Sym (Fin 26)`. -/
def atomDFA : FST.PartialDFA Sym (Fin 26) :=
  atomCompactDFA.toPartialDFASym (by decide)

theorem card_atomDFA_states : Fintype.card (Fin atomCompactDFA.numStates) = 26 :=
  Fintype.card_fin 26

/-! ### 58-state kernel-checked bisimulation proving Table 3 `R_irred` correct -/

/-- Normalize an `R_split` state code to `0..20` (alive) or `21` (dead). -/
private def norm21 (q : Nat) : Nat :=
  if q < 21 then q else 21

/-- Normalize an `R_irred` state code to `0..25` (alive) or `26` (dead). -/
private def norm26 (q : Nat) : Nat :=
  if q < 26 then q else 26

private def stepRsplitMaskAux (mask c : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | q + 1, acc =>
    let acc' :=
      if (mask >>> q) &&& 1 == 1 then
        let t := splittingCompactDFA.stepNat q c
        if t < 21 then acc ||| (1 <<< t) else acc
      else acc
    stepRsplitMaskAux mask c q acc'

private def stepRsplitMask (mask c : Nat) : Nat :=
  stepRsplitMaskAux mask c 21 0

private def evalMaskStep (qs0 : Nat) (ne : Bool) (mask c : Nat) : Nat :=
  let m := stepRsplitMask mask c
  if ne then
    let cut := splittingCompactDFA.stepNat qs0 4
    if cut < 21 then
      let t := splittingCompactDFA.stepNat cut c
      if t < 21 then m ||| (1 <<< t) else m
    else m
  else m

private structure AtomBisimCert : Type where
  numStates : Nat
  checkDepth : Nat
  treeDepth : Nat
  rsplitAcceptMask : Nat
  tree : NatTree

private def AtomBisimCert.entry (cert : AtomBisimCert) (i : Nat) : Nat :=
  (cert.tree.get cert.treeDepth (i >>> 2) >>> ((i &&& 3) * 64)) &&& ((1 <<< 64) - 1)

private def AtomBisimCert.stateBits (e : Nat) : Nat :=
  e &&& ((1 <<< 32) - 1)

private def packAtomState (qr qs0 ne mask : Nat) : Nat :=
  qr ||| (qs0 <<< 5) ||| (ne <<< 10) ||| (mask <<< 11)

private def AtomBisimCert.checkEntry (cert : AtomBisimCert) (i : Nat) : Bool :=
  let e := cert.entry i
  let qr := e &&& 31
  let qs0 := (e >>> 5) &&& 31
  let ne := (e >>> 10) &&& 1
  let mask := (e >>> 11) &&& ((1 <<< 21) - 1)
  let accR := atomCompactDFA.isAccept qr
  let accSpec := (ne == 1) && splittingCompactDFA.isAccept qs0 &&
    ((mask &&& cert.rsplitAcceptMask) == 0)
  (accR == accSpec) &&
  checkNat4 fun c ↦
    let j := (e >>> (32 + 6 * c)) &&& 63
    let qr2 := norm26 (atomCompactDFA.stepNat qr c)
    let qs02 := norm21 (splittingCompactDFA.stepNat qs0 c)
    let m2 := evalMaskStep qs0 (ne == 1) mask c
    j < cert.numStates && (AtomBisimCert.stateBits (cert.entry j) == packAtomState qr2 qs02 1 m2)

private def AtomBisimCert.check (cert : AtomBisimCert) : Bool :=
  0 < cert.numStates &&
  (AtomBisimCert.stateBits (cert.entry 0) == packAtomState 0 0 0 0) &&
  checkRange cert.checkEntry cert.numStates cert.checkDepth 0

private def atomBisimCert : AtomBisimCert where
  numStates := 58
  checkDepth := 6
  treeDepth := 4
  rsplitAcceptMask := 0xcbfff
  tree :=
    .node
      (.node
        (.node
          (.node
            (.leaf 0x10b181000004f7002892070000049800103185000004210010308100000000)
            (.leaf 0x7b674c0008051a00d4e34c4020055a00d23cf2200404fa008a1c5f000104ba))
          (.node
            (.leaf 0x8a145f02020486001031a61000044300289587040004a7001031a500000463)
            (.leaf 0x8a1e1f0201849a0078e7770000343a008a195f000204da00b0e34c00a0055a)))
        (.node
          (.node
            (.leaf 0x11b1810000050e0068e34c400005540064b617200004e900289587000004b9)
            (.leaf 0x8a1c5f040104ba0094e34c0080059a0090e34c00800574008a159f040204ad))
          (.node
            (.leaf 0x1251810000052f00a8e34c8000057200a4e34c00400553008a1a1f0201048c)
            (.leaf 0xa8e34c00c0057a008a1c5f040304ba))))
      (.node
        (.node
          (.node
            (.leaf 0x5544d20800042500289447020004840010319000000442003ce34c00000550)
            (.leaf 0x78e7500000444b0078e7650000447a00965965000006ba0094e34c00000592))
          (.node
            (.leaf 0x78e7670000242a00289947000004c8003ce34c008005560078b74c001004f5)
            (.leaf 0x78e7660000645a007a574c0010053a00a8e34c8040057a00e4e34c0060055a)))
        (.node
          (.node
            (.leaf 0x90e34c00000571007a374c000404fa008a181f0000849a0078e75c0000143a)
            (.leaf 0x7a374c001404fa008a1adf0202849a0078e7661000245a00a8e34c0040057a))
          (.node
            (.leaf 0xc2fbad0800143a00b0e34c0020055a008a1adf0200849a0078e7660000245a)
            (.leaf 0x0))))

private theorem atomBisimCert_check : atomBisimCert.check = true := rfl

private def evalAtomSpec : Nat → Bool → Nat → List Nat → Nat × Bool × Nat
  | qs0, ne, mask, [] => (norm21 qs0, ne, mask)
  | qs0, ne, mask, c :: cs =>
    evalAtomSpec (norm21 (splittingCompactDFA.stepNat qs0 c)) true (evalMaskStep qs0 ne mask c) cs

private theorem evalAtomSpec_append (qs0 : Nat) (ne : Bool) (mask : Nat) (u v : List Nat) :
    evalAtomSpec qs0 ne mask (u ++ v) =
      let res := evalAtomSpec qs0 ne mask u
      evalAtomSpec res.1 res.2.1 res.2.2 v := by
  induction u generalizing qs0 ne mask with
  | nil =>
    cases v with
    | nil =>
      simp only [List.nil_append, evalAtomSpec]
      have h : norm21 (norm21 qs0) = norm21 qs0 := by unfold norm21; split_ifs <;> omega
      rw [h]
    | cons c cs =>
      simp only [List.nil_append, evalAtomSpec]
      have hstep : ∀ x, splittingCompactDFA.stepNat (norm21 qs0) x =
          splittingCompactDFA.stepNat qs0 x := by
        intro x
        unfold norm21
        split_ifs with h
        · rfl
        · rw [splittingCompactDFA.stepNat_of_ge (by change ¬ 21 < 21; omega),
            splittingCompactDFA.stepNat_of_ge (by change ¬ qs0 < 21; exact h)]
      simp only [evalMaskStep, hstep]
  | cons c cs ih =>
    simpa [evalAtomSpec] using ih (norm21 (splittingCompactDFA.stepNat qs0 c)) true
      (evalMaskStep qs0 ne mask c)

private theorem testBit_lt_of_mask {x n k : Nat} (hx : x < 2 ^ n) (hk : n ≤ k) :
    Nat.testBit x k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))

private theorem testBit_two_pow_sub_one {n k : Nat} :
    Nat.testBit (2 ^ n - 1) k = decide (k < n) := by
  rw [Nat.testBit_two_pow_sub_one]

private theorem testBit_shiftLeft_sub_one (n k : Nat) :
    Nat.testBit ((1 <<< n) - 1) k = decide (k < n) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem atom_stateBits_mp {e qr qs0 ne mask : Nat}
    (hqr : qr < 32) (hqs0 : qs0 < 32) (hne : ne < 2) (hmask : mask < 2 ^ 21)
    (h : AtomBisimCert.stateBits e = packAtomState qr qs0 ne mask) :
    (e &&& 31 = qr) ∧ (((e >>> 5) &&& 31) = qs0) ∧
    (((e >>> 10) &&& 1) = ne) ∧ (((e >>> 11) &&& ((1 <<< 21) - 1)) = mask) := by
  unfold AtomBisimCert.stateBits packAtomState at h
  have hbit : ∀ k, Nat.testBit (e &&& ((1 <<< 32) - 1)) k =
      Nat.testBit (qr ||| (qs0 <<< 5) ||| (ne <<< 10) ||| (mask <<< 11)) k :=
    fun k ↦ congrArg (fun x ↦ Nat.testBit x k) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    have hk := hbit k
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_shiftLeft_sub_one] at hk ⊢
    by_cases h5 : k < 5
    · simp only [show k < 32 by omega, decide_true, Bool.and_true, show ¬ 5 ≤ k by omega,
        show ¬ 10 ≤ k by omega, show ¬ 11 ≤ k by omega, decide_false, Bool.false_and,
        Bool.or_false] at hk
      have h31 : Nat.testBit 31 k = true := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true h5
      rw [hk, h31, Bool.and_true]
    · have h31 : Nat.testBit 31 k = false := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp [h5]
      rw [h31, Bool.and_false, testBit_lt_of_mask (n := 5) (by omega) (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    have hk := hbit (5 + k)
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_shiftLeft_sub_one] at hk ⊢
    by_cases h5 : k < 5
    · have hqr0 : Nat.testBit qr (5 + k) = false :=
        testBit_lt_of_mask (n := 5) (by omega) (by omega)
      simp only [show 5 + k < 32 by omega, decide_true, Bool.and_true, hqr0, Bool.false_or,
        show 5 ≤ 5 + k by omega, show 5 + k - 5 = k by omega, show ¬ 10 ≤ 5 + k by omega,
        show ¬ 11 ≤ 5 + k by omega, decide_false, Bool.false_and, Bool.or_false,
        Bool.true_and] at hk
      have h31 : Nat.testBit 31 k = true := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true h5
      rw [hk, h31, Bool.and_true]
    · have h31 : Nat.testBit 31 k = false := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp [h5]
      rw [h31, Bool.and_false, testBit_lt_of_mask (n := 5) (by omega) (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    have hk := hbit (10 + k)
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_shiftLeft_sub_one] at hk ⊢
    by_cases h1 : k < 1
    · have hk0 : k = 0 := by omega
      subst hk0
      have hqr0 : Nat.testBit qr 10 = false := testBit_lt_of_mask (n := 5) (by omega) (by omega)
      have hqs0_0 : Nat.testBit qs0 5 = false := testBit_lt_of_mask (n := 5) (by omega) (by omega)
      simp only [show (10 + 0 : Nat) = 10 by rfl, show (10 : Nat) < 32 by omega, decide_true,
        Bool.and_true, hqr0, hqs0_0, Bool.false_or, show 5 ≤ 10 by omega,
        show 10 - 5 = 5 by rfl, show 10 ≤ 10 by omega, show 10 - 10 = 0 by rfl,
        show ¬ 11 ≤ 10 by omega, decide_false, Bool.false_and, Bool.or_false,
        Bool.true_and] at hk
      simpa using hk
    · have h1_bit : Nat.testBit 1 k = false := testBit_lt_of_mask (n := 1) (by omega) (by omega)
      rw [h1_bit, Bool.and_false, testBit_lt_of_mask (n := 1) (by omega) (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    have hk := hbit (11 + k)
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_shiftLeft_sub_one] at hk ⊢
    by_cases h21 : k < 21
    · have hqr0 : Nat.testBit qr (11 + k) = false :=
        testBit_lt_of_mask (n := 5) (by omega) (by omega)
      have hqs0_0 : Nat.testBit qs0 (11 + k - 5) = false :=
        testBit_lt_of_mask (n := 5) (by omega) (by omega)
      have hne0 : Nat.testBit ne (11 + k - 10) = false :=
        testBit_lt_of_mask (n := 1) (by omega) (by omega)
      simp only [show 11 + k < 32 by omega, decide_true, Bool.and_true, hqr0, hqs0_0, hne0,
        Bool.false_or, show 5 ≤ 11 + k by omega, show 10 ≤ 11 + k by omega,
        show 11 ≤ 11 + k by omega, show 11 + k - 11 = k by omega, Bool.true_and] at hk
      rw [hk, decide_eq_true h21, Bool.and_true]
    · rw [decide_eq_false h21, Bool.and_false, testBit_lt_of_mask (n := 21) hmask (by omega)]

private theorem stepRsplitMaskAux_lt (mask c k acc : Nat) (hacc : acc < 2 ^ 21) :
    stepRsplitMaskAux mask c k acc < 2 ^ 21 := by
  induction k generalizing acc with
  | zero => exact hacc
  | succ k ih =>
    unfold stepRsplitMaskAux
    dsimp only
    apply ih
    split_ifs with h1 h2
    · rw [Nat.lt_iff_le_pred (by omega)]
      have hpow : (1 <<< splittingCompactDFA.stepNat k c) < 2 ^ 21 := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) h2
      exact Nat.le_sub_one_of_lt (Nat.or_lt_two_pow hacc hpow)
    · exact hacc
    · exact hacc

private theorem evalMaskStep_lt (qs0 : Nat) (ne : Bool) (mask c : Nat) :
    evalMaskStep qs0 ne mask c < 2 ^ 21 := by
  unfold evalMaskStep
  dsimp only
  have hm : stepRsplitMask mask c < 2 ^ 21 := stepRsplitMaskAux_lt mask c 21 0 (by decide)
  split_ifs with h1 h2 h3
  · exact Nat.or_lt_two_pow hm (by
      rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) h3)
  · exact hm
  · exact hm
  · exact hm

private theorem atomCompactDFA_acceptsNat_eq_spec (w : List Nat) (hw : ∀ c ∈ w, c < 4) :
    atomCompactDFA.acceptsNat w =
      let res := evalAtomSpec 0 false 0 w
      res.2.1 && splittingCompactDFA.isAccept res.1 && ((res.2.2 &&& 0xcbfff) == 0) := by
  have hcheck := atomBisimCert_check
  simp only [AtomBisimCert.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  obtain ⟨⟨hpos, hinit⟩, hrange⟩ := hcheck
  have hall := checkRange_zero hrange (by decide)
  have hwalk : ∀ (ws : List Nat), (∀ c ∈ ws, c < 4) →
      ∀ i < atomBisimCert.numStates, ∀ qr qs0 ne mask,
        AtomBisimCert.stateBits (atomBisimCert.entry i) =
          packAtomState qr qs0 (if ne then 1 else 0) mask →
        qr < 32 → qs0 < 32 → mask < 2 ^ 21 →
        atomCompactDFA.isAccept (atomCompactDFA.evalNat qr ws) =
          let res := evalAtomSpec qs0 ne mask ws
          res.2.1 && splittingCompactDFA.isAccept res.1 && ((res.2.2 &&& 0xcbfff) == 0) := by
    intro ws hws
    induction ws with
    | nil =>
      intro i hi qr qs0 ne mask hst hqr hqs0 hmask
      have hent := hall i hi
      simp only [AtomBisimCert.checkEntry, Bool.and_eq_true, beq_iff_eq] at hent
      have hne_lt : (if ne then 1 else 0) < 2 := by cases ne <;> decide
      obtain ⟨h1, h2, h3, h4⟩ := atom_stateBits_mp hqr hqs0 hne_lt hmask hst
      rw [h1, h2, h3, h4] at hent
      simp only [CompactDFA.evalNat_nil, evalAtomSpec]
      have hacc_norm : atomCompactDFA.isAccept (atomCompactDFA.norm qr) =
          atomCompactDFA.isAccept qr :=
        atomCompactDFA.isAccept_norm (by decide) qr
      have hqs0_acc : splittingCompactDFA.isAccept (norm21 qs0) =
          splittingCompactDFA.isAccept qs0 := by
        unfold norm21
        split_ifs with h
        · rfl
        · rw [splittingCompactDFA.isAccept_of_ge (by change ¬ 21 < 21; omega),
            splittingCompactDFA.isAccept_of_ge (by change ¬ qs0 < 21; exact h)]
      have hne_eq : ((if ne then 1 else 0) == 1) = ne := by cases ne <;> rfl
      rw [hacc_norm, hqs0_acc, hent.1, hne_eq]
      rfl
    | cons c cs ih =>
      intro i hi qr qs0 ne mask hst hqr hqs0 hmask
      have hc : c < 4 := hws c (List.mem_cons_self ..)
      have hcs : ∀ x ∈ cs, x < 4 := fun x hx ↦ hws x (List.mem_cons_of_mem c hx)
      have hent := hall i hi
      simp only [AtomBisimCert.checkEntry, Bool.and_eq_true, beq_iff_eq] at hent
      have hne_lt : (if ne then 1 else 0) < 2 := by cases ne <;> decide
      obtain ⟨h1, h2, h3, h4⟩ := atom_stateBits_mp hqr hqs0 hne_lt hmask hst
      rw [h1, h2, h3, h4] at hent
      have hstep := checkNat4_eq_true hent.2 c hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstep
      have hne_eq : ((if ne then 1 else 0) == 1) = ne := by cases ne <;> rfl
      rw [hne_eq] at hstep
      set j := (atomBisimCert.entry i >>> (32 + 6 * c)) &&& 63
      set qr2 := norm26 (atomCompactDFA.stepNat qr c)
      set qs02 := norm21 (splittingCompactDFA.stepNat qs0 c)
      set m2 := evalMaskStep qs0 ne mask c
      have hqr2 : qr2 < 32 := by unfold qr2 norm26; split_ifs <;> omega
      have hqs02 : qs02 < 32 := by unfold qs02 norm21; split_ifs <;> omega
      have hm2 : m2 < 2 ^ 21 := evalMaskStep_lt qs0 ne mask c
      have hih := ih hcs j hstep.1 qr2 qs02 true m2 hstep.2 hqr2 hqs02 hm2
      simp only [CompactDFA.evalNat_cons, evalAtomSpec]
      have hqr_eval : atomCompactDFA.evalNat (atomCompactDFA.stepNat qr c) cs =
          atomCompactDFA.evalNat qr2 cs := by
        unfold qr2 norm26
        split_ifs with h
        · rfl
        · have hge : ¬ atomCompactDFA.stepNat qr c < atomCompactDFA.numStates := h
          have hge2 : ¬ (26 : Nat) < atomCompactDFA.numStates := by decide
          rw [atomCompactDFA.evalNat_of_ge (by decide) hge,
            atomCompactDFA.evalNat_of_ge (by decide) hge2]
      rw [hqr_eval]
      exact hih
  exact hwalk w hw 0 hpos 0 0 false 0 hinit (by decide) (by decide) (by decide)

private theorem testBit_stepRsplitMaskAux (mask c k acc q' : Nat) :
    Nat.testBit (stepRsplitMaskAux mask c k acc) q' = true ↔
      Nat.testBit acc q' = true ∨
      (q' < 21 ∧ ∃ q < k, Nat.testBit mask q = true ∧ splittingCompactDFA.stepNat q c = q') := by
  induction k generalizing acc with
  | zero => simp [stepRsplitMaskAux]
  | succ k ih =>
    unfold stepRsplitMaskAux
    dsimp only
    rw [ih]
    have hbitk : ((mask >>> k) &&& 1 == 1) = Nat.testBit mask k := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      cases Nat.mod_two_eq_zero_or_one (mask / 2 ^ k) with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hbitk]
    constructor
    · rintro (hacc | ⟨hq', q, hq, hmq, hst⟩)
      · split_ifs at hacc with hmk ht
        · rw [Nat.testBit_or, Bool.or_eq_true] at hacc
          rcases hacc with hacc | hsh
          · exact Or.inl hacc
          · rw [Nat.testBit_shiftLeft] at hsh
            have hq'_eq : q' = splittingCompactDFA.stepNat k c := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh
              have h1 := hsh.2
              have : q' - splittingCompactDFA.stepNat k c = 0 := by
                by_contra hne
                have := testBit_lt_of_mask (x := 1) (n := 1)
                  (k := q' - splittingCompactDFA.stepNat k c) (by omega) (by omega)
                rw [this] at h1; exact Bool.false_ne_true h1
              omega
            exact Or.inr ⟨hq'_eq ▸ ht, k, Nat.lt_succ_self k, hmk, hq'_eq.symm⟩
        · exact Or.inl hacc
        · exact Or.inl hacc
      · exact Or.inr ⟨hq', q, Nat.lt_succ_of_lt hq, hmq, hst⟩
    · rintro (hacc | ⟨hq', q, hq, hmq, hst⟩)
      · left
        split_ifs with hmk ht
        · rw [Nat.testBit_or, hacc]; rfl
        · exact hacc
        · exact hacc
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
        · exact Or.inr ⟨hq', q, hlt, hmq, hst⟩
        · left
          rw [hst]
          simp only [hmq, hq', ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
          right
          rw [Nat.testBit_shiftLeft, Nat.sub_self]
          simp

private theorem testBit_stepRsplitMask (mask c q' : Nat) :
    Nat.testBit (stepRsplitMask mask c) q' = true ↔
      q' < 21 ∧ ∃ q < 21, Nat.testBit mask q = true ∧ splittingCompactDFA.stepNat q c = q' := by
  simpa [stepRsplitMask] using testBit_stepRsplitMaskAux mask c 21 0 q'

private theorem evalAtomSpec_spec (w : List Nat) (hw : ∀ c ∈ w, c < 4) :
    let res := evalAtomSpec 0 false 0 w
    res.1 = norm21 (splittingCompactDFA.evalNat 0 w) ∧
    res.2.1 = !w.isEmpty ∧
    (∀ q < 21, Nat.testBit res.2.2 q = true ↔
      ∃ u v : List Nat, u ≠ [] ∧ v ≠ [] ∧ w = u ++ v ∧
        splittingCompactDFA.evalNat 0 (u ++ [4] ++ v) = q) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, rfl, fun q _ ↦ ?_⟩
    simp only [evalAtomSpec, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro u v hu _ hnil _
    exact hu (List.append_eq_nil_iff.mp hnil.symm).1
  | append_singleton p c ih =>
    have hp : ∀ x ∈ p, x < 4 := fun x hx ↦ hw x (List.mem_append_left [c] hx)
    obtain ⟨ih1, ih2, ih3⟩ := ih hp
    rw [evalAtomSpec_append]
    set res := evalAtomSpec 0 false 0 p
    have hstep_single : evalAtomSpec res.1 res.2.1 res.2.2 [c] =
        (norm21 (splittingCompactDFA.stepNat res.1 c), true,
          evalMaskStep res.1 res.2.1 res.2.2 c) := by
      simp only [evalAtomSpec]
      have h : norm21 (norm21 (splittingCompactDFA.stepNat res.1 c)) =
          norm21 (splittingCompactDFA.stepNat res.1 c) := by
        unfold norm21; split_ifs <;> omega
      rw [h]
    rw [hstep_single]
    have hstep_norm : ∀ x, splittingCompactDFA.stepNat res.1 x =
        splittingCompactDFA.stepNat (splittingCompactDFA.evalNat 0 p) x := by
      intro x
      rw [ih1]
      unfold norm21
      split_ifs with h
      · rfl
      · rw [splittingCompactDFA.stepNat_of_ge (by change ¬ 21 < 21; omega),
          splittingCompactDFA.stepNat_of_ge (by change ¬ _ < 21; exact h)]
    refine ⟨?_, by simp, fun q hq ↦ ?_⟩
    · rw [hstep_norm c, splittingCompactDFA.evalNat_append 0 p [c] (by decide),
        splittingCompactDFA.evalNat_singleton (by decide)]
    · unfold evalMaskStep
      dsimp only
      rw [ih2, hstep_norm 4]
      constructor
      · intro hbit
        by_cases hp_nil : p = []
        · subst hp_nil
          simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbit
          obtain ⟨_, q0, hq0, hbit0, _⟩ := (testBit_stepRsplitMask _ c q).mp hbit
          obtain ⟨u, _, hu, _, hnil, _⟩ := (ih3 q0 hq0).mp hbit0
          exact absurd (List.append_eq_nil_iff.mp hnil.symm).1 hu
        · have hne_p : (!p.isEmpty) = true := by
            cases p with | nil => contradiction | cons _ _ => rfl
          simp only [hne_p, ↓reduceIte] at hbit
          have hcase : Nat.testBit (stepRsplitMask res.2.2 c) q = true ∨
              (splittingCompactDFA.stepNat (splittingCompactDFA.evalNat 0 p) 4 < 21 ∧
                splittingCompactDFA.stepNat
                  (splittingCompactDFA.stepNat (splittingCompactDFA.evalNat 0 p) 4) c = q) := by
            split_ifs at hbit with hcut ht
            · rw [Nat.testBit_or, Bool.or_eq_true] at hbit
              rcases hbit with hm | hsh
              · exact Or.inl hm
              · right
                refine ⟨hcut, ?_⟩
                rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hsh
                have : q - splittingCompactDFA.stepNat
                    (splittingCompactDFA.stepNat (splittingCompactDFA.evalNat 0 p) 4) c = 0 := by
                  by_contra hne
                  have := testBit_lt_of_mask (x := 1) (n := 1)
                    (k := q - splittingCompactDFA.stepNat
                      (splittingCompactDFA.stepNat (splittingCompactDFA.evalNat 0 p) 4) c)
                    (by omega) (by omega)
                  rw [this] at hsh; exact Bool.false_ne_true hsh.2
                omega
            · exact Or.inl hbit
            · exact Or.inl hbit
          rcases hcase with hm | ⟨hcut, hqeq⟩
          · obtain ⟨_, q0, hq0, hbit0, hst⟩ := (testBit_stepRsplitMask _ c q).mp hm
            obtain ⟨u, v', hu, hv', hp_eq, hev⟩ := (ih3 q0 hq0).mp hbit0
            refine ⟨u, v' ++ [c], hu, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
              by rw [hp_eq, List.append_assoc], ?_⟩
            rw [← List.append_assoc, splittingCompactDFA.evalNat_append 0 _ [c] (by decide), hev,
              splittingCompactDFA.evalNat_singleton (by decide), hst]
          · refine ⟨p, [c], hp_nil, List.cons_ne_nil _ _, rfl, ?_⟩
            have happ : p ++ [4] ++ [c] = p ++ [4, c] := List.append_assoc p [4] [c]
            rw [happ, splittingCompactDFA.evalNat_append 0 p [4, c] (by decide),
              CompactDFA.evalNat_cons, splittingCompactDFA.evalNat_singleton (by decide), hqeq]
      · rintro ⟨u, v, hu, hv, hp_eq, hev⟩
        have hne_p : (!p.isEmpty) = true := by
          cases p with
          | nil =>
            have hlen := congrArg List.length hp_eq
            have h1 := List.length_pos_of_ne_nil hu
            have h2 := List.length_pos_of_ne_nil hv
            simp at hlen; omega
          | cons _ _ => rfl
        simp only [hne_p, ↓reduceIte]
        cases hv_rev : v.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hv_rev) hv
        | cons last rinit =>
          have hv_eq : v = rinit.reverse ++ [last] := by
            have := congrArg List.reverse hv_rev
            simpa using this
          rw [hv_eq, ← List.append_assoc] at hp_eq
          have hpair := List.append_inj_right' hp_eq rfl
          have hp_u : p = u ++ rinit.reverse := List.append_inj_left' hp_eq rfl
          have hclast : c = last := by simpa using hpair
          subst hclast
          cases hrinit : rinit.reverse with
          | nil =>
            rw [hrinit, List.nil_append] at hv_eq
            rw [hrinit, List.append_nil] at hp_u
            have happ : u ++ [4] ++ [c] = u ++ [4, c] := List.append_assoc u [4] [c]
            rw [hv_eq, happ, splittingCompactDFA.evalNat_append 0 u [4, c] (by decide),
              ← hp_u, CompactDFA.evalNat_cons,
              splittingCompactDFA.evalNat_singleton (by decide)] at hev
            have hst_eq : splittingCompactDFA.stepNat
                (splittingCompactDFA.stepNat (splittingCompactDFA.evalNat 0 p) 4) c = q := hev
            have hcut : splittingCompactDFA.stepNat (splittingCompactDFA.evalNat 0 p) 4 < 21 := by
              by_contra hnot
              have := splittingCompactDFA.stepNat_of_ge (by change ¬ _ < 21; exact hnot) c
              rw [this] at hst_eq
              have : splittingCompactDFA.deadCode = 63 := rfl
              omega
            simp only [hcut, ↓reduceIte, hst_eq, hq, Nat.testBit_or, Bool.or_eq_true]
            right
            rw [Nat.testBit_shiftLeft, Nat.sub_self]; simp
          | cons b bs =>
            have hv'_ne : b :: bs ≠ [] := List.cons_ne_nil _ _
            rw [hv_eq, hrinit, ← List.append_assoc,
              splittingCompactDFA.evalNat_append 0 _ [c] (by decide),
              splittingCompactDFA.evalNat_singleton (by decide)] at hev
            set q0 := splittingCompactDFA.evalNat 0 (u ++ [4] ++ (b :: bs))
            have hst_eq : splittingCompactDFA.stepNat q0 c = q := hev
            have hq0 : q0 < 21 := by
              by_contra hnot
              have := splittingCompactDFA.stepNat_of_ge (by change ¬ _ < 21; exact hnot) c
              rw [this] at hst_eq
              have : splittingCompactDFA.deadCode = 63 := rfl
              omega
            have hbit0 : Nat.testBit res.2.2 q0 = true :=
              (ih3 q0 hq0).mpr ⟨u, b :: bs, hu, hv'_ne, by rw [hp_u, hrinit], rfl⟩
            have hbit_m : Nat.testBit (stepRsplitMask res.2.2 c) q = true :=
              (testBit_stepRsplitMask _ c q).mpr ⟨hq, q0, hq0, hbit0, hst_eq⟩
            split_ifs
            · rw [Nat.testBit_or, hbit_m]; rfl
            · exact hbit_m
            · exact hbit_m

private theorem mask_and_rsplitAcceptMask_eq_zero_iff (mask : Nat) (hmask : mask < 2 ^ 21) :
    ((mask &&& 0xcbfff) == 0) = true ↔
      ∀ q < 21, Nat.testBit mask q = true → splittingCompactDFA.isAccept q = false := by
  have hacc_bit : ∀ q < 21, Nat.testBit 0xcbfff q = splittingCompactDFA.isAccept q := by
    intro q hq
    match q, hq with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
    | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl
    | 15, _ => rfl | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl | 19, _ => rfl
    | 20, _ => rfl | _ + 21, hq => omega
  rw [beq_iff_eq]
  constructor
  · intro h0 q hq hbit
    have := congrArg (fun x ↦ Nat.testBit x q) h0
    simp only [Nat.testBit_and, Nat.zero_testBit, hbit, Bool.true_and, hacc_bit q hq] at this
    exact this
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro q
    simp only [Nat.testBit_and, Nat.zero_testBit]
    by_cases hq : q < 21
    · rw [hacc_bit q hq]
      cases hbm : Nat.testBit mask q
      · rfl
      · simp [hall q hq hbm]
    · rw [testBit_lt_of_mask (n := 21) hmask (by omega), Bool.false_and]

private theorem evalAtomSpec_mask_lt (qs0 : Nat) (ne : Bool) (mask : Nat) (w : List Nat)
    (hmask : mask < 2 ^ 21) : (evalAtomSpec qs0 ne mask w).2.2 < 2 ^ 21 := by
  induction w generalizing qs0 ne mask with
  | nil => exact hmask
  | cons c cs ih =>
    exact ih _ true _ (evalMaskStep_lt qs0 ne mask c)

private theorem isSplitting_embed_iff_mem_dayOne (x : List Sym) :
    IsSplitting (WithMark.embed x) ↔ x ∈ DayOne := by
  rw [isSplitting_iff, WithMark.strip_embed, splitBlocks_embed]
  constructor
  · exact fun h ↦ h.1
  · intro hx
    refine ⟨hx, splitsInto_iff.mpr ⟨by simp, fun _ ↦ by simp⟩⟩

private theorem isSplitting_embed_mark_embed_iff (u v : List Sym) :
    IsSplitting (WithMark.embed u ++ [.mark] ++ WithMark.embed v) ↔
      (u ++ v) ∈ DayOne ∧ SplitsInto (u ++ v) [u, v] := by
  rw [isSplitting_iff]
  have hstrip : WithMark.strip (WithMark.embed u ++ [.mark] ++ WithMark.embed v) = u ++ v := by
    simp [WithMark.strip_append, WithMark.strip_embed]
  have hsb : splitBlocks (WithMark.embed u ++ [.mark] ++ WithMark.embed v) = [u, v] := by
    rw [splitBlocks_append_mark, splitBlocks_embed, splitBlocks_embed]; rfl
  rw [hstrip, hsb]

private theorem map_augToFin_embed (x : List Sym) :
    (WithMark.embed x).map (fun c : AugSym ↦ c.toFin.val) = x.map (fun a ↦ a.toFin.val) := by
  induction x with
  | nil => rfl
  | cons a rest ih =>
    change (AugSym.toFin (.sym a)).val :: (WithMark.embed rest).map (fun c : AugSym ↦ c.toFin.val) =
      a.toFin.val :: rest.map (fun a ↦ a.toFin.val)
    rw [ih]
    congr 1
    cases a <;> rfl

/-- Exact characterization of Table 3 `atomCompactDFA`: accepts `x` iff `x ∈ DayOne ∧ IsAtom x`. -/
theorem atomCompactDFA_acceptsNat_iff (x : List Sym) :
    atomCompactDFA.acceptsNat (x.map fun a ↦ a.toFin.val) = true ↔ x ∈ DayOne ∧ IsAtom x := by
  have hw : ∀ c ∈ x.map fun a ↦ a.toFin.val, c < 4 := by
    intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact a.toFin.isLt
  rw [atomCompactDFA_acceptsNat_eq_spec _ hw]
  set res := evalAtomSpec 0 false 0 (x.map fun a ↦ a.toFin.val)
  obtain ⟨h1, h2, h3⟩ := evalAtomSpec_spec (x.map fun a ↦ a.toFin.val) hw
  have hmask_lt : res.2.2 < 2 ^ 21 := evalAtomSpec_mask_lt 0 false 0 _ (by decide)
  rw [Bool.and_eq_true, Bool.and_eq_true,
    mask_and_rsplitAcceptMask_eq_zero_iff res.2.2 hmask_lt]
  have hne_iff : res.2.1 = true ↔ x ≠ [] := by
    rw [h2]; cases x <;> simp
  have hday_iff : splittingCompactDFA.isAccept res.1 = true ↔ x ∈ DayOne := by
    rw [h1]
    have hacc_norm : splittingCompactDFA.isAccept (norm21 (splittingCompactDFA.evalNat 0
        (x.map fun a ↦ a.toFin.val))) =
        splittingCompactDFA.acceptsNat (x.map fun a ↦ a.toFin.val) := by
      rw [CompactDFA.acceptsNat_eq_isAccept]
      have hst : splittingCompactDFA.start = 0 := rfl
      rw [hst]
      unfold norm21
      split_ifs with h
      · rfl
      · rw [splittingCompactDFA.isAccept_of_ge (by change ¬ 21 < 21; omega),
          splittingCompactDFA.isAccept_of_ge (by change ¬ _ < 21; exact h)]
    rw [hacc_norm, ← map_augToFin_embed, ← isSplitting_iff_splittingCompactDFA,
      isSplitting_embed_iff_mem_dayOne]
  rw [hne_iff, hday_iff]
  have hofFin : ∀ (ws : List Nat), (∀ c ∈ ws, c < 4) →
      ∃ ys : List Sym, ys.map (fun a ↦ a.toFin.val) = ws := by
    intro ws hws
    induction ws with
    | nil => exact ⟨[], rfl⟩
    | cons c cs ih =>
      obtain ⟨ys, hys⟩ := ih (fun a ha ↦ hws a (List.mem_cons_of_mem c ha))
      have hc : c < 4 := hws c (List.mem_cons_self ..)
      refine ⟨Sym.ofFin ⟨c, hc⟩ :: ys, ?_⟩
      simp [hys]
  have hmap_inj : Function.Injective (fun a : Sym ↦ a.toFin.val) := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  constructor
  · rintro ⟨⟨hne, hday⟩, hnomask⟩
    refine ⟨hday, ?_⟩
    rw [isAtom_iff]
    refine ⟨hne, fun u v hu hv hsp ↦ ?_⟩
    have hx_eq : x = u ++ v := by simpa using (splitsInto_iff.mp hsp).1
    have his : IsSplitting (WithMark.embed u ++ [.mark] ++ WithMark.embed v) :=
      (isSplitting_embed_mark_embed_iff u v).mpr ⟨hx_eq ▸ hday, hx_eq ▸ hsp⟩
    rw [isSplitting_iff_splittingCompactDFA] at his
    have hmap_uv :
        ((WithMark.embed u ++ [.mark] ++ WithMark.embed v : List AugSym).map
          fun c ↦ c.toFin.val) =
        u.map (fun a ↦ a.toFin.val) ++ [4] ++ v.map (fun a ↦ a.toFin.val) := by
      simp [List.map_append, map_augToFin_embed, show (AugSym.toFin .mark).val = 4 from rfl]
    rw [hmap_uv] at his
    rw [CompactDFA.acceptsNat_eq_isAccept] at his
    set q := splittingCompactDFA.evalNat 0
      (u.map (fun a ↦ a.toFin.val) ++ [4] ++ v.map (fun a ↦ a.toFin.val))
    have hq21 : q < 21 := splittingCompactDFA.lt_numStates_of_isAccept his
    have hbit : Nat.testBit res.2.2 q = true :=
      (h3 q hq21).mpr ⟨u.map (fun a ↦ a.toFin.val), v.map (fun a ↦ a.toFin.val),
        by simp [hu], by simp [hv], by rw [hx_eq, List.map_append], rfl⟩
    have hfalse := hnomask q hq21 hbit
    change splittingCompactDFA.isAccept q = true at his
    rw [hfalse] at his
    exact Bool.false_ne_true his
  · rintro ⟨hday, hat⟩
    rw [isAtom_iff] at hat
    refine ⟨⟨hat.1, hday⟩, fun q hq hbit ↦ ?_⟩
    obtain ⟨us, vs, hus, hvs, hsplit, hev⟩ := (h3 q hq).mp hbit
    have hus4 : ∀ c ∈ us, c < 4 := fun c hc ↦ hw c (hsplit ▸ List.mem_append_left vs hc)
    have hvs4 : ∀ c ∈ vs, c < 4 := fun c hc ↦ hw c (hsplit ▸ List.mem_append_right us hc)
    obtain ⟨u, rfl⟩ := hofFin us hus4
    obtain ⟨v, rfl⟩ := hofFin vs hvs4
    have hu : u ≠ [] := fun h ↦ hus (by simp [h])
    have hv : v ≠ [] := fun h ↦ hvs (by simp [h])
    have hx_eq : x = u ++ v := by
      rw [← List.map_append] at hsplit
      exact List.map_injective_iff.mpr hmap_inj hsplit
    by_contra hacc
    have hacc_t : splittingCompactDFA.isAccept q = true := by
      cases h : splittingCompactDFA.isAccept q <;> simp_all
    have hmap_uv :
        ((WithMark.embed u ++ [.mark] ++ WithMark.embed v : List AugSym).map
          fun c ↦ c.toFin.val) =
        u.map (fun a ↦ a.toFin.val) ++ [4] ++ v.map (fun a ↦ a.toFin.val) := by
      simp [List.map_append, map_augToFin_embed, show (AugSym.toFin .mark).val = 4 from rfl]
    have his : IsSplitting (WithMark.embed u ++ [.mark] ++ WithMark.embed v) := by
      rw [isSplitting_iff_splittingCompactDFA, hmap_uv, CompactDFA.acceptsNat_eq_isAccept]
      change splittingCompactDFA.isAccept
        (splittingCompactDFA.evalNat 0
          (u.map (fun a ↦ a.toFin.val) ++ [4] ++ v.map (fun a ↦ a.toFin.val))) = true
      rw [hev]
      exact hacc_t
    have hsp := ((isSplitting_embed_mark_embed_iff u v).mp his).2
    exact hat.2 u v hu hv (hx_eq ▸ hsp)

/-- Exact characterization of Table 3 `atomDFA`: accepts `x` iff `x ∈ DayOne ∧ IsAtom x`. -/
theorem mem_atomDFA_accepts_iff (x : List Sym) :
    x ∈ atomDFA.accepts ↔ x ∈ DayOne ∧ IsAtom x := by
  have h1 := CompactDFA.mem_accepts_toPartialDFASym_iff atomCompactDFA (by decide) (by decide) x
  exact h1.trans (atomCompactDFA_acceptsNat_iff x)

/-! ### Algebraic construction `R_irred = compl(R_split ∘ Mark) ∘ (Sink ∘ Audio)_filter` -/

/-- Complement of a recognizer `T : FST Q A PEmpty`, obtained via Mathlib's powerset `DFA`
determinization and complementation (Section 3.2, citing Hopcroft–Motwani–Ullman §4.2). -/
def complRecognizer.{u, v} {Q : Type u} {A : Type v} (T : FST Q A PEmpty.{v + 1}) :
    FST (Set Q) A PEmpty.{v + 1} :=
  FST.ofDFA { T.toEpsilonNFA.toNFA.toDFA with accept := T.toEpsilonNFA.toNFA.toDFA.acceptᶜ }

theorem inputLang_complRecognizer.{u, v} {Q : Type u} {A : Type v} (T : FST Q A PEmpty.{v + 1}) :
    (complRecognizer T).inputLang = T.inputLangᶜ := by
  ext w
  rw [complRecognizer, FST.inputLang_ofDFA]
  change w ∈ ({ T.toEpsilonNFA.toNFA.toDFA with
      accept := T.toEpsilonNFA.toNFA.toDFA.acceptᶜ } : DFA A (Set Q)).accepts ↔
    w ∉ T.inputLang
  rw [DFA.mem_accepts, ← T.toEpsilonNFA_accepts, ← εNFA.toNFA_correct, ← NFA.toDFA_correct,
    DFA.mem_accepts]
  rfl

/-- The atom recognizer constructed algebraically in Section 3.2:
`R_irred = compl(R_split ∘ Mark) ∘ (Sink ∘ Audio)_filter`. -/
def atomRecognizer :
    FST ((AudioState × PUnit.{1}) × Set (FST.MarkState × Option (Fin 21))) Sym PEmpty.{1} :=
  (complRecognizer (splittingRecognizer.comp (FST.markTransducer.{0} Sym))).comp
    (((FST.sinkTransducer.{0, 0, 0} Sym).comp audioTransducer).toFilter)

/-- **Lemma 4** (Section 3.2, `main.tex:703–705`): the automaton
`R_irred = compl(R_split ∘ Mark) ∘ (Sink ∘ Audio)_filter` recognizes precisely the set of all
atoms in `DayOne`. -/
theorem atom_recognizer_correct (x : List Sym) :
    x ∈ atomRecognizer.inputLang ↔ x ∈ DayOne ∧ IsAtom x := by
  rw [atomRecognizer, FST.mem_inputLang_iff]
  simp only [FST.translates_comp_iff, FST.translates_toFilter_iff]
  have hsink : ∀ u : List Sym,
      u ∈ ((FST.sinkTransducer Sym).comp audioTransducer).inputLang ↔ u ∈ DayOne := by
    intro u
    rw [FST.mem_inputLang_iff]
    simp only [FST.translates_comp_iff, FST.translates_sink_iff, translates_audio_iff]
    constructor
    · rintro ⟨_, z, ⟨hu, _⟩, _⟩; exact hu
    · intro hu; exact ⟨[], audioactive u, ⟨hu, rfl⟩, rfl⟩
  have hcompl : ∀ u : List Sym,
      (∃ v : List PEmpty,
        (complRecognizer (splittingRecognizer.comp (FST.markTransducer Sym))).Translates u v) ↔
      u ∉ (splittingRecognizer.comp (FST.markTransducer Sym)).inputLang := by
    intro u
    rw [← FST.mem_inputLang_iff, inputLang_complRecognizer]
    rfl
  constructor
  · rintro ⟨v, z, ⟨rfl, hz⟩, htr⟩
    have hday : x ∈ DayOne := (hsink x).mp hz
    have hnot : x ∉ (splittingRecognizer.comp (FST.markTransducer Sym)).inputLang :=
      (hcompl x).mp ⟨v, htr⟩
    refine ⟨hday, ?_⟩
    rw [isAtom_iff]
    refine ⟨?_, fun u₁ u₂ hu₁ hu₂ hsp ↦ ?_⟩
    · intro hnil
      subst hnil
      apply hnot
      rw [FST.mem_inputLang_iff]
      refine ⟨[], (FST.translates_comp_iff _ _ [] []).mpr ⟨[],
        (FST.translates_mark_iff [] []).mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩⟩
      have h0 : ([] : List AugSym) ∈ splittingRecognizer.inputLang :=
        (mem_inputLang_splittingRecognizer_iff []).mpr
          ((isSplitting_embed_iff_mem_dayOne []).mpr hday)
      rw [FST.mem_inputLang_iff] at h0
      obtain ⟨w, hw⟩ := h0
      cases w with | nil => exact hw | cons e _ => exact PEmpty.elim e
    · have hx_eq : x = u₁ ++ u₂ := by simpa using (splitsInto_iff.mp hsp).1
      apply hnot
      rw [FST.mem_inputLang_iff]
      refine ⟨[], (FST.translates_comp_iff _ _ x []).mpr
        ⟨WithMark.embed u₁ ++ [.mark] ++ WithMark.embed u₂,
          (FST.translates_mark_iff x _).mpr (Or.inr ⟨u₁, u₂, hu₁, hu₂, hx_eq, rfl⟩), ?_⟩⟩
      have hsp_is : WithMark.embed u₁ ++ [.mark] ++ WithMark.embed u₂ ∈
          splittingRecognizer.inputLang :=
        (mem_inputLang_splittingRecognizer_iff _).mpr
          ((isSplitting_embed_mark_embed_iff u₁ u₂).mpr ⟨hx_eq ▸ hday, hx_eq ▸ hsp⟩)
      rw [FST.mem_inputLang_iff] at hsp_is
      obtain ⟨w, hw⟩ := hsp_is
      cases w with | nil => exact hw | cons e _ => exact PEmpty.elim e
  · rintro ⟨hday, hat⟩
    rw [isAtom_iff] at hat
    have hnot : x ∉ (splittingRecognizer.comp (FST.markTransducer Sym)).inputLang := by
      rw [FST.mem_inputLang_iff]
      rintro ⟨v, htr⟩
      obtain ⟨z, hmark, hsp⟩ := (FST.translates_comp_iff _ _ x v).mp htr
      have hzin : z ∈ splittingRecognizer.inputLang :=
        (FST.mem_inputLang_iff splittingRecognizer).mpr ⟨v, hsp⟩
      have hz_spl : IsSplitting z := (mem_inputLang_splittingRecognizer_iff z).mp hzin
      rcases (FST.translates_mark_iff x z).mp hmark with ⟨rfl, _⟩ | ⟨u₁, u₂, hu₁, hu₂, rfl, rfl⟩
      · exact hat.1 rfl
      · exact hat.2 u₁ u₂ hu₁ hu₂ ((isSplitting_embed_mark_embed_iff u₁ u₂).mp hz_spl).2
    obtain ⟨v, htr⟩ := (hcompl x).mpr hnot
    exact ⟨v, x, ⟨rfl, (hsink x).mpr hday⟩, htr⟩

/-- Equivalence between Table 3 `atomDFA.toRecognizer` and the algebraic `atomRecognizer`. -/
theorem atomDFA_toRecognizer_equiv : atomDFA.toRecognizer.Equiv atomRecognizer := by
  rw [FST.equiv_iff]
  intro u v
  have hv : v = [] := by cases v with | nil => rfl | cons e _ => exact PEmpty.elim e
  subst hv
  have hL : atomDFA.toRecognizer.Translates u [] ↔ u ∈ atomDFA.toRecognizer.inputLang := by
    rw [FST.mem_inputLang_iff]
    exact ⟨fun h ↦ ⟨[], h⟩, fun ⟨w, hw⟩ ↦ by
      cases w with | nil => exact hw | cons e _ => exact PEmpty.elim e⟩
  have hR : atomRecognizer.Translates u [] ↔ u ∈ atomRecognizer.inputLang := by
    rw [FST.mem_inputLang_iff]
    exact ⟨fun h ↦ ⟨[], h⟩, fun ⟨w, hw⟩ ↦ by
      cases w with | nil => exact hw | cons e _ => exact PEmpty.elim e⟩
  rw [hL, hR, FST.PartialDFA.inputLang_toRecognizer, mem_atomDFA_accepts_iff,
    atom_recognizer_correct]

/-! ### Section 3.2 atom examples and infinitely many atoms -/

/-- Section 3.2 example: `32211` is an atom in `DayOne`. -/
theorem example_32211_isAtom : IsAtom [.three, .two, .two, .one, .one] :=
  ((atomCompactDFA_acceptsNat_iff [.three, .two, .two, .one, .one]).mp (by decide)).2

/-- Section 3.2 example: for every `n ≥ 1`, the `n`-fold concatenation of `332` is an atom in
`DayOne` (following the cycle `w → n → d → w` in Table 3 `R_irred`). -/
theorem infinitely_many_atoms (n : ℕ) (hn : 1 ≤ n) :
    (List.replicate n [.three, .three, .two]).flatten ∈ DayOne ∧
    IsAtom (List.replicate n [.three, .three, .two]).flatten := by
  rw [← atomCompactDFA_acceptsNat_iff]
  have hcycle : ∀ k : ℕ, atomCompactDFA.evalNat 0
      (((List.replicate (k + 1) [Sym.three, Sym.three, Sym.two]).flatten).map
        fun a ↦ a.toFin.val) = 4 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hrep : (List.replicate (k + 2) [Sym.three, Sym.three, Sym.two]).flatten =
          (List.replicate (k + 1) [Sym.three, Sym.three, Sym.two]).flatten ++
            [Sym.three, Sym.three, Sym.two] := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rw [hrep, List.map_append, atomCompactDFA.evalNat_append 0 _ _ (by decide), ih]
      rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k, CompactDFA.acceptsNat_eq_isAccept]
  change atomCompactDFA.isAccept (atomCompactDFA.evalNat 0 _) = true
  rw [hcycle k]
  rfl

/-! ### The atomic factor transducer `AtomicF` and `AtomicF ∘ Audio ≡ AtomicF ∘ Audio ∘ AtomicF` -/

/-- The atomic factor transducer (Section 3.3, `main.tex:741`):
`AtomicF = R_irred_filter ∘ Scissors ∘ R_split_filter ∘ Multi`. -/
def atomicFactorTransducer :
    FST (((PUnit.{1} × Option (Fin 21)) × FST.ScissorsState) × Option (Fin 26)) Sym Sym :=
  atomDFA.toFilter.comp
    ((FST.scissorsTransducer Sym).comp
      (splittingDFA.toFilter.comp (FST.multiTransducer.{0} Sym)))

private theorem splitBlocks_mark_embed_mark (p s : List AugSym) (v : List Sym) :
    splitBlocks (p ++ [.mark] ++ WithMark.embed v ++ [.mark] ++ s) =
      splitBlocks p ++ [v] ++ splitBlocks s := by
  rw [show p ++ [.mark] ++ WithMark.embed v ++ [.mark] ++ s =
      p ++ [.mark] ++ (WithMark.embed v ++ [.mark] ++ s) by simp [List.append_assoc],
    splitBlocks_append_mark, splitBlocks_append_mark, splitBlocks_embed, List.append_assoc]

/-- Exact characterization of `AtomicF` (Section 3.3, `main.tex:739`):
`u →_{AtomicF} v` iff `u ∈ DayOne` and `v` is an atomic factor of `u`. -/
theorem translates_atomicFactor_iff (u v : List Sym) :
    atomicFactorTransducer.Translates u v ↔ u ∈ DayOne ∧ IsAtomicFactor v u := by
  simp only [atomicFactorTransducer, FST.translates_comp_iff,
    FST.PartialDFA.translates_toFilter_iff, FST.translates_multi_iff,
    FST.translates_scissors_iff, mem_atomDFA_accepts_iff, ← isSplitting_iff_mem_splittingDFA]
  constructor
  · rintro ⟨v', ⟨z', ⟨z, hu_z, rfl, hz_spl⟩, p, s, rfl⟩, hv', hv_day, hv_at⟩
    subst hv'
    subst hu_z
    rw [isSplitting_iff] at hz_spl
    have hsb := splitBlocks_mark_embed_mark p s v'
    rw [hsb] at hz_spl
    have hsf : IsSplittingFactor v'
        (WithMark.strip (p ++ [.mark] ++ WithMark.embed v' ++ [.mark] ++ s)) :=
      splitsInto_mem_isSplittingFactor hz_spl.2 (by simp)
    exact ⟨hz_spl.1, isAtomicFactor_iff.mpr ⟨hsf, hv_at⟩⟩
  · rintro ⟨hu_day, hatf⟩
    obtain ⟨hsf, hv_at⟩ := isAtomicFactor_iff.mp hatf
    obtain ⟨p, s, hsp⟩ := isSplittingFactor_iff.mp hsf
    have hu_eq : u = p ++ v ++ s := by simpa [List.append_assoc] using (splitsInto_iff.mp hsp).1
    have hv_day : v ∈ DayOne := by
      rw [mem_dayOne_iff] at hu_day ⊢
      intro a hq
      exact hu_day a (hq.trans ⟨p, s, hu_eq.symm⟩)
    set z : List AugSym :=
      WithMark.embed p ++ [.mark] ++ WithMark.embed v ++ [.mark] ++ WithMark.embed s
    have hstrip : WithMark.strip z = u := by
      simp [z, WithMark.strip_append, WithMark.strip_embed, hu_eq, List.append_assoc]
    have hsb : splitBlocks z = [p, v, s] := by
      rw [splitBlocks_mark_embed_mark, splitBlocks_embed, splitBlocks_embed]; rfl
    have hz_spl : IsSplitting z := by
      rw [isSplitting_iff, hstrip, hsb]
      exact ⟨hu_day, hsp⟩
    exact ⟨v, ⟨z, ⟨z, hstrip.symm, rfl, hz_spl⟩, WithMark.embed p, WithMark.embed s, rfl⟩,
      rfl, hv_day, hv_at⟩

private theorem splitsInto_audioactive {x : List Sym} {us : List (List Sym)}
    (h : SplitsInto x us) : SplitsInto (audioactive x) (us.map audioactive) := by
  have h' := splitsInto_iff.mp h
  refine splitsInto_iff.mpr ⟨by simpa using h'.2 1, fun n ↦ ?_⟩
  have h1 := h'.2 (n + 1)
  rw [Function.iterate_succ_apply audioactive n x] at h1
  rw [h1, List.map_map]
  rfl

private theorem flatten_flatMap_eq {α β : Type*} (l : List α) (f : α → List (List β)) :
    (l.flatMap f).flatten = (l.map fun a ↦ (f a).flatten).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- Key algebraic identity (Section 3.3, `main.tex:768`):
`AtomicF ∘ Audio ≡ AtomicF ∘ Audio ∘ AtomicF`. -/
theorem atomicFactor_comp_audio_equiv :
    (atomicFactorTransducer.comp audioTransducer).Equiv
      ((atomicFactorTransducer.comp audioTransducer).comp atomicFactorTransducer) := by
  rw [FST.equiv_iff]
  intro u v
  simp only [FST.translates_comp_iff, translates_atomicFactor_iff, translates_audio_iff]
  constructor
  · rintro ⟨y, ⟨hu_day, rfl⟩, _, hv_atf⟩
    obtain ⟨hv_sf, hv_at⟩ := isAtomicFactor_iff.mp hv_atf
    have hv_ne : v ≠ [] := (isAtom_iff.mp hv_at).1
    obtain ⟨p, s, hpvs⟩ := isSplittingFactor_iff.mp hv_sf
    have hpvs' := splitsInto_iff.mp hpvs
    have hu_ne : u ≠ [] := by
      intro h0
      subst h0
      have h1 := hpvs'.1
      have : audioactive [] = [] := rfl
      rw [this] at h1
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h1
      exact hv_ne (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h1.symm).2).1
    obtain ⟨us, hus_sp, hus_at⟩ := exists_atomic_splitting u hu_ne
    have hstep_sp : SplitsInto (audioactive u) (us.map audioactive) :=
      splitsInto_audioactive hus_sp
    have hstep_sp' := splitsInto_iff.mp hstep_sp
    have hex_sub : ∀ w : List Sym,
        ∃ bs : List (List Sym),
          (w ≠ [] → SplitsInto (audioactive w) bs ∧ ∀ b ∈ bs, IsAtom b) := by
      intro w
      by_cases hw : w = []
      · exact ⟨[], fun h ↦ absurd hw h⟩
      · have haw : audioactive w ≠ [] := by
          intro h0
          exact hw ((audioactive_iterate_eq_nil_iff w 1).mp h0)
        obtain ⟨bs, hbs1, hbs2⟩ := exists_atomic_splitting (audioactive w) haw
        exact ⟨bs, fun _ ↦ ⟨hbs1, hbs2⟩⟩
    choose sub hsub using hex_sub
    have hL_sp : SplitsInto (audioactive u) (us.flatMap sub) := by
      refine splitsInto_iff.mpr ⟨?_, fun n ↦ ?_⟩
      · rw [hstep_sp'.1, flatten_flatMap_eq]
        congr 1
        refine List.map_congr_left fun w hw ↦ ?_
        have hw_ne : w ≠ [] := (isAtom_iff.mp (hus_at w hw)).1
        exact (splitsInto_iff.mp (hsub w hw_ne).1).1
      · rw [hstep_sp'.2 n, List.map_flatMap, flatten_flatMap_eq, List.map_map]
        congr 1
        refine List.map_congr_left fun w hw ↦ ?_
        have hw_ne : w ≠ [] := (isAtom_iff.mp (hus_at w hw)).1
        exact (splitsInto_iff.mp (hsub w hw_ne).1).2 n
    have hL_at : ∀ b ∈ us.flatMap sub, IsAtom b := by
      intro b hb
      obtain ⟨w, hw, hbw⟩ := List.mem_flatMap.mp hb
      exact (hsub w (isAtom_iff.mp (hus_at w hw)).1).2 b hbw
    have hps_at : ∃ ps : List (List Sym), SplitsInto p ps ∧ ∀ b ∈ ps, IsAtom b := by
      by_cases hp : p = []
      · exact ⟨[], by
          subst hp
          exact splitsInto_iff.mpr ⟨rfl, fun n ↦ by simpa using audioactive_iterate_nil n⟩,
          fun _ h ↦ by cases h⟩
      · exact exists_atomic_splitting p hp
    have hss_at : ∃ ss : List (List Sym), SplitsInto s ss ∧ ∀ b ∈ ss, IsAtom b := by
      by_cases hs : s = []
      · exact ⟨[], by
          subst hs
          exact splitsInto_iff.mpr ⟨rfl, fun n ↦ by simpa using audioactive_iterate_nil n⟩,
          fun _ h ↦ by cases h⟩
      · exact exists_atomic_splitting s hs
    obtain ⟨ps, hps_sp, hps_atoms⟩ := hps_at
    obtain ⟨ss, hss_sp, hss_atoms⟩ := hss_at
    have hps_sp' := splitsInto_iff.mp hps_sp
    have hss_sp' := splitsInto_iff.mp hss_sp
    have hR_sp : SplitsInto (audioactive u) (ps ++ [v] ++ ss) := by
      refine splitsInto_iff.mpr ⟨?_, fun n ↦ ?_⟩
      · rw [hpvs'.1]
        simp [hps_sp'.1, hss_sp'.1, List.append_assoc]
      · rw [hpvs'.2 n]
        simp [hps_sp'.2 n, hss_sp'.2 n, List.append_assoc]
    have hR_at : ∀ b ∈ ps ++ [v] ++ ss, IsAtom b := by
      intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with (hb | rfl) | hb
      · exact hps_atoms b hb
      · exact hv_at
      · exact hss_atoms b hb
    have heq_lists := atomic_splitting_unique hR_sp hR_at hL_sp hL_at
    have hv_mem : v ∈ us.flatMap sub := by
      rw [← heq_lists]; simp
    obtain ⟨w, hw_mem, hv_sub⟩ := List.mem_flatMap.mp hv_mem
    have hw_at : IsAtom w := hus_at w hw_mem
    have hw_sf : IsSplittingFactor w u := splitsInto_mem_isSplittingFactor hus_sp hw_mem
    have hw_day : w ∈ DayOne := by
      obtain ⟨p', s', hp's'⟩ := isSplittingFactor_iff.mp hw_sf
      have hu_eq : u = p' ++ w ++ s' := by
        simpa [List.append_assoc] using (splitsInto_iff.mp hp's').1
      rw [mem_dayOne_iff] at hu_day ⊢
      intro a hq
      exact hu_day a (hq.trans ⟨p', s', hu_eq.symm⟩)
    have hv_sf_w : IsSplittingFactor v (audioactive w) :=
      splitsInto_mem_isSplittingFactor (hsub w (isAtom_iff.mp hw_at).1).1 hv_sub
    exact ⟨w, ⟨hu_day, isAtomicFactor_iff.mpr ⟨hw_sf, hw_at⟩⟩,
      audioactive w, ⟨hw_day, rfl⟩, audioactive_mem_dayOne w,
      isAtomicFactor_iff.mpr ⟨hv_sf_w, hv_at⟩⟩
  · rintro ⟨w, ⟨hu_day, hw_atf⟩, y, ⟨_, rfl⟩, _, hv_atf⟩
    obtain ⟨hw_sf, _⟩ := isAtomicFactor_iff.mp hw_atf
    obtain ⟨hv_sf, hv_at⟩ := isAtomicFactor_iff.mp hv_atf
    obtain ⟨p, s, hps⟩ := isSplittingFactor_iff.mp hw_sf
    obtain ⟨p', s', hp's'⟩ := isSplittingFactor_iff.mp hv_sf
    have hstep : SplitsInto (audioactive u) [audioactive p, audioactive w, audioactive s] := by
      simpa using splitsInto_audioactive hps
    have hstep' := splitsInto_iff.mp hstep
    have hp's'' := splitsInto_iff.mp hp's'
    have href : SplitsInto (audioactive u) [audioactive p, p', v, s', audioactive s] := by
      refine splitsInto_iff.mpr ⟨?_, fun n ↦ ?_⟩
      · rw [hstep'.1]
        simp [hp's''.1, List.append_assoc]
      · rw [hstep'.2 n]
        simp [hp's''.2 n, List.append_assoc]
    have hv_sf_u : IsSplittingFactor v (audioactive u) :=
      splitsInto_mem_isSplittingFactor href (by simp)
    exact ⟨audioactive u, ⟨hu_day, rfl⟩, audioactive_mem_dayOne u,
      isAtomicFactor_iff.mpr ⟨hv_sf_u, hv_at⟩⟩

/-- Recursive step characterization of `E_n = L_out(AtomicF ∘ Audio^n ∘ Src)` (Section 3.3,
`main.tex:771–772`). -/
theorem mem_outputLang_atomicFactor_pow_succ_iff (n : ℕ) (v : List Sym) :
    v ∈ ((atomicFactorTransducer.comp (audioTransducer.pow (n + 1))).comp
        (FST.srcTransducer.{0, 0, 0} Sym)).outputLang ↔
      ∃ u ∈ ((atomicFactorTransducer.comp (audioTransducer.pow n)).comp
          (FST.srcTransducer.{0, 0, 0} Sym)).outputLang,
        u ∈ DayOne ∧ IsAtomicFactor v (audioactive u) := by
  have h1 : ∀ m (w : List Sym),
      w ∈ ((atomicFactorTransducer.comp (audioTransducer.pow m)).comp
          (FST.srcTransducer.{0, 0, 0} Sym)).outputLang ↔
        ∃ x : List Sym, (m = 0 ∨ x ∈ DayOne) ∧ (audioactive^[m] x) ∈ DayOne ∧
          IsAtomicFactor w (audioactive^[m] x) := by
    intro m w
    rw [FST.outputLang_comp_src, FST.mem_outputLang_iff]
    simp only [FST.translates_comp_iff, translates_audio_pow_iff, translates_atomicFactor_iff]
    constructor
    · rintro ⟨x, y, ⟨hm, rfl⟩, hy, hw⟩
      exact ⟨x, hm, hy, hw⟩
    · rintro ⟨x, hm, hy, hw⟩
      exact ⟨x, audioactive^[m] x, ⟨hm, rfl⟩, hy, hw⟩
  rw [h1 (n + 1) v]
  constructor
  · rintro ⟨x, hx, _, hv⟩
    have hx_day : x ∈ DayOne := by
      rcases hx with h | h
      · cases h
      · exact h
    have hxn_day : audioactive^[n] x ∈ DayOne := by
      cases n with
      | zero => exact hx_day
      | succ m => exact audioactive_iterate_mem_dayOne x (m + 1) (by omega)
    rw [Function.iterate_succ_apply' audioactive n x] at hv
    have htr : (atomicFactorTransducer.comp audioTransducer).Translates (audioactive^[n] x) v := by
      rw [FST.translates_comp_iff]
      exact ⟨audioactive (audioactive^[n] x),
        (translates_audio_iff _ _).mpr ⟨hxn_day, rfl⟩,
        (translates_atomicFactor_iff _ _).mpr ⟨audioactive_mem_dayOne _, hv⟩⟩
    have htr' := (FST.equiv_iff.mp atomicFactor_comp_audio_equiv (audioactive^[n] x) v).mp htr
    rw [FST.translates_comp_iff] at htr'
    obtain ⟨u, hu_af, hu_step⟩ := htr'
    obtain ⟨_, hu_atf⟩ := (translates_atomicFactor_iff _ _).mp hu_af
    rw [FST.translates_comp_iff] at hu_step
    obtain ⟨y, hy_aud, hy_af⟩ := hu_step
    obtain ⟨hu_day, rfl⟩ := (translates_audio_iff u y).mp hy_aud
    obtain ⟨_, hv_u⟩ := (translates_atomicFactor_iff _ v).mp hy_af
    exact ⟨u, (h1 n u).mpr ⟨x, Or.inr hx_day, hxn_day, hu_atf⟩, hu_day, hv_u⟩
  · rintro ⟨u, hu_mem, hu_day, hv_u⟩
    obtain ⟨x, hxn, hxn_day, hu_atf⟩ := (h1 n u).mp hu_mem
    have htr' : ((atomicFactorTransducer.comp audioTransducer).comp
        atomicFactorTransducer).Translates (audioactive^[n] x) v := by
      rw [FST.translates_comp_iff]
      refine ⟨u, (translates_atomicFactor_iff _ _).mpr ⟨hxn_day, hu_atf⟩, ?_⟩
      rw [FST.translates_comp_iff]
      exact ⟨audioactive u, (translates_audio_iff _ _).mpr ⟨hu_day, rfl⟩,
        (translates_atomicFactor_iff _ _).mpr ⟨audioactive_mem_dayOne u, hv_u⟩⟩
    have htr :=
      (FST.equiv_iff.mp atomicFactor_comp_audio_equiv (audioactive^[n] x) v).mpr htr'
    rw [FST.translates_comp_iff] at htr
    obtain ⟨y, hy_aud, hy_af⟩ := htr
    obtain ⟨_, rfl⟩ := (translates_audio_iff _ y).mp hy_aud
    obtain ⟨hy_day, hv_y⟩ := (translates_atomicFactor_iff _ v).mp hy_af
    have hx_day : x ∈ DayOne := by
      rcases hxn with rfl | h
      · exact hxn_day
      · exact h
    exact ⟨x, Or.inr hx_day, by rwa [Function.iterate_succ_apply'],
      by rwa [Function.iterate_succ_apply']⟩

end

end Papers.arxiv_2409_20341
