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

public import Papers.arxiv_2409_20341.CosmoDFAs2
public import Papers.arxiv_2409_20341.PeriodicTable

/-!
# Acyclic Exhaustion of `D_9` and 15-Step Decay into `E`

Exhaustively enumerates all 439 words accepted by the acyclic 430-state minimal DFA `cosmoDFA_9`
(for `E_9`) via 3-layer bounded-depth DFS (`checkD9Depth` with cuts at depths 18 and 34), maps
each word to its exact decay rank `r ≤ 15` into Conway's 94-element periodic table `E`, and proves
purely by kernel reduction under standard Lean axioms that every 15-step atomic descendant of every
word in `D_9` belongs to `periodicElements`.

## Main definitions

- `encodeRev`, `decodeNatWord4`: injective prefix-order base-4 encoding for words over `Sym`.
- `WordRankMap`: binary search tree mapping encoded `E_9` words to `(rank, cutMask)`.
- `AtomicStepPow`: `k`-step iteration of taking atomic factors of `audioactive`.

## Main results

- `d9_decays_to_periodicElements`: if `cosmoDFA_9.acceptsNat (u.map toFin.val) = true` and
  `AtomicStepPow 15 u v`, then `v ∈ periodicElements`.
- `periodicElements_closed_atomicStepPow`: `periodicElements` is invariant under `AtomicStepPow k`.
-/

namespace Papers.arxiv_2409_20341

public section

/-- Prefix-order base-4 encoding of a list of digits `< 4` (starting from sentinel `acc = 1`). -/
@[expose] def encodeRev (acc : Nat) : List Nat → Nat
  | [] => acc
  | c :: cs => encodeRev (acc * 4 + c) cs

/-- 4-symbol unrolled `encodeRev` (cuts kernel recursion depth by 4x). -/
@[expose] def encodeRev4 (acc : Nat) : List Nat → Nat
  | [] => acc
  | [a] => acc * 4 + a
  | [a, b] => (acc * 4 + a) * 4 + b
  | [a, b, c] => ((acc * 4 + a) * 4 + b) * 4 + c
  | a :: b :: c :: d :: rest =>
    encodeRev4 ((((acc * 4 + a) * 4 + b) * 4 + c) * 4 + d) rest

private theorem encodeRev4_eq (acc : Nat) (w : List Nat) : encodeRev4 acc w = encodeRev acc w := by
  match w with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | a :: b :: c :: d :: rest =>
    exact encodeRev4_eq ((((acc * 4 + a) * 4 + b) * 4 + c) * 4 + d) rest

/-- Convert `0, 1, 2, 3` back to `Sym`. -/
@[expose] def symOfNat : Nat → Sym
  | 0 => .one
  | 1 => .two
  | 2 => .three
  | _ => .d

/-- 4-element unrolled `List.reverseAux` (cuts kernel recursion depth by 4x on long lists). -/
@[expose] def reverseAux4 {α : Type*} : List α → List α → List α
  | [], acc => acc
  | [a], acc => a :: acc
  | [a, b], acc => b :: a :: acc
  | [a, b, c], acc => c :: b :: a :: acc
  | a :: b :: c :: d :: rest, acc => reverseAux4 rest (d :: c :: b :: a :: acc)

private theorem reverseAux4_eq {α : Type*} (l acc : List α) :
    reverseAux4 l acc = l.reverse ++ acc := by
  match l with
  | [] => simp [reverseAux4]
  | [_] => simp [reverseAux4]
  | [_, _] => simp [reverseAux4]
  | [_, _, _] => simp [reverseAux4]
  | a :: b :: c :: d :: rest =>
    rw [reverseAux4, reverseAux4_eq rest]
    simp [List.append_assoc]

/-- Decode up to 4 base-4 digits (`< 4`) per recursion step directly into `List Nat`. -/
@[expose] def decodeNatWord4 : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, code, acc =>
    if code ≤ 1 then acc
    else
      let acc1 := (code % 4) :: acc
      let c1 := code / 4
      if c1 ≤ 1 then acc1
      else
        let acc2 := (c1 % 4) :: acc1
        let c2 := c1 / 4
        if c2 ≤ 1 then acc2
        else
          let acc3 := (c2 % 4) :: acc2
          let c3 := c2 / 4
          if c3 ≤ 1 then acc3
          else decodeNatWord4 fuel (c3 / 4) ((c3 % 4) :: acc3)

private theorem decodeNatWord4_lt4 (fuel code : Nat) (acc : List Nat) (hacc : ∀ c ∈ acc, c < 4) :
    ∀ c ∈ decodeNatWord4 fuel code acc, c < 4 := by
  induction fuel generalizing code acc with
  | zero => exact hacc
  | succ f ih =>
    unfold decodeNatWord4
    dsimp only
    split_ifs
    · exact hacc
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.mod_lt _ (by omega)
      · exact hacc c hc
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.mod_lt _ (by omega)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.mod_lt _ (by omega)
        · exact hacc c hc
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.mod_lt _ (by omega)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.mod_lt _ (by omega)
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact Nat.mod_lt _ (by omega)
          · exact hacc c hc
    · apply ih
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.mod_lt _ (by omega)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.mod_lt _ (by omega)
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact Nat.mod_lt _ (by omega)
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact Nat.mod_lt _ (by omega)
            · exact hacc c hc

/-- Strict-forcing `CompactDFA.evalNat` (prevents call-by-name `stepNat` thunk chains). -/
@[expose] def evalNatStrict (D : CompactDFA) (q : Nat) : List Nat → Nat
  | [] => D.norm q
  | c :: cs =>
    let q' := D.stepNat q c
    if q' < D.numStates then evalNatStrict D q' cs else D.deadCode

private theorem evalNatStrict_eq_evalNat (D : CompactDFA) (hdead : D.numStates ≤ D.deadCode)
    (q : Nat) (w : List Nat) : evalNatStrict D q w = D.evalNat q w := by
  induction w generalizing q with
  | nil => rfl
  | cons c cs ih =>
    unfold evalNatStrict
    dsimp only
    rw [CompactDFA.evalNat_cons]
    split_ifs with hlt
    · exact ih (D.stepNat q c)
    · rw [D.stepNat_eq_dead_of_not_lt hlt, D.evalNat_dead cs hdead]

/-- Strict-forcing `CompactDFA.acceptsNat`. -/
@[expose] def acceptsNatStrict (D : CompactDFA) (w : List Nat) : Bool :=
  D.isAccept (evalNatStrict D D.start w)

private theorem acceptsNatStrict_eq (D : CompactDFA) (hdead : D.numStates ≤ D.deadCode)
    (w : List Nat) : acceptsNatStrict D w = D.acceptsNat w := by
  simp [acceptsNatStrict, CompactDFA.acceptsNat_eq_isAccept, evalNatStrict_eq_evalNat D hdead]

/-- Tail-recursive pure-`Nat` audioactive derivation on valid `DayOne` digit lists (`< 4`). -/
@[expose] def audioNatGo (cur cnt : Nat) (acc : List Nat) : List Nat → List Nat
  | [] => reverseAux4 (cur :: (cnt - 1) :: acc) []
  | a :: rest =>
    if a == cur then audioNatGo cur (cnt + 1) acc rest
    else audioNatGo a 1 (cur :: (cnt - 1) :: acc) rest

/-- 2-symbol unrolled `audioNatGo` (halves kernel recursion depth on length-48 words). -/
@[expose] def audioNatGo2 (cur cnt : Nat) (acc : List Nat) : List Nat → List Nat
  | [] => reverseAux4 (cur :: (cnt - 1) :: acc) []
  | [a] =>
    if a == cur then reverseAux4 (cur :: cnt :: acc) []
    else reverseAux4 (a :: 0 :: cur :: (cnt - 1) :: acc) []
  | a :: b :: rest =>
    if a == cur then
      if b == cur then audioNatGo2 cur (cnt + 2) acc rest
      else audioNatGo2 b 1 (cur :: cnt :: acc) rest
    else
      if b == a then audioNatGo2 a 2 (cur :: (cnt - 1) :: acc) rest
      else audioNatGo2 b 1 (a :: 0 :: cur :: (cnt - 1) :: acc) rest

private theorem audioNatGo2_eq (cur cnt : Nat) (acc l : List Nat) :
    audioNatGo2 cur cnt acc l = audioNatGo cur cnt acc l := by
  match l with
  | [] => rfl
  | [a] =>
    unfold audioNatGo2 audioNatGo
    split_ifs <;> rfl
  | a :: b :: rest =>
    unfold audioNatGo2
    simp only [audioNatGo]
    split_ifs <;> exact audioNatGo2_eq _ _ _ rest

/-- Tail-recursive pure-`Nat` audioactive step (matches `(audioactive w).map toFin.val`). -/
@[expose] def audioNatFast : List Nat → List Nat
  | [] => []
  | a :: rest => audioNatGo2 a 1 [] rest

private theorem runsAux_exists_ge (a : Sym) (k : ℕ+) (w : List Sym) :
    ∃ p ∈ runsAux a k w, k.val ≤ p.1.val := by
  induction w generalizing a k with
  | nil => exact ⟨(k, a), by simp [runsAux_nil], le_rfl⟩
  | cons b rest ih =>
    simp only [runsAux_cons]
    split_ifs
    · obtain ⟨p, hp, hle⟩ := ih a (k + 1)
      have hstep : k.val ≤ (k + 1).val := by simp [PNat.add_coe]
      exact ⟨p, hp, le_trans hstep hle⟩
    · exact ⟨(k, a), List.mem_cons_self .., le_rfl⟩

private theorem audioNatGo_eq (a : Sym) (k : ℕ+) (hk : k.val ≤ 3) (acc : List Nat) (w : List Sym)
    (hw : ∀ p ∈ runsAux a k w, p.1.val ≤ 3) :
    audioNatGo a.toFin.val k.val acc (w.map fun s ↦ s.toFin.val) =
      acc.reverse ++ ((runsAux a k w).flatMap fun p ↦ [projSym p.1, p.2]).map
        fun s ↦ s.toFin.val := by
  induction w generalizing a k acc with
  | nil =>
    simp only [List.map_nil, audioNatGo, reverseAux4_eq, runsAux_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_cons, List.reverse_cons, List.append_assoc]
    simp [projSym_toFin_val_of_le_three hk]
  | cons b rest ih =>
    simp only [List.map_cons, audioNatGo, runsAux_cons] at hw ⊢
    by_cases hba : b = a
    · subst hba
      simp only [beq_self_eq_true, ↓reduceIte] at hw ⊢
      have hk1 : (k + 1).val ≤ 3 := by
        obtain ⟨p, hp, hle⟩ := runsAux_exists_ge b (k + 1) rest
        exact le_trans hle (hw p hp)
      simpa [PNat.add_coe] using ih b (k + 1) hk1 acc hw
    · have hne : (b.toFin.val == a.toFin.val) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun h ↦ hba (Sym.toFin_val_injective h)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hba] at hw ⊢
      have hw' : ∀ p ∈ runsAux b 1 rest, p.1.val ≤ 3 :=
        fun p hp ↦ hw p (List.mem_cons_of_mem _ hp)
      have hih := ih b 1 (by decide) (a.toFin.val :: (k.val - 1) :: acc) hw'
      simp only [PNat.val_ofNat] at hih
      rw [hih]
      simp [projSym_toFin_val_of_le_three hk, List.append_assoc]

private theorem audioNatFast_eq (w : List Sym) (hw : w ∈ DayOne) :
    audioNatFast (w.map fun a ↦ a.toFin.val) = (audioactive w).map fun a ↦ a.toFin.val := by
  cases w with
  | nil => rfl
  | cons a rest =>
    have hruns : ∀ p ∈ runs (a :: rest), p.1.val ≤ 3 :=
      mem_dayOne_iff_runs_le_three.mp hw
    simpa [audioNatFast, audioNatGo2_eq, audioactive_eq_flatMap_runs, runs_cons] using
      audioNatGo_eq a 1 (by decide) [] rest hruns

/-- Tail-recursive splitter of a `Nat` word at bitmask `mask` into nonempty `Nat` blocks. -/
@[expose] def splitMaskNatGo : List Nat → Nat → List Nat → List (List Nat) → List (List Nat)
  | [], _, cur, acc => reverseAux4 (reverseAux4 cur [] :: acc) []
  | [a], _, cur, acc => reverseAux4 (reverseAux4 (a :: cur) [] :: acc) []
  | a :: b :: rest, mask, cur, acc =>
    if (mask &&& 1) == 1 then
      splitMaskNatGo (b :: rest) (mask >>> 1) [] (reverseAux4 (a :: cur) [] :: acc)
    else
      splitMaskNatGo (b :: rest) (mask >>> 1) (a :: cur) acc

/-- 2-symbol unrolled `splitMaskNatGo` (halves kernel recursion depth on length-52 words). -/
@[expose] def splitMaskNatGo2 : List Nat → Nat → List Nat → List (List Nat) → List (List Nat)
  | [], _, cur, acc => reverseAux4 (reverseAux4 cur [] :: acc) []
  | [a], _, cur, acc => reverseAux4 (reverseAux4 (a :: cur) [] :: acc) []
  | [a, b], mask, cur, acc =>
    if (mask &&& 1) == 1 then
      reverseAux4 (reverseAux4 [b] [] :: reverseAux4 (a :: cur) [] :: acc) []
    else
      reverseAux4 (reverseAux4 (b :: a :: cur) [] :: acc) []
  | a :: b :: c :: rest, mask, cur, acc =>
    if (mask &&& 1) == 1 then
      if ((mask >>> 1) &&& 1) == 1 then
        splitMaskNatGo2 (c :: rest) ((mask >>> 1) >>> 1) []
          (reverseAux4 [b] [] :: reverseAux4 (a :: cur) [] :: acc)
      else
        splitMaskNatGo2 (c :: rest) ((mask >>> 1) >>> 1) [b]
          (reverseAux4 (a :: cur) [] :: acc)
    else
      if ((mask >>> 1) &&& 1) == 1 then
        splitMaskNatGo2 (c :: rest) ((mask >>> 1) >>> 1) []
          (reverseAux4 (b :: a :: cur) [] :: acc)
      else
        splitMaskNatGo2 (c :: rest) ((mask >>> 1) >>> 1) (b :: a :: cur) acc

private theorem splitMaskNatGo2_eq (y : List Nat) (mask : Nat) (cur : List Nat)
    (acc : List (List Nat)) :
    splitMaskNatGo2 y mask cur acc = splitMaskNatGo y mask cur acc := by
  match y with
  | [] => rfl
  | [_] => rfl
  | [a, b] =>
    unfold splitMaskNatGo2
    simp only [splitMaskNatGo]
  | a :: b :: c :: rest =>
    unfold splitMaskNatGo2
    simp only [splitMaskNatGo]
    split_ifs <;> exact splitMaskNatGo2_eq (c :: rest) _ _ _

/-- Split a `Nat` word at bitmask `mask` into nonempty `Nat` blocks (unrolled wrapper). -/
@[expose] def splitByMaskNat (y : List Nat) (mask : Nat) : List (List Nat) :=
  splitMaskNatGo2 y mask [] []

private theorem splitMaskNatGo_ne_nil (y : List Nat) (mask : Nat) (cur : List Nat)
    (acc : List (List Nat)) : splitMaskNatGo y mask cur acc ≠ [] := by
  induction y generalizing mask cur acc with
  | nil => simp [splitMaskNatGo, reverseAux4_eq]
  | cons a rest ih =>
    cases rest with
    | nil => simp [splitMaskNatGo, reverseAux4_eq]
    | cons b rest' =>
      unfold splitMaskNatGo
      split_ifs <;> exact ih _ _ _

private theorem splitMaskNatGo_flatten (y : List Nat) (mask : Nat) (cur : List Nat)
    (acc : List (List Nat)) :
    (splitMaskNatGo y mask cur acc).flatten = acc.reverse.flatten ++ cur.reverse ++ y := by
  induction y generalizing mask cur acc with
  | nil => simp [splitMaskNatGo, reverseAux4_eq]
  | cons a rest ih =>
    cases rest with
    | nil => simp [splitMaskNatGo, reverseAux4_eq, List.append_assoc]
    | cons b rest' =>
      unfold splitMaskNatGo
      split_ifs
      · rw [ih]; simp [reverseAux4_eq, List.append_assoc]
      · rw [ih]; simp [List.append_assoc]

private theorem splitMaskNatGo_all_lt4 (y : List Nat) (mask : Nat) (cur : List Nat)
    (acc : List (List Nat)) (hy : ∀ c ∈ y, c < 4) (hcur : ∀ c ∈ cur, c < 4)
    (hacc : ∀ b ∈ acc, ∀ c ∈ b, c < 4) :
    ∀ b ∈ splitMaskNatGo y mask cur acc, ∀ c ∈ b, c < 4 := by
  induction y generalizing mask cur acc with
  | nil =>
    intro b hb c hc
    simp only [splitMaskNatGo, reverseAux4_eq, List.append_nil, List.mem_reverse,
      List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hcur c (List.mem_reverse.mp hc)
    · exact hacc b hb c hc
  | cons a rest ih =>
    have ha : a < 4 := hy a (List.mem_cons_self ..)
    have hrest : ∀ c ∈ rest, c < 4 := fun c hc ↦ hy c (List.mem_cons_of_mem a hc)
    cases rest with
    | nil =>
      intro b hb c hc
      simp only [splitMaskNatGo, reverseAux4_eq, List.append_nil, List.mem_reverse,
        List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp only [List.mem_reverse, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ha
        · exact hcur c hc
      · exact hacc b hb c hc
    | cons b rest' =>
      unfold splitMaskNatGo
      split_ifs
      · apply ih _ _ _ hrest (fun _ h ↦ by cases h)
        intro blk hblk c hc
        simp only [List.mem_cons] at hblk
        rcases hblk with rfl | hblk
        · simp only [reverseAux4_eq, List.append_nil, List.mem_reverse, List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact ha
          · exact hcur c hc
        · exact hacc blk hblk c hc
      · apply ih _ _ _ hrest _ hacc
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ha
        · exact hcur c hc

/-- Evaluate `splittingCompactDFA` strictly across `joinBlocks` of `Nat` blocks. -/
@[expose] def evalJoinStrict (q : Nat) : List (List Nat) → Nat
  | [] => splittingCompactDFA.norm q
  | [b] => evalNatStrict splittingCompactDFA q b
  | b :: b' :: rest =>
    let q1 := evalNatStrict splittingCompactDFA q b
    if q1 < 21 then
      let q2 := splittingCompactDFA.stepNat q1 4
      if q2 < 21 then evalJoinStrict q2 (b' :: rest) else 63
    else 63

private theorem evalJoinStrict_eq (q : Nat) (bs : List (List Sym)) :
    evalJoinStrict q (bs.map fun b ↦ b.map fun a ↦ a.toFin.val) =
      splittingCompactDFA.evalNat q ((joinBlocks bs).map fun c ↦ c.toFin.val) := by
  have hdead : splittingCompactDFA.numStates ≤ splittingCompactDFA.deadCode := by decide
  have hmap_embed : ∀ w : List Sym,
      (WithMark.embed w).map (fun c : AugSym ↦ c.toFin.val) = w.map (fun a ↦ a.toFin.val) := by
    intro w; induction w with
    | nil => rfl
    | cons a r ih =>
      change (AugSym.toFin (.sym a)).val :: (WithMark.embed r).map (fun c : AugSym ↦ c.toFin.val) =
        a.toFin.val :: r.map (fun a ↦ a.toFin.val)
      rw [ih]; congr 1; cases a <;> rfl
  induction bs generalizing q with
  | nil => rfl
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, evalJoinStrict, joinBlocks_singleton, hmap_embed]
      exact evalNatStrict_eq_evalNat splittingCompactDFA hdead q _
    | cons b' rest' =>
      simp only [List.map_cons, evalJoinStrict, joinBlocks_cons_cons, List.map_append, hmap_embed]
      rw [evalNatStrict_eq_evalNat splittingCompactDFA hdead]
      have hmark : (AugSym.toFin WithMark.mark).val = 4 := rfl
      simp only [List.map_nil, hmark, List.append_assoc, List.cons_append, List.nil_append]
      rw [splittingCompactDFA.evalNat_append q (b.map fun a ↦ a.toFin.val) _ hdead,
        CompactDFA.evalNat_cons]
      set q1 := splittingCompactDFA.evalNat q (b.map fun a ↦ a.toFin.val)
      split_ifs with h1 h2
      · exact ih (splittingCompactDFA.stepNat q1 4)
      · rw [splittingCompactDFA.stepNat_eq_dead_of_not_lt h2,
          splittingCompactDFA.evalNat_dead _ hdead]
        rfl
      · have hst : splittingCompactDFA.stepNat q1 4 = splittingCompactDFA.deadCode :=
          splittingCompactDFA.stepNat_of_ge (by change ¬ q1 < 21; exact h1) 4
        rw [hst, splittingCompactDFA.evalNat_dead _ hdead]
        rfl

private theorem encodeRev_append (acc : Nat) (w₁ w₂ : List Nat) :
    encodeRev acc (w₁ ++ w₂) = encodeRev (encodeRev acc w₁) w₂ := by
  induction w₁ generalizing acc with
  | nil => rfl
  | cons c cs ih => exact ih (acc * 4 + c)

private theorem encodeRev_pos (acc : Nat) (hacc : 1 ≤ acc) (w : List Nat) :
    1 ≤ encodeRev acc w := by
  induction w generalizing acc with
  | nil => exact hacc
  | cons c cs ih => exact ih (acc * 4 + c) (by omega)

private theorem encodeRev_inj {w₁ w₂ : List Nat}
    (h₁ : ∀ c ∈ w₁, c < 4) (h₂ : ∀ c ∈ w₂, c < 4)
    (heq : encodeRev 1 w₁ = encodeRev 1 w₂) : w₁ = w₂ := by
  induction w₁ using List.reverseRecOn generalizing w₂ with
  | nil =>
    cases List.eq_nil_or_concat w₂ with
    | inl hnil => exact hnil.symm
    | inr hcat =>
      obtain ⟨p₂, c₂, rfl⟩ := hcat
      rw [List.concat_eq_append, encodeRev_append] at heq
      simp only [encodeRev] at heq
      have hp := encodeRev_pos 1 (by omega) p₂
      omega
  | append_singleton p₁ c₁ ih =>
    cases List.eq_nil_or_concat w₂ with
    | inl hnil =>
      subst hnil
      rw [encodeRev_append] at heq
      simp only [encodeRev] at heq
      have hp := encodeRev_pos 1 (by omega) p₁
      omega
    | inr hcat =>
      obtain ⟨p₂, c₂, rfl⟩ := hcat
      rw [List.concat_eq_append] at h₂ heq ⊢
      rw [encodeRev_append, encodeRev_append] at heq
      simp only [encodeRev] at heq
      have hc₁ : c₁ < 4 := h₁ c₁ (by simp)
      have hc₂ : c₂ < 4 := h₂ c₂ (by simp)
      have hp_eq : encodeRev 1 p₁ = encodeRev 1 p₂ := by omega
      have hc_eq : c₁ = c₂ := by omega
      have hp₁ : ∀ c ∈ p₁, c < 4 := fun c hc ↦ h₁ c (by simp [hc])
      have hp₂ : ∀ c ∈ p₂, c < 4 := fun c hc ↦ h₂ c (by simp [hc])
      rw [ih hp₁ hp₂ hp_eq, hc_eq]

private theorem sym_map_toFin_inj {w₁ w₂ : List Sym}
    (h : w₁.map (fun a ↦ a.toFin.val) = w₂.map (fun a ↦ a.toFin.val)) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a r ih =>
    cases w₂ with
    | nil => simp at h
    | cons b s =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Sym.toFin_val_injective h.1, ih h.2]

private theorem map_toFin_symOfNat (l : List Nat) (hl : ∀ c ∈ l, c < 4) :
    (l.map symOfNat).map (fun a ↦ a.toFin.val) = l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hc : c < 4 := hl c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x < 4 := fun x hx ↦ hl x (List.mem_cons_of_mem c hx)
    simp only [List.map_cons, ih hcs, List.cons.injEq, and_true]
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- Binary search tree mapping prefix-encoded `E_9` words to `(rank, cutMask)`. -/
inductive WordRankMap : Type
  | empty : WordRankMap
  | node (code rank cmask : Nat) (left right : WordRankMap) : WordRankMap

/-- Look up `key` in a `WordRankMap`, returning `some (rank, cmask)` if present. -/
@[expose] def WordRankMap.get (key : Nat) : WordRankMap → Option (Nat × Nat)
  | .empty => none
  | .node k r cm l rt =>
    if key == k then some (r, cm)
    else if key < k then l.get key
    else rt.get key

/-- Verify predicate `f` on every node stored in a `WordRankMap`. -/
@[expose] def WordRankMap.checkAll (f : Nat → Nat → Nat → Bool) : WordRankMap → Bool
  | .empty => true
  | .node k r cm l rt => f k r cm && l.checkAll f && rt.checkAll f

private theorem checkAll_node {f : Nat → Nat → Nat → Bool} {k r cm : Nat} {l rt : WordRankMap}
    (h0 : f k r cm = true) (hl : l.checkAll f = true) (hr : rt.checkAll f = true) :
    (WordRankMap.node k r cm l rt).checkAll f = true := by
  simp [WordRankMap.checkAll, h0, hl, hr]

/-- Soundness of `WordRankMap.checkAll`: any entry returned by `get` satisfies `f`. -/
theorem WordRankMap.checkAll_get {m : WordRankMap} {f : Nat → Nat → Nat → Bool}
    {k r cm : Nat} (hall : m.checkAll f = true) (hget : m.get k = some (r, cm)) :
    f k r cm = true := by
  induction m with
  | empty => simp [WordRankMap.get] at hget
  | node k0 r0 cm0 l rt ihl ihr =>
    simp only [WordRankMap.checkAll, Bool.and_eq_true] at hall
    unfold WordRankMap.get at hget
    split_ifs at hget with h1 h2
    · simp only [beq_iff_eq] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at hget
      rw [h1, ← hget.1, ← hget.2]
      exact hall.1.1
    · exact ihl hall.1.2 hget
    · exact ihr hall.2 hget

/-- Bounded-depth DFS over `cosmoDFA_9` (depth ≤ 18 keeps kernel recursion depth small). -/
@[expose] def checkD9Depth (m : WordRankMap) (onCut : Nat → Nat → Bool) :
    Nat → Nat → Nat → Bool
  | 0, q, code => onCut q code
  | fuel + 1, q, code =>
    (if cosmoDFA_9.isAccept q then (m.get code).isSome else true) &&
    checkNat4 fun c ↦
      let q2 := cosmoDFA_9.stepNat q c
      if q2 < 430 then checkD9Depth m onCut fuel q2 (code * 4 + c) else true

private theorem checkD9Depth_sound {m : WordRankMap} {onCut : Nat → Nat → Bool}
    {fuel q code : Nat} {w : List Nat}
    (hok : checkD9Depth m onCut fuel q code = true) (hq : q < 430)
    (hw : ∀ c ∈ w, c < 4) (hacc : cosmoDFA_9.isAccept (cosmoDFA_9.evalNat q w) = true) :
    (m.get (encodeRev code w)).isSome = true ∨
      ∃ w₁ w₂, w = w₁ ++ w₂ ∧
        cosmoDFA_9.evalNat q w₁ < 430 ∧
        onCut (cosmoDFA_9.evalNat q w₁) (encodeRev code w₁) = true ∧
        cosmoDFA_9.isAccept (cosmoDFA_9.evalNat (cosmoDFA_9.evalNat q w₁) w₂) = true := by
  induction fuel generalizing q code w with
  | zero =>
    right
    refine ⟨[], w, rfl, ?_, ?_, ?_⟩
    · rw [cosmoDFA_9.evalNat_nil_of_lt hq]; exact hq
    · rw [cosmoDFA_9.evalNat_nil_of_lt hq]
      simpa [checkD9Depth, encodeRev] using hok
    · rwa [cosmoDFA_9.evalNat_nil_of_lt hq]
  | succ f ih =>
    simp only [checkD9Depth, Bool.and_eq_true] at hok
    cases w with
    | nil =>
      left
      have hacc_q : cosmoDFA_9.isAccept q = true := by
        rwa [cosmoDFA_9.evalNat_nil_of_lt hq] at hacc
      simpa [hacc_q, encodeRev] using hok.1
    | cons c cs =>
      have hc : c < 4 := hw c (List.mem_cons_self ..)
      have hcs : ∀ x ∈ cs, x < 4 := fun x hx ↦ hw x (List.mem_cons_of_mem c hx)
      have hstep := checkNat4_eq_true hok.2 c hc
      set q2 := cosmoDFA_9.stepNat q c
      have hdead9 : cosmoDFA_9.numStates ≤ cosmoDFA_9.deadCode := by decide
      have hq2 : q2 < 430 := by
        by_contra hge
        have hst : q2 = cosmoDFA_9.deadCode := cosmoDFA_9.stepNat_eq_dead_of_not_lt hge
        rw [CompactDFA.evalNat_cons] at hacc
        change cosmoDFA_9.isAccept (cosmoDFA_9.evalNat q2 cs) = true at hacc
        rw [hst, cosmoDFA_9.evalNat_dead cs hdead9, cosmoDFA_9.isAccept_dead hdead9] at hacc
        exact Bool.false_ne_true hacc
      simp only [hq2, ↓reduceIte] at hstep
      rcases ih hstep hq2 hcs hacc with hcov | ⟨w₁, w₂, hcs_eq, hq1, hcut, hacc2⟩
      · exact Or.inl hcov
      · exact Or.inr ⟨c :: w₁, w₂, by simp [hcs_eq], hq1, hcut, hacc2⟩

private abbrev nd := WordRankMap.node
private abbrev em := WordRankMap.empty

private def elemOfIdx (n : Nat) : Option Element :=
  match n / 8 with
  | 0 => [.H, .He, .Li, .Be, .B, .C, .N, .O][n % 8]?
  | 1 => [.F, .Ne, .Na, .Mg, .Al, .Si, .P, .S][n % 8]?
  | 2 => [.Cl, .Ar, .K, .Ca, .Sc, .Ti, .V, .Cr][n % 8]?
  | 3 => [.Mn, .Fe, .Co, .Ni, .Cu, .Zn, .Ga, .Ge][n % 8]?
  | 4 => [.As, .Se, .Br, .Kr, .Rb, .Sr, .Y, .Zr][n % 8]?
  | 5 => [.Nb, .Mo, .Tc, .Ru, .Rh, .Pd, .Ag, .Cd][n % 8]?
  | 6 => [.In, .Sn, .Sb, .Te, .I, .Xe, .Cs, .Ba][n % 8]?
  | 7 => [.La, .Ce, .Pr, .Nd, .Pm, .Sm, .Eu, .Gd][n % 8]?
  | 8 => [.Tb, .Dy, .Ho, .Er, .Tm, .Yb, .Lu, .Hf][n % 8]?
  | 9 => [.Ta, .W, .Re, .Os, .Ir, .Pt, .Au, .Hg][n % 8]?
  | 10 => [.Tl, .Pb, .Bi, .Po, .At, .Rn, .Fr, .Ra][n % 8]?
  | 11 => [.Ac, .Th, .Pa, .U, .Np, .Pu][n % 8]?
  | _ => none

/-- Check one entry `(code, rank, cmask)` of the 439-word `E_9` decay map (all pure `Nat`). -/
private def checkE9Entry (m : WordRankMap) (code rank cmask : Nat) : Bool :=
  let wn := decodeNatWord4 13 code []
  (encodeRev4 1 wn == code) && (rank ≤ 15) && acceptsNatStrict atomCompactDFA wn &&
  (if rank == 0 then
    match elemOfIdx cmask with
    | some e => encodeRev4 1 (e.word.map fun a ↦ a.toFin.val) == code
    | none => false
  else
    let yn := audioNatFast wn
    let bs := splitByMaskNat yn cmask
    splittingCompactDFA.isAccept (evalJoinStrict 0 bs) &&
    bs.all fun bn ↦
      acceptsNatStrict atomCompactDFA bn &&
      match m.get (encodeRev4 1 bn) with
      | some (r', _) => r' < rank
      | none => false)

private def e9Sub0 : WordRankMap :=
  nd 0x408 0 0x38
   (nd 0x61 0 0x1d
     (nd 0x15 0 0
       (nd 0x11 0 0x13
         (nd 0x6 0 0x5b em em)
         (nd 0x12 0 0x5a em em))
       (nd 0x49 0 0x3c
         (nd 0x18 6 0 em em)
         em))
     (nd 0x124 4 0
       (nd 0x102 0 0x59
         (nd 0x101 0 0x12 em em)
         (nd 0x120 5 0 em em))
       (nd 0x182 0 0x58
         (nd 0x181 0 0x11 em em)
         em)))
   (nd 0x1021 0 0x3b
     (nd 0x60a 1 0x14
       (nd 0x490 0 0x31
         (nd 0x409 0 0x47 em em)
         (nd 0x609 0 0x17 em em))
       (nd 0x641 0 0x1a
         (nd 0x614 6 0 em em)
         em))
     (nd 0x1241 0 0x10
       (nd 0x1195 2 0
         (nd 0x1024 4 0 em em)
         (nd 0x1201 0 0x1c em em))
       (nd 0x1820 0 0x37
         (nd 0x1242 0 0x57 em em)
         em)))

private def e9Sub1 : WordRankMap :=
  nd 0x10242 8 0
   (nd 0x4942 0 0x54
     (nd 0x4095 0 0x3e
       (nd 0x1850 2 0
         (nd 0x1829 0 0x3d em em)
         (nd 0x404a 0 0x26 em em))
       (nd 0x4941 0 0xd
         (nd 0x4909 0 0x42 em em)
         em))
     (nd 0x10129 1 0x40
       (nd 0x6054 0 0x32
         (nd 0x6041 0 0x25 em em)
         (nd 0x6195 10 0 em em))
       (nd 0x10214 0 0x30
         (nd 0x10210 3 0 em em)
         em)))
   (nd 0x18201 0 0x3a
     (nd 0x12141 0 0x19
       (nd 0x12050 5 0
         (nd 0x10281 0 0x1b em em)
         (nd 0x12054 1 0x10 em em))
       (nd 0x12424 0 0x36
         (nd 0x12421 0 0x16 em em)
         em))
     (nd 0x46542 0 0x51
       (nd 0x46541 0 0xa
         (nd 0x18210 3 0 em em)
         em)
       (nd 0x4804a 9 0x400
         (nd 0x46543 8 0 em em)
         em)))

private def e9Sub2 : WordRankMap :=
  nd 0x182014 2 0
   (nd 0x102541 0 0xc
     (nd 0x102141 0 0xf
       (nd 0x60941 3 0
         (nd 0x60815 0 0x43 em em)
         (nd 0x64141 7 0 em em))
       (nd 0x102454 4 0
         (nd 0x102142 0 0x56 em em)
         em))
     (nd 0x124141 0 0x24
       (nd 0x102543 10 0
         (nd 0x102542 0 0x53 em em)
         (nd 0x120129 9 0x400 em em))
       (nd 0x124281 0 0x39
         (nd 0x124201 0 0x45 em em)
         em)))
   (nd 0x408509 5 0
     (nd 0x182941 0 0xb
       (nd 0x182142 7 0
         (nd 0x182050 0 0x2f em em)
         (nd 0x182509 4 0 em em))
       (nd 0x182943 9 4
         (nd 0x182942 0 0x52 em em)
         em))
     (nd 0x482509 9 0
       (nd 0x409095 8 0
         (nd 0x40850a 1 0x500 em em)
         (nd 0x40a041 8 4 em em))
       (nd 0x494201 3 0
         (nd 0x490815 6 0x400 em em)
         em)))

private def e9Sub3 : WordRankMap :=
  nd 0x1820541 0 0xe
   (nd 0x1021421 0 0x41
     (nd 0x1012942 0 0x50
       (nd 0x650941 13 0
         (nd 0x604195 8 0 em em)
         (nd 0x1012941 0 9 em em))
       (nd 0x1020541 0 0x18
         (nd 0x1012943 7 0 em em)
         em))
     (nd 0x1242454 0 0x2e
       (nd 0x1214541 6 0
         (nd 0x1021429 1 0x500 em em)
         (nd 0x1242014 2 0 em em))
       (nd 0x1242850 1 0x150
         (nd 0x1242541 2 0 em em)
         em)))
   (nd 0x4942850 0 0x33
     (nd 0x4654141 15 0
       (nd 0x1821090 3 0
         (nd 0x1820542 0 0x55 em em)
         (nd 0x1821429 7 0x1400 em em))
       (nd 0x490504a 7 0x10000
         (nd 0x4654281 1 0x540 em em)
         em))
     (nd 0x6094281 3 0x500
       (nd 0x6094141 5 0
         (nd 0x4942941 1 0x40 em em)
         em)
       (nd 0x6414129 7 0x4000
         (nd 0x6142541 2 0 em em)
         em)))

private def e9Sub4 : WordRankMap :=
  nd 0x18294281 3 0x504
   (nd 0x12420542 6 0x400
     (nd 0x10254141 15 0
       (nd 0x10214281 0 0x44
         (nd 0x10214210 0 0x35 em em)
         (nd 0x10214541 0 0x23 em em))
       (nd 0x12414129 7 0x10000
         (nd 0x10254281 2 0x150 em em)
         em))
     (nd 0x18106542 0 0x4f
       (nd 0x12542541 12 0
         (nd 0x12425421 3 0 em em)
         (nd 0x18106541 0 8 em em))
       (nd 0x18205421 4 0x40
         (nd 0x18106543 6 0 em em)
         em)))
   (nd 0x101294281 9 0x1400
     (nd 0x49421090 5 0
       (nd 0x46542850 1 0x540
         (nd 0x18294541 14 0x14 em em)
         (nd 0x48515041 6 0 em em))
       (nd 0x65094141 13 0
         (nd 0x60942454 0 0x2a em em)
         em))
     (nd 0x102142850 1 0x500
       (nd 0x102050941 5 0
         (nd 0x101294541 14 0x40 em em)
         (nd 0x102142014 2 0 em em))
       (nd 0x102142942 1 0x100
         (nd 0x102142941 1 0x100 em em)
         em)))

private def e9Sub5 : WordRankMap :=
  nd 0x465414129 15 0x40000
   (nd 0x182050941 0 0x22
     (nd 0x120942454 9 0
       (nd 0x11950504a 15 0x40000
         (nd 0x102942941 11 0x40 em em)
         (nd 0x120542941 1 0x150 em em))
       (nd 0x1250a150a 1 0x15140
         (nd 0x124254541 4 0 em em)
         em))
     (nd 0x182942850 3 0x504
       (nd 0x182054281 0 0x14
         (nd 0x182054201 0 0x40 em em)
         (nd 0x18250504a 7 0x40000 em em))
       (nd 0x40950504a 15 0x10000
         (nd 0x408515041 6 0 em em)
         em)))
   (nd 0x614254541 4 0
     (nd 0x609414129 7 0x40000
       (nd 0x494285429 0 0x1e
         (nd 0x490805095 2 0 em em)
         (nd 0x494294541 14 0x140 em em))
       (nd 0x614254141 15 0
         (nd 0x60a515041 14 0x14 em em)
         em))
     (nd 0x1012942850 9 0x1400
       (nd 0x641412942 7 0
         (nd 0x641412941 7 0 em em)
         em)
       (nd 0x1025414129 15 0x10000
         (nd 0x1021421090 0 0x2d em em)
         em)))

private def e9Sub6 : WordRankMap :=
  nd 0x404a515041 14 0x40
   (nd 0x1254254541 12 0
     (nd 0x1241412943 5 0
       (nd 0x1241412941 0 7
         (nd 0x1028106542 8 4 em em)
         (nd 0x1241412942 0 0x4e em em))
       (nd 0x1242942941 3 0x1050
         (nd 0x1242014214 2 0 em em)
         em))
     (nd 0x1820542850 1 0x1540
       (nd 0x1820542014 0 0x34
         (nd 0x1820142541 2 0 em em)
         (nd 0x1820542454 6 0x40 em em))
       (nd 0x194250504a 13 0x100000
         (nd 0x1824542541 4 0 em em)
         em)))
   (nd 0x10214290941 3 0x500
     (nd 0x6509414129 13 0x100000
       (nd 0x4851504195 8 0
         (nd 0x4654285429 1 0x54540 em em)
         (nd 0x4909515041 6 0 em em))
       (nd 0x10214285429 1 0x54500
         (nd 0x10205094141 5 0 em em)
         em))
     (nd 0x12054290941 3 0x550
       (nd 0x10294290941 11 0x140
         (nd 0x10214294201 2 0x100 em em)
         (nd 0x11950805095 10 0 em em))
       (nd 0x12420142541 2 0
         (nd 0x12054294541 14 0x550 em em)
         em)))

private def e9Sub7 : WordRankMap :=
  nd 0x46541412941 15 0
   (nd 0x18214294201 7 0x400
     (nd 0x1250a515041 14 0x140
       (nd 0x12425421090 0 0x29
         (nd 0x12424542541 0 0x21 em em)
         (nd 0x12428542941 1 0x5150 em em))
       (nd 0x18210942941 3 0x10000
         (nd 0x18205094141 5 0 em em)
         em))
     (nd 0x40850805095 2 0
       (nd 0x1850950504a 15 0x400000
         (nd 0x18294285429 3 0x54504 em em)
         (nd 0x18509515041 6 0 em em))
       (nd 0x40950805095 4 0
         (nd 0x40851504195 8 0 em em)
         em)))
   (nd 0x60941412941 3 0
     (nd 0x49428542050 0 0x2b
       (nd 0x46541412943 15 0
         (nd 0x46541412942 15 0 em em)
         (nd 0x46542014214 10 0 em em))
       (nd 0x608150a150a 1 0x151540
         (nd 0x49509515041 12 0 em em)
         em))
     (nd 0x60a50805095 2 4
       (nd 0x60941412943 3 0
         (nd 0x60941412942 3 0 em em)
         em)
       (nd 0x61425414129 15 0x400000
         (nd 0x60a51504195 14 0x14 em em)
         em)))

private def e9Sub8 : WordRankMap :=
  nd 0x182054285429 1 0x151540
   (nd 0x121454106541 6 0
     (nd 0x102541412942 15 0
       (nd 0x102425421090 8 0
         (nd 0x101294285429 9 0x151400 em em)
         (nd 0x102541412941 15 0 em em))
       (nd 0x102542014214 4 0
         (nd 0x102541412943 15 0 em em)
         em))
     (nd 0x124210942941 3 0x100000
       (nd 0x121454106543 6 0
         (nd 0x121454106542 6 0 em em)
         (nd 0x124141294281 9 0x500000 em em))
       (nd 0x182014254541 4 0
         (nd 0x124294290941 3 0x5050 em em)
         em)))
   (nd 0x490951504195 8 0
     (nd 0x40814250504a 7 0x1000000
       (nd 0x182942014214 1 4
         (nd 0x182454254541 4 0 em em)
         (nd 0x404a51504195 14 0x40 em em))
       (nd 0x48150a515041 14 0x550
         (nd 0x465428542050 0 0x27 em em)
         em))
     (nd 0x641412942850 9 0x140000
       (nd 0x60814250504a 7 0x4000000
         (nd 0x494210942941 5 0x100000 em em)
         (nd 0x608150805095 0 0x1f em em))
       (nd 0x650941412942 13 0
         (nd 0x650941412941 13 0 em em)
         em)))

private def e9Sub9 : WordRankMap :=
  nd 0x1242454254541 4 0
   (nd 0x1021454106543 4 0
     (nd 0x1021429094141 5 0x500
       (nd 0x1021428542050 1 0x500
         (nd 0x1020509414129 7 0x1000000 em em)
         (nd 0x1021428542941 1 0x14500 em em))
       (nd 0x1021454106542 0 0x4d
         (nd 0x1021454106541 0 6 em em)
         em))
     (nd 0x1241412942850 9 0x500000
       (nd 0x1029429094141 11 0x140
         (nd 0x1025428542050 2 0x150 em em)
         (nd 0x1205429094141 5 0x550 em em))
       (nd 0x1242454254141 15 0
         (nd 0x1242014254141 15 0 em em)
         em)))
   (nd 0x1829428542050 3 0x504
     (nd 0x1820509414129 7 0x4000000
       (nd 0x1242854294541 14 0x15150
         (nd 0x1242854290941 3 0x15150 em em)
         (nd 0x1250a51504195 14 0x140 em em))
       (nd 0x1821094294541 14 0x50000
         (nd 0x1820542014214 0 0x2c em em)
         em))
     (nd 0x1829454106543 14 0x14
       (nd 0x1829454106542 14 0x14
         (nd 0x1829454106541 14 0x14 em em)
         em)
       (nd 0x4950951504195 12 0
         (nd 0x1850951504195 8 0 em em)
         em)))

private def e9Sub10 : WordRankMap :=
  nd 0x12425454106543 2 0
   (nd 0x10129454106541 14 0x40
     (nd 0x6142541412942 15 0
       (nd 0x6091509515041 6 0
         (nd 0x6080509515041 6 0 em em)
         (nd 0x6142541412941 15 0 em em))
       (nd 0x10129428542050 9 0x1400
         (nd 0x6142541412943 15 0 em em)
         em))
     (nd 0x12421094290941 3 0x500000
       (nd 0x10129454106543 14 0x40
         (nd 0x10129454106542 14 0x40 em em)
         (nd 0x10214210942941 0 0x20 em em))
       (nd 0x12425454106542 2 0
         (nd 0x12425454106541 2 0 em em)
         em)))
   (nd 0x40a50a4250504a 11 0x10000140
     (nd 0x18205428542050 1 0x1540
       (nd 0x18106542014214 10 0
         (nd 0x12429429094141 5 0x5050 em em)
         (nd 0x18205424542541 6 0x40 em em))
       (nd 0x40850a50805095 2 0x100
         (nd 0x40850a4250504a 7 0x40000500 em em)
         em))
     (nd 0x4909150950504a 15 0x100000000
       (nd 0x48150a51504195 14 0x550
         (nd 0x48150a4250504a 7 0x40000550 em em)
         (nd 0x4908050950504a 15 0x40000000 em em))
       (nd 0x490a150a515041 14 0x15150
         (nd 0x49091509515041 6 0 em em)
         em)))

private def e9Sub11 : WordRankMap :=
  nd 0x102942909414129 11 0x10000140
   (nd 0x64141294285429 9 0x15140000
     (nd 0x61425454106541 0 2
       (nd 0x49429454106542 14 0x140
         (nd 0x49429454106541 14 0x140 em em)
         (nd 0x6084250a515041 14 0x50000 em em))
       (nd 0x61425454106543 0 0x5d
         (nd 0x61425454106542 0 0x49 em em)
         em))
     (nd 0x102142854294541 14 0x54500
       (nd 0x102050941412942 5 0
         (nd 0x102050941412941 5 0 em em)
         (nd 0x102050941412943 5 0 em em))
       (nd 0x102142942014214 0 0x28
         (nd 0x102142909414129 7 0x40000500 em em)
         em)))
   (nd 0x125425454106541 12 0
     (nd 0x124205424542541 6 0x400
       (nd 0x124141294285429 9 0x54500000
         (nd 0x120542909414129 7 0x40000550 em em)
         (nd 0x124201425414129 15 0x40000000 em em))
       (nd 0x124285429094141 5 0x15150
         (nd 0x124245425414129 15 0x100000000 em em)
         em))
     (nd 0x182050941412941 0 5
       (nd 0x125425454106543 12 0
         (nd 0x125425454106542 12 0 em em)
         em)
       (nd 0x182050941412943 3 0
         (nd 0x182050941412942 0 0x4c em em)
         em)))

private def e9Sub12 : WordRankMap :=
  nd 0x125084250a515041 14 0x500000
   (nd 0x1021421094294541 14 0x1400000
     (nd 0x608050951504195 8 0
       (nd 0x490a50a4250504a 7 0x400005050
         (nd 0x40a041950805095 10 4 em em)
         (nd 0x494285420542941 5 0x540140 em em))
       (nd 0x1021421094290941 3 0x1400000
         (nd 0x609150951504195 8 0 em em)
         em))
     (nd 0x1205429454106543 14 0x550
       (nd 0x1205429454106541 14 0x550
         (nd 0x1028106542014214 10 4 em em)
         (nd 0x1205429454106542 14 0x550 em em))
       (nd 0x1242942909414129 7 0x400005050
         (nd 0x1242109429094141 5 0x500000 em em)
         em)))
   (nd 0x10214290941412941 1 0x500
     (nd 0x490a150a51504195 14 0x15150
       (nd 0x40850a150a515041 14 0x54500
         (nd 0x1820542454254141 15 0x40 em em)
         (nd 0x4909150951504195 8 0 em em))
       (nd 0x6414129428542050 9 0x140000
         (nd 0x6084250a51504195 14 0x50000 em em)
         em))
     (nd 0x10294290941412941 11 0x140
       (nd 0x10214290941412943 1 0x500
         (nd 0x10214290941412942 1 0x500 em em)
         (nd 0x10254285420542941 5 0x540150 em em))
       (nd 0x10294290941412943 11 0x140
         (nd 0x10294290941412942 11 0x140 em em)
         em)))

private def e9Sub13 : WordRankMap :=
  nd 0x18245425454106541 4 0
   (nd 0x12420542454254141 15 0x400
     (nd 0x12420142541412941 15 0
       (nd 0x12054290941412943 0 0x5c
         (nd 0x12054290941412942 0 0x48 em em)
         (nd 0x12414129428542050 9 0x500000 em em))
       (nd 0x12420142541412943 15 0
         (nd 0x12420142541412942 15 0 em em)
         em))
     (nd 0x12428542909414129 7 0x1000015150
       (nd 0x12424542541412942 15 0
         (nd 0x12424542541412941 15 0 em em)
         (nd 0x12424542541412943 15 0 em em))
       (nd 0x18201425454106542 2 0
         (nd 0x18201425454106541 2 0 em em)
         em)))
   (nd 0x102142109429094141 5 0x1400000
     (nd 0x49084250a4250504a 7 0x40000500000
       (nd 0x18245425454106543 4 0
         (nd 0x18245425454106542 4 0 em em)
         (nd 0x4085084250a515041 14 0x1400000 em em))
       (nd 0x6081509150950504a 15 0x1000000040
         (nd 0x49428542054294541 14 0x1540140 em em)
         em))
     (nd 0x124245425454106542 0 0x4b
       (nd 0x124245425454106541 0 4
         (nd 0x124210942909414129 7 0x40000500000 em em)
         em)
       (nd 0x124285429454106541 14 0x15150
         (nd 0x124245425454106543 2 0 em em)
         em)))

private def e9Sub14 : WordRankMap :=
  nd 0x1242854290941412942 1 0x15150
   (nd 0x182109429454106541 14 0x50000
     (nd 0x125084250a51504195 14 0x500000
       (nd 0x124294290941412942 3 0x5050
         (nd 0x124294290941412941 3 0x5050 em em)
         (nd 0x124294290941412943 3 0x5050 em em))
       (nd 0x182054285420542941 5 0x5401540
         (nd 0x182054245425414129 15 0x1000000040 em em)
         em))
     (nd 0x1025428542054294541 14 0x1540150
       (nd 0x40850a150a51504195 14 0x54500
         (nd 0x182109429454106542 14 0x50000 em em)
         (nd 0x49081509150950504a 15 0x10000000400 em em))
       (nd 0x1242854290941412941 1 0x15150
         (nd 0x1242054245425414129 15 0x10000000400 em em)
         em)))
   (nd 0x10214210942909414129 7 0x100001400000
     (nd 0x4942109429454106541 14 0x500000
       (nd 0x4085084250a4250504a 7 0x100001400000
         (nd 0x1250a1508150a515041 14 0x1540140 em em)
         (nd 0x4085084250a51504195 14 0x1400000 em em))
       (nd 0x4942109429454106543 14 0x500000
         (nd 0x4942109429454106542 14 0x500000 em em)
         em))
     (nd 0x12421094290941412941 3 0x500000
       (nd 0x10214285429454106542 14 0x54500
         (nd 0x10214285429454106541 14 0x54500 em em)
         (nd 0x10214285429454106543 14 0x54500 em em))
       (nd 0x12421094290941412943 3 0x500000
         (nd 0x12421094290941412942 3 0x500000 em em)
         em)))

private def e9Sub15 : WordRankMap :=
  nd 0x1021421094290941412942 0 0x4a
   (nd 0x102142109429454106543 14 0x1400000
     (nd 0x40950a1508150a515041 14 0x1540150
       (nd 0x18205424542541412943 15 0x40
         (nd 0x18205424542541412942 15 0x40 em em)
         (nd 0x18205428542054294541 14 0x15401540 em em))
       (nd 0x102142109429454106542 14 0x1400000
         (nd 0x102142109429454106541 14 0x1400000 em em)
         em))
     (nd 0x1250a1508150a51504195 14 0x1540140
       (nd 0x124205424542541412942 15 0x400
         (nd 0x124205424542541412941 15 0x400 em em)
         (nd 0x124205424542541412943 15 0x400 em em))
       (nd 0x1021421094290941412941 0 3
         (nd 0x608150a1508150a515041 14 0x15401540 em em)
         em)))
   (nd 0x102542854205429454106541 14 0x1540150
     (nd 0x4942854205429454106542 14 0x1540140
       (nd 0x40950a1508150a51504195 14 0x1540150
         (nd 0x1021421094290941412943 1 0x1400000 em em)
         (nd 0x4942854205429454106541 14 0x1540140 em em))
       (nd 0x608150a1508150a51504195 14 0x15401540
         (nd 0x4942854205429454106543 14 0x1540140 em em)
         em))
     (nd 0x1820542854205429454106541 14 0x15401540
       (nd 0x102542854205429454106543 14 0x1540150
         (nd 0x102542854205429454106542 14 0x1540150 em em)
         em)
       (nd 0x1820542854205429454106543 14 0x15401540
         (nd 0x1820542854205429454106542 14 0x15401540 em em)
         em)))

private def e9Map : WordRankMap :=
  nd 0x64141294281 9 0x140000
   (nd 0x10214201 0 0x15
     (nd 0x49095 2 0
       (nd 0x1821 0 0x46 e9Sub0 e9Sub1)
       (nd 0x494281 0 0x3f e9Sub2 e9Sub3))
     (nd 0x1028106541 8 4
       (nd 0x102425421 8 0 e9Sub4 e9Sub5)
       (nd 0x12420542454 6 0x400 e9Sub6 e9Sub7)))
   (nd 0x182142942014214 7 0x400
     (nd 0x6041950805095 10 0
       (nd 0x650941412943 13 0 e9Sub8 e9Sub9)
       (nd 0x49421094294541 14 0x500000 e9Sub10 e9Sub11))
     (nd 0x124285429454106542 14 0x15150
       (nd 0x12054290941412941 0 1 e9Sub12 e9Sub13)
       (nd 0x18205424542541412941 15 0x40 e9Sub14 e9Sub15)))

private theorem e9Sub0_valid : e9Sub0.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub1_valid : e9Sub1.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub2_valid : e9Sub2.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub3_valid : e9Sub3.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub4_valid : e9Sub4.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub5_valid : e9Sub5.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub6_valid : e9Sub6.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub7_valid : e9Sub7.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub8_valid : e9Sub8.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub9_valid : e9Sub9.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub10_valid : e9Sub10.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub11_valid : e9Sub11.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub12_valid : e9Sub12.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub13_valid : e9Sub13.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub14_valid : e9Sub14.checkAll (checkE9Entry e9Map) = true := rfl
private theorem e9Sub15_valid : e9Sub15.checkAll (checkE9Entry e9Map) = true := rfl

private theorem e9Map_valid : e9Map.checkAll (checkE9Entry e9Map) = true := by
  unfold e9Map
  have hn0 : checkE9Entry e9Map 0x1821 0 0x46 = true := rfl
  have ht0 := checkAll_node hn0 e9Sub0_valid e9Sub1_valid
  have hn1 : checkE9Entry e9Map 0x494281 0 0x3f = true := rfl
  have ht1 := checkAll_node hn1 e9Sub2_valid e9Sub3_valid
  have hn2 : checkE9Entry e9Map 0x49095 2 0 = true := rfl
  have ht2 := checkAll_node hn2 ht0 ht1
  have hn3 : checkE9Entry e9Map 0x102425421 8 0 = true := rfl
  have ht3 := checkAll_node hn3 e9Sub4_valid e9Sub5_valid
  have hn4 : checkE9Entry e9Map 0x12420542454 6 0x400 = true := rfl
  have ht4 := checkAll_node hn4 e9Sub6_valid e9Sub7_valid
  have hn5 : checkE9Entry e9Map 0x1028106541 8 4 = true := rfl
  have ht5 := checkAll_node hn5 ht3 ht4
  have hn6 : checkE9Entry e9Map 0x10214201 0 0x15 = true := rfl
  have ht6 := checkAll_node hn6 ht2 ht5
  have hn7 : checkE9Entry e9Map 0x650941412943 13 0 = true := rfl
  have ht7 := checkAll_node hn7 e9Sub8_valid e9Sub9_valid
  have hn8 : checkE9Entry e9Map 0x49421094294541 14 0x500000 = true := rfl
  have ht8 := checkAll_node hn8 e9Sub10_valid e9Sub11_valid
  have hn9 : checkE9Entry e9Map 0x6041950805095 10 0 = true := rfl
  have ht9 := checkAll_node hn9 ht7 ht8
  have hn10 : checkE9Entry e9Map 0x12054290941412941 0 1 = true := rfl
  have ht10 := checkAll_node hn10 e9Sub12_valid e9Sub13_valid
  have hn11 : checkE9Entry e9Map 0x18205424542541412941 15 0x40 = true := rfl
  have ht11 := checkAll_node hn11 e9Sub14_valid e9Sub15_valid
  have hn12 : checkE9Entry e9Map 0x124285429454106542 14 0x15150 = true := rfl
  have ht12 := checkAll_node hn12 ht10 ht11
  have hn13 : checkE9Entry e9Map 0x182142942014214 7 0x400 = true := rfl
  have ht13 := checkAll_node hn13 ht9 ht12
  have hn14 : checkE9Entry e9Map 0x64141294281 9 0x140000 = true := rfl
  have ht14 := checkAll_node hn14 ht6 ht13
  exact ht14

private def d9Cut18 : List (Nat × Nat) := [
  (7, 0x1012942850), (325, 0x1012942854), (302, 0x1012945410), (214, 0x1020509414),
  (28, 0x1021420142), (7, 0x1021421090), (378, 0x1021421094), (379, 0x1021428542),
  (175, 0x1021429094), (380, 0x1021429420), (347, 0x1021454106), (350, 0x1024254210),
  (365, 0x1025414129), (366, 0x1025420142), (381, 0x1025428542), (7, 0x1028106541),
  (311, 0x1028106542), (175, 0x1029429094), (382, 0x11950504a5), (82, 0x1195080508),
  (49, 0x1195080509), (383, 0x11950a1508), (2, 0x11950a150a), (175, 0x1205429094),
  (187, 0x1205429454), (384, 0x1214541065), (7, 0x1241412941), (237, 0x1241412942),
  (7, 0x1241412943), (7, 0x1242014214), (175, 0x1242014254), (356, 0x1242054245),
  (109, 0x1242109429), (235, 0x1242454254), (385, 0x1242542109), (302, 0x1242545410),
  (386, 0x1242854290), (228, 0x1242854294), (107, 0x1242942909), (7, 0x1242942941),
  (164, 0x125084250a), (256, 0x1250a15081), (387, 0x1250a51504), (249, 0x1254254541),
  (273, 0x1810654201), (7, 0x1820142541), (284, 0x1820142545), (214, 0x1820509414),
  (388, 0x1820542014), (389, 0x1820542454), (7, 0x1820542850), (283, 0x1820542854),
  (228, 0x1821094294), (390, 0x1821429420), (7, 0x1824542541), (119, 0x1824542545),
  (382, 0x18250504a5), (366, 0x1829420142), (367, 0x1829428542), (347, 0x1829454106),
  (299, 0x1850950504), (275, 0x1850951504), (184, 0x190504a50a), (344, 0x194250504a)
]

private def d9Cut34 : List (Nat × Nat) := [
  (272, 0x102142109429094141), (347, 0x102142109429454106), (384, 0x102142854294541065),
  (187, 0x102542854205429454), (323, 0x124205424542541412), (365, 0x124210942909414129),
  (7, 0x124245425454106541), (7, 0x124245425454106542), (7, 0x124245425454106543),
  (420, 0x124285429094141294), (7, 0x124285429454106541), (7, 0x124285429454106542),
  (7, 0x124294290941412941), (7, 0x124294290941412942), (7, 0x124294290941412943),
  (395, 0x125084250a51504195), (275, 0x1250a1508150a51504), (365, 0x182054245425414129),
  (7, 0x182054285420542941), (119, 0x182054285420542945), (7, 0x182109429454106541),
  (7, 0x182109429454106542)
]

private theorem d9_layer0_ok :
    checkD9Depth e9Map (fun q c ↦ d9Cut18.contains (q, c)) 18 0 1 = true := rfl

private theorem d9_layer1_ok :
    d9Cut18.all (fun p ↦ checkD9Depth e9Map (fun q c ↦ d9Cut34.contains (q, c)) 16 p.1 p.2) =
      true := rfl

private theorem d9_layer2_ok :
    d9Cut34.all (fun p ↦ checkD9Depth e9Map (fun _ _ ↦ false) 15 p.1 p.2) = true := rfl

/-- `k`-step atomic descendant relation: `v` is obtained from `u` by `k` steps of taking an atomic
factor of `audioactive`. -/
def AtomicStepPow : ℕ → List Sym → List Sym → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, IsAtomicFactor w (audioactive u) ∧ AtomicStepPow k w v

theorem atomicStepPow_zero_iff (u v : List Sym) : AtomicStepPow 0 u v ↔ u = v := Iff.rfl

theorem atomicStepPow_succ_iff (k : ℕ) (u v : List Sym) :
    AtomicStepPow (k + 1) u v ↔ ∃ w, IsAtomicFactor w (audioactive u) ∧ AtomicStepPow k w v :=
  Iff.rfl

/-- `periodicElements` is closed under arbitrarily many steps of `AtomicStepPow`. -/
theorem periodicElements_closed_atomicStepPow (k : ℕ) {u v : List Sym}
    (hu : u ∈ periodicElements) (hstep : AtomicStepPow k u v) : v ∈ periodicElements := by
  induction k generalizing u with
  | zero => exact hstep ▸ hu
  | succ k ih =>
    obtain ⟨w, hw, hrest⟩ := hstep
    exact ih (periodicElements_closed_atomicFactor hu hw) hrest

private theorem e9Map_decay (m : ℕ) {u v : List Sym} {r cm : Nat}
    (hget : e9Map.get (encodeRev 1 (u.map fun a ↦ a.toFin.val)) = some (r, cm))
    (hr : r ≤ m) (hstep : AtomicStepPow m u v) : v ∈ periodicElements := by
  induction m generalizing u r cm with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    have hok := WordRankMap.checkAll_get e9Map_valid hget
    unfold checkE9Entry at hok
    dsimp only at hok
    simp only [encodeRev4_eq, Bool.and_eq_true, beq_iff_eq, ↓reduceIte] at hok
    have hmem : u ∈ periodicElements := by
      cases hel : elemOfIdx cm with
      | none => simp [hel] at hok
      | some e =>
        simp only [hel, beq_iff_eq] at hok
        have he_eq : e.word.map (fun a ↦ a.toFin.val) = u.map (fun a ↦ a.toFin.val) :=
          encodeRev_inj
            (fun c hc ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; exact a.toFin.isLt)
            (fun c hc ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; exact a.toFin.isLt)
            hok.2
        exact mem_periodicElements_iff.mpr ⟨e, sym_map_toFin_inj he_eq⟩
    exact hstep ▸ hmem
  | succ m ih =>
    have hok := WordRankMap.checkAll_get e9Map_valid hget
    unfold checkE9Entry at hok
    dsimp only at hok
    simp only [encodeRev4_eq, Bool.and_eq_true, beq_iff_eq] at hok
    set wn := decodeNatWord4 13 (encodeRev 1 (u.map fun a ↦ a.toFin.val)) []
    have hwn_lt4 : ∀ c ∈ wn, c < 4 :=
      decodeNatWord4_lt4 13 _ [] (fun _ h ↦ by cases h)
    have hwn_eq : wn = u.map (fun a ↦ a.toFin.val) :=
      encodeRev_inj hwn_lt4
        (fun c hc ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; exact a.toFin.isLt)
        hok.1.1.1
    have hu_day : u ∈ DayOne := by
      have ha := hok.1.2
      rw [hwn_eq, acceptsNatStrict_eq atomCompactDFA (by decide)] at ha
      exact ((atomCompactDFA_acceptsNat_iff u).mp ha).1
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceIte] at hok
      have hmem : u ∈ periodicElements := by
        cases hel : elemOfIdx cm with
        | none => simp [hel] at hok
        | some e =>
          simp only [hel, beq_iff_eq] at hok
          have he_eq : e.word.map (fun a ↦ a.toFin.val) = u.map (fun a ↦ a.toFin.val) :=
            encodeRev_inj
              (fun c hc ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; exact a.toFin.isLt)
              (fun c hc ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; exact a.toFin.isLt)
              hok.2
          exact mem_periodicElements_iff.mpr ⟨e, sym_map_toFin_inj he_eq⟩
      exact periodicElements_closed_atomicStepPow (m + 1) hmem hstep
    · simp only [hr0, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨hspl_acc, hblocks_ok⟩ := hok.2
      rw [hwn_eq, audioNatFast_eq u hu_day] at hspl_acc hblocks_ok
      set bns := splitByMaskNat ((audioactive u).map fun a ↦ a.toFin.val) cm
      set bs : List (List Sym) := bns.map (List.map symOfNat)
      have hbns_lt4 : ∀ bn ∈ bns, ∀ c ∈ bn, c < 4 := by
        simpa [bns, splitByMaskNat, splitMaskNatGo2_eq] using
          splitMaskNatGo_all_lt4 ((audioactive u).map fun a ↦ a.toFin.val) cm [] []
            (fun c hc ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; exact a.toFin.isLt)
            (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      have hbs_map : bs.map (fun b ↦ b.map fun a ↦ a.toFin.val) = bns := by
        dsimp only [bs]
        rw [List.map_map]
        conv_rhs => rw [← List.map_id bns]
        exact List.map_congr_left fun bn hbn ↦ map_toFin_symOfNat bn (hbns_lt4 bn hbn)
      have hbs_ne : bs ≠ [] := by
        simp only [bs, bns, splitByMaskNat, splitMaskNatGo2_eq, ne_eq, List.map_eq_nil_iff]
        exact splitMaskNatGo_ne_nil _ _ _ _
      have hbs_flat : bs.flatten = audioactive u := by
        apply sym_map_toFin_inj
        rw [List.map_flatten, hbs_map]
        simpa [bns, splitByMaskNat, splitMaskNatGo2_eq] using splitMaskNatGo_flatten
          ((audioactive u).map fun a ↦ a.toFin.val) cm [] []
      rw [← hbs_map, evalJoinStrict_eq] at hspl_acc
      have hspl : IsSplitting (joinBlocks bs) := by
        apply (isSplitting_iff_splittingCompactDFA (joinBlocks bs)).mpr
        simpa [CompactDFA.acceptsNat_eq_isAccept, show splittingCompactDFA.start = 0 from rfl]
          using hspl_acc
      have hsp : SplitsInto (audioactive u) bs := by
        have h := (isSplitting_iff.mp hspl).2
        rwa [strip_joinBlocks, hbs_flat, splitBlocks_joinBlocks hbs_ne] at h
      have hblocks_all := List.all_eq_true.mp hblocks_ok
      have hblocks_at : ∀ b ∈ bs, IsAtom b := by
        intro b hb
        have hbn_mem : (b.map fun a ↦ a.toFin.val) ∈ bns := by
          rw [← hbs_map]; exact List.mem_map_of_mem hb
        have hb' := (Bool.and_eq_true _ _).mp (hblocks_all _ hbn_mem)
        rw [acceptsNatStrict_eq atomCompactDFA (by decide)] at hb'
        exact ((atomCompactDFA_acceptsNat_iff b).mp hb'.1).2
      obtain ⟨w1, hw1_atf, hrest⟩ := hstep
      have hw1_mem : w1 ∈ bs := mem_of_isAtomicFactor_of_splitsInto hsp hblocks_at hw1_atf
      have hw1_bn_mem : (w1.map fun a ↦ a.toFin.val) ∈ bns := by
        rw [← hbs_map]; exact List.mem_map_of_mem hw1_mem
      have hw1_ok := (Bool.and_eq_true _ _).mp (hblocks_all _ hw1_bn_mem)
      cases hget1 : e9Map.get (encodeRev 1 (w1.map fun a ↦ a.toFin.val)) with
      | none => simp [hget1] at hw1_ok
      | some p1 =>
        rcases p1 with ⟨r1, cm1⟩
        simp only [hget1, decide_eq_true_eq] at hw1_ok
        exact ih hget1 (by omega) hrest

/-- Every 15-step atomic descendant of a word accepted by `cosmoDFA_9` belongs to Conway's
94-element periodic table `periodicElements`. -/
theorem d9_decays_to_periodicElements {u v : List Sym}
    (hu : cosmoDFA_9.acceptsNat (u.map fun a ↦ a.toFin.val) = true)
    (hstep : AtomicStepPow 15 u v) : v ∈ periodicElements := by
  have hun : ∀ c ∈ u.map (fun a ↦ a.toFin.val), c < 4 :=
    fun c hc ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; exact a.toFin.isLt
  have hacc0 : cosmoDFA_9.isAccept (cosmoDFA_9.evalNat 0 (u.map fun a ↦ a.toFin.val)) = true := by
    simpa [CompactDFA.acceptsNat_eq_isAccept, show cosmoDFA_9.start = 0 from rfl] using hu
  have hisSome : (e9Map.get (encodeRev 1 (u.map fun a ↦ a.toFin.val))).isSome = true := by
    rcases checkD9Depth_sound d9_layer0_ok (by omega) hun hacc0 with hcov |
      ⟨w₁, w₂, heq1, hq1, hcut1, hacc1⟩
    · exact hcov
    · have hmem1 : (cosmoDFA_9.evalNat 0 w₁, encodeRev 1 w₁) ∈ d9Cut18 := by simpa using hcut1
      have hok1 := List.all_eq_true.mp d9_layer1_ok _ hmem1
      have hw2 : ∀ c ∈ w₂, c < 4 := fun c hc ↦ hun c (by rw [heq1]; simp [hc])
      rcases checkD9Depth_sound hok1 hq1 hw2 hacc1 with hcov2 |
        ⟨w₂₁, w₂₂, heq2, hq2, hcut2, hacc2⟩
      · simpa [heq1, encodeRev_append] using hcov2
      · have hmem2 : (cosmoDFA_9.evalNat (cosmoDFA_9.evalNat 0 w₁) w₂₁,
            encodeRev (encodeRev 1 w₁) w₂₁) ∈ d9Cut34 := by simpa using hcut2
        have hok2 := List.all_eq_true.mp d9_layer2_ok _ hmem2
        have hw22 : ∀ c ∈ w₂₂, c < 4 := fun c hc ↦ hw2 c (by rw [heq2]; simp [hc])
        rcases checkD9Depth_sound hok2 hq2 hw22 hacc2 with hcov3 | ⟨_, _, _, _, hfalse, _⟩
        · simpa [heq1, heq2, encodeRev_append] using hcov3
        · exact absurd hfalse Bool.false_ne_true
  cases hget : e9Map.get (encodeRev 1 (u.map fun a ↦ a.toFin.val)) with
  | none => simp [hget] at hisSome
  | some p =>
    rcases p with ⟨r, cm⟩
    have hok := WordRankMap.checkAll_get e9Map_valid hget
    unfold checkE9Entry at hok
    dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact e9Map_decay 15 hget hok.1.1.2 hstep

end

end Papers.arxiv_2409_20341
