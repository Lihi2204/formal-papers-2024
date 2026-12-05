module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Tułowiecki, Łukasz Czerwiński, Konrad
   Deka, Jan Gwinner, Witold Jarnicki, Adam Szady, "Diagonal operator decomposition on
   restricted topologies via enumeration of quantum state subsets", arXiv:2403.02109v1,
   https://arxiv.org/abs/2403.02109v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02109.Defs
public import Papers.arxiv_2403_02109.GeneralCase

import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.Words.GrayCode

/-!
# Fully-Connected Topology Results (Section 4.1)

This module formalizes Section 4.1 of arXiv:2403.02109, reusing the binary reflected Gray code
from `PaperLib.InformationTheory.Coding.GrayCode`:

- **Theorem `thm:wpa-lower-bound` (`main.tex:312-327`)**:
  Any WPA solution on `n ≥ 1` qubits (on any topology, in particular fully connected) uses at
  least `2ⁿ - 2` `CX` gates.
- **Theorem `thm:npa-fully-connected` (`main.tex:329-339`)**:
  On the fully-connected topology (`⊤ : SimpleGraph (Fin n)`), the shortest NPA solution has
  length `2ⁿ - 2` for all `n ≥ 1`, realized recursively via Gray codes.
- **Corollary `cor:wpa-npa-fully-conn` (`main.tex:351-359`)**:
  On the fully-connected topology, `WPA(n) = NPA(n) = 2ⁿ - 2` for all `n ≥ 1`.
- **Theorem (`main.tex:363-373`)**:
  On the fully-connected topology, the shortest SPA solution has length `2ⁿ - n - 1`.
- **Exact-vs-SPA formalization note witness**:
  On `n = 2` qubits, exact generic diagonal circuits require `2` `CX` gates whereas unconstrained
  enumeration (SPA) requires only `1`.
-/

public section

namespace Papers.arxiv_2403_02109

open PaperLib.Coding

/-! ### Theorem `thm:wpa-lower-bound`: Universal `2ⁿ - 2` Lower Bound for WPA -/

private theorem wireSignature_eq_stdBasis_of_not_targ {n : ℕ} (Q : CXCircuit n) {k : Fin n}
    (hk : ∀ g ∈ Q, g.targ ≠ k) (t : ℕ) :
    wireSignature Q t k = stdBasis n k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [wireSignature_succ]
    split_ifs with h1 h2
    · exact absurd h2.symm (hk Q[t] (List.getElem_mem h1))
    · exact ih
    · exact ih

private theorem wireSignature_eq_of_no_targ_after {n : ℕ} (Q : CXCircuit n) {k : Fin n}
    {s t : ℕ} (hst : s ≤ t)
    (hno : ∀ j : ℕ, (hj : j < Q.length) → s ≤ j → j < t → Q[j].targ ≠ k) :
    wireSignature Q t k = wireSignature Q s k := by
  induction t with
  | zero =>
    have hs : s = 0 := Nat.eq_zero_of_le_zero hst
    subst hs; rfl
  | succ t ih =>
    by_cases hst' : s ≤ t
    · rw [wireSignature_succ]
      split_ifs with h1 h2
      · exact absurd h2.symm (hno t h1 hst' (Nat.lt_succ_self t))
      · exact ih hst' (fun j hj h1' h2' => hno j hj h1' (Nat.lt_succ_of_lt h2'))
      · exact ih hst' (fun j hj h1' h2' => hno j hj h1' (Nat.lt_succ_of_lt h2'))
    · have heq : s = t + 1 := by omega
      subst heq; rfl

/-- **Theorem `thm:wpa-lower-bound` (`main.tex:312-327`)**:
For `n ≥ 1`, any solution to the WPA problem (on any topology `G`, in particular the
fully-connected topology `⊤`) has length at least `2ⁿ - 2`. -/
theorem wpa_length_ge {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)} {Q : CXCircuit n}
    (hQ : IsWPASolution G Q) : 2 ^ n - 2 ≤ Q.length := by
  classical
  by_cases hn1 : n = 1
  · subst hn1; simp
  have hn2 : 2 ≤ n := by omega
  rcases isWPASolution_iff.mp hQ with ⟨hSPA, σ, hFinal⟩
  rcases isSPASolution_iff.mp hSPA with ⟨_, hEnum⟩
  let T : Finset (Fin n) := Finset.univ.filter fun k => ∃ g ∈ Q, g.targ = k
  -- Step 1: At least `n - 1` wires are targeted by some `CX` gate in `Q`.
  have hTcard : n - 1 ≤ T.card := by
    by_contra hlt
    have hcomp : 2 ≤ (Finset.univ \ T).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ T).card) with ⟨a, ha, b, hb, hab⟩
    have haNot : ∀ g ∈ Q, g.targ ≠ a := by
      intro g hg heq
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, heq⟩)
    have hbNot : ∀ g ∈ Q, g.targ ≠ b := by
      intro g hg heq
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, heq⟩)
    have heab_ne : stdBasis n a + stdBasis n b ≠ 0 := by
      intro h0
      have hcoord := congrFun h0 a
      simp [hab] at hcoord
    rcases mem_achievedSignatures_iff.mp
        (enumeratesNonzero_iff.mp hEnum (stdBasis n a + stdBasis n b) heab_ne) with
      ⟨t, _, c, hc⟩
    have hwa : wireSignature Q t a = stdBasis n a := wireSignature_eq_stdBasis_of_not_targ Q haNot t
    have hwb : wireSignature Q t b = stdBasis n b := wireSignature_eq_stdBasis_of_not_targ Q hbNot t
    have hca : c ≠ a := by
      intro h
      subst h
      rw [hwa] at hc
      have hcoord := congrFun hc b
      simp [Ne.symm hab] at hcoord
    have hcb : c ≠ b := by
      intro h
      subst h
      rw [hwb] at hc
      have hcoord := congrFun hc a
      simp [hab] at hcoord
    have hli := Fintype.linearIndependent_iff.mp (wireSignature_linearIndependent Q t)
    let coeff : Fin n → ZMod 2 := fun i => if i = a ∨ i = b ∨ i = c then 1 else 0
    have hsum : ∑ i : Fin n, coeff i • wireSignature Q t i = 0 := by
      have hsplit : ∑ i : Fin n, coeff i • wireSignature Q t i =
          wireSignature Q t a + wireSignature Q t b + wireSignature Q t c := by
        have hmem : ∀ i : Fin n, coeff i • wireSignature Q t i =
            if i ∈ ({a, b, c} : Finset (Fin n)) then wireSignature Q t i else 0 := by
          intro i
          simp only [coeff, Finset.mem_insert, Finset.mem_singleton]
          split_ifs <;> simp
        simp_rw [hmem, Finset.sum_ite_mem, Finset.univ_inter]
        rw [Finset.sum_insert (by simp [hab, Ne.symm hca]),
          Finset.sum_insert (by simp [Ne.symm hcb]), Finset.sum_singleton, add_assoc]
      rw [hsplit, hwa, hwb, hc]
      funext i
      simp only [Pi.add_apply, Pi.zero_apply]
      exact zmod2_add_self (stdBasis n a i + stdBasis n b i)
    have h0 := hli coeff hsum a
    simp [coeff] at h0
  -- Step 2: Map each gate index `idx` to the signature it produces on its target wire.
  let B : Finset (Fin n → ZMod 2) := T.image (fun k => stdBasis n (σ k))
  let B' : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun v => v ≠ 0 ∧ ∀ i : Fin n, v ≠ stdBasis n i
  let produced : Fin Q.length → (Fin n → ZMod 2) :=
    fun idx => wireSignature Q (idx.1 + 1) Q[idx.1].targ
  have hDisj : Disjoint B B' := by
    rw [Finset.disjoint_left]
    intro v hvB hvB'
    rcases Finset.mem_image.mp hvB with ⟨k, _, rfl⟩
    exact (Finset.mem_filter.mp hvB').2.2 (σ k) rfl
  have hBsub : B ⊆ Finset.univ.image produced := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨k, hkT, rfl⟩
    let Sk : Finset (Fin Q.length) := Finset.univ.filter fun idx : Fin Q.length => Q[idx.1].targ = k
    have hSk_ne : Sk.Nonempty := by
      rcases (Finset.mem_filter.mp hkT).2 with ⟨g, hg, rfl⟩
      rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let idxMax := Sk.max' hSk_ne
    have hmemMax := Finset.max'_mem Sk hSk_ne
    have htargMax : Q[idxMax.1].targ = k := (Finset.mem_filter.mp hmemMax).2
    refine Finset.mem_image.mpr ⟨idxMax, Finset.mem_univ _, ?_⟩
    simp only [produced, htargMax]
    have hconst : wireSignature Q Q.length k = wireSignature Q (idxMax.1 + 1) k := by
      apply wireSignature_eq_of_no_targ_after Q (Nat.succ_le_of_lt idxMax.2)
      intro j hj hge _ hEq
      have hmemj : (⟨j, hj⟩ : Fin Q.length) ∈ Sk :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
      have hle : (⟨j, hj⟩ : Fin Q.length) ≤ idxMax := Finset.le_max' Sk ⟨j, hj⟩ hmemj
      exact Nat.not_lt_of_ge hle (Nat.lt_of_succ_le hge)
    rw [← hconst, hFinal k]
  have hB'sub : B' ⊆ Finset.univ.image produced := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hv0, hvStd⟩
    have hex : ∃ t : ℕ, t ≤ Q.length ∧ ∃ k : Fin n, wireSignature Q t k = v := by
      rcases mem_achievedSignatures_iff.mp (enumeratesNonzero_iff.mp hEnum v hv0) with
        ⟨t, ht, k, hk⟩
      exact ⟨t, ht, k, hk⟩
    let tMin := Nat.find hex
    have htMinSpec : tMin ≤ Q.length ∧ ∃ k : Fin n, wireSignature Q tMin k = v :=
      Nat.find_spec hex
    have htPos : 0 < tMin := by
      by_contra h0
      have ht0 : tMin = 0 := Nat.eq_zero_of_not_pos h0
      rcases htMinSpec.2 with ⟨k, hk⟩
      rw [ht0, wireSignature_zero] at hk
      exact hvStd k hk.symm
    rcases htMinSpec.2 with ⟨k, hk⟩
    have hlt : tMin - 1 < Q.length := by omega
    have hprev : wireSignature Q (tMin - 1) k ≠ v := by
      intro heq
      have hmin := Nat.find_min hex (Nat.sub_lt htPos Nat.one_pos)
      exact hmin ⟨by omega, k, heq⟩
    have hsucc : tMin - 1 + 1 = tMin := Nat.sub_add_cancel htPos
    rw [← hsucc, wireSignature_succ] at hk
    simp only [hlt, ↓reduceDIte] at hk
    by_cases hkt : k = Q[tMin - 1].targ
    · refine Finset.mem_image.mpr ⟨⟨tMin - 1, hlt⟩, Finset.mem_univ _, ?_⟩
      dsimp only [produced]
      rw [← hkt, wireSignature_succ]
      simp only [hlt, ↓reduceDIte, hkt, ↓reduceIte]
      simpa [hkt] using hk
    · simp only [hkt, ↓reduceIte] at hk
      exact absurd hk hprev
  have hUnionSub : B ∪ B' ⊆ Finset.univ.image produced := Finset.union_subset hBsub hB'sub
  have hBcard : B.card = T.card :=
    Finset.card_image_of_injective T ((stdBasis_injective n).comp σ.injective)
  have hB'card : B'.card = 2 ^ n - n - 1 := by
    let stdSet : Finset (Fin n → ZMod 2) := Finset.univ.image (stdBasis n)
    have hstdCard : stdSet.card = n := by
      rw [Finset.card_image_of_injective _ (stdBasis_injective n), Finset.card_univ,
        Fintype.card_fin]
    have h0not : (0 : Fin n → ZMod 2) ∉ stdSet := by
      intro h0
      rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
      exact stdBasis_ne_zero i hi
    have hEq : B' = Finset.univ \ insert (0 : Fin n → ZMod 2) stdSet := by
      ext v
      simp only [B', stdSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_image, not_or, not_exists]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i => Ne.symm (h2 i)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun i => Ne.symm (h2 i)⟩⟩
    rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem h0not,
      hstdCard, Finset.card_univ]
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    omega
  have hTotal : B.card + B'.card ≤ Q.length := by
    calc B.card + B'.card = (B ∪ B').card := (Finset.card_union_of_disjoint hDisj).symm
      _ ≤ (Finset.univ.image produced).card := Finset.card_le_card hUnionSub
      _ ≤ (Finset.univ : Finset (Fin Q.length)).card := Finset.card_image_le
      _ = Q.length := by simp
  have hpow : n + 1 ≤ 2 ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    omega
  omega

/-! ### Recursive Gray-Code Constructions on Fully-Connected Topology -/

/-- Embed a `CX` circuit on `n` wires into the first `n` wires of an `(n + 1)`-wire register. -/
def embedFirstCX {n : ℕ} (Q : CXCircuit n) : CXCircuit (n + 1) :=
  Q.map fun g => ⟨g.ctrl.castSucc, g.targ.castSucc, fun h => g.ne (Fin.castSucc_injective _ h)⟩

@[simp]
theorem embedFirstCX_length {n : ℕ} (Q : CXCircuit n) :
    (embedFirstCX Q).length = Q.length :=
  List.length_map _

/-- Pad a vector in `𝔽₂ⁿ` with a trailing `0` to `𝔽₂ⁿ⁺¹`. -/
def padZero {n : ℕ} (v : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  Fin.snoc v 0

private theorem padZero_stdBasis {n : ℕ} (k : Fin n) :
    padZero (stdBasis n k) = stdBasis (n + 1) k.castSucc := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [padZero, (Fin.castSucc_ne_last k).symm]
  · simp [padZero, Fin.castSucc_inj]

private theorem padZero_add {n : ℕ} (u v : Fin n → ZMod 2) :
    padZero (u + v) = padZero u + padZero v := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [padZero]
  · simp [padZero]

private theorem applyCXCircuit_embedFirst {n : ℕ} (Q : CXCircuit n)
    (init : Fin n → Fin n → ZMod 2) (lastVec : Fin (n + 1) → ZMod 2) (t : ℕ) :
    applyCXCircuit (embedFirstCX Q) (Fin.snoc (fun k => padZero (init k)) lastVec) t =
      Fin.snoc (fun k => padZero (applyCXCircuit Q init t k)) lastVec := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [applyCXCircuit_succ, applyCXCircuit_succ, ih]
    by_cases h : t < Q.length
    · have h' : t < (embedFirstCX Q).length := by simpa using h
      simp only [h, h', ↓reduceDIte]
      let g := Q[t]'h
      let g' : CXGate (n + 1) :=
        ⟨g.ctrl.castSucc, g.targ.castSucc, fun heq => g.ne (Fin.castSucc_injective _ heq)⟩
      have hg' : (embedFirstCX Q)[t]'h' = g' := by simp [embedFirstCX, g', g]
      rw [hg']
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hne : Fin.last n ≠ g'.targ := (Fin.castSucc_ne_last g.targ).symm
        rw [applyCXGate_of_ne g' _ hne, Fin.snoc_last, Fin.snoc_last]
      · by_cases hj : j = g.targ
        · subst hj
          have htg : g.targ.castSucc = g'.targ := rfl
          rw [htg, applyCXGate_targ g']
          simp only [Fin.snoc_castSucc, g', g, applyCXGate_targ, padZero_add]
        · have hne : j.castSucc ≠ g'.targ := fun heq => hj (Fin.castSucc_injective _ heq)
          rw [applyCXGate_of_ne g' _ hne, Fin.snoc_castSucc, Fin.snoc_castSucc,
            applyCXGate_of_ne g _ hj]
    · have h' : ¬t < (embedFirstCX Q).length := by simpa using h
      simp only [h, h', ↓reduceDIte]

private theorem wireSignature_embedFirst_castSucc {n : ℕ} (Q : CXCircuit n) (t : ℕ) (k : Fin n) :
    wireSignature (embedFirstCX Q) t k.castSucc = padZero (wireSignature Q t k) := by
  have hinit : stdBasis (n + 1) =
      Fin.snoc (fun j : Fin n => padZero (stdBasis n j)) (stdBasis (n + 1) (Fin.last n)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [padZero_stdBasis]
  rw [wireSignature_eq_applyCXCircuit, hinit, applyCXCircuit_embedFirst, Fin.snoc_castSucc,
    wireSignature_eq_applyCXCircuit]

private theorem wireSignature_embedFirst_last {n : ℕ} (Q : CXCircuit n) (t : ℕ) :
    wireSignature (embedFirstCX Q) t (Fin.last n) = stdBasis (n + 1) (Fin.last n) := by
  apply wireSignature_eq_stdBasis_of_not_targ
  intro g hg
  rcases List.mem_map.mp hg with ⟨g', _, rfl⟩
  exact Fin.castSucc_ne_last g'.targ

/-- Extract the unique bit index where consecutive codewords of `binaryReflectedGrayCode n`
differ (for `n ≥ 1`). -/
private noncomputable def grayDiffBit (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 ^ n)) : Fin n :=
  Classical.choose <|
    Finset.card_eq_one.mp <| by
      have hG := isGrayCode_binaryReflectedGrayCode hn
      simpa [hammingDist] using hG.hammingDist_succ_mod i

private theorem binaryReflectedGrayCode_step (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 ^ n)) :
    binaryReflectedGrayCode n
        ⟨(i.1 + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
      binaryReflectedGrayCode n i + stdBasis n (grayDiffBit n hn i) := by
  have hG := isGrayCode_binaryReflectedGrayCode hn
  have hcard : (Finset.univ.filter fun j : Fin n =>
      binaryReflectedGrayCode n i j ≠
        binaryReflectedGrayCode n ⟨(i.1 + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ j) =
      {grayDiffBit n hn i} :=
    Classical.choose_spec
      (Finset.card_eq_one.mp (by simpa [hammingDist] using hG.hammingDist_succ_mod i))
  funext j
  by_cases hj : j = grayDiffBit n hn i
  · subst hj
    have hmem : grayDiffBit n hn i ∈ Finset.univ.filter (fun k : Fin n =>
        binaryReflectedGrayCode n i k ≠
          binaryReflectedGrayCode n
            ⟨(i.1 + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ k) := by
      rw [hcard]; exact Finset.mem_singleton_self _
    have hne := (Finset.mem_filter.mp hmem).2
    simp only [Pi.add_apply, stdBasis_apply, ↓reduceIte]
    rcases zmod2_eq_zero_or_one (binaryReflectedGrayCode n i (grayDiffBit n hn i)) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (binaryReflectedGrayCode n
        ⟨(i.1 + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ (grayDiffBit n hn i)) with
        h2 | h2 <;>
      simp_all [zmod2_add_self]
  · have hnot : j ∉ Finset.univ.filter (fun k : Fin n =>
        binaryReflectedGrayCode n i k ≠
          binaryReflectedGrayCode n
            ⟨(i.1 + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ k) := by
      rw [hcard]; exact Finset.notMem_singleton.mpr hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    simp [stdBasis_apply, hj, hnot]

/-- The Gray-code prefix of `m` `CX` gates targeting the last wire `Fin.last n` with controls
given by `grayDiffBit n hn`. -/
noncomputable def grayPhaseCX (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : m ≤ 2 ^ n) : CXCircuit (n + 1) :=
  (List.finRange m).map fun i =>
    ⟨(grayDiffBit n hn ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).castSucc, Fin.last n,
      Fin.castSucc_ne_last _⟩

@[simp]
theorem grayPhaseCX_length (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : m ≤ 2 ^ n) :
    (grayPhaseCX n hn m hm).length = m := by
  simp [grayPhaseCX]

private theorem wireSignature_grayPhaseCX_castSucc (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : m ≤ 2 ^ n)
    (t : ℕ) (k : Fin n) :
    wireSignature (grayPhaseCX n hn m hm) t k.castSucc = stdBasis (n + 1) k.castSucc := by
  apply wireSignature_eq_stdBasis_of_not_targ
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  exact (Fin.castSucc_ne_last k).symm

private theorem wireSignature_grayPhaseCX_last (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : m ≤ 2 ^ n)
    {t : ℕ} (ht : t ≤ m) :
    wireSignature (grayPhaseCX n hn m hm) t (Fin.last n) =
      Fin.snoc (binaryReflectedGrayCode n ⟨t % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) 1 := by
  induction t with
  | zero =>
    simp only [wireSignature_zero, Nat.zero_mod]
    have h0 : (⟨0, pow_pos (by decide) n⟩ : Fin (2 ^ n)) = 0 := rfl
    rw [h0, binaryReflectedGrayCode_zero_eq_zero]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.castSucc_ne_last]
  | succ t ih =>
    have htlt : t < m := Nat.lt_of_succ_le ht
    have htlen : t < (grayPhaseCX n hn m hm).length := by simpa using htlt
    rw [wireSignature_succ]
    simp only [htlen, ↓reduceDIte]
    have hg : (grayPhaseCX n hn m hm)[t]'htlen =
        ⟨(grayDiffBit n hn ⟨t, Nat.lt_of_lt_of_le htlt hm⟩).castSucc, Fin.last n,
          Fin.castSucc_ne_last _⟩ := by
      simp [grayPhaseCX]
    simp only [hg, ↓reduceIte]
    rw [ih (Nat.le_of_succ_le ht), wireSignature_grayPhaseCX_castSucc]
    have htmod : t % 2 ^ n = t := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le htlt hm)
    have hfin : (⟨t % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (2 ^ n)) =
        ⟨t, Nat.lt_of_lt_of_le htlt hm⟩ := Fin.ext htmod
    rw [hfin]
    have hstep := binaryReflectedGrayCode_step n hn ⟨t, Nat.lt_of_lt_of_le htlt hm⟩
    rw [hstep]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [(Fin.castSucc_ne_last _).symm]
    · simp [Fin.castSucc_inj]

/-- Explicit recursive NPA circuit on the fully-connected topology (Theorem
`thm:npa-fully-connected`, `main.tex:329-339`). -/
noncomputable def fullyConnectedNPA : (n : ℕ) → CXCircuit n
  | 0 => []
  | 1 => []
  | n + 2 =>
    embedFirstCX (fullyConnectedNPA (n + 1)) ++
      grayPhaseCX (n + 1) (Nat.succ_pos n) (2 ^ (n + 1)) le_rfl

/-- Exact length of `fullyConnectedNPA n`: `2ⁿ - 2` for all `n ≥ 1`. -/
theorem fullyConnectedNPA_length {n : ℕ} (hn : 1 ≤ n) :
    (fullyConnectedNPA n).length = 2 ^ n - 2 := by
  match n with
  | 0 => omega
  | 1 => rfl
  | m + 2 =>
    have ih := fullyConnectedNPA_length (n := m + 1) (Nat.succ_pos m)
    simp only [fullyConnectedNPA, List.length_append, embedFirstCX_length, grayPhaseCX_length, ih]
    have h2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
    omega

/-- `fullyConnectedNPA n` solves NPA on the fully-connected topology for all `n ≥ 1`. -/
theorem fullyConnectedNPA_isNPASolution {n : ℕ} (hn : 1 ≤ n) :
    IsNPASolution (⊤ : SimpleGraph (Fin n)) (fullyConnectedNPA n) := by
  match n with
  | 0 => omega
  | 1 =>
    rw [isNPASolution_iff, isSPASolution_iff, enumeratesNonzero_iff]
    refine ⟨⟨respectsTopology_top _, fun v hv => ?_⟩, fun k => by simp [fullyConnectedNPA]⟩
    refine mem_achievedSignatures_iff.mpr ⟨0, le_rfl, 0, ?_⟩
    rw [wireSignature_zero]
    funext i
    fin_cases i
    rcases zmod2_eq_zero_or_one (v 0) with h0 | h1
    · exfalso; apply hv; funext j; fin_cases j; exact h0
    · simp [h1]
  | m + 2 =>
    have ih := isNPASolution_iff.mp (fullyConnectedNPA_isNPASolution (n := m + 1) (Nat.succ_pos m))
    have ihEnum := (isSPASolution_iff.mp ih.1).2
    let Q₁ : CXCircuit (m + 2) := embedFirstCX (fullyConnectedNPA (m + 1))
    let Q₂ : CXCircuit (m + 2) := grayPhaseCX (m + 1) (Nat.succ_pos m) (2 ^ (m + 1)) le_rfl
    have hQ1End : wireSignature Q₁ Q₁.length = stdBasis (m + 2) := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · exact wireSignature_embedFirst_last (fullyConnectedNPA (m + 1)) _
      · have h := wireSignature_embedFirst_castSucc (fullyConnectedNPA (m + 1))
          (fullyConnectedNPA (m + 1)).length j
        rw [ih.2 j, padZero_stdBasis] at h
        simpa [Q₁] using h
    rw [isNPASolution_iff, isSPASolution_iff, enumeratesNonzero_iff]
    refine ⟨⟨respectsTopology_top _, fun v hv => ?_⟩, fun k => ?_⟩
    · by_cases hlast : v (Fin.last (m + 1)) = 0
      · let v' : Fin (m + 1) → ZMod 2 := fun j => v j.castSucc
        have hv' : v' ≠ 0 := by
          intro h0
          apply hv
          funext i
          refine Fin.lastCases hlast (fun j => congrFun h0 j) i
        rcases mem_achievedSignatures_iff.mp (enumeratesNonzero_iff.mp ihEnum v' hv') with
          ⟨t, ht, k, hk⟩
        have hpad : padZero v' = v := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [padZero, hlast]
          · simp [padZero, v']
        refine mem_achievedSignatures_iff.mpr ⟨t, ?_, k.castSucc, ?_⟩
        · simp only [fullyConnectedNPA, List.length_append, embedFirstCX_length]
          omega
        · change wireSignature (Q₁ ++ Q₂) t k.castSucc = v
          rw [congrFun (wireSignature_append_left Q₁ Q₂ (by simpa [Q₁] using ht)) k.castSucc]
          have h1 := wireSignature_embedFirst_castSucc (fullyConnectedNPA (m + 1)) t k
          rw [hk, hpad] at h1
          exact h1
      · have hlast1 : v (Fin.last (m + 1)) = 1 := by
          rcases zmod2_eq_zero_or_one (v (Fin.last (m + 1))) with h0 | h1
          · exact absurd h0 hlast
          · exact h1
        let v' : Fin (m + 1) → ZMod 2 := fun j => v j.castSucc
        rcases (isGrayCode_binaryReflectedGrayCode (Nat.succ_pos m)).bijective.2 v' with ⟨idx, hidx⟩
        refine mem_achievedSignatures_iff.mpr ⟨Q₁.length + idx.1, ?_, Fin.last (m + 1), ?_⟩
        · change Q₁.length + idx.1 ≤ (Q₁ ++ Q₂).length
          simp only [List.length_append, Q₂, grayPhaseCX_length]
          exact Nat.add_le_add_left (Nat.le_of_lt idx.2) _
        · change wireSignature (Q₁ ++ Q₂) (Q₁.length + idx.1) (Fin.last (m + 1)) = v
          rw [congrFun (wireSignature_append_right Q₁ Q₂ idx.1) (Fin.last (m + 1)), hQ1End,
            ← wireSignature_eq_applyCXCircuit]
          have hG := wireSignature_grayPhaseCX_last (m + 1) (Nat.succ_pos m) (2 ^ (m + 1)) le_rfl
            (Nat.le_of_lt idx.2)
          have hmod : (⟨idx.1 % 2 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩ :
              Fin (2 ^ (m + 1))) = idx := Fin.ext (Nat.mod_eq_of_lt idx.2)
          rw [hmod, hidx] at hG
          rw [hG]
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [hlast1]
          · simp [v']
    · change wireSignature (Q₁ ++ Q₂) (Q₁ ++ Q₂).length k = stdBasis (m + 2) k
      rw [List.length_append, congrFun (wireSignature_append_right Q₁ Q₂ Q₂.length) k, hQ1End,
        ← wireSignature_eq_applyCXCircuit]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · have hG := wireSignature_grayPhaseCX_last (m + 1) (Nat.succ_pos m) (2 ^ (m + 1)) le_rfl
          (le_refl (2 ^ (m + 1)))
        have h0 : (⟨2 ^ (m + 1) % 2 ^ (m + 1),
            Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩ : Fin (2 ^ (m + 1))) = 0 :=
          Fin.ext (Nat.mod_self _)
        rw [h0, binaryReflectedGrayCode_zero_eq_zero] at hG
        rw [show Q₂.length = 2 ^ (m + 1) from grayPhaseCX_length _ _ _ _, hG]
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp [Fin.castSucc_ne_last]
      · exact wireSignature_grayPhaseCX_castSucc (m + 1) (Nat.succ_pos m) (2 ^ (m + 1)) le_rfl
          Q₂.length j

/-- **Theorem `thm:npa-fully-connected` (`main.tex:329-339`)**:
On the fully-connected topology, the shortest solution to NPA on `n ≥ 1` qubits has length
`2ⁿ - 2`. -/
theorem minNPA_fullyConnected {n : ℕ} (hn : 1 ≤ n) :
    minNPA (⊤ : SimpleGraph (Fin n)) = 2 ^ n - 2 := by
  apply le_antisymm
  · rw [← fullyConnectedNPA_length hn]
    exact minNPA_le_of_isNPASolution (fullyConnectedNPA_isNPASolution hn)
  · exact le_minNPA_of_forall ⟨fullyConnectedNPA n, fullyConnectedNPA_isNPASolution hn⟩
      fun Q hQ => wpa_length_ge hn hQ.isWPASolution

/-- **Corollary `cor:wpa-npa-fully-conn` (`main.tex:351-359`)**:
On the fully-connected topology, the shortest WPA and NPA solutions on `n ≥ 1` qubits have the
same length `2ⁿ - 2`. -/
theorem minWPA_eq_minNPA_fullyConnected {n : ℕ} (hn : 1 ≤ n) :
    minWPA (⊤ : SimpleGraph (Fin n)) = minNPA (⊤ : SimpleGraph (Fin n)) ∧
    minWPA (⊤ : SimpleGraph (Fin n)) = 2 ^ n - 2 := by
  have hle := (variants_inequalities ⟨fullyConnectedNPA n, fullyConnectedNPA_isNPASolution hn⟩).2
  have hge : 2 ^ n - 2 ≤ minWPA (⊤ : SimpleGraph (Fin n)) :=
    le_minWPA_of_forall ⟨fullyConnectedNPA n, (fullyConnectedNPA_isNPASolution hn).isWPASolution⟩
      fun Q hQ => wpa_length_ge hn hQ
  have hnpa := minNPA_fullyConnected hn
  omega

/-- Explicit recursive SPA circuit on the fully-connected topology (Theorem, `main.tex:363-373`). -/
noncomputable def fullyConnectedSPA : (n : ℕ) → CXCircuit n
  | 0 => []
  | 1 => []
  | n + 2 =>
    grayPhaseCX (n + 1) (Nat.succ_pos n) (2 ^ (n + 1) - 1) (Nat.sub_le _ _) ++
      embedFirstCX (fullyConnectedSPA (n + 1))

/-- Exact length of `fullyConnectedSPA n`: `2ⁿ - n - 1`. -/
theorem fullyConnectedSPA_length (n : ℕ) :
    (fullyConnectedSPA n).length = 2 ^ n - n - 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    have ih := fullyConnectedSPA_length (m + 1)
    simp only [fullyConnectedSPA, List.length_append, grayPhaseCX_length, embedFirstCX_length, ih]
    have hpow1 : m + 2 ≤ 2 ^ (m + 1) := by
      have := Nat.lt_two_pow_self (n := m + 1)
      omega
    have hpow2 : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
    omega

/-- `fullyConnectedSPA n` solves SPA on the fully-connected topology for all `n`. -/
theorem fullyConnectedSPA_isSPASolution (n : ℕ) :
    IsSPASolution (⊤ : SimpleGraph (Fin n)) (fullyConnectedSPA n) := by
  match n with
  | 0 =>
    rw [isSPASolution_iff, enumeratesNonzero_iff]
    refine ⟨respectsTopology_top _, fun v hv => ?_⟩
    exfalso; apply hv; funext i; exact Fin.elim0 i
  | 1 =>
    rw [isSPASolution_iff, enumeratesNonzero_iff]
    refine ⟨respectsTopology_top _, fun v hv => ?_⟩
    refine mem_achievedSignatures_iff.mpr ⟨0, le_rfl, 0, ?_⟩
    rw [wireSignature_zero]
    funext i
    fin_cases i
    rcases zmod2_eq_zero_or_one (v 0) with h0 | h1
    · exfalso; apply hv; funext j; fin_cases j; exact h0
    · simp [h1]
  | m + 2 =>
    have ih := (isSPASolution_iff.mp (fullyConnectedSPA_isSPASolution (m + 1))).2
    let Q₁ : CXCircuit (m + 2) :=
      grayPhaseCX (m + 1) (Nat.succ_pos m) (2 ^ (m + 1) - 1) (Nat.sub_le _ _)
    let Q₂ : CXCircuit (m + 2) := embedFirstCX (fullyConnectedSPA (m + 1))
    let lastSig : Fin (m + 2) → ZMod 2 := wireSignature Q₁ Q₁.length (Fin.last (m + 1))
    have hQ1End : wireSignature Q₁ Q₁.length =
        Fin.snoc (fun j : Fin (m + 1) => padZero (stdBasis (m + 1) j)) lastSig := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [lastSig]
      · have h := wireSignature_grayPhaseCX_castSucc (m + 1) (Nat.succ_pos m)
          (2 ^ (m + 1) - 1) (Nat.sub_le _ _) Q₁.length j
        rw [← padZero_stdBasis] at h
        simpa [Q₁] using h
    rw [isSPASolution_iff, enumeratesNonzero_iff]
    refine ⟨respectsTopology_top _, fun v hv => ?_⟩
    by_cases hlast : v (Fin.last (m + 1)) = 0
    · let v' : Fin (m + 1) → ZMod 2 := fun j => v j.castSucc
      have hv' : v' ≠ 0 := by
        intro h0
        apply hv
        funext i
        refine Fin.lastCases hlast (fun j => congrFun h0 j) i
      rcases mem_achievedSignatures_iff.mp (enumeratesNonzero_iff.mp ih v' hv') with ⟨t, ht, k, hk⟩
      have hpad : padZero v' = v := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [padZero, hlast]
        · simp [padZero, v']
      refine mem_achievedSignatures_iff.mpr ⟨Q₁.length + t, ?_, k.castSucc, ?_⟩
      · change Q₁.length + t ≤ (Q₁ ++ Q₂).length
        simp only [List.length_append, Q₂, embedFirstCX_length]
        omega
      · change wireSignature (Q₁ ++ Q₂) (Q₁.length + t) k.castSucc = v
        rw [congrFun (wireSignature_append_right Q₁ Q₂ t) k.castSucc, hQ1End,
          applyCXCircuit_embedFirst, Fin.snoc_castSucc, ← wireSignature_eq_applyCXCircuit, hk, hpad]
    · have hlast1 : v (Fin.last (m + 1)) = 1 := by
        rcases zmod2_eq_zero_or_one (v (Fin.last (m + 1))) with h0 | h1
        · exact absurd h0 hlast
        · exact h1
      let v' : Fin (m + 1) → ZMod 2 := fun j => v j.castSucc
      rcases (isGrayCode_binaryReflectedGrayCode (Nat.succ_pos m)).bijective.2 v' with ⟨idx, hidx⟩
      have hidxLe : idx.1 ≤ 2 ^ (m + 1) - 1 := Nat.le_pred_of_lt idx.2
      refine mem_achievedSignatures_iff.mpr ⟨idx.1, ?_, Fin.last (m + 1), ?_⟩
      · change idx.1 ≤ (Q₁ ++ Q₂).length
        simp only [List.length_append, Q₁, grayPhaseCX_length]
        omega
      · change wireSignature (Q₁ ++ Q₂) idx.1 (Fin.last (m + 1)) = v
        rw [congrFun (wireSignature_append_left Q₁ Q₂ (by
          simp only [Q₁, grayPhaseCX_length]; exact hidxLe)) (Fin.last (m + 1))]
        have hG := wireSignature_grayPhaseCX_last (m + 1) (Nat.succ_pos m)
          (2 ^ (m + 1) - 1) (Nat.sub_le _ _) hidxLe
        have hmod : (⟨idx.1 % 2 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩ :
            Fin (2 ^ (m + 1))) = idx := Fin.ext (Nat.mod_eq_of_lt idx.2)
        rw [hmod, hidx] at hG
        rw [hG]
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hlast1]
        · simp [v']

/-- **Theorem (`main.tex:363-373`)**:
On the fully-connected topology, the shortest solution to the SPA problem on `n` qubits has
length `2ⁿ - n - 1`. -/
theorem minSPA_fullyConnected (n : ℕ) :
    minSPA (⊤ : SimpleGraph (Fin n)) = 2 ^ n - n - 1 := by
  apply le_antisymm
  · rw [← fullyConnectedSPA_length n]
    exact minSPA_le_of_isSPASolution (fullyConnectedSPA_isSPASolution n)
  · exact le_minSPA_of_forall ⟨fullyConnectedSPA n, fullyConnectedSPA_isSPASolution n⟩
      fun Q hQ => cxCount_ge_of_enumeratesNonzero (isSPASolution_iff.mp hQ).2

/-- **Formalization note witness (Corollary `cor:cx-lower-bound`, `main.tex:204-212`)**:
On `n = 2` qubits with fully-connected topology, an exact generic diagonal circuit requires
`2` `CX` gates (`minNPA = 2`), whereas unconstrained enumeration of `𝔽₂² \ {0}` (SPA) requires
only `1` `CX` gate (`minSPA = 1`). Thus the equality in Corollary `cor:cx-lower-bound` holds
when both sides share the same final-basis condition (exact = NPA, or up-to-permutation = SPA). -/
theorem exact_genericDiagonal_minCX_ne_minSPA_two :
    minCXGenericDiagonal (⊤ : SimpleGraph (Fin 2)) = 2 ∧
    minSPA (⊤ : SimpleGraph (Fin 2)) = 1 ∧
    minCXGenericDiagonal (⊤ : SimpleGraph (Fin 2)) ≠ minSPA (⊤ : SimpleGraph (Fin 2)) := by
  have h1 : minCXGenericDiagonal (⊤ : SimpleGraph (Fin 2)) = 2 := by
    rw [minCXGenericDiagonal_eq_minNPA, minNPA_fullyConnected (by decide)]
    decide
  have h2 : minSPA (⊤ : SimpleGraph (Fin 2)) = 1 := by
    rw [minSPA_fullyConnected 2]
    decide
  exact ⟨h1, h2, by omega⟩

end Papers.arxiv_2403_02109
