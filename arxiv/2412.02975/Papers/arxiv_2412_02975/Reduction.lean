module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Binghui Peng, Hongxun Wu,
   "Theoretical limitations of multi-layer Transformer", arXiv:2412.02975,
   https://arxiv.org/abs/2412.02975. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02975.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction from Decoder-Only Transformers to Autoregressive Communication (`arXiv:2412.02975`, §3)

This module formalizes Section 3.1 of Chen–Peng–Wu (`arXiv:2412.02975`):

- **Block partition lemmas**: `playerPositions P n i` partitions `Fin n` in causal order
  `(pad + z_L, z_{L-1}, ..., z_1, z_0, w)` so that `t ∈ E_j, r ∈ E_i` satisfies `t < r`
  whenever `i < j` and `r < t` whenever `j < i`.
- **Claim 3.2** (`claim_reduction_hypothesis`): after `ℓ` epochs, player `i`'s communication
  state `X_i^{(ℓ)}` determines the exact intermediate Transformer embeddings
  `{x_t^{(ℓ)}}_{t ∈ E_i}`.
- **Lemma 3.1** (`lem_reduction`): any `L`-layer `p`-bit (even position-dependent) decoder-only
  Transformer with `H` heads and head dimension `d` solving `L-FuncComp` yields a deterministic
  `L`-epoch, `B = H * d * p` message-bits-per-token autoregressive communication protocol
  solving `L-FuncComp`.
-/

public section

namespace Papers.arxiv_2412_02975

/-! ## Block Partition Properties -/

theorem blockStart_last {L : ℕ} (P : SeqCompParams L) (n : ℕ) :
    blockStart P n ⟨L + 1, by omega⟩ = n - P.promptLen := by
  rw [blockStart_eq]
  have hempty : Finset.univ.filter (fun j : Fin (L + 2) ↦ (⟨L + 1, by omega⟩ : Fin (L + 2)) < j) =
      ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      Fin.lt_def]
    omega
  rw [hempty, Finset.sum_empty, add_zero]

theorem blockStart_eq_add_succ {L : ℕ} (P : SeqCompParams L) (n : ℕ) (i : Fin (L + 2))
    (hi : i.val < L + 1) :
    blockStart P n i =
      blockStart P n ⟨i.val + 1, by omega⟩ + P.tokenCount ⟨i.val + 1, by omega⟩ := by
  rw [blockStart_eq, blockStart_eq]
  have hfilter : Finset.univ.filter (fun j : Fin (L + 2) ↦ i < j) =
      insert ⟨i.val + 1, by omega⟩
        (Finset.univ.filter (fun j : Fin (L + 2) ↦ (⟨i.val + 1, by omega⟩ : Fin (L + 2)) < j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  have hnotmem : (⟨i.val + 1, by omega⟩ : Fin (L + 2)) ∉
      Finset.univ.filter (fun j : Fin (L + 2) ↦ (⟨i.val + 1, by omega⟩ : Fin (L + 2)) < j) := by
    simp [Fin.lt_def]
  rw [hfilter, Finset.sum_insert hnotmem]
  omega

theorem blockStart_add_tokenCount_le_of_lt {L : ℕ} (P : SeqCompParams L) (n : ℕ)
    {i j : Fin (L + 2)} (hij : i < j) :
    blockStart P n j + P.tokenCount j ≤ blockStart P n i := by
  rw [blockStart_eq, blockStart_eq]
  have hsub : insert j (Finset.univ.filter (fun k : Fin (L + 2) ↦ j < k)) ⊆
      Finset.univ.filter (fun k : Fin (L + 2) ↦ i < k) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hjk
    · exact hij
    · exact lt_trans hij hjk
  have hnotmem : j ∉ Finset.univ.filter (fun k : Fin (L + 2) ↦ j < k) := by simp
  have hle := Finset.sum_le_sum_of_subset (f := P.tokenCount) hsub
  rw [Finset.sum_insert hnotmem] at hle
  omega

theorem blockStart_zero_add_tokenCount {L : ℕ} (P : SeqCompParams L) {n : ℕ}
    (hn : P.promptLen ≤ n) :
    blockStart P n ⟨0, by omega⟩ + P.tokenCount ⟨0, by omega⟩ = n := by
  rw [blockStart_eq]
  have hsplit : (Finset.univ : Finset (Fin (L + 2))) =
      insert ⟨0, by omega⟩
        (Finset.univ.filter (fun j : Fin (L + 2) ↦ (⟨0, by omega⟩ : Fin (L + 2)) < j)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.lt_def, Fin.ext_iff]
    omega
  have hnotmem : (⟨0, by omega⟩ : Fin (L + 2)) ∉
      Finset.univ.filter (fun j : Fin (L + 2) ↦ (⟨0, by omega⟩ : Fin (L + 2)) < j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  have hsum : P.promptLen =
      P.tokenCount ⟨0, by omega⟩ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 2) ↦ (⟨0, by omega⟩ : Fin (L + 2)) < j),
          P.tokenCount j := by
    conv_lhs => rw [SeqCompParams.promptLen_eq_sum_tokenCount, hsplit]
    exact Finset.sum_insert hnotmem
  omega

theorem blockStart_add_tokenCount_le_n {L : ℕ} (P : SeqCompParams L) {n : ℕ}
    (hn : P.promptLen ≤ n) (i : Fin (L + 2)) :
    blockStart P n i + P.tokenCount i ≤ n := by
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0; exact le_of_eq (blockStart_zero_add_tokenCount P hn)
  · have hlt : (⟨0, by omega⟩ : Fin (L + 2)) < i := by
      rw [Fin.lt_def]; exact Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
    have h1 := blockStart_add_tokenCount_le_of_lt P n hlt
    have h2 := blockStart_zero_add_tokenCount P hn
    omega

theorem blockStart_ge_pad {L : ℕ} (P : SeqCompParams L) (n : ℕ) (i : Fin (L + 2)) :
    n - P.promptLen ≤ blockStart P n i := by
  rw [blockStart_eq]; omega

theorem playerPositions_lt_of_lt {L : ℕ} (P : SeqCompParams L) (n : ℕ)
    {i j : Fin (L + 2)} (hij : i < j) {r t : Fin n}
    (hr : r ∈ playerPositions P n i) (ht : t ∈ playerPositions P n j) :
    t < r := by
  rw [mem_playerPositions_iff] at hr ht
  have hi_ne : i.val ≠ L + 1 := by rw [Fin.lt_def] at hij; omega
  simp only [hi_ne, ↓reduceIte] at hr
  have htj : t.val < blockStart P n j + P.tokenCount j := by
    split_ifs at ht with hj
    · exact ht
    · exact ht.2
  have hle := blockStart_add_tokenCount_le_of_lt P n hij
  rw [Fin.lt_def]
  omega

theorem playerPositions_disjoint {L : ℕ} (P : SeqCompParams L) (n : ℕ)
    {i j : Fin (L + 2)} (hne : i ≠ j) :
    Disjoint (playerPositions P n i) (playerPositions P n j) := by
  rw [Finset.disjoint_left]
  intro t hti htj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact lt_irrefl t (playerPositions_lt_of_lt P n hij hti htj)
  · exact lt_irrefl t (playerPositions_lt_of_lt P n hji htj hti)

theorem exists_mem_playerPositions {L : ℕ} (P : SeqCompParams L) {n : ℕ}
    (hn : P.promptLen ≤ n) (t : Fin n) :
    ∃ i : Fin (L + 2), t ∈ playerPositions P n i := by
  have hlast : blockStart P n ⟨0, by omega⟩ + P.tokenCount ⟨0, by omega⟩ = n :=
    blockStart_zero_add_tokenCount P hn
  let S : Finset (Fin (L + 2)) :=
    Finset.univ.filter fun i ↦ t.val < blockStart P n i + P.tokenCount i
  have hS : S.Nonempty := ⟨⟨0, by omega⟩, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hlast]; exact t.isLt⟩
  let i := S.max' hS
  have hi_mem : i ∈ S := Finset.max'_mem S hS
  have hi_lt : t.val < blockStart P n i + P.tokenCount i := (Finset.mem_filter.mp hi_mem).2
  refine ⟨i, ?_⟩
  rw [mem_playerPositions_iff]
  by_cases hi_top : i.val = L + 1
  · simp only [hi_top, ↓reduceIte]; exact hi_lt
  · simp only [hi_top, ↓reduceIte]
    refine ⟨?_, hi_lt⟩
    have hsucc_not : (⟨i.val + 1, by omega⟩ : Fin (L + 2)) ∉ S := by
      intro hmem
      have hle := Finset.le_max' S _ hmem
      rw [Fin.le_def] at hle
      change i.val + 1 ≤ i.val at hle
      omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hsucc_not
    rw [blockStart_eq_add_succ P n i (by omega)]
    exact hsucc_not

theorem last_mem_playerPositions_zero {L : ℕ} (P : SeqCompParams L) {n : ℕ}
    (hn : P.promptLen ≤ n) (hn0 : 0 < n) :
    (⟨n - 1, by omega⟩ : Fin n) ∈ playerPositions P n ⟨0, by omega⟩ := by
  rw [mem_playerPositions_iff]
  have h0ne : (0 : ℕ) ≠ L + 1 := by omega
  simp only [h0ne, ↓reduceIte]
  have h1 := blockStart_zero_add_tokenCount P hn
  have htc : P.tokenCount ⟨0, by omega⟩ = 1 := rfl
  omega

/-- Causal mask decomposition: for `r ∈ E_i`, the causal mask `{t | t ≤ r}` is the disjoint
union of `E_j` over all `j > i` together with `{t ∈ E_i | t ≤ r}` (§3.1, Proof of Claim 3.2). -/
theorem attnMask_true_eq_disjUnion {L : ℕ} (P : SeqCompParams L) {n : ℕ}
    (hn : P.promptLen ≤ n) {i : Fin (L + 2)} {r : Fin n} (hr : r ∈ playerPositions P n i) :
    attnMask true r =
      (Finset.univ.filter (fun j : Fin (L + 2) ↦ i < j)).biUnion (playerPositions P n) ∪
        (playerPositions P n i).filter (fun t ↦ t ≤ r) := by
  rw [attnMask_true_eq]
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · intro htr
    obtain ⟨j, htj⟩ := exists_mem_playerPositions P hn t
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl ⟨j, hij, htj⟩
    · exact Or.inr ⟨htj, htr⟩
    · exfalso
      have hrt := playerPositions_lt_of_lt P n hji htj hr
      exact not_lt_of_ge htr hrt
  · rintro (⟨j, hij, htj⟩ | ⟨_, htr⟩)
    · exact le_of_lt (playerPositions_lt_of_lt P n hij hr htj)
    · exact htr

theorem attnMask_true_disjoint_parts {L : ℕ} (P : SeqCompParams L) (n : ℕ) (i : Fin (L + 2))
    (r : Fin n) :
    Disjoint
      ((Finset.univ.filter (fun j : Fin (L + 2) ↦ i < j)).biUnion (playerPositions P n))
      ((playerPositions P n i).filter (fun t ↦ t ≤ r)) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
  obtain ⟨j, hij, htj⟩ := ht1
  have hdisj := playerPositions_disjoint P n (ne_of_lt hij)
  exact Finset.disjoint_left.mp hdisj ht2.1 htj

/-- On `t ∈ E_i`, `E.buildPrompt x t` depends only on player `i`'s input `x i`. -/
theorem buildPrompt_eq_of_mem_playerPositions {L : ℕ} {P : SeqCompParams L} {n H d : ℕ}
    (E : SeqCompEncoding P n H d) (x : P.FullInput) {i : Fin (L + 2)} {t : Fin n}
    (ht : t ∈ playerPositions P n i) :
    E.buildPrompt x t =
      if hpad : t.val < n - P.promptLen then
        E.pad ⟨t.val, hpad⟩
      else if hi : t.val - blockStart P n i < P.tokenCount i then
        E.emb i (x i) ⟨t.val - blockStart P n i, hi⟩
      else
        0 := by
  rw [buildPrompt_apply]
  by_cases hpad : t.val < n - P.promptLen
  · simp [hpad]
  · simp only [hpad, ↓reduceDIte]
    have hmem_i : blockStart P n i ≤ t.val ∧ t.val < blockStart P n i + P.tokenCount i := by
      rw [mem_playerPositions_iff] at ht
      split_ifs at ht with hi_top
      · have hstart : blockStart P n i = n - P.promptLen := by
          have : i = ⟨L + 1, by omega⟩ := Fin.ext hi_top
          rw [this, blockStart_last]
        omega
      · exact ht
    have huniq : Finset.univ.filter (fun k : Fin (L + 2) ↦
        blockStart P n k ≤ t.val ∧ t.val < blockStart P n k + P.tokenCount k) = {i} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hk
        by_contra hne
        rcases lt_or_gt_of_ne hne with hki | hik
        · have := blockStart_add_tokenCount_le_of_lt P n hki; omega
        · have := blockStart_add_tokenCount_le_of_lt P n hik; omega
      · rintro rfl; exact hmem_i
    rw [huniq]
    simp only [Finset.toList_singleton]

/-! ## Bit Packing of Block Partial Sums (`(d + 1) * H * p ≤ 2 * H * d * p`) -/

/-- Canonical bijection `ZMod (2 ^ p) ≃ (Fin p → Bool)`. -/
private noncomputable def zmodBitEquiv (p : ℕ) : ZMod (2 ^ p) ≃ (Fin p → Bool) :=
  Fintype.equivOfCardEq (by simp [ZMod.card])

/-- Injection from `(pos, head, slot ∈ Fin (d + 1), bit)` into `Fin (2 * (H * d * p) * m)`
when `1 ≤ d`. -/
private def msgSlotEmbed (H d p m : ℕ) (hd : 1 ≤ d) :
    Fin m × Fin H × Fin (d + 1) × Fin p ↪ Fin (2 * (H * d * p) * m) :=
  let e1 : Fin m × Fin H × Fin (d + 1) × Fin p ≃ Fin (m * (H * ((d + 1) * p))) :=
    (Equiv.prodCongrRight fun _ ↦
      Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans
      ((Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans finProdFinEquiv)
  have hle : m * (H * ((d + 1) * p)) ≤ 2 * (H * d * p) * m := by
    have hd2 : d + 1 ≤ 2 * d := by omega
    calc m * (H * ((d + 1) * p))
        = (H * (d + 1) * p) * m := by ring
      _ ≤ (H * (2 * d) * p) * m := by
          refine Nat.mul_le_mul_right m (Nat.mul_le_mul_right p (Nat.mul_le_mul_left H hd2))
      _ = 2 * (H * d * p) * m := by ring
  e1.toEmbedding.trans (Fin.castLEEmb hle)

/-- Pack block partial sums `(num, den)` for all `k : Fin m` and `h : Fin H` into a bitstring
of length `2 * (H * d * p) * m` (for `1 ≤ d`). -/
private noncomputable def packPartialSums (H d p m : ℕ) (hd : 1 ≤ d)
    (num : Fin m → Fin H → Fin d → ZMod (2 ^ p))
    (den : Fin m → Fin H → ZMod (2 ^ p)) :
    Fin (2 * (H * d * p) * m) → Bool :=
  fun idx ↦
    let emb := msgSlotEmbed H d p m hd
    have : DecidablePred (fun idx ↦ ∃ q, emb q = idx) := Classical.decPred _
    if h : ∃ q, emb q = idx then
      let q := Classical.choose h
      let k := q.1
      let hh := q.2.1
      let slot := q.2.2.1
      let bit := q.2.2.2
      if hs : slot.val < d then
        zmodBitEquiv p (num k hh ⟨slot.val, hs⟩) bit
      else
        zmodBitEquiv p (den k hh) bit
    else
      false

/-- Unpack the numerator partial sums from a packed message. -/
private noncomputable def unpackNum (H d p m : ℕ) (hd : 1 ≤ d)
    (bits : Fin (2 * (H * d * p) * m) → Bool)
    (k : Fin m) (h : Fin H) (c : Fin d) : ZMod (2 ^ p) :=
  (zmodBitEquiv p).symm fun bit ↦
    bits (msgSlotEmbed H d p m hd (k, h, ⟨c.val, by omega⟩, bit))

/-- Unpack the denominator partial sum from a packed message. -/
private noncomputable def unpackDen (H d p m : ℕ) (hd : 1 ≤ d)
    (bits : Fin (2 * (H * d * p) * m) → Bool)
    (k : Fin m) (h : Fin H) : ZMod (2 ^ p) :=
  (zmodBitEquiv p).symm fun bit ↦
    bits (msgSlotEmbed H d p m hd (k, h, ⟨d, by omega⟩, bit))

private theorem unpackNum_packPartialSums (H d p m : ℕ) (hd : 1 ≤ d)
    (num : Fin m → Fin H → Fin d → ZMod (2 ^ p))
    (den : Fin m → Fin H → ZMod (2 ^ p))
    (k : Fin m) (h : Fin H) (c : Fin d) :
    unpackNum H d p m hd (packPartialSums H d p m hd num den) k h c = num k h c := by
  unfold unpackNum packPartialSums
  dsimp only
  rw [← (zmodBitEquiv p).symm_apply_apply (num k h c)]
  congr 1
  funext bit
  have hex : ∃ q, msgSlotEmbed H d p m hd q =
      msgSlotEmbed H d p m hd (k, h, ⟨c.val, by omega⟩, bit) := ⟨_, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hq : Classical.choose hex = (k, h, ⟨c.val, by omega⟩, bit) :=
    (msgSlotEmbed H d p m hd).injective (Classical.choose_spec hex)
  rw [hq]
  simp [c.isLt]

private theorem unpackDen_packPartialSums (H d p m : ℕ) (hd : 1 ≤ d)
    (num : Fin m → Fin H → Fin d → ZMod (2 ^ p))
    (den : Fin m → Fin H → ZMod (2 ^ p))
    (k : Fin m) (h : Fin H) :
    unpackDen H d p m hd (packPartialSums H d p m hd num den) k h = den k h := by
  unfold unpackDen packPartialSums
  dsimp only
  rw [← (zmodBitEquiv p).symm_apply_apply (den k h)]
  congr 1
  funext bit
  have hex : ∃ q, msgSlotEmbed H d p m hd q =
      msgSlotEmbed H d p m hd (k, h, ⟨d, by omega⟩, bit) := ⟨_, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hq : Classical.choose hex = (k, h, ⟨d, by omega⟩, bit) :=
    (msgSlotEmbed H d p m hd).injective (Classical.choose_spec hex)
  rw [hq]
  simp

/-! ## Construction of the Simulating Protocol & Claim 3.2 / Lemma 3.1 -/

/-- Reconstruct player `i`'s local Transformer embeddings `{x_t^{(ℓ)}}_{t ∈ E_i}` solely from
player `i`'s communication state `X_i^{(ℓ)}` (Claim 3.2, `claim:reduction-hypothesis`). -/
noncomputable def recoverBlockEmbed {L n H d p f : ℕ} (P : SeqCompParams L)
    (T : NonUniformTransformer n L H d p f) (E : SeqCompEncoding P n H d)
    (hd : 1 ≤ d) :
    (ℓ : ℕ) → ℓ ≤ L → (i : Fin (L + 2)) →
      ARState (H * d * p) P.tokenCount P.PlayerInput i ℓ →
      (t : Fin n) → Fin (H * d) → ℝ
  | 0, _, i, st, t =>
    if hpad : t.val < n - P.promptLen then
      E.pad ⟨t.val, hpad⟩
    else if hi : t.val - blockStart P n i < P.tokenCount i then
      E.emb i st ⟨t.val - blockStart P n i, hi⟩
    else
      0
  | ℓ + 1, hℓ, i, (prevSt, msgs), r =>
    let xPrev : Fin n → Fin (H * d) → ℝ := recoverBlockEmbed P T E hd ℓ (by omega) i prevSt
    let layer := T.layers ⟨ℓ, hℓ⟩
    let y_r : Fin (H * d) → ℝ := fun idx ↦
      let hc := finProdFinEquiv.symm idx
      let h := hc.1
      let c := hc.2
      let head := layer.heads h
      let localDen : ZMod (2 ^ p) :=
        ∑ t ∈ (playerPositions P n i).filter (fun t ↦ t ≤ r), attnWeight p f head xPrev r t
      let localNum : ZMod (2 ^ p) :=
        ∑ t ∈ (playerPositions P n i).filter (fun t ↦ t ≤ r),
          attnWeightedVal p f head xPrev r t c
      let remoteDen : ZMod (2 ^ p) :=
        ∑ j : {j : Fin (L + 2) // i < j},
          if hr : r.val - blockStart P n i < P.tokenCount i then
            unpackDen H d p (P.tokenCount i) hd (msgs j) ⟨r.val - blockStart P n i, hr⟩ h
          else 0
      let remoteNum : ZMod (2 ^ p) :=
        ∑ j : {j : Fin (L + 2) // i < j},
          if hr : r.val - blockStart P n i < P.tokenCount i then
            unpackNum H d p (P.tokenCount i) hd (msgs j) ⟨r.val - blockStart P n i, hr⟩ h c
          else 0
      fromFixed p f (remoteNum + localNum) / fromFixed p f (remoteDen + localDen)
    layer.mlp r (xPrev r) y_r

/-- The autoregressive communication protocol simulating an `L`-layer decoder-only Transformer
`T` on `L-FuncComp` (Lemma 3.1, `lem:reduction`), for `1 ≤ d`. -/
noncomputable def transformerProtocol {L n H d p f : ℕ} (P : SeqCompParams L)
    (hn : P.promptLen ≤ n) (T : NonUniformTransformer n L H d p f)
    (E : SeqCompEncoding P n H d) (hd : 1 ≤ d) :
    AutoregressiveProtocol (L + 2) L (H * d * p) P.tokenCount P.PlayerInput
      (Fin (P.N (L - 1))) where
  msg ℓ i j hij stI stJ :=
    let xI := recoverBlockEmbed P T E hd ℓ.val (Nat.le_of_lt ℓ.isLt) i stI
    let xJ := recoverBlockEmbed P T E hd ℓ.val (Nat.le_of_lt ℓ.isLt) j stJ
    let layer := T.layers ℓ
    let num : Fin (P.tokenCount i) → Fin H → Fin d → ZMod (2 ^ p) := fun k h c ↦
      let head := layer.heads h
      have hpos : blockStart P n i + k.val < n := by
        have := blockStart_add_tokenCount_le_n P hn i
        omega
      let r : Fin n := ⟨blockStart P n i + k.val, hpos⟩
      ∑ t ∈ playerPositions P n j,
        toFixed p f
          (Real.exp (∑ c' : Fin d,
            (head.Q r).mulVec (xI r) c' * (head.K t).mulVec (xJ t) c') *
            (head.V t).mulVec (xJ t) c)
    let den : Fin (P.tokenCount i) → Fin H → ZMod (2 ^ p) := fun k h ↦
      let head := layer.heads h
      have hpos : blockStart P n i + k.val < n := by
        have := blockStart_add_tokenCount_le_n P hn i
        omega
      let r : Fin n := ⟨blockStart P n i + k.val, hpos⟩
      ∑ t ∈ playerPositions P n j,
        toFixed p f
          (Real.exp (∑ c' : Fin d,
            (head.Q r).mulVec (xI r) c' * (head.K t).mulVec (xJ t) c'))
    packPartialSums H d p (P.tokenCount i) hd num den
  output st0 :=
    have hn0 : 0 < n := by
      have hplen := P.promptLen_eq
      omega
    E.readout (recoverBlockEmbed P T E hd L le_rfl 0 st0 ⟨n - 1, by omega⟩)

private theorem recoverBlockEmbed_zero {L n H d p f : ℕ} (P : SeqCompParams L)
    (T : NonUniformTransformer n L H d p f) (E : SeqCompEncoding P n H d)
    (hd : 1 ≤ d) (i : Fin (L + 2)) (st : P.PlayerInput i) (t : Fin n) :
    recoverBlockEmbed P T E hd 0 (Nat.zero_le L) i st t =
      if hpad : t.val < n - P.promptLen then E.pad ⟨t.val, hpad⟩
      else if hi : t.val - blockStart P n i < P.tokenCount i then
        E.emb i st ⟨t.val - blockStart P n i, hi⟩
      else 0 := rfl

private theorem recoverBlockEmbed_succ {L n H d p f : ℕ} (P : SeqCompParams L)
    (T : NonUniformTransformer n L H d p f) (E : SeqCompEncoding P n H d)
    (hd : 1 ≤ d) (s : ℕ) (hℓ : s + 1 ≤ L) (i : Fin (L + 2))
    (prevSt : ARState (H * d * p) P.tokenCount P.PlayerInput i s)
    (msgs : (j : {j : Fin (L + 2) // i < j}) → Fin (2 * (H * d * p) * P.tokenCount i) → Bool)
    (r : Fin n) :
    recoverBlockEmbed P T E hd (s + 1) hℓ i (prevSt, msgs) r =
      (T.layers ⟨s, hℓ⟩).mlp r (recoverBlockEmbed P T E hd s (by omega) i prevSt r)
        (fun idx ↦
          let hc := finProdFinEquiv.symm idx
          let head := (T.layers ⟨s, hℓ⟩).heads hc.1
          let xPrev := recoverBlockEmbed P T E hd s (by omega) i prevSt
          let localDen : ZMod (2 ^ p) :=
            ∑ t ∈ (playerPositions P n i).filter (fun t ↦ t ≤ r), attnWeight p f head xPrev r t
          let localNum : ZMod (2 ^ p) :=
            ∑ t ∈ (playerPositions P n i).filter (fun t ↦ t ≤ r),
              attnWeightedVal p f head xPrev r t hc.2
          let remoteDen : ZMod (2 ^ p) :=
            ∑ j : {j : Fin (L + 2) // i < j},
              if hr : r.val - blockStart P n i < P.tokenCount i then
                unpackDen H d p (P.tokenCount i) hd (msgs j) ⟨r.val - blockStart P n i, hr⟩ hc.1
              else 0
          let remoteNum : ZMod (2 ^ p) :=
            ∑ j : {j : Fin (L + 2) // i < j},
              if hr : r.val - blockStart P n i < P.tokenCount i then
                unpackNum H d p (P.tokenCount i) hd (msgs j)
                  ⟨r.val - blockStart P n i, hr⟩ hc.1 hc.2
              else 0
          fromFixed p f (remoteNum + localNum) / fromFixed p f (remoteDen + localDen)) := rfl

private theorem transformerProtocol_msg {L n H d p f : ℕ} (P : SeqCompParams L)
    (hn : P.promptLen ≤ n) (T : NonUniformTransformer n L H d p f)
    (E : SeqCompEncoding P n H d) (hd : 1 ≤ d) (ℓ : Fin L) (i j : Fin (L + 2)) (hij : i < j)
    (stI : ARState (H * d * p) P.tokenCount P.PlayerInput i ℓ.val)
    (stJ : ARState (H * d * p) P.tokenCount P.PlayerInput j ℓ.val) :
    (transformerProtocol P hn T E hd).msg ℓ i j hij stI stJ =
      packPartialSums H d p (P.tokenCount i) hd
        (fun k h c ↦
          let head := (T.layers ℓ).heads h
          let r : Fin n := ⟨blockStart P n i + k.val,
            by have := blockStart_add_tokenCount_le_n P hn i; omega⟩
          ∑ t ∈ playerPositions P n j,
            toFixed p f
              (Real.exp (∑ c' : Fin d,
                (head.Q r).mulVec
                  (recoverBlockEmbed P T E hd ℓ.val (Nat.le_of_lt ℓ.isLt) i stI r) c' *
                (head.K t).mulVec
                  (recoverBlockEmbed P T E hd ℓ.val (Nat.le_of_lt ℓ.isLt) j stJ t) c') *
                (head.V t).mulVec
                  (recoverBlockEmbed P T E hd ℓ.val (Nat.le_of_lt ℓ.isLt) j stJ t) c))
        (fun k h ↦
          let head := (T.layers ℓ).heads h
          let r : Fin n := ⟨blockStart P n i + k.val,
            by have := blockStart_add_tokenCount_le_n P hn i; omega⟩
          ∑ t ∈ playerPositions P n j,
            toFixed p f
              (Real.exp (∑ c' : Fin d,
                (head.Q r).mulVec
                  (recoverBlockEmbed P T E hd ℓ.val (Nat.le_of_lt ℓ.isLt) i stI r) c' *
                (head.K t).mulVec
                  (recoverBlockEmbed P T E hd ℓ.val (Nat.le_of_lt ℓ.isLt) j stJ t) c'))) :=
  rfl

/-- **Claim 3.2** (`claim:reduction-hypothesis`): for every `ℓ ∈ [0 : L]` and player
`i ∈ [-1 : L]`, the reconstructed embedding `recoverBlockEmbed` from player `i`'s state
`X_i^{(ℓ)}` agrees with the exact `ℓ`-th layer Transformer embedding `x_t^{(ℓ)}` on every
position `t ∈ E_i`. -/
theorem claim_reduction_hypothesis {L n H d p f : ℕ} (P : SeqCompParams L)
    (hn : P.promptLen ≤ n) (T : NonUniformTransformer n L H d p f)
    (E : SeqCompEncoding P n H d) (hd : 1 ≤ d) (x : P.FullInput)
    (ℓ : ℕ) (hℓ : ℓ ≤ L) (i : Fin (L + 2)) (r : Fin n) (hr : r ∈ playerPositions P n i) :
    recoverBlockEmbed P T E hd ℓ hℓ i
        ((transformerProtocol P hn T E hd).state x ℓ hℓ i) r =
      evalLayers true T (E.buildPrompt x) ℓ hℓ r := by
  induction ℓ generalizing i r with
  | zero =>
    rw [AutoregressiveProtocol.state_zero, evalLayers_zero, recoverBlockEmbed_zero]
    exact (buildPrompt_eq_of_mem_playerPositions E x hr).symm
  | succ s ih =>
    rw [AutoregressiveProtocol.state_succ, evalLayers_succ, evalLayer_apply, recoverBlockEmbed_succ]
    have hprev_r : recoverBlockEmbed P T E hd s (by omega) i
        ((transformerProtocol P hn T E hd).state x s (by omega) i) r =
        evalLayers true T (E.buildPrompt x) s (by omega) r := ih (by omega) i r hr
    rw [hprev_r]
    congr 1
    funext idx
    rw [evalAttn_apply, evalHead_apply]
    dsimp only
    set hc := finProdFinEquiv.symm idx
    set h := hc.1
    set c := hc.2
    set head := (T.layers ⟨s, hℓ⟩).heads h
    set xS := evalLayers true T (E.buildPrompt x) s (by omega)
    set xI := recoverBlockEmbed P T E hd s (by omega) i
      ((transformerProtocol P hn T E hd).state x s (by omega) i)
    -- Show local sums match
    have hlocDen : ∑ t ∈ (playerPositions P n i).filter (fun t ↦ t ≤ r),
        attnWeight p f head xI r t =
        ∑ t ∈ (playerPositions P n i).filter (fun t ↦ t ≤ r),
          attnWeight p f head xS r t := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hti : t ∈ playerPositions P n i := (Finset.mem_filter.mp ht).1
      have hprev_t : xI t = xS t := ih (by omega) i t hti
      rw [attnWeight_eq, attnWeight_eq, attnScore_eq, attnScore_eq, hprev_r, hprev_t]
    have hlocNum : ∑ t ∈ (playerPositions P n i).filter (fun t ↦ t ≤ r),
        attnWeightedVal p f head xI r t c =
        ∑ t ∈ (playerPositions P n i).filter (fun t ↦ t ≤ r),
          attnWeightedVal p f head xS r t c := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hti : t ∈ playerPositions P n i := (Finset.mem_filter.mp ht).1
      have hprev_t : xI t = xS t := ih (by omega) i t hti
      rw [attnWeightedVal_eq, attnWeightedVal_eq, attnScore_eq, attnScore_eq, hprev_r, hprev_t]
    -- Show remote sums match the biUnion over `j > i`
    have hremDen : (∑ j : {j : Fin (L + 2) // i < j},
        if hr' : r.val - blockStart P n i < P.tokenCount i then
          unpackDen H d p (P.tokenCount i) hd
            ((transformerProtocol P hn T E hd).transcript x ⟨s, hℓ⟩ i j.1 j.2)
            ⟨r.val - blockStart P n i, hr'⟩ h
        else 0) =
        ∑ t ∈ (Finset.univ.filter (fun j : Fin (L + 2) ↦ i < j)).biUnion (playerPositions P n),
          attnWeight p f head xS r t := by
      rw [Finset.sum_biUnion (fun a _ b _ hab ↦ playerPositions_disjoint P n hab)]
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun j : Fin (L + 2) ↦ i < j))]
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h' ↦ Subtype.ext (Subtype.mk.inj h'))
        (fun j _ ↦ ⟨⟨j.1, (Finset.mem_filter.mp j.2).2⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ ↦ ?_)
      have hi_ne : i.val ≠ L + 1 := by have := j.2; rw [Fin.lt_def] at this; omega
      have hr_bounds : blockStart P n i ≤ r.val ∧ r.val < blockStart P n i + P.tokenCount i := by
        rw [mem_playerPositions_iff] at hr
        simpa [hi_ne] using hr
      have hr' : r.val - blockStart P n i < P.tokenCount i := by omega
      simp only [hr', ↓reduceDIte]
      rw [AutoregressiveProtocol.transcript_eq, transformerProtocol_msg, unpackDen_packPartialSums]
      have hr_eq : (⟨blockStart P n i + (r.val - blockStart P n i), by
          have := blockStart_add_tokenCount_le_n P hn i; omega⟩ : Fin n) = r := by
        ext; dsimp only; omega
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hr_eq, attnWeight_eq, attnScore_eq]
      dsimp only [head, xS]
      rw [ih (by omega) i r hr, ih (by omega) j.1 t ht]
    have hremNum : (∑ j : {j : Fin (L + 2) // i < j},
        if hr' : r.val - blockStart P n i < P.tokenCount i then
          unpackNum H d p (P.tokenCount i) hd
            ((transformerProtocol P hn T E hd).transcript x ⟨s, hℓ⟩ i j.1 j.2)
            ⟨r.val - blockStart P n i, hr'⟩ h c
        else 0) =
        ∑ t ∈ (Finset.univ.filter (fun j : Fin (L + 2) ↦ i < j)).biUnion (playerPositions P n),
          attnWeightedVal p f head xS r t c := by
      rw [Finset.sum_biUnion (fun a _ b _ hab ↦ playerPositions_disjoint P n hab)]
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun j : Fin (L + 2) ↦ i < j))]
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h' ↦ Subtype.ext (Subtype.mk.inj h'))
        (fun j _ ↦ ⟨⟨j.1, (Finset.mem_filter.mp j.2).2⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ ↦ ?_)
      have hi_ne : i.val ≠ L + 1 := by have := j.2; rw [Fin.lt_def] at this; omega
      have hr_bounds : blockStart P n i ≤ r.val ∧ r.val < blockStart P n i + P.tokenCount i := by
        rw [mem_playerPositions_iff] at hr
        simpa [hi_ne] using hr
      have hr' : r.val - blockStart P n i < P.tokenCount i := by omega
      simp only [hr', ↓reduceDIte]
      rw [AutoregressiveProtocol.transcript_eq, transformerProtocol_msg, unpackNum_packPartialSums]
      have hr_eq : (⟨blockStart P n i + (r.val - blockStart P n i), by
          have := blockStart_add_tokenCount_le_n P hn i; omega⟩ : Fin n) = r := by
        ext; dsimp only; omega
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hr_eq, attnWeightedVal_eq, attnScore_eq]
      dsimp only [head, xS]
      rw [ih (by omega) i r hr, ih (by omega) j.1 t ht]
    rw [hlocDen, hlocNum, hremDen, hremNum, attnMask_true_eq_disjUnion P hn hr,
      Finset.sum_union (attnMask_true_disjoint_parts P n i r),
      Finset.sum_union (attnMask_true_disjoint_parts P n i r)]

/-- **Lemma 3.1** (`lem:reduction`): If an `L`-layer `p`-bit (even position-dependent)
decoder-only Transformer with `H` heads and head dimension `d` solves `L-FuncComp` with
parameters `P` on prompt length `n ≥ P.promptLen`, then there exists a deterministic `L`-epoch,
`B = H * d * p` message-bits-per-token autoregressive communication protocol solving
`L-FuncComp`. -/
theorem lem_reduction {L n H d p f : ℕ} (P : SeqCompParams L) (hn : P.promptLen ≤ n)
    (T : NonUniformTransformer n L H d p f) (E : SeqCompEncoding P n H d)
    (hn0 : 0 < n) (hsolves : NonUniformDecoderSolves P T E hn0) :
    ∃ proto : AutoregressiveProtocol (L + 2) L (H * d * p) P.tokenCount P.PlayerInput
        (Fin (P.N (L - 1))), proto.Solves P.seqComp := by
  rw [nonUniformDecoderSolves_iff] at hsolves
  by_cases hd : 1 ≤ d
  · refine ⟨transformerProtocol P hn T E hd,
      (AutoregressiveProtocol.solves_iff _ _).mpr fun x ↦ ?_⟩
    rw [AutoregressiveProtocol.eval_eq]
    have hout : (transformerProtocol P hn T E hd).output =
        fun st0 ↦ E.readout (recoverBlockEmbed P T E hd L le_rfl 0 st0 ⟨n - 1, by omega⟩) := rfl
    rw [hout]
    dsimp only
    have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ playerPositions P n 0 :=
      last_mem_playerPositions_zero P hn hn0
    rw [claim_reduction_hypothesis P hn T E hd x L le_rfl 0 ⟨n - 1, by omega⟩ hlast,
      ← evalDecoder_eq]
    exact hsolves x
  · -- Degenerate case `d = 0`: `Fin (H * 0) → ℝ` is a subsingleton, so `T.evalDecoder` is
    -- constant and player `0` outputs that constant directly with `0` message bits.
    have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨{
      msg := fun _ _ _ _ _ _ _ ↦ false
      output := fun _ ↦ E.readout 0
    }, (AutoregressiveProtocol.solves_iff _ _).mpr fun x ↦ ?_⟩
    rw [AutoregressiveProtocol.eval_eq]
    dsimp only
    have hzero : T.evalDecoder (E.buildPrompt x) ⟨n - 1, by omega⟩ = 0 := by
      funext idx; exact Fin.elim0 (by simpa using idx)
    have hs := hsolves x
    rw [hzero] at hs
    exact hs

end Papers.arxiv_2412_02975
end
