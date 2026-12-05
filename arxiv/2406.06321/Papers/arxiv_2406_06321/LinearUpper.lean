module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Baruch Schieber, "Optimal
   Preprocessing for Answering On-Line Product Queries", arXiv:2406.06321,
   https://arxiv.org/abs/2406.06321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06321.LinearBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `k`-Step and Linear `O(α(n))` Linear Product Schemes (`main.tex`, Section 2.1)

This module formalizes the block-decomposition combinator, the general `k`-step Linear Product
preprocessing scheme (`main.tex`, lines 539–575), and the optimal linear-preprocessing
`O(α(n))`-step scheme (`main.tex`, lines 618–653) of Alon and Schieber (`arXiv:2406.06321`),
with zero divisibility assumptions.

## Main definitions & results

* `Papers.arxiv_2406_06321.linearSchemeK`: general `k`-step scheme (`k ≥ 2`) with
  `prog.size ≤ 8 * k * n * λ(k, n) + 8 * n` for every `n : ℕ` (`main.tex`, lines 539–575).
* `Papers.arxiv_2406_06321.linearSchemeLinearAlpha`: optimal linear-preprocessing scheme with
  `prog.size ≤ 21 * n` and `≤ 4 * α(n) + 4` steps (`main.tex`, lines 618–653).
-/

public section

namespace Papers.arxiv_2406_06321

/-! ### Block-Decomposition Combinator (Powers Both `k`-Step and Linear `O(α(n))` Schemes) -/

/-- General block-decomposition combinator (`main.tex`, lines 542–570, 620–643):
splits `Fin n` into `q = n / ℓ` full blocks of length `ℓ` plus one remainder tail block of
length `r = n % ℓ < ℓ` (with zero divisibility assumption), combining intra-block schemes,
per-block prefix/suffix tables (`3 * n` total), and a top-level inter-block scheme on `Fin q`. -/
private def blockDecompCombine {n ℓ k_intra k_top : ℕ} (hℓ : 1 ≤ ℓ)
    (intraBlock : Fin (n / ℓ) → LinearQueryScheme ℓ k_intra)
    (intraTail : LinearQueryScheme (n % ℓ) k_intra)
    (top : LinearQueryScheme (n / ℓ) k_top) :
    { S : LinearQueryScheme n (max k_intra (k_top + 2)) //
      S.prog.size ≤
        (∑ b : Fin (n / ℓ), (intraBlock b).prog.size) + intraTail.prog.size +
          3 * n + top.prog.size } := by
  let q : ℕ := n / ℓ
  let r : ℕ := n % ℓ
  have hqr : q * ℓ + r = n := by
    have := Nat.div_add_mod n ℓ
    rw [mul_comm] at this
    exact this
  let embBlock (b : Fin q) : Fin ℓ → Fin n := fun t ↦
    ⟨b.1 * ℓ + t.1, by
      have h1 : (b.1 + 1) * ℓ ≤ q * ℓ := Nat.mul_le_mul_right ℓ b.2
      rw [add_mul, one_mul] at h1
      omega⟩
  let embTail : Fin r → Fin n := fun t ↦ ⟨q * ℓ + t.1, by omega⟩
  let MIntra := buildMultiProg q (fun b : Fin q ↦ (intraBlock b).prog.mapInput (embBlock b))
  let MPS := buildMultiProg q (fun b : Fin q ↦ (prefixSuffixProg ℓ).mapInput (embBlock b))
  let PTailIntra := intraTail.prog.mapInput embTail
  let PTailPS := (prefixSuffixProg r).mapInput embTail
  let P1 := MIntra.prog.append PTailIntra
  let P2 := MPS.prog.append PTailPS
  let base := P1.append P2
  let blockProdIdx (b : Fin q) : Fin base.size :=
    PrepProgram.appendRight (P := P1) (Q := P2)
      (PrepProgram.appendLeft (P := MPS.prog) (Q := PTailPS)
        (MPS.idx b (⟨(prefixIdx ⟨ℓ - 1, by omega⟩).1, (prefixIdx ⟨ℓ - 1, by omega⟩).2⟩)))
  let comp := base.compose top.prog blockProdIdx
  let P := comp.prog
  let liftBase (t : Fin base.size) : Fin P.size :=
    ⟨t.1, lt_of_lt_of_le t.2 comp.size_ge⟩
  let liftIntra (b : Fin q) (t : Fin (intraBlock b).prog.size) : Fin P.size :=
    liftBase (PrepProgram.appendLeft (P := P1) (Q := P2)
      (PrepProgram.appendLeft (P := MIntra.prog) (Q := PTailIntra)
        (MIntra.idx b ⟨t.1, t.2⟩)))
  let liftTailIntra (t : Fin intraTail.prog.size) : Fin P.size :=
    liftBase (PrepProgram.appendLeft (P := P1) (Q := P2)
      (PrepProgram.appendRight (P := MIntra.prog) (Q := PTailIntra)
        (⟨t.1, t.2⟩ : Fin PTailIntra.size)))
  let liftPref (b : Fin q) (j : Fin ℓ) : Fin P.size :=
    liftBase (PrepProgram.appendRight (P := P1) (Q := P2)
      (PrepProgram.appendLeft (P := MPS.prog) (Q := PTailPS)
        (MPS.idx b ⟨(prefixIdx j).1, (prefixIdx j).2⟩)))
  let liftSuf (b : Fin q) (i : Fin ℓ) : Fin P.size :=
    liftBase (PrepProgram.appendRight (P := P1) (Q := P2)
      (PrepProgram.appendLeft (P := MPS.prog) (Q := PTailPS)
        (MPS.idx b ⟨(suffixIdx i).1, (suffixIdx i).2⟩)))
  let liftTailPref (j : Fin r) : Fin P.size :=
    liftBase (PrepProgram.appendRight (P := P1) (Q := P2)
      (PrepProgram.appendRight (P := MPS.prog) (Q := PTailPS)
        (⟨(prefixIdx j).1, (prefixIdx j).2⟩ : Fin PTailPS.size)))
  let liftTop (t : Fin top.prog.size) : Fin P.size := comp.mapIdx t
  have heval_base : ∀ t : Fin base.size,
      P.eval FreeSemigroup.of (liftBase t) = base.eval FreeSemigroup.of t :=
    fun t ↦ base.eval_compose_base top.prog blockProdIdx FreeSemigroup.of t
  have heval_blockProd : ∀ b : Fin q,
      base.eval FreeSemigroup.of (blockProdIdx b) =
        rangeProd FreeSemigroup.of (embBlock b ⟨0, by omega⟩) (embBlock b ⟨ℓ - 1, by omega⟩)
          (by change b.1 * ℓ + 0 ≤ b.1 * ℓ + (ℓ - 1); omega) := by
    intro b
    dsimp only [base, blockProdIdx]
    rw [PrepProgram.eval_appendRight P1 P2]
    dsimp only [P2]
    rw [PrepProgram.eval_appendLeft MPS.prog PTailPS,
      MPS.eval_idx b ⟨(prefixIdx ⟨ℓ - 1, by omega⟩).1, (prefixIdx ⟨ℓ - 1, by omega⟩).2⟩]
    change ((prefixSuffixProg ℓ).mapInput (embBlock b)).eval FreeSemigroup.of
      (prefixIdx ⟨ℓ - 1, by omega⟩) = _
    rw [eval_mapInput_free (embBlock b) (prefixSuffixProg ℓ) (prefixIdx ⟨ℓ - 1, by omega⟩),
      eval_prefixIdx]
    exact rangeProd_lift_slice (n := n) (offset := b.1 * ℓ) (len := ℓ) (by
      have h1 : (b.1 + 1) * ℓ ≤ q * ℓ := Nat.mul_le_mul_right ℓ b.2
      rw [add_mul, one_mul] at h1; omega) ⟨0, by omega⟩ ⟨ℓ - 1, by omega⟩ (Nat.zero_le _)
  have heval_suf : ∀ (b : Fin q) (i : Fin ℓ),
      P.eval FreeSemigroup.of (liftSuf b i) =
        rangeProd FreeSemigroup.of (embBlock b i) (embBlock b ⟨ℓ - 1, by omega⟩)
          (by change b.1 * ℓ + i.1 ≤ b.1 * ℓ + (ℓ - 1); omega) := by
    intro b i
    dsimp only [liftSuf]
    rw [heval_base]
    dsimp only [base]
    rw [PrepProgram.eval_appendRight P1 P2]
    dsimp only [P2]
    rw [PrepProgram.eval_appendLeft MPS.prog PTailPS,
      MPS.eval_idx b ⟨(suffixIdx i).1, (suffixIdx i).2⟩]
    change ((prefixSuffixProg ℓ).mapInput (embBlock b)).eval FreeSemigroup.of (suffixIdx i) = _
    rw [eval_mapInput_free (embBlock b) (prefixSuffixProg ℓ) (suffixIdx i), eval_suffixIdx]
    exact rangeProd_lift_slice (n := n) (offset := b.1 * ℓ) (len := ℓ) (by
      have h1 : (b.1 + 1) * ℓ ≤ q * ℓ := Nat.mul_le_mul_right ℓ b.2
      rw [add_mul, one_mul] at h1; omega) i ⟨ℓ - 1, by omega⟩ (by change i.1 ≤ ℓ - 1; omega)
  have heval_pref : ∀ (b : Fin q) (j : Fin ℓ),
      P.eval FreeSemigroup.of (liftPref b j) =
        rangeProd FreeSemigroup.of (embBlock b ⟨0, by omega⟩) (embBlock b j)
          (by change b.1 * ℓ + 0 ≤ b.1 * ℓ + j.1; omega) := by
    intro b j
    dsimp only [liftPref]
    rw [heval_base]
    dsimp only [base]
    rw [PrepProgram.eval_appendRight P1 P2]
    dsimp only [P2]
    rw [PrepProgram.eval_appendLeft MPS.prog PTailPS,
      MPS.eval_idx b ⟨(prefixIdx j).1, (prefixIdx j).2⟩]
    change ((prefixSuffixProg ℓ).mapInput (embBlock b)).eval FreeSemigroup.of (prefixIdx j) = _
    rw [eval_mapInput_free (embBlock b) (prefixSuffixProg ℓ) (prefixIdx j), eval_prefixIdx]
    exact rangeProd_lift_slice (n := n) (offset := b.1 * ℓ) (len := ℓ) (by
      have h1 : (b.1 + 1) * ℓ ≤ q * ℓ := Nat.mul_le_mul_right ℓ b.2
      rw [add_mul, one_mul] at h1; omega) ⟨0, by omega⟩ j (Nat.zero_le _)
  have heval_tailPref : ∀ (j : Fin r),
      P.eval FreeSemigroup.of (liftTailPref j) =
        rangeProd FreeSemigroup.of (embTail ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩) (embTail j)
          (by change q * ℓ + 0 ≤ q * ℓ + j.1; omega) := by
    intro j
    dsimp only [liftTailPref]
    rw [heval_base]
    dsimp only [base]
    rw [PrepProgram.eval_appendRight P1 P2]
    dsimp only [P2]
    rw [PrepProgram.eval_appendRight MPS.prog PTailPS]
    change ((prefixSuffixProg r).mapInput embTail).eval FreeSemigroup.of (prefixIdx j) = _
    rw [eval_mapInput_free embTail (prefixSuffixProg r) (prefixIdx j), eval_prefixIdx]
    exact rangeProd_lift_slice (n := n) (offset := q * ℓ) (len := r) (by omega)
      ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ j (Nat.zero_le _)
  have htop_range : ∀ (b₁ b₂ : Fin q) (hb : b₁ ≤ b₂),
      rangeProd (fun b : Fin q ↦ base.eval FreeSemigroup.of (blockProdIdx b)) b₁ b₂ hb =
        rangeProd FreeSemigroup.of (embBlock b₁ ⟨0, by omega⟩) (embBlock b₂ ⟨ℓ - 1, by omega⟩)
          (by
            have hle : b₁.1 * ℓ ≤ b₂.1 * ℓ := Nat.mul_le_mul_right ℓ hb
            change b₁.1 * ℓ + 0 ≤ b₂.1 * ℓ + (ℓ - 1); omega) := by
    intro b₁ b₂ hb
    obtain ⟨d, hd⟩ : ∃ d, b₂.1 = b₁.1 + d := ⟨b₂.1 - b₁.1, by omega⟩
    induction d generalizing b₂ with
    | zero =>
      have heq : b₂ = b₁ := by ext; omega
      subst heq
      rw [rangeProd_self, heval_blockProd]
    | succ d ih =>
      have hprev_lt : b₁.1 + d + 1 < q := by omega
      have hb2_eq : b₂ = ⟨b₁.1 + d + 1, hprev_lt⟩ := by ext; dsimp only; omega
      subst hb2_eq
      let prev : Fin q := ⟨b₁.1 + d, by omega⟩
      have hprev : b₁ ≤ prev := by change b₁.1 ≤ b₁.1 + d; omega
      have hstep := rangeProd_succ_right
        (fun b : Fin q ↦ base.eval FreeSemigroup.of (blockProdIdx b)) hprev hprev_lt
      rw [← hstep, ih prev hprev rfl, heval_blockProd]
      have hmul_prev : (prev.1 + 1) * ℓ = prev.1 * ℓ + ℓ := by ring
      have hsplit := rangeProd_split (n := n) FreeSemigroup.of
        (i := embBlock b₁ ⟨0, by omega⟩)
        (m := embBlock prev ⟨ℓ - 1, by omega⟩)
        (j := embBlock ⟨prev.1 + 1, hprev_lt⟩ ⟨ℓ - 1, by omega⟩)
        (by
          have : b₁.1 * ℓ ≤ prev.1 * ℓ := Nat.mul_le_mul_right ℓ hprev
          change b₁.1 * ℓ + 0 ≤ prev.1 * ℓ + (ℓ - 1); omega)
        (by
          change prev.1 * ℓ + (ℓ - 1) + 1 ≤ (prev.1 + 1) * ℓ + (ℓ - 1)
          omega)
      have hm_eq : (⟨(embBlock prev ⟨ℓ - 1, by omega⟩).1 + 1, by
          change prev.1 * ℓ + (ℓ - 1) + 1 < n
          have h1 : (prev.1 + 1) * ℓ < q * ℓ := Nat.mul_lt_mul_of_pos_right hprev_lt hℓ
          omega⟩ : Fin n) =
          embBlock ⟨prev.1 + 1, hprev_lt⟩ ⟨0, by omega⟩ := by
        ext; simp only [embBlock]; omega
      simpa [hm_eq] using hsplit
  have heval_top_plan : ∀ (b₁ b₂ : Fin q) (hb : b₁ ≤ b₂),
      listProd (((top.plan b₁ b₂ hb).map liftTop).map (P.eval FreeSemigroup.of))
        (by simp [top.plan_ne_nil]) =
        rangeProd FreeSemigroup.of (embBlock b₁ ⟨0, by omega⟩) (embBlock b₂ ⟨ℓ - 1, by omega⟩)
          (by
            have hle : b₁.1 * ℓ ≤ b₂.1 * ℓ := Nat.mul_le_mul_right ℓ hb
            change b₁.1 * ℓ + 0 ≤ b₂.1 * ℓ + (ℓ - 1); omega) := by
    intro b₁ b₂ hb
    have hmap : ((top.plan b₁ b₂ hb).map liftTop).map (P.eval FreeSemigroup.of) =
        (top.plan b₁ b₂ hb).map
          (top.prog.eval (fun b ↦ base.eval FreeSemigroup.of (blockProdIdx b))) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro t _
      exact base.eval_compose_mapIdx top.prog blockProdIdx FreeSemigroup.of t
    rw [listProd_congr hmap _ (by simp [top.plan_ne_nil]),
      top.correct (fun b ↦ base.eval FreeSemigroup.of (blockProdIdx b)) b₁ b₂ hb, htop_range]
  have hPsize : P.size ≤
      (∑ b : Fin q, (intraBlock b).prog.size) + intraTail.prog.size + 3 * n + top.prog.size := by
    have hcomp : P.size ≤ base.size + top.prog.size := comp.size_le
    have hbase : base.size =
        MIntra.prog.size + intraTail.prog.size + MPS.prog.size + 3 * r := by
      change (MIntra.prog.size + intraTail.prog.size) + (MPS.prog.size + 3 * r) = _
      omega
    have hMIntra : MIntra.prog.size = ∑ b : Fin q, (intraBlock b).prog.size := MIntra.size_eq
    have hMPS : MPS.prog.size = 3 * (q * ℓ) := by
      rw [MPS.size_eq]
      simp [prefixSuffixProg_size, PrepProgram.size_mapInput]
      ring
    omega
  refine ⟨{
    prog := P
    plan := fun i j h ↦
      if hi_tail : q * ℓ ≤ i.1 then
        (intraTail.plan ⟨i.1 - q * ℓ, by omega⟩ ⟨j.1 - q * ℓ, by omega⟩
          (by change i.1 - q * ℓ ≤ j.1 - q * ℓ; omega)).map liftTailIntra
      else if hj_tail : q * ℓ ≤ j.1 then
        let bx : Fin q := ⟨i.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)⟩
        if hbx : bx.1 + 1 = q then
          [liftSuf bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩, liftTailPref ⟨j.1 - q * ℓ, by omega⟩]
        else
          liftSuf bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩ ::
            (top.plan ⟨bx.1 + 1, by omega⟩ ⟨q - 1, by omega⟩
              (by change bx.1 + 1 ≤ q - 1; omega)).map liftTop ++
            [liftTailPref ⟨j.1 - q * ℓ, by omega⟩]
      else
        let bx : Fin q := ⟨i.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)⟩
        let by_ : Fin q := ⟨j.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)⟩
        if hsame : bx = by_ then
          have hmod_le : i.1 % ℓ ≤ j.1 % ℓ := by
            have hdiv : i.1 / ℓ = j.1 / ℓ := congrArg Fin.val hsame
            have h1 := Nat.div_add_mod i.1 ℓ
            have h2 := Nat.div_add_mod j.1 ℓ
            rw [hdiv] at h1
            have hij : i.1 ≤ j.1 := h
            omega
          ((intraBlock bx).plan ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩ ⟨j.1 % ℓ, Nat.mod_lt _ hℓ⟩
            hmod_le).map (liftIntra bx)
        else if hadj : bx.1 + 1 = by_.1 then
          [liftSuf bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩, liftPref by_ ⟨j.1 % ℓ, Nat.mod_lt _ hℓ⟩]
        else
          have hlt : bx.1 + 1 ≤ by_.1 - 1 := by
            have hle : bx.1 ≤ by_.1 := Nat.div_le_div_right h
            have hne : bx.1 ≠ by_.1 := fun heq ↦ hsame (Fin.ext heq)
            omega
          liftSuf bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩ ::
            (top.plan ⟨bx.1 + 1, by omega⟩ ⟨by_.1 - 1, by omega⟩ hlt).map liftTop ++
            [liftPref by_ ⟨j.1 % ℓ, Nat.mod_lt _ hℓ⟩]
    plan_ne_nil := fun i j h ↦ by
      by_cases hi_tail : q * ℓ ≤ i.1
      · simp only [hi_tail, ↓reduceDIte, ne_eq, List.map_eq_nil_iff]
        exact intraTail.plan_ne_nil _ _ _
      · by_cases hj_tail : q * ℓ ≤ j.1
        · simp only [hi_tail, ↓reduceDIte, hj_tail]
          split_ifs <;> simp
        · simp only [hi_tail, ↓reduceDIte, hj_tail]
          split_ifs with hsame hadj
          · simp only [ne_eq, List.map_eq_nil_iff]
            exact (intraBlock _).plan_ne_nil _ _ _
          · simp
          · simp
    plan_length_le := fun i j h ↦ by
      by_cases hi_tail : q * ℓ ≤ i.1
      · simp only [hi_tail, ↓reduceDIte, List.length_map]
        exact (intraTail.plan_length_le _ _ _).trans (le_max_left _ _)
      · by_cases hj_tail : q * ℓ ≤ j.1
        · simp only [hi_tail, ↓reduceDIte, hj_tail]
          split_ifs with hbx
          · simp only [List.length_cons, List.length_nil]
            exact le_trans (by omega : 2 ≤ k_top + 2) (le_max_right _ _)
          · simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
            have hdiv_lt : i.1 / ℓ < q := (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)
            have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hdiv_lt
            have hbx' : i.1 / ℓ + 1 ≠ q := hbx
            have := top.plan_length_le ⟨i.1 / ℓ + 1, by omega⟩ ⟨q - 1, by omega⟩
              (by change i.1 / ℓ + 1 ≤ q - 1; omega)
            omega
        · simp only [hi_tail, ↓reduceDIte, hj_tail]
          split_ifs with hsame hadj
          · simp only [List.length_map]
            exact ((intraBlock _).plan_length_le _ _ _).trans (le_max_left _ _)
          · simp only [List.length_cons, List.length_nil]
            exact le_trans (by omega : 2 ≤ k_top + 2) (le_max_right _ _)
          · simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
            have hdiv_lt : i.1 / ℓ < q := (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)
            have hdiv_lt_j : j.1 / ℓ < q := (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)
            have hle : i.1 / ℓ ≤ j.1 / ℓ := Nat.div_le_div_right h
            have hne : i.1 / ℓ ≠ j.1 / ℓ := fun heq ↦ hsame (Fin.ext heq)
            have hhadj : i.1 / ℓ + 1 ≠ j.1 / ℓ := hadj
            have hlt : i.1 / ℓ + 1 ≤ j.1 / ℓ - 1 := by omega
            have := top.plan_length_le ⟨i.1 / ℓ + 1, by omega⟩ ⟨j.1 / ℓ - 1, by omega⟩ hlt
            omega
    correct_free := fun i j h ↦ by
      by_cases hi_tail : q * ℓ ≤ i.1
      · simp only [hi_tail, ↓reduceDIte]
        have hsub : (⟨i.1 - q * ℓ, by omega⟩ : Fin r) ≤ ⟨j.1 - q * ℓ, by omega⟩ := by
          change i.1 - q * ℓ ≤ j.1 - q * ℓ; omega
        have hmap : ((intraTail.plan ⟨i.1 - q * ℓ, by omega⟩ ⟨j.1 - q * ℓ, by omega⟩ hsub).map
            liftTailIntra).map (P.eval FreeSemigroup.of) =
            (intraTail.plan ⟨i.1 - q * ℓ, by omega⟩ ⟨j.1 - q * ℓ, by omega⟩ hsub).map
              (intraTail.prog.eval (FreeSemigroup.of ∘ embTail)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro t _
          dsimp only [Function.comp_apply, liftTailIntra]
          rw [heval_base]
          dsimp only [base]
          rw [PrepProgram.eval_appendLeft P1 P2]
          dsimp only [P1]
          rw [PrepProgram.eval_appendRight MIntra.prog PTailIntra]
          exact intraTail.prog.eval_mapInput embTail FreeSemigroup.of t
        rw [listProd_congr hmap _ (by simp [intraTail.plan_ne_nil]),
          intraTail.correct (FreeSemigroup.of ∘ embTail)]
        have hsl := rangeProd_slice (n := n) (offset := q * ℓ) (len := r) hqr.le FreeSemigroup.of
          ⟨i.1 - q * ℓ, by omega⟩ ⟨j.1 - q * ℓ, by omega⟩ hsub
        have hi_eq : (⟨q * ℓ + (i.1 - q * ℓ), by omega⟩ : Fin n) = i := by ext; dsimp only; omega
        have hj_eq : (⟨q * ℓ + (j.1 - q * ℓ), by omega⟩ : Fin n) = j := by ext; dsimp only; omega
        exact hsl.trans (rangeProd_congr FreeSemigroup.of hi_eq hj_eq _ _)
      · by_cases hj_tail : q * ℓ ≤ j.1
        · simp only [hi_tail, ↓reduceDIte, hj_tail]
          let bx : Fin q := ⟨i.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)⟩
          have hi_decomp : embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩ = i := by
            ext; simp only [embBlock, bx]; have := Nat.div_add_mod i.1 ℓ; rw [mul_comm]; omega
          have hj_decomp : embTail ⟨j.1 - q * ℓ, by omega⟩ = j := by
            ext; simp only [embTail]; omega
          by_cases hbx : i.1 / ℓ + 1 = q
          · simp only [hbx, ↓reduceDIte, List.map_cons, List.map_nil]
            rw [listProd_cons_of_ne_nil _ (List.cons_ne_nil _ _), listProd_singleton,
              heval_suf bx, heval_tailPref]
            have hsplit := rangeProd_split (n := n) FreeSemigroup.of
              (i := embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩)
              (m := embBlock bx ⟨ℓ - 1, by omega⟩) (j := j)
              (by
                change bx.1 * ℓ + i.1 % ℓ ≤ bx.1 * ℓ + (ℓ - 1)
                have := Nat.mod_lt i.1 hℓ; omega)
              (by
                change bx.1 * ℓ + (ℓ - 1) + 1 ≤ j.1
                have hmul : (bx.1 + 1) * ℓ = q * ℓ := by rw [show bx.1 + 1 = q from hbx]
                rw [add_mul, one_mul] at hmul; omega)
            have hm_eq : (⟨(embBlock bx ⟨ℓ - 1, by omega⟩).1 + 1, by
                have hmul : (bx.1 + 1) * ℓ = q * ℓ := by rw [show bx.1 + 1 = q from hbx]
                rw [add_mul, one_mul] at hmul; change bx.1 * ℓ + (ℓ - 1) + 1 < n; omega⟩ :
                Fin n) = embTail ⟨0, by omega⟩ := by
              ext; simp only [embBlock, embTail]
              have hmul : (bx.1 + 1) * ℓ = q * ℓ := by rw [show bx.1 + 1 = q from hbx]
              rw [add_mul, one_mul] at hmul; omega
            simpa [hi_decomp, hj_decomp, hm_eq] using hsplit
          · simp only [hbx, ↓reduceDIte, List.map_append, List.map_cons, List.map_nil]
            have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) bx.2
            rw [listProd_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),
              listProd_cons_of_ne_nil _ (by simp [top.plan_ne_nil]),
              listProd_singleton, heval_suf bx, heval_top_plan, heval_tailPref]
            have h1 := rangeProd_split (n := n) FreeSemigroup.of
              (i := embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩)
              (m := embBlock bx ⟨ℓ - 1, by omega⟩)
              (j := embBlock ⟨q - 1, by omega⟩ ⟨ℓ - 1, by omega⟩)
              (by
                change bx.1 * ℓ + i.1 % ℓ ≤ bx.1 * ℓ + (ℓ - 1)
                have := Nat.mod_lt i.1 hℓ; omega)
              (by
                have hle : (bx.1 + 1) * ℓ ≤ (q - 1) * ℓ := Nat.mul_le_mul_right ℓ (by
                  change i.1 / ℓ + 1 ≤ q - 1; have := bx.2; dsimp [bx] at this; omega)
                rw [add_mul, one_mul] at hle
                change bx.1 * ℓ + (ℓ - 1) + 1 ≤ (q - 1) * ℓ + (ℓ - 1); omega)
            have hm1 : (⟨(embBlock bx ⟨ℓ - 1, by omega⟩).1 + 1, by
                have hle : (bx.1 + 1) * ℓ ≤ q * ℓ := Nat.mul_le_mul_right ℓ bx.2
                rw [add_mul, one_mul] at hle; change bx.1 * ℓ + (ℓ - 1) + 1 < n; omega⟩ : Fin n) =
                embBlock ⟨bx.1 + 1, by have := bx.2; dsimp [bx] at this ⊢; omega⟩
                  ⟨0, by omega⟩ := by
              ext; simp only [embBlock]; rw [add_mul, one_mul]; omega
            have hleft :
                rangeProd FreeSemigroup.of (embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩)
                  (embBlock bx ⟨ℓ - 1, by omega⟩) (by
                    change bx.1 * ℓ + i.1 % ℓ ≤ bx.1 * ℓ + (ℓ - 1)
                    have := Nat.mod_lt i.1 hℓ; omega) *
                rangeProd FreeSemigroup.of
                  (embBlock ⟨bx.1 + 1, by have := bx.2; dsimp [bx] at this ⊢; omega⟩ ⟨0, by omega⟩)
                  (embBlock ⟨q - 1, by omega⟩ ⟨ℓ - 1, by omega⟩) (by
                    have hle : (bx.1 + 1) * ℓ ≤ (q - 1) * ℓ := Nat.mul_le_mul_right ℓ (by
                      change i.1 / ℓ + 1 ≤ q - 1; have := bx.2; dsimp [bx] at this; omega)
                    change (bx.1 + 1) * ℓ + 0 ≤ (q - 1) * ℓ + (ℓ - 1); omega) =
                rangeProd FreeSemigroup.of (embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩)
                  (embBlock ⟨q - 1, by omega⟩ ⟨ℓ - 1, by omega⟩)
                  (by
                    have hle : bx.1 * ℓ ≤ (q - 1) * ℓ := Nat.mul_le_mul_right ℓ (by
                      have := bx.2; dsimp [bx] at this ⊢; omega)
                    have := Nat.mod_lt i.1 hℓ
                    change bx.1 * ℓ + i.1 % ℓ ≤ (q - 1) * ℓ + (ℓ - 1); omega) := by
              simpa [hm1] using h1
            rw [hleft]
            have h2 := rangeProd_split (n := n) FreeSemigroup.of
              (i := embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩)
              (m := embBlock ⟨q - 1, by omega⟩ ⟨ℓ - 1, by omega⟩)
              (j := j)
              (by
                have hle : bx.1 * ℓ ≤ (q - 1) * ℓ := Nat.mul_le_mul_right ℓ (by
                  have := bx.2; dsimp [bx] at this ⊢; omega)
                have := Nat.mod_lt i.1 hℓ
                change bx.1 * ℓ + i.1 % ℓ ≤ (q - 1) * ℓ + (ℓ - 1); omega)
              (by
                have hmul : (q - 1 + 1) * ℓ = q * ℓ := by congr 1; omega
                rw [add_mul, one_mul] at hmul
                change (q - 1) * ℓ + (ℓ - 1) + 1 ≤ j.1; omega)
            have hm2 : (⟨(embBlock ⟨q - 1, by omega⟩ ⟨ℓ - 1, by omega⟩).1 + 1, by
                have hmul : (q - 1 + 1) * ℓ = q * ℓ := by congr 1; omega
                rw [add_mul, one_mul] at hmul
                change (q - 1) * ℓ + (ℓ - 1) + 1 < n; omega⟩ : Fin n) =
                embTail ⟨0, by omega⟩ := by
              ext; simp only [embBlock, embTail]
              have hmul : (q - 1 + 1) * ℓ = q * ℓ := by congr 1; omega
              rw [add_mul, one_mul] at hmul; omega
            simpa [hi_decomp, hj_decomp, hm2] using h2
        · simp only [hi_tail, ↓reduceDIte, hj_tail]
          let bx : Fin q := ⟨i.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)⟩
          let by_ : Fin q := ⟨j.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)⟩
          have hi_decomp : embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩ = i := by
            ext; simp only [embBlock, bx]; have := Nat.div_add_mod i.1 ℓ; rw [mul_comm]; omega
          have hj_decomp : embBlock by_ ⟨j.1 % ℓ, Nat.mod_lt _ hℓ⟩ = j := by
            ext; simp only [embBlock, by_]; have := Nat.div_add_mod j.1 ℓ; rw [mul_comm]; omega
          by_cases hsame : (⟨i.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)⟩ : Fin q) =
              ⟨j.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (by omega)⟩
          · simp only [hsame, ↓reduceDIte]
            have hmod_le : (⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) ≤ ⟨j.1 % ℓ, Nat.mod_lt _ hℓ⟩ := by
              have hdiv : i.1 / ℓ = j.1 / ℓ := congrArg Fin.val hsame
              have h1 := Nat.div_add_mod i.1 ℓ
              have h2 := Nat.div_add_mod j.1 ℓ
              rw [hdiv] at h1
              have hij : i.1 ≤ j.1 := h
              change i.1 % ℓ ≤ j.1 % ℓ; omega
            have hmap : (((intraBlock bx).plan ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩
                ⟨j.1 % ℓ, Nat.mod_lt _ hℓ⟩ hmod_le).map (liftIntra bx)).map
                  (P.eval FreeSemigroup.of) =
                ((intraBlock bx).plan ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩
                  ⟨j.1 % ℓ, Nat.mod_lt _ hℓ⟩ hmod_le).map
                    ((intraBlock bx).prog.eval (FreeSemigroup.of ∘ embBlock bx)) := by
              rw [List.map_map]
              apply List.map_congr_left
              intro t _
              dsimp only [Function.comp_apply, liftIntra]
              rw [heval_base]
              dsimp only [base]
              rw [PrepProgram.eval_appendLeft P1 P2]
              dsimp only [P1]
              rw [PrepProgram.eval_appendLeft MIntra.prog PTailIntra, MIntra.eval_idx bx ⟨t.1, t.2⟩]
              exact (intraBlock bx).prog.eval_mapInput (embBlock bx) FreeSemigroup.of t
            rw [listProd_congr hmap _ (by simp [(intraBlock bx).plan_ne_nil]),
              (intraBlock bx).correct (FreeSemigroup.of ∘ embBlock bx)]
            have hsl := rangeProd_slice (n := n) (offset := bx.1 * ℓ) (len := ℓ) (by
              have h1 : (bx.1 + 1) * ℓ ≤ q * ℓ := Nat.mul_le_mul_right ℓ bx.2
              rw [add_mul, one_mul] at h1; omega) FreeSemigroup.of
              ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩ ⟨j.1 % ℓ, Nat.mod_lt _ hℓ⟩ hmod_le
            have hj_eq : embBlock bx ⟨j.1 % ℓ, Nat.mod_lt _ hℓ⟩ = j := by
              have hbxeq : bx = by_ := hsame
              rw [hbxeq]; exact hj_decomp
            exact hsl.trans (rangeProd_congr FreeSemigroup.of hi_decomp hj_eq _ _)
          · by_cases hadj : i.1 / ℓ + 1 = j.1 / ℓ
            · simp only [hsame, ↓reduceDIte, hadj, List.map_cons, List.map_nil]
              rw [listProd_cons_of_ne_nil _ (List.cons_ne_nil _ _), listProd_singleton,
                heval_suf bx, heval_pref by_]
              have hsplit := rangeProd_split (n := n) FreeSemigroup.of
                (i := embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩)
                (m := embBlock bx ⟨ℓ - 1, by omega⟩) (j := j)
                (by
                  change bx.1 * ℓ + i.1 % ℓ ≤ bx.1 * ℓ + (ℓ - 1)
                  have := Nat.mod_lt i.1 hℓ; omega)
                (by
                  have hmul : bx.1 * ℓ + ℓ = ℓ * (j.1 / ℓ) := by
                    calc bx.1 * ℓ + ℓ = (bx.1 + 1) * ℓ := by ring
                      _ = (j.1 / ℓ) * ℓ := by rw [show bx.1 + 1 = j.1 / ℓ from hadj]
                      _ = ℓ * (j.1 / ℓ) := mul_comm _ _
                  have hdiv := Nat.div_add_mod j.1 ℓ
                  change bx.1 * ℓ + (ℓ - 1) + 1 ≤ j.1
                  omega)
              have hm_eq : (⟨(embBlock bx ⟨ℓ - 1, by omega⟩).1 + 1, by
                  have hlt_q : bx.1 + 1 < q := by
                    have hby := by_.2
                    have : bx.1 + 1 = by_.1 := hadj
                    omega
                  have h1 : (bx.1 + 1) * ℓ < q * ℓ := Nat.mul_lt_mul_of_pos_right hlt_q hℓ
                  have h2 : (bx.1 + 1) * ℓ = bx.1 * ℓ + ℓ := by ring
                  change bx.1 * ℓ + (ℓ - 1) + 1 < n; omega⟩ :
                  Fin n) = embBlock by_ ⟨0, by omega⟩ := by
                ext; simp only [embBlock]
                have hmul : (bx.1 + 1) * ℓ = by_.1 * ℓ := by rw [show bx.1 + 1 = by_.1 from hadj]
                have h2 : (bx.1 + 1) * ℓ = bx.1 * ℓ + ℓ := by ring
                omega
              simpa [hi_decomp, hj_decomp, hm_eq] using hsplit
            · simp only [hsame, ↓reduceDIte, hadj, List.map_append, List.map_cons, List.map_nil]
              have hlt : bx.1 + 1 ≤ by_.1 - 1 := by
                have hle : bx.1 ≤ by_.1 := Nat.div_le_div_right h
                have hne : bx.1 ≠ by_.1 := fun heq ↦ hsame (Fin.ext heq)
                have hhadj : bx.1 + 1 ≠ by_.1 := hadj
                omega
              rw [listProd_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),
                listProd_cons_of_ne_nil _ (by simp [top.plan_ne_nil]),
                listProd_singleton, heval_suf bx, heval_top_plan, heval_pref by_]
              have h1 := rangeProd_split (n := n) FreeSemigroup.of
                (i := embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩)
                (m := embBlock bx ⟨ℓ - 1, by omega⟩)
                (j := embBlock ⟨by_.1 - 1, by omega⟩ ⟨ℓ - 1, by omega⟩)
                (by
                  change bx.1 * ℓ + i.1 % ℓ ≤ bx.1 * ℓ + (ℓ - 1)
                  have := Nat.mod_lt i.1 hℓ; omega)
                (by
                  have hle : (bx.1 + 1) * ℓ ≤ (by_.1 - 1) * ℓ := Nat.mul_le_mul_right ℓ hlt
                  have h2 : (bx.1 + 1) * ℓ = bx.1 * ℓ + ℓ := by ring
                  change bx.1 * ℓ + (ℓ - 1) + 1 ≤ (by_.1 - 1) * ℓ + (ℓ - 1); omega)
              have hm1 : (⟨(embBlock bx ⟨ℓ - 1, by omega⟩).1 + 1, by
                  have hlt_q : bx.1 + 1 < q := by have := by_.2; omega
                  have h1 : (bx.1 + 1) * ℓ < q * ℓ := Nat.mul_lt_mul_of_pos_right hlt_q hℓ
                  have h2 : (bx.1 + 1) * ℓ = bx.1 * ℓ + ℓ := by ring
                  change bx.1 * ℓ + (ℓ - 1) + 1 < n; omega⟩ :
                  Fin n) = embBlock ⟨bx.1 + 1, by omega⟩ ⟨0, by omega⟩ := by
                ext; simp only [embBlock]
                have h2 : (bx.1 + 1) * ℓ = bx.1 * ℓ + ℓ := by ring
                omega
              have hleft :
                  rangeProd FreeSemigroup.of (embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩)
                    (embBlock bx ⟨ℓ - 1, by omega⟩) (by
                      change bx.1 * ℓ + i.1 % ℓ ≤ bx.1 * ℓ + (ℓ - 1)
                      have := Nat.mod_lt i.1 hℓ; omega) *
                  rangeProd FreeSemigroup.of (embBlock ⟨bx.1 + 1, by omega⟩ ⟨0, by omega⟩)
                    (embBlock ⟨by_.1 - 1, by omega⟩ ⟨ℓ - 1, by omega⟩) (by
                      have hle : (bx.1 + 1) * ℓ ≤ (by_.1 - 1) * ℓ := Nat.mul_le_mul_right ℓ hlt
                      change (bx.1 + 1) * ℓ + 0 ≤ (by_.1 - 1) * ℓ + (ℓ - 1); omega) =
                  rangeProd FreeSemigroup.of (embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩)
                    (embBlock ⟨by_.1 - 1, by omega⟩ ⟨ℓ - 1, by omega⟩)
                    (by
                      have hle : bx.1 * ℓ ≤ (by_.1 - 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
                      have := Nat.mod_lt i.1 hℓ
                      change bx.1 * ℓ + i.1 % ℓ ≤ (by_.1 - 1) * ℓ + (ℓ - 1); omega) := by
                simpa [hm1] using h1
              rw [hleft]
              have h2 := rangeProd_split (n := n) FreeSemigroup.of
                (i := embBlock bx ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩)
                (m := embBlock ⟨by_.1 - 1, by omega⟩ ⟨ℓ - 1, by omega⟩)
                (j := j)
                (by
                  have hle : bx.1 * ℓ ≤ (by_.1 - 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
                  have := Nat.mod_lt i.1 hℓ
                  change bx.1 * ℓ + i.1 % ℓ ≤ (by_.1 - 1) * ℓ + (ℓ - 1); omega)
                (by
                  have hmul : (by_.1 - 1) * ℓ + ℓ = ℓ * (j.1 / ℓ) := by
                    calc (by_.1 - 1) * ℓ + ℓ = (by_.1 - 1 + 1) * ℓ := by ring
                      _ = by_.1 * ℓ := by congr 1; omega
                      _ = ℓ * (j.1 / ℓ) := mul_comm _ _
                  have hdiv := Nat.div_add_mod j.1 ℓ
                  change (by_.1 - 1) * ℓ + (ℓ - 1) + 1 ≤ j.1
                  omega)
              have hm2 : (⟨(embBlock ⟨by_.1 - 1, by omega⟩ ⟨ℓ - 1, by omega⟩).1 + 1, by
                  have h1 : by_.1 * ℓ < q * ℓ := Nat.mul_lt_mul_of_pos_right by_.2 hℓ
                  have h2 : (by_.1 - 1) * ℓ + ℓ = by_.1 * ℓ := by
                    calc (by_.1 - 1) * ℓ + ℓ = (by_.1 - 1 + 1) * ℓ := by ring
                      _ = by_.1 * ℓ := by congr 1; omega
                  change (by_.1 - 1) * ℓ + (ℓ - 1) + 1 < n; omega⟩ : Fin n) =
                  embBlock by_ ⟨0, by omega⟩ := by
                ext; simp only [embBlock]
                have h2 : (by_.1 - 1) * ℓ + ℓ = by_.1 * ℓ := by
                  calc (by_.1 - 1) * ℓ + ℓ = (by_.1 - 1 + 1) * ℓ := by ring
                    _ = by_.1 * ℓ := by congr 1; omega
                omega
              simpa [hi_decomp, hj_decomp, hm2] using h2
  }, by exact hPsize⟩

/-! ### General `k`-Step Linear Product Scheme (`main.tex`, lines 539–575) -/

private theorem lambda_pos_of_three_le {k n : ℕ} (hn : 3 ≤ n) : 1 ≤ lambda k n := by
  by_contra h0
  have hle0 : lambda k n ≤ 0 := by omega
  rcases Nat.even_or_odd' k with ⟨i, hi | hi⟩
  · rw [hi, lambda_even_le_iff] at hle0
    cases i with
    | zero => simp [ackA_zero] at hle0; omega
    | succ i' => simp [ackA_succ_zero] at hle0; omega
  · rw [hi, lambda_odd_le_iff] at hle0
    cases i with
    | zero => simp [ackB_zero] at hle0; omega
    | succ i' => simp [ackB_succ_zero] at hle0; omega

/-- Recursive well-founded builder for the `k`-step Linear Product scheme (`k ≥ 2`) with
preprocessing size `≤ 8 * k * n * λ(k, n) + 8 * n` for every `n : ℕ`. -/
private noncomputable def linearSchemeKAux (k : ℕ) :
    2 ≤ k → ∀ n : ℕ,
      { S : LinearQueryScheme n k // S.prog.size ≤ 8 * k * n * lambda k n + 8 * n } :=
  WellFounded.fix Nat.lt_wfRel.wf
    (C := fun k ↦ 2 ≤ k → ∀ n : ℕ,
      { S : LinearQueryScheme n k // S.prog.size ≤ 8 * k * n * lambda k n + 8 * n })
    (fun k ihk hk ↦
      if hk2 : k = 2 then
        fun n ↦
          ⟨{ prog := (linearSchemeTwo n).prog
             plan := (linearSchemeTwo n).plan
             plan_ne_nil := (linearSchemeTwo n).plan_ne_nil
             plan_length_le := fun i j h ↦ by
               rw [hk2]; exact (linearSchemeTwo n).plan_length_le i j h
             correct_free := (linearSchemeTwo n).correct_free },
           by
            subst hk2
            have h2 := linearSchemeTwo_size_le n
            rw [lambda_two]
            have hmul : 3 * (n * Nat.clog 2 n) ≤ 16 * (n * Nat.clog 2 n) :=
              Nat.mul_le_mul_right _ (by decide)
            change (linearSchemeTwo n).prog.size ≤ 8 * 2 * n * Nat.clog 2 n + 8 * n
            linarith⟩
      else
        WellFounded.fix Nat.lt_wfRel.wf
          (C := fun n ↦
            { S : LinearQueryScheme n k // S.prog.size ≤ 8 * k * n * lambda k n + 8 * n })
          (fun n ihn ↦
            if hn2 : n ≤ 2 then
              ⟨{ prog := (linearSchemeOne n).prog
                 plan := (linearSchemeOne n).plan
                 plan_ne_nil := (linearSchemeOne n).plan_ne_nil
                 plan_length_le := fun i j h ↦
                   ((linearSchemeOne n).plan_length_le i j h).trans (by omega)
                 correct_free := (linearSchemeOne n).correct_free },
               by
                change (linearSchemeOne n).prog.size ≤ _
                rw [linearSchemeOne_size]
                have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
                rcases this with rfl | rfl | rfl <;> simp⟩
            else
              let ℓ : ℕ := lambda (k - 2) n
              have hℓ_pos : 1 ≤ ℓ := lambda_pos_of_three_le (by omega)
              have hℓ_lt : ℓ < n := lambda_lt_self (by omega) (by omega)
              let q : ℕ := n / ℓ
              let r : ℕ := n % ℓ
              have hr_lt : r < n := lt_trans (Nat.mod_lt n (by omega)) hℓ_lt
              let intraBlock := ihn ℓ hℓ_lt
              let intraTail := ihn r hr_lt
              have hdrop : lambda k ℓ + 1 ≤ lambda k n :=
                lambda_step_add_one_le (k := k) (n := n) (by omega) (by omega)
              have hdrop_r : lambda k r + 1 ≤ lambda k n :=
                (Nat.add_le_add_right
                  (lambda_mono_right k (Nat.mod_lt n (by omega)).le) 1).trans hdrop
              have hqr : q * ℓ + r = n := by
                have := Nat.div_add_mod n ℓ
                rw [mul_comm] at this
                exact this
              have hsum_intra :
                  (∑ _b : Fin q, intraBlock.1.prog.size) + intraTail.1.prog.size ≤
                    8 * k * n * (lambda k n - 1) + 8 * n := by
                have h1 : intraBlock.1.prog.size ≤ 8 * k * ℓ * (lambda k n - 1) + 8 * ℓ :=
                  intraBlock.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
                have h2 : intraTail.1.prog.size ≤ 8 * k * r * (lambda k n - 1) + 8 * r :=
                  intraTail.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
                have hsum_q : (∑ _b : Fin q, intraBlock.1.prog.size) ≤
                    q * (8 * k * ℓ * (lambda k n - 1) + 8 * ℓ) := by
                  simpa using
                    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) fun _ _ ↦ h1
                calc (∑ _b : Fin q, intraBlock.1.prog.size) + intraTail.1.prog.size
                    ≤ q * (8 * k * ℓ * (lambda k n - 1) + 8 * ℓ) +
                        (8 * k * r * (lambda k n - 1) + 8 * r) := Nat.add_le_add hsum_q h2
                  _ = 8 * k * (q * ℓ + r) * (lambda k n - 1) + 8 * (q * ℓ + r) := by ring
                  _ = 8 * k * n * (lambda k n - 1) + 8 * n := by rw [hqr]
              have hsplit :
                  8 * k * n * lambda k n = 8 * k * n * (lambda k n - 1) + 8 * k * n := by
                have : lambda k n = (lambda k n - 1) + 1 := by omega
                conv_lhs => rw [this]
                ring
              if hk3 : k = 3 then
                let top := linearSchemeOne q
                let C := blockDecompCombine hℓ_pos (fun _ ↦ intraBlock.1) intraTail.1 top
                ⟨{ prog := C.1.prog
                   plan := C.1.plan
                   plan_ne_nil := C.1.plan_ne_nil
                   plan_length_le := fun i j h ↦ (C.1.plan_length_le i j h).trans (by omega)
                   correct_free := C.1.correct_free },
                 by
                  have htop_le : top.prog.size ≤ n := by
                    rw [linearSchemeOne_size]
                    have hℓ1 : n ≤ ℓ ^ 2 := by
                      have : lambda 1 n ≤ ℓ := by simp [ℓ, hk3]
                      exact (lambda_one_le_iff n ℓ).mp this
                    have hq_le_ℓ : q ≤ ℓ :=
                      Nat.div_le_of_le_mul (by simpa [sq] using hℓ1)
                    have hqℓ : q * ℓ ≤ n := Nat.div_mul_le_self n ℓ
                    have hq_le_n : q ≤ n := Nat.div_le_self n ℓ
                    have hprod : q * (q + 1) ≤ 2 * n := by
                      calc q * (q + 1) = q * q + q := by ring
                        _ ≤ q * ℓ + q := Nat.add_le_add_right (Nat.mul_le_mul_left q hq_le_ℓ) q
                        _ ≤ n + n := Nat.add_le_add hqℓ hq_le_n
                        _ = 2 * n := by ring
                    omega
                  have hC : C.1.prog.size ≤
                      (∑ _b : Fin q, intraBlock.1.prog.size) + intraTail.1.prog.size +
                        3 * n + top.prog.size := C.2
                  have hkn : 24 * n = 8 * k * n := by subst hk3; ring
                  change C.1.prog.size ≤ 8 * k * n * lambda k n + 8 * n
                  linarith⟩
              else
                have hklt : k - 2 < k := by omega
                let top := ihk (k - 2) hklt (by omega) q
                let C := blockDecompCombine hℓ_pos (fun _ ↦ intraBlock.1) intraTail.1 top.1
                ⟨{ prog := C.1.prog
                   plan := C.1.plan
                   plan_ne_nil := C.1.plan_ne_nil
                   plan_length_le := fun i j h ↦ (C.1.plan_length_le i j h).trans (by omega)
                   correct_free := C.1.correct_free },
                 by
                  have htop_le : top.1.prog.size ≤ 8 * (k - 2) * n + 8 * n := by
                    have hq_le_n : q ≤ n := Nat.div_le_self n ℓ
                    have hlam_q : lambda (k - 2) q ≤ ℓ := lambda_mono_right (k - 2) hq_le_n
                    have hqℓ : q * ℓ ≤ n := Nat.div_mul_le_self n ℓ
                    have hmul : q * lambda (k - 2) q ≤ n :=
                      (Nat.mul_le_mul_left q hlam_q).trans hqℓ
                    calc top.1.prog.size
                        ≤ 8 * (k - 2) * q * lambda (k - 2) q + 8 * q := top.2
                      _ = 8 * (k - 2) * (q * lambda (k - 2) q) + 8 * q := by ring
                      _ ≤ 8 * (k - 2) * n + 8 * n :=
                        Nat.add_le_add (Nat.mul_le_mul_left _ hmul) (Nat.mul_le_mul_left 8 hq_le_n)
                  have hk_diff : 8 * (k - 2) * n + 16 * n = 8 * k * n := by
                    have : k = (k - 2) + 2 := by omega
                    conv_rhs => rw [this]
                    ring
                  have hC : C.1.prog.size ≤
                      (∑ _b : Fin q, intraBlock.1.prog.size) + intraTail.1.prog.size +
                        3 * n + top.1.prog.size := C.2
                  change C.1.prog.size ≤ 8 * k * n * lambda k n + 8 * n
                  linarith⟩)) k

/-- General `k`-step Linear Product preprocessing scheme (`main.tex`, lines 539–575) for all
`k ≥ 2` and all `n : ℕ`. -/
noncomputable def linearSchemeK (n k : ℕ) (hk : 2 ≤ k) : LinearQueryScheme n k :=
  (linearSchemeKAux k hk n).1

/-- Preprocessing time and space bound for `linearSchemeK`:
`prog.size ≤ 8 * k * n * λ(k, n) + 8 * n = O(k n λ(k, n))` for every `k ≥ 2` and `n : ℕ`. -/
theorem linearSchemeK_size_le (n k : ℕ) (hk : 2 ≤ k) :
    (linearSchemeK n k hk).prog.size ≤ 8 * k * n * lambda k n + 8 * n :=
  (linearSchemeKAux k hk n).2

/-! ### Optimal Linear-Preprocessing `O(α(n))`-Step Scheme (`main.tex`, lines 618–653) -/

private theorem two_mul_clog_two_sq_le (a : ℕ) (ha : 1 ≤ a) :
    max 1 (2 * Nat.clog 2 (2 * a ^ 2)) ≤ 4 * a + 4 := by
  have hpow : 2 * a ^ 2 ≤ 2 ^ (2 * a + 2) := by
    have hsq : a ^ 2 ≤ 2 ^ (2 * a) := by
      have ha2 : a ≤ 2 ^ a := by
        induction a with
        | zero => omega
        | succ m _ => exact Nat.lt_two_pow_self.le
      calc a ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left ha2 2
        _ = 2 ^ (2 * a) := by rw [← pow_mul, mul_comm]
    calc 2 * a ^ 2 ≤ 2 * 2 ^ (2 * a) := Nat.mul_le_mul_left 2 hsq
      _ = 2 ^ (2 * a + 1) := (pow_succ' 2 (2 * a)).symm
      _ ≤ 2 ^ (2 * a + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hclog : Nat.clog 2 (2 * a ^ 2) ≤ 2 * a + 2 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
  omega

/-- Auxiliary builder for the optimal linear-preprocessing `O(α(n))`-step scheme. -/
private noncomputable def linearAlphaAux (n : ℕ) :
    { S : LinearQueryScheme n (4 * alpha n + 4) // S.prog.size ≤ 21 * n } :=
  if hn : n ≤ 2 then
    ⟨{ prog := (linearSchemeOne n).prog
       plan := (linearSchemeOne n).plan
       plan_ne_nil := (linearSchemeOne n).plan_ne_nil
       plan_length_le := fun i j h ↦ ((linearSchemeOne n).plan_length_le i j h).trans (by omega)
       correct_free := (linearSchemeOne n).correct_free },
     by
      change (linearSchemeOne n).prog.size ≤ 21 * n
      rw [linearSchemeOne_size]
      have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide⟩
  else
    let a : ℕ := alpha n
    have ha1 : 1 ≤ a := by
      by_contra h0
      have : n ≤ ackA 0 0 := (alpha_le_iff n 0).mp (by omega)
      simp [ackA_zero] at this
      omega
    let ℓ : ℕ := 2 * a ^ 2
    have hℓ_pos : 1 ≤ ℓ := by
      have ha_sq : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha1
      dsimp only [ℓ]
      omega
    let q : ℕ := n / ℓ
    let r : ℕ := n % ℓ
    let intraBlock := linearSchemeBalancedTree ℓ
    let intraTail := linearSchemeBalancedTree r
    let top := linearSchemeK q (2 * a) (by omega)
    let intraTailCast : LinearQueryScheme r (max 1 (2 * Nat.clog 2 ℓ)) :=
      { prog := intraTail.prog
        plan := intraTail.plan
        plan_ne_nil := intraTail.plan_ne_nil
        plan_length_le := fun i j h ↦
          (intraTail.plan_length_le i j h).trans (by
            have : Nat.clog 2 r ≤ Nat.clog 2 ℓ := Nat.clog_mono_right 2 (Nat.mod_lt n hℓ_pos).le
            omega)
        correct_free := intraTail.correct_free }
    let C := blockDecompCombine hℓ_pos (fun _ ↦ intraBlock) intraTailCast top
    ⟨{ prog := C.1.prog
       plan := C.1.plan
       plan_ne_nil := C.1.plan_ne_nil
       plan_length_le := fun i j h ↦
         (C.1.plan_length_le i j h).trans (by
           have h1 : max 1 (2 * Nat.clog 2 ℓ) ≤ 4 * a + 4 := two_mul_clog_two_sq_le a ha1
           omega)
       correct_free := C.1.correct_free },
     by
      have hqr : q * ℓ + r = n := by
        have := Nat.div_add_mod n ℓ
        rw [mul_comm] at this
        exact this
      have hintra_sum :
          (∑ _b : Fin q, intraBlock.prog.size) + intraTailCast.prog.size ≤ 2 * n := by
        have h1 : intraBlock.prog.size ≤ 2 * ℓ :=
          (linearSchemeBalancedTree_size_le ℓ).trans (Nat.sub_le _ _)
        have h2 : intraTailCast.prog.size ≤ 2 * r :=
          (linearSchemeBalancedTree_size_le r).trans (Nat.sub_le _ _)
        have hq_sum : (∑ _b : Fin q, intraBlock.prog.size) ≤ q * (2 * ℓ) := by
          simpa using
            Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) fun _ _ ↦ h1
        calc (∑ _b : Fin q, intraBlock.prog.size) + intraTailCast.prog.size
            ≤ q * (2 * ℓ) + 2 * r := Nat.add_le_add hq_sum h2
          _ = 2 * (q * ℓ + r) := by ring
          _ = 2 * n := by rw [hqr]
      have htop_le : top.prog.size ≤ 16 * n := by
        have hq_le_n : q ≤ n := Nat.div_le_self n ℓ
        have hqℓ : q * ℓ ≤ n := Nat.div_mul_le_self n ℓ
        have hlam_q : lambda (2 * a) q ≤ a :=
          (lambda_mono_right (2 * a) hq_le_n).trans (lambda_two_alpha_le n)
        calc top.prog.size
            ≤ 8 * (2 * a) * q * lambda (2 * a) q + 8 * q :=
              linearSchemeK_size_le q (2 * a) (by omega)
          _ ≤ 8 * (2 * a) * q * a + 8 * q :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hlam_q) _
          _ = 8 * (q * (2 * a ^ 2)) + 8 * q := by ring
          _ ≤ 8 * n + 8 * n :=
            Nat.add_le_add (Nat.mul_le_mul_left 8 hqℓ) (Nat.mul_le_mul_left 8 hq_le_n)
          _ = 16 * n := by ring
      have hC : C.1.prog.size ≤
          (∑ _b : Fin q, intraBlock.prog.size) + intraTailCast.prog.size +
            3 * n + top.prog.size := C.2
      change C.1.prog.size ≤ 21 * n
      omega⟩

/-- Optimal linear-preprocessing Linear Product scheme (`main.tex`, lines 618–653):
uses `≤ 21 * n` preprocessing time and space and answers every query in `≤ 4 * α(n) + 4 = O(α(n))`
steps. -/
noncomputable def linearSchemeLinearAlpha (n : ℕ) : LinearQueryScheme n (4 * alpha n + 4) :=
  (linearAlphaAux n).1

/-- Linear preprocessing size bound for `linearSchemeLinearAlpha`: `prog.size ≤ 21 * n`. -/
theorem linearSchemeLinearAlpha_size_le (n : ℕ) :
    (linearSchemeLinearAlpha n).prog.size ≤ 21 * n :=
  (linearAlphaAux n).2

end Papers.arxiv_2406_06321
