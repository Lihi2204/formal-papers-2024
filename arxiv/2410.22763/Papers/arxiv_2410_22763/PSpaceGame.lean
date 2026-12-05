module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Logical Dynamics of Knowing and Forgetting", arXiv:2410.22763,
   https://arxiv.org/abs/2410.22763, DOI: https://doi.org/10.4204/EPTCS.409.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22763.PSpaceVerifier
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.Alternation.GuessVerify
import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography.Membership

/-!
# Hintikka Game Equivalence for `mcVerifier`

Proves the structural-induction Hintikka game equivalence `alternation_mcStepBlock` connecting
the alternating bit-block verifier `mcVerifier` with `SatisfiesBounded` over the 2-fresh-skill pool
`S₁ ∪ {s, s'}`.

## Main results

* `Papers.arxiv_2410_22763.poolCapAgrees_init`: initial capability bitmask agrees with `M.cap`.
* `Papers.arxiv_2410_22763.alternation_mcStepBlock`: full structural-induction Hintikka game
  equivalence for all 15 constructors of `FinFormula`.
-/

public section

namespace Papers.arxiv_2410_22763

open Cslib.Complexity PaperLib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FinFormula (FinToken)

/-! ### Semantic correctness of `mcVerifier` -/

/-- Agreement between flat capability bitmask `c` and capability `C` over `S₁ ∪ {s, s'}`. -/
@[expose]
def PoolCapAgrees (A₀ S₁ : List ℕ) (s s' : ℕ) (c : List Bool) (C : ℕ → Set ℕ) : Prop :=
  c.length = A₀.length * mcPoolWidth S₁ ∧
  (∀ a, C a ⊆ ((insert s' (insert s S₁.toFinset) : Finset ℕ) : Set ℕ)) ∧
  (∀ i (hi : i < A₀.length) k (hk : k < mcPoolWidth S₁),
    c.getD (i * mcPoolWidth S₁ + k) false = true ↔
      (if h : k < S₁.length then S₁[k] else if k = S₁.length then s else s') ∈ C A₀[i])

private def slotVal (S₁ : List ℕ) (s s' k : ℕ) : ℕ :=
  if h : k < S₁.length then S₁[k] else if k = S₁.length then s else s'

/-- The initial capability bitmask `mcInitCapBits` agrees with `M.toModel.cap`. -/
theorem poolCapAgrees_init {M : FinModel} {φ : FinFormula} {s s' : ℕ}
    (hs : s ∉ (mcSkillPool M φ).toFinset) (hs' : s' ∉ (mcSkillPool M φ).toFinset) :
    PoolCapAgrees (mcAgentPool M φ) (mcSkillPool M φ) s s'
      (mcInitCapBits (mcAgentPool M φ) (mcSkillPool M φ) M) M.toModel.cap := by
  set A₀ := mcAgentPool M φ
  set S₁ := mcSkillPool M φ
  set W := mcPoolWidth S₁
  refine ⟨by simp [mcInitCapBits_eq_map], ?_, ?_⟩
  · intro a t ht
    simp only [FinModel.toModel_cap_eq, Set.mem_ofPred_eq] at ht
    obtain ⟨p, hp, _, htp⟩ := ht
    have hmem : t ∈ S₁ :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, htp⟩))
    exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (List.mem_toFinset.2 hmem)))
  · intro i hi k hk
    have hpos : i * W + k < A₀.length * W := by
      have : (i + 1) * W ≤ A₀.length * W := Nat.mul_le_mul_right _ hi
      have hmul : (i + 1) * W = i * W + W := by ring
      omega
    have hdiv : (i * W + k) / W = i := by
      rw [Nat.mul_comm, Nat.mul_add_div (by simp [W, mcPoolWidth_eq_add_two]), Nat.div_eq_of_lt hk,
        add_zero]
    have hmod : (i * W + k) % W = k := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    simp only [mcInitCapBits_eq_map, List.getD_eq_getElem, List.length_map, List.length_range, W,
      hpos,
      List.getElem_map,
      List.getElem_range, hdiv, hmod, decide_eq_true_eq]
    by_cases hk1 : k < S₁.length
    · simp only [hk1, ↓reduceIte, ↓reduceDIte, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ hk1, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        List.contains_eq_mem, decide_eq_true_eq, FinModel.toModel_cap_eq, Set.mem_ofPred_eq]
    · simp only [hk1, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, false_iff,
        FinModel.toModel_cap_eq, Set.mem_ofPred_eq, not_exists, not_and]
      intro p hp _ htp
      have hmem : (if k = S₁.length then s else s') ∈ S₁ :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, htp⟩))
      split_ifs at hmem
      · exact hs (List.mem_toFinset.2 hmem)
      · exact hs' (List.mem_toFinset.2 hmem)

private theorem rightChildPos_imp (φ₁ φ₂ : FinFormula) (pre suf : List FinToken) :
    rightChildPos (pre ++ (FinFormula.imp φ₁ φ₂).tokens ++ suf) pre.length =
      pre.length + 1 + φ₁.tokens.length := by
  have hscan : ∀ (ψ : FinFormula) (r : List FinToken) (rem idx : ℕ),
      0 < rem →
      (ψ.tokens ++ r).foldl
        (fun (acc : ℕ × ℕ) (t : FinToken) =>
          if acc.1 == 0 then acc
          else
            let tag := t.1.val
            let rem' := if tag == 0 then acc.1 - 1 else if tag == 2 then acc.1 + 1 else acc.1
            (rem', acc.2 + 1))
        (rem, idx) =
      r.foldl
        (fun (acc : ℕ × ℕ) (t : FinToken) =>
          if acc.1 == 0 then acc
          else
            let tag := t.1.val
            let rem' := if tag == 0 then acc.1 - 1 else if tag == 2 then acc.1 + 1 else acc.1
            (rem', acc.2 + 1))
        (rem - 1, idx + ψ.tokens.length) := by
    intro ψ
    have hunary : ∀ (tok : FinToken) (φ : FinFormula) (r : List FinToken) (rem idx : ℕ),
        0 < rem → (tok.1.val == 0) = false → (tok.1.val == 2) = false →
        (∀ r rem idx, 0 < rem →
          (φ.tokens ++ r).foldl
            (fun (acc : ℕ × ℕ) (t : FinToken) =>
              if acc.1 == 0 then acc
              else
                let tag := t.1.val
                let rem' := if tag == 0 then acc.1 - 1 else if tag == 2 then acc.1 + 1 else acc.1
                (rem', acc.2 + 1)) (rem, idx) =
          r.foldl
            (fun (acc : ℕ × ℕ) (t : FinToken) =>
              if acc.1 == 0 then acc
              else
                let tag := t.1.val
                let rem' := if tag == 0 then acc.1 - 1 else if tag == 2 then acc.1 + 1 else acc.1
                (rem', acc.2 + 1)) (rem - 1, idx + φ.tokens.length)) →
        ((tok :: φ.tokens) ++ r).foldl
          (fun (acc : ℕ × ℕ) (t : FinToken) =>
            if acc.1 == 0 then acc
            else
              let tag := t.1.val
              let rem' := if tag == 0 then acc.1 - 1 else if tag == 2 then acc.1 + 1 else acc.1
              (rem', acc.2 + 1)) (rem, idx) =
        r.foldl
          (fun (acc : ℕ × ℕ) (t : FinToken) =>
            if acc.1 == 0 then acc
            else
              let tag := t.1.val
              let rem' := if tag == 0 then acc.1 - 1 else if tag == 2 then acc.1 + 1 else acc.1
              (rem', acc.2 + 1)) (rem - 1, idx + (tok :: φ.tokens).length) := by
      intro tok φ r rem idx hrem h0 h2 ih
      have hne : (rem == 0) = false := by simp; omega
      simp only [List.cons_append, List.foldl_cons, hne, h0, h2, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      rw [ih r rem (idx + 1) hrem, show idx + 1 + φ.tokens.length = idx + (φ.tokens.length + 1)
        by omega]
    induction ψ with
    | atom p =>
      intro r rem idx hrem
      have hne : rem ≠ 0 := by omega
      simp [hne]
    | neg φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_neg φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro r rem idx hrem
      have hne : (rem == 0) = false := by simp; omega
      simp only [FinFormula.tokens_imp, List.cons_append, List.append_assoc, List.foldl_cons, hne,
        Bool.false_eq_true, ↓reduceIte, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq,
        beq_self_eq_true, List.length_cons, List.length_append]
      rw [ih₁ (ψ₂.tokens ++ r) (rem + 1) (idx + 1) (by omega), Nat.add_sub_cancel,
          ih₂ r rem (idx + 1 + ψ₁.tokens.length) hrem,
          show idx + 1 + ψ₁.tokens.length + ψ₂.tokens.length =
            idx + (ψ₁.tokens.length + ψ₂.tokens.length + 1) by omega]
    | know _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_know _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | common _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_common _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | distrib _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_distrib _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | everybody _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_everybody _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | field _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_field _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | upskill _ _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_upskill _ _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | downskill _ _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_downskill _ _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | reskill _ _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_reskill _ _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | learn _ _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_learn _ _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | boxplus _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_boxplus _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | boxminus _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_boxminus _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
    | box _ φ ih =>
      intro r rem idx hrem
      exact FinFormula.tokens_box _ φ ▸ hunary _ φ r rem idx hrem rfl rfl ih
  have hzero : ∀ (r : List FinToken) (idx : ℕ),
      (r.foldl
        (fun (acc : ℕ × ℕ) (t : FinToken) =>
          if acc.1 == 0 then acc
          else
            let tag := t.1.val
            let rem' := if tag == 0 then acc.1 - 1 else if tag == 2 then acc.1 + 1 else acc.1
            (rem', acc.2 + 1))
        (0, idx)).2 = idx := by
    intro r
    induction r with
    | nil => intro idx; rfl
    | cons _ tl ih =>
      intro idx
      simp only [List.foldl_cons, beq_self_eq_true, ↓reduceIte]
      exact ih idx
  simp only [rightChildPos_eq_foldl]
  have hdrop : (pre ++ (FinFormula.imp φ₁ φ₂).tokens ++ suf).drop (pre.length + 1) =
      φ₁.tokens ++ (φ₂.tokens ++ suf) := by
    simp [List.append_assoc]
  rw [hdrop, hscan φ₁ (φ₂.tokens ++ suf) 1 (pre.length + 1) (by omega)]
  exact hzero _ _

/-- **Hintikka game equivalence** for `mcVerifier`. -/
theorem alternation_mcStepBlock {M : FinModel} {A₀ S₁ : List ℕ} {s s' : ℕ}
    (hs : s ∉ S₁.toFinset) (hs' : s' ∉ S₁.toFinset) (hss' : s ≠ s')
    (hE : ∀ w u : Fin (M.numWorlds + 1), M.toModel.edge w u ⊆ (S₁.toFinset : Set ℕ))
    (B : ℕ) (hBn : M.numWorlds + 1 ≤ B) (hBW : mcPoolWidth S₁ ≤ B) :
    ∀ (ψ : FinFormula) (r : ℕ) (pre suf : List FinToken)
      (w : Fin (M.numWorlds + 1)) (pol : Bool) (c : List Bool) (C : ℕ → Set ℕ),
      ψ.tokens.length < r →
      (∀ t ∈ ψ.tokens, (∀ a ∈ mcTokenAgents t, a ∈ A₀) ∧ (∀ s₀ ∈ mcTokenSkills t, s₀ ∈ S₁)) →
      PoolCapAgrees A₀ S₁ s s' c C →
      (Alternation true (List.replicate (2 * B * r) 1)
          (fun z => ((GeneralizedGeography.blocks B r z).foldl
            (mcStepBlock M A₀ S₁ (pre ++ ψ.tokens ++ suf) B)
            (none, pre.length, w.val, pol, c)).1.getD false = true) ↔
        if pol then SatisfiesBounded (insert s' (insert s S₁.toFinset))
            { M.toModel with cap := C } w ψ.toFormula
        else ¬ SatisfiesBounded (insert s' (insert s S₁.toFinset))
            { M.toModel with cap := C } w ψ.toFormula) := by
  have hfold_some : ∀ (tokens : List FinToken) (b : Bool) (rest : ℕ × ℕ × Bool × List Bool)
      (bs : List (List Bool)),
      bs.foldl (mcStepBlock M A₀ S₁ tokens B) (some b, rest) = (some b, rest) := by
    intro tokens b rest bs
    induction bs with
    | nil => rfl
    | cons _ tl ih =>
      rw [List.foldl_cons, mcStepBlock_eq_ite, ite_eq_left (show (some b).isSome = true from rfl)]
      exact ih
  have hblocks_succ : ∀ (R : ℕ) (z : List Bool),
      GeneralizedGeography.blocks B (R + 1) z =
        z.take (2 * B) :: GeneralizedGeography.blocks B R (z.drop (2 * B)) := by
    intro R z
    simp only [GeneralizedGeography.blocks, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.mul_zero, List.drop_zero]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, List.drop_drop, Nat.succ_eq_add_one]
    congr 2; ring
  have hmover_take : ∀ (first : Bool) (z : List Bool),
      GeneralizedGeography.moverBits B first (z.take (2 * B)) =
        GeneralizedGeography.moverBits B first z := by
    intro first z
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by split <;> omega)]
  have hget_head : ∀ (t : FinToken) (tl pre suf : List FinToken),
      (pre ++ (t :: tl) ++ suf).getD pre.length (0, 0, 0, []) = t := by
    intro t tl pre suf
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_left (by simp),
      List.getElem_append_right le_rfl]
    simp
  have hpos_div : ∀ (i k : ℕ), i < A₀.length → k < mcPoolWidth S₁ →
      i * mcPoolWidth S₁ + k < A₀.length * mcPoolWidth S₁ ∧
      (i * mcPoolWidth S₁ + k) / mcPoolWidth S₁ = i ∧
      (i * mcPoolWidth S₁ + k) % mcPoolWidth S₁ = k := by
    intro i k hi hk
    refine ⟨?_, ?_, ?_⟩
    · have : (i + 1) * mcPoolWidth S₁ ≤ A₀.length * mcPoolWidth S₁ := Nat.mul_le_mul_right _ hi
      have hmul : (i + 1) * mcPoolWidth S₁ = i * mcPoolWidth S₁ + mcPoolWidth S₁ := by ring
      omega
    · rw [Nat.mul_comm, Nat.mul_add_div (by simp [mcPoolWidth_eq_add_two]), Nat.div_eq_of_lt hk,
      add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have hcapSub_iff : ∀ {c : List Bool} {C : ℕ → Set ℕ},
      PoolCapAgrees A₀ S₁ s s' c C → ∀ {a : ℕ}, a ∈ A₀ → ∀ (w u : Fin (M.numWorlds + 1)),
      mcCapSubEdge M A₀ S₁ c a w.val u.val = true ↔ C a ⊆ M.toModel.edge w u := by
    intro c C hC a ha w u
    have hbit : ∀ k (hk : k < mcPoolWidth S₁),
        mcGetCapBit A₀ S₁ c a k = true ↔ slotVal S₁ s s' k ∈ C a := by
      intro k hk
      simp only [mcGetCapBit_eq_ite, ha, decide_true, ↓reduceIte, slotVal]
      have := hC.2.2 (A₀.idxOf a) (List.idxOf_lt_length_of_mem ha) k hk
      rwa [List.getElem_idxOf] at this
    simp only [mcCapSubEdge_eq_all, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true',
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h t ht
      have htP := hC.2.1 a ht
      simp only [Finset.mem_coe, Finset.mem_insert, List.mem_toFinset] at htP
      rcases htP with rfl | rfl | ht1
      · have hb : mcGetCapBit A₀ S₁ c a (S₁.length + 1) = true :=
          (hbit (S₁.length + 1) (by simp [mcPoolWidth_eq_add_two])).2 (by simp [slotVal, ht])
        rcases h (S₁.length + 1) (by simp [mcPoolWidth_eq_add_two]) with hf | ⟨hl, _⟩
        · rw [hb] at hf; exact Bool.noConfusion hf
        · omega
      · have hb : mcGetCapBit A₀ S₁ c a S₁.length = true :=
          (hbit S₁.length (by simp [mcPoolWidth_eq_add_two])).2 (by simp [slotVal, ht])
        rcases h S₁.length (by simp [mcPoolWidth_eq_add_two]) with hf | ⟨hl, _⟩
        · rw [hb] at hf; exact Bool.noConfusion hf
        · omega
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht1
        have hb : mcGetCapBit A₀ S₁ c a k = true :=
          (hbit k (by simp [mcPoolWidth_eq_add_two]; omega)).2 (by simp [slotVal, hk, ht])
        rcases h k (by simp [mcPoolWidth_eq_add_two]; omega) with hf | ⟨_, he⟩
        · rw [hb] at hf; exact Bool.noConfusion hf
        · rw [List.getD_eq_getElem _ _ hk] at he
          simpa only [mcEdgeContains_eq_any, FinModel.toModel_edge_eq, Set.mem_ofPred_eq,
            List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem,
            decide_eq_true_eq] using he
    · intro hsub k hk
      by_cases hb : mcGetCapBit A₀ S₁ c a k = true
      · right
        have hmem := (hbit k hk).1 hb
        have hEsub := hE w u (hsub hmem)
        simp only [Finset.mem_coe, List.mem_toFinset] at hEsub
        by_cases hk1 : k < S₁.length
        · refine ⟨hk1, ?_⟩
          rw [List.getD_eq_getElem _ _ hk1]
          simpa only [mcEdgeContains_eq_any, FinModel.toModel_edge_eq, Set.mem_ofPred_eq,
            List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem,
            decide_eq_true_eq, slotVal, hk1, ↓reduceDIte] using hsub hmem
        · exfalso; simp only [slotVal, hk1, ↓reduceDIte] at hEsub
          split_ifs at hEsub
          · exact hs (List.mem_toFinset.2 hEsub)
          · exact hs' (List.mem_toFinset.2 hEsub)
      · left; cases h' : mcGetCapBit A₀ S₁ c a k <;> simp_all
  have hfieldSub_iff : ∀ {c : List Bool} {C : ℕ → Set ℕ},
      PoolCapAgrees A₀ S₁ s s' c C → ∀ {G : ℕ × List ℕ},
      (∀ a ∈ G.1 :: G.2, a ∈ A₀) → ∀ (w u : Fin (M.numWorlds + 1)),
      mcFieldSubEdge M A₀ S₁ c (G.1 :: G.2) w.val u.val = true ↔
        (⋂ a ∈ (insert G.1 G.2.toFinset : Finset ℕ), C a) ⊆ M.toModel.edge w u := by
    intro c C hC G hG w u
    have hbit : ∀ a, a ∈ G.1 :: G.2 → ∀ k (hk : k < mcPoolWidth S₁),
        mcGetCapBit A₀ S₁ c a k = true ↔ slotVal S₁ s s' k ∈ C a := by
      intro a ha k hk
      simp only [mcGetCapBit_eq_ite, hG a ha, decide_true, ↓reduceIte, slotVal]
      have := hC.2.2 (A₀.idxOf a) (List.idxOf_lt_length_of_mem (hG a ha)) k hk
      rwa [List.getElem_idxOf] at this
    simp only [mcFieldSubEdge_eq_all, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true',
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h t ht
      simp only [Set.mem_iInter, Finset.mem_insert, List.mem_toFinset] at ht
      have htP := hC.2.1 G.1 (ht G.1 (Or.inl rfl))
      simp only [Finset.mem_coe, Finset.mem_insert, List.mem_toFinset] at htP
      rcases htP with rfl | rfl | ht1
      · have hb : (G.1 :: G.2).all (fun a => mcGetCapBit A₀ S₁ c a (S₁.length + 1)) = true :=
          List.all_eq_true.2 fun a ha => (hbit a ha (S₁.length +
            1) (by simp [mcPoolWidth_eq_add_two])).2
            (by simp [slotVal, ht a (by simpa [List.mem_cons] using ha)])
        rcases h (S₁.length + 1) (by simp [mcPoolWidth_eq_add_two]) with hf | ⟨hl, _⟩
        · rw [hb] at hf; exact Bool.noConfusion hf
        · omega
      · have hb : (G.1 :: G.2).all (fun a => mcGetCapBit A₀ S₁ c a S₁.length) = true :=
          List.all_eq_true.2 fun a ha => (hbit a ha S₁.length (by simp [mcPoolWidth_eq_add_two])).2
            (by simp [slotVal, ht a (by simpa [List.mem_cons] using ha)])
        rcases h S₁.length (by simp [mcPoolWidth_eq_add_two]) with hf | ⟨hl, _⟩
        · rw [hb] at hf; exact Bool.noConfusion hf
        · omega
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht1
        have hb : (G.1 :: G.2).all (fun a => mcGetCapBit A₀ S₁ c a k) = true :=
          List.all_eq_true.2 fun a ha => (hbit a ha k (by simp [mcPoolWidth_eq_add_two]; omega)).2
            (by simp [slotVal, hk, ht a (by simpa [List.mem_cons] using ha)])
        rcases h k (by simp [mcPoolWidth_eq_add_two]; omega) with hf | ⟨_, he⟩
        · rw [hb] at hf; exact Bool.noConfusion hf
        · rw [List.getD_eq_getElem _ _ hk] at he
          simpa only [mcEdgeContains_eq_any, FinModel.toModel_edge_eq, Set.mem_ofPred_eq,
            List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem,
            decide_eq_true_eq] using he
    · intro hsub k hk
      by_cases hb : (G.1 :: G.2).all (fun a => mcGetCapBit A₀ S₁ c a k) = true
      · right
        have hmem : slotVal S₁ s s' k ∈ ⋂ a ∈ (insert G.1 G.2.toFinset : Finset ℕ), C a := by
          simp only [Set.mem_iInter, Finset.mem_insert, List.mem_toFinset]
          intro a ha
          have ha' : a ∈ G.1 :: G.2 := by simpa [List.mem_cons] using ha
          exact (hbit a ha' k hk).1 (List.all_eq_true.1 hb a ha')
        have hEsub := hE w u (hsub hmem)
        simp only [Finset.mem_coe, List.mem_toFinset] at hEsub
        by_cases hk1 : k < S₁.length
        · refine ⟨hk1, ?_⟩
          rw [List.getD_eq_getElem _ _ hk1]
          simpa only [mcEdgeContains_eq_any, FinModel.toModel_edge_eq, Set.mem_ofPred_eq,
            List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem,
            decide_eq_true_eq, slotVal, hk1, ↓reduceDIte] using hsub hmem
        · exfalso; simp only [slotVal, hk1, ↓reduceDIte] at hEsub
          split_ifs at hEsub
          · exact hs (List.mem_toFinset.2 hEsub)
          · exact hs' (List.mem_toFinset.2 hEsub)
      · left; cases h' : (G.1 :: G.2).all (fun a => mcGetCapBit A₀ S₁ c a k) <;> simp_all
  -- Helper: `bitInS` ↔ membership in `Sfin(Sbits)` (even with duplicates in `S₁`!)
  let mkSfin : List Bool → Finset ℕ := fun Sbits =>
    ((List.range (mcPoolWidth S₁)).filterMap fun k =>
      if Sbits.getD k false then some (slotVal S₁ s s' k) else none).toFinset
  have hbitInS_iff : ∀ (Sbits : List Bool) (k : ℕ), k < mcPoolWidth S₁ →
      (bitInS S₁ Sbits k = true ↔ slotVal S₁ s s' k ∈ mkSfin Sbits) := by
    intro Sbits k hk
    have hmem_mk : ∀ t, t ∈ mkSfin Sbits ↔
        ∃ j < mcPoolWidth S₁, Sbits.getD j false = true ∧ slotVal S₁ s s' j = t := by
      intro t
      simp only [mkSfin, List.mem_toFinset, List.mem_filterMap, List.mem_range]
      constructor
      · rintro ⟨j, hj, h⟩; split_ifs at h with hb; exact ⟨j, hj, hb, Option.some.inj h⟩
      · rintro ⟨j, hj, hb, rfl⟩; exact ⟨j, hj, by rw [ite_eq_left hb]⟩
    rw [hmem_mk]
    simp only [bitInS_eq_ite]
    by_cases hk1 : k < S₁.length
    · simp only [hk1, decide_true, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        beq_iff_eq]
      constructor
      · rintro ⟨j, hj, hb, heq⟩
        refine ⟨j, by simp [mcPoolWidth_eq_add_two]; omega, hb, ?_⟩
        simp only [slotVal, hj, hk1, ↓reduceDIte]
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk1] at heq
        exact heq
      · rintro ⟨j, hj, hb, heq⟩
        by_cases hj1 : j < S₁.length
        · refine ⟨j, hj1, hb, ?_⟩
          rw [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hk1]
          simpa only [slotVal, hj1, hk1, ↓reduceDIte] using heq
        · exfalso; simp only [slotVal, hj1, hk1, ↓reduceDIte] at heq
          split_ifs at heq
          · exact hs (List.mem_toFinset.2 (heq ▸ List.getElem_mem hk1))
          · exact hs' (List.mem_toFinset.2 (heq ▸ List.getElem_mem hk1))
    · simp only [hk1, decide_false, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hb; exact ⟨k, hk, hb, rfl⟩
      · rintro ⟨j, hj, hb, heq⟩
        have hjk : j = k := by
          by_cases hj1 : j < S₁.length
          · exfalso; simp only [slotVal, hj1, hk1, ↓reduceDIte] at heq
            split_ifs at heq
            · exact hs (List.mem_toFinset.2 (heq ▸ List.getElem_mem hj1))
            · exact hs' (List.mem_toFinset.2 (heq ▸ List.getElem_mem hj1))
          · simp only [slotVal, hj1, hk1, ↓reduceDIte] at heq
            have h1 : j = S₁.length ∨ j = S₁.length + 1 := by
              simp [mcPoolWidth_eq_add_two] at hj; omega
            have h2 : k = S₁.length ∨ k = S₁.length + 1 := by
              simp [mcPoolWidth_eq_add_two] at hk; omega
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · rfl
            · exact absurd heq (by simp [hss'])
            · exact absurd heq.symm (by simp [hss'])
            · rfl
        exact hjk ▸ hb
  have hSfin_sub : ∀ Sbits, mkSfin Sbits ⊆ insert s' (insert s S₁.toFinset) := by
    intro Sbits t ht
    simp only [mkSfin, List.mem_toFinset, List.mem_filterMap, List.mem_range] at ht
    obtain ⟨k, hk, h⟩ := ht
    split_ifs at h with hb
    · obtain rfl := Option.some.inj h
      unfold slotVal; split_ifs with hk1
      · exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.getElem_mem hk1)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self s _)
      · exact Finset.mem_insert_self s' _
  have hSfin_ne : ∀ Sbits : List Bool, Sbits.length = mcPoolWidth S₁ →
      (Sbits.any id = true ↔ (mkSfin Sbits).Nonempty) := by
    intro Sbits hlen
    constructor
    · intro h
      obtain ⟨b, hb, rfl⟩ := List.any_eq_true.1 h
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hb
      have hkW : k < mcPoolWidth S₁ := hlen ▸ hk
      refine ⟨slotVal S₁ s s' k, ?_⟩
      simp only [mkSfin, List.mem_toFinset, List.mem_filterMap, List.mem_range]
      exact ⟨k, hkW, by rw [List.getD_eq_getElem _ _ hk, hget]; rfl⟩
    · rintro ⟨t, ht⟩
      simp only [mkSfin, List.mem_toFinset, List.mem_filterMap, List.mem_range] at ht
      obtain ⟨k, hk, h⟩ := ht
      split_ifs at h with hb
      · rw [List.getD_eq_getElem _ _ (hlen ▸ hk)] at hb
        exact List.any_eq_true.2 ⟨true, hb ▸ List.getElem_mem (hlen ▸ hk), rfl⟩
  have hSfin_surj : ∀ S : Finset ℕ, S ⊆ insert s' (insert s S₁.toFinset) →
      ∃ Sbits : List Bool, Sbits.length = B ∧ mkSfin (Sbits.take (mcPoolWidth S₁)) = S := by
    intro S hS
    let Sbits : List Bool := (List.range B).map fun k =>
      if k < mcPoolWidth S₁ then decide (slotVal S₁ s s' k ∈ S) else false
    refine ⟨Sbits, by simp [Sbits], ?_⟩
    have htake : Sbits.take (mcPoolWidth S₁) =
        (List.range (mcPoolWidth S₁)).map fun k => decide (slotVal S₁ s s' k ∈ S) := by
      apply List.ext_getElem
      · simp [Sbits, Nat.min_eq_left hBW]
      · intro k hk1 hk2
        simp only [List.getElem_take, Sbits, List.getElem_map, List.getElem_range]
        have hkW : k < mcPoolWidth S₁ := by simpa using hk2
        simp [hkW]
    rw [htake]
    ext t
    simp only [mkSfin, List.mem_toFinset, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨k, hk, h⟩
      split_ifs at h with hb
      · obtain rfl := Option.some.inj h
        rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range] at hb
        exact of_decide_eq_true hb
    · intro ht
      have hP := hS ht
      simp only [Finset.mem_insert, List.mem_toFinset] at hP
      rcases hP with ht' | ht' | h1
      · refine ⟨S₁.length + 1, by simp [mcPoolWidth_eq_add_two], ?_⟩
        have hval : slotVal S₁ s s' (S₁.length + 1) = s' := by simp [slotVal]
        rw [List.getD_eq_getElem _ _ (by simp [mcPoolWidth_eq_add_two]), List.getElem_map,
          List.getElem_range,
          hval, ← ht']
        simp [ht]
      · refine ⟨S₁.length, by simp [mcPoolWidth_eq_add_two], ?_⟩
        have hval : slotVal S₁ s s' S₁.length = s := by simp [slotVal]
        rw [List.getD_eq_getElem _ _ (by simp [mcPoolWidth_eq_add_two]), List.getElem_map,
          List.getElem_range,
          hval, ← ht']
        simp [ht]
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h1
        refine ⟨k, by simp [mcPoolWidth_eq_add_two]; omega, ?_⟩
        have hval : slotVal S₁ s s' k = S₁[k] := by simp [slotVal, hk]
        rw [List.getD_eq_getElem _ _ (by simp [mcPoolWidth_eq_add_two]; omega), List.getElem_map,
          List.getElem_range, hval]
        simp [ht]
  -- Helper: `mcUpdateCap` preserves `PoolCapAgrees` for all 7 update/quantifier tags!
  have hupd_agree : ∀ {c : List Bool} {C : ℕ → Set ℕ},
      PoolCapAgrees A₀ S₁ s s' c C →
      (∀ (S : ℕ × List ℕ) (a : ℕ), (∀ t ∈ S.1 :: S.2, t ∈ S₁) →
        PoolCapAgrees A₀ S₁ s s' (mcUpdateCap A₀ S₁ c (8, S.1, a, S.2) [])
          (capAdd C a (insert S.1 S.2.toFinset : Finset ℕ))) ∧
      (∀ (S : ℕ × List ℕ) (a : ℕ), (∀ t ∈ S.1 :: S.2, t ∈ S₁) →
        PoolCapAgrees A₀ S₁ s s' (mcUpdateCap A₀ S₁ c (9, S.1, a, S.2) [])
          (capSub C a (insert S.1 S.2.toFinset : Finset ℕ))) ∧
      (∀ (S : ℕ × List ℕ) (a : ℕ), (∀ t ∈ S.1 :: S.2, t ∈ S₁) →
        PoolCapAgrees A₀ S₁ s s' (mcUpdateCap A₀ S₁ c (10, S.1, a, S.2) [])
          (capAssign C a (insert S.1 S.2.toFinset : Finset ℕ))) ∧
      (∀ (b a : ℕ), b ∈ A₀ →
        PoolCapAgrees A₀ S₁ s s' (mcUpdateCap A₀ S₁ c (11, b, a, []) []) (capLearn C a b)) ∧
      (∀ (a : ℕ) (Sbits : List Bool),
        PoolCapAgrees A₀ S₁ s s' (mcUpdateCap A₀ S₁ c (12, a, 0, []) Sbits)
          (capAdd C a (mkSfin Sbits : Set ℕ))) ∧
      (∀ (a : ℕ) (Sbits : List Bool),
        PoolCapAgrees A₀ S₁ s s' (mcUpdateCap A₀ S₁ c (13, a, 0, []) Sbits)
          (capSub C a (mkSfin Sbits : Set ℕ))) ∧
      (∀ (a : ℕ) (Sbits : List Bool),
        PoolCapAgrees A₀ S₁ s s' (mcUpdateCap A₀ S₁ c (14, a, 0, []) Sbits)
          (capAssign C a (mkSfin Sbits : Set ℕ))) := by
    intro c C hC
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro S a hS
      refine ⟨by simp [mcUpdateCap_eq_map], fun x t ht => by
        simp only [capAdd_apply] at ht; split_ifs at ht with hxa
        · subst hxa; rcases ht with ht | ht
          · exact hC.2.1 x ht
          · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (List.mem_toFinset.2 (hS t (by simpa [List.mem_cons] using ht)))))
        · exact hC.2.1 x ht,
        fun i hi k hk => ?_⟩
      obtain ⟨hpos, hdiv, hmod⟩ := hpos_div i k hi hk
      simp only [mcUpdateCap_eq_map, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq,
        Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem, List.length_map, List.length_range,
        hpos, List.getElem_map, List.getElem_range, hdiv, hmod, List.getD_eq_getElem _ _ hi,
        capAdd_apply]
      by_cases hia : A₀[i] = a
      · simp only [hia, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, List.contains_eq_mem, Set.mem_union, Finset.mem_coe, Finset.mem_insert,
          List.mem_toFinset]
        rw [hC.2.2 i hi k hk, hia]
        refine or_congr Iff.rfl ?_
        by_cases hk1 : k < S₁.length
        · simp [hk1, List.mem_cons]
        · simp only [hk1, false_and, false_iff, ↓reduceDIte]
          rintro (h1 | hmem)
          · split_ifs at h1
            · exact hs (List.mem_toFinset.2 (h1 ▸ hS _ List.mem_cons_self))
            · exact hs' (List.mem_toFinset.2 (h1 ▸ hS _ List.mem_cons_self))
          · split_ifs at hmem
            · exact hs (List.mem_toFinset.2 (hS _ (List.mem_cons_of_mem _ hmem)))
            · exact hs' (List.mem_toFinset.2 (hS _ (List.mem_cons_of_mem _ hmem)))
      · simp only [beq_iff_eq, hia, ↓reduceIte]; exact hC.2.2 i hi k hk
    · intro S a hS
      refine ⟨by simp [mcUpdateCap_eq_map], fun x t ht => by
        simp only [capSub_apply] at ht; split_ifs at ht with hxa
        · subst hxa; exact hC.2.1 x ht.1
        · exact hC.2.1 x ht,
        fun i hi k hk => ?_⟩
      obtain ⟨hpos, hdiv, hmod⟩ := hpos_div i k hi hk
      simp only [mcUpdateCap_eq_map, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq,
        Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem, List.length_map, List.length_range,
        hpos, List.getElem_map, List.getElem_range, hdiv, hmod, List.getD_eq_getElem _ _ hi,
        capSub_apply]
      by_cases hia : A₀[i] = a
      · simp only [hia, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_imp, decide_eq_true_eq, List.contains_eq_mem,
          decide_eq_false_iff_not, Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert,
          List.mem_toFinset]
        rw [hC.2.2 i hi k hk, hia]
        refine and_congr Iff.rfl ?_
        by_cases hk1 : k < S₁.length
        · simp [hk1, List.mem_cons]
        · simp only [hk1, false_implies, true_iff, ↓reduceDIte]
          rintro (h1 | hmem)
          · split_ifs at h1
            · exact hs (List.mem_toFinset.2 (h1 ▸ hS _ List.mem_cons_self))
            · exact hs' (List.mem_toFinset.2 (h1 ▸ hS _ List.mem_cons_self))
          · split_ifs at hmem
            · exact hs (List.mem_toFinset.2 (hS _ (List.mem_cons_of_mem _ hmem)))
            · exact hs' (List.mem_toFinset.2 (hS _ (List.mem_cons_of_mem _ hmem)))
      · simp only [beq_iff_eq, hia, ↓reduceIte]; exact hC.2.2 i hi k hk
    · intro S a hS
      refine ⟨by simp [mcUpdateCap_eq_map], fun x t ht => by
        simp only [capAssign_apply] at ht; split_ifs at ht
        · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (List.mem_toFinset.2 (hS t (by simpa [List.mem_cons] using ht)))))
        · exact hC.2.1 x ht,
        fun i hi k hk => ?_⟩
      obtain ⟨hpos, hdiv, hmod⟩ := hpos_div i k hi hk
      simp only [mcUpdateCap_eq_map, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq,
        Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem, List.length_map, List.length_range,
        hpos, List.getElem_map, List.getElem_range, hdiv, hmod, List.getD_eq_getElem _ _ hi,
        capAssign_apply]
      by_cases hia : A₀[i] = a
      · simp only [hia, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          List.contains_eq_mem, Finset.mem_coe, Finset.mem_insert, List.mem_toFinset]
        by_cases hk1 : k < S₁.length
        · simp [hk1, List.mem_cons]
        · simp only [hk1, false_and, false_iff, ↓reduceDIte]
          rintro (h1 | hmem)
          · split_ifs at h1
            · exact hs (List.mem_toFinset.2 (h1 ▸ hS _ List.mem_cons_self))
            · exact hs' (List.mem_toFinset.2 (h1 ▸ hS _ List.mem_cons_self))
          · split_ifs at hmem
            · exact hs (List.mem_toFinset.2 (hS _ (List.mem_cons_of_mem _ hmem)))
            · exact hs' (List.mem_toFinset.2 (hS _ (List.mem_cons_of_mem _ hmem)))
      · simp only [beq_iff_eq, hia, ↓reduceIte]; exact hC.2.2 i hi k hk
    · intro b a hb
      refine ⟨by simp [mcUpdateCap_eq_map], fun x t ht => by
        simp only [capLearn_apply] at ht; split_ifs at ht
        · exact hC.2.1 b ht
        · exact hC.2.1 x ht,
        fun i hi k hk => ?_⟩
      obtain ⟨hpos, hdiv, hmod⟩ := hpos_div i k hi hk
      simp only [mcUpdateCap_eq_map, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq,
        Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem, List.length_map, List.length_range,
        hpos, List.getElem_map, List.getElem_range, hdiv, hmod, List.getD_eq_getElem _ _ hi,
        capLearn_apply]
      by_cases hia : A₀[i] = a
      · simp only [hia, beq_self_eq_true, ↓reduceIte, mcGetCapBit_eq_ite, hb, decide_true]
        have := hC.2.2 (A₀.idxOf b) (List.idxOf_lt_length_of_mem hb) k hk
        rwa [List.getElem_idxOf] at this
      · simp only [beq_iff_eq, hia, ↓reduceIte]; exact hC.2.2 i hi k hk
    · intro a Sbits
      refine ⟨by simp [mcUpdateCap_eq_map], fun x t ht => by
        simp only [capAdd_apply] at ht; split_ifs at ht with hxa
        · subst hxa; rcases ht with ht | ht
          · exact hC.2.1 x ht
          · exact Finset.mem_coe.2 (hSfin_sub Sbits (Finset.mem_coe.1 ht))
        · exact hC.2.1 x ht,
        fun i hi k hk => ?_⟩
      obtain ⟨hpos, hdiv, hmod⟩ := hpos_div i k hi hk
      simp only [mcUpdateCap_eq_map, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq,
        Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem, List.length_map, List.length_range,
        hpos, List.getElem_map, List.getElem_range, hdiv, hmod, List.getD_eq_getElem _ _ hi,
        capAdd_apply]
      by_cases hia : A₀[i] = a
      · simp only [hia, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Set.mem_union,
          Finset.mem_coe]
        have hb := hbitInS_iff Sbits k hk
        unfold slotVal at hb
        rw [hC.2.2 i hi k hk, hia, hb]
      · simp only [beq_iff_eq, hia, ↓reduceIte]; exact hC.2.2 i hi k hk
    · intro a Sbits
      refine ⟨by simp [mcUpdateCap_eq_map], fun x t ht => by
        simp only [capSub_apply] at ht; split_ifs at ht with hxa
        · subst hxa; exact hC.2.1 x ht.1
        · exact hC.2.1 x ht,
        fun i hi k hk => ?_⟩
      obtain ⟨hpos, hdiv, hmod⟩ := hpos_div i k hi hk
      simp only [mcUpdateCap_eq_map, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq,
        Bool.or_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem, List.length_map,
        List.length_range, hpos, List.getElem_map, List.getElem_range, hdiv, hmod,
        List.getD_eq_getElem _ _ hi, capSub_apply]
      by_cases hia : A₀[i] = a
      · simp only [hia, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          Set.mem_sdiff, Finset.mem_coe]
        have hb := hbitInS_iff Sbits k hk
        unfold slotVal at hb
        rw [hC.2.2 i hi k hk, hia]
        exact and_congr Iff.rfl (by rw [← hb]; cases bitInS S₁ Sbits k <;> simp)
      · simp only [beq_iff_eq, hia, ↓reduceIte]; exact hC.2.2 i hi k hk
    · intro a Sbits
      refine ⟨by simp [mcUpdateCap_eq_map], fun x t ht => by
        simp only [capAssign_apply] at ht; split_ifs at ht
        · exact Finset.mem_coe.2 (hSfin_sub Sbits (Finset.mem_coe.1 ht))
        · exact hC.2.1 x ht,
        fun i hi k hk => ?_⟩
      obtain ⟨hpos, hdiv, hmod⟩ := hpos_div i k hi hk
      simp only [mcUpdateCap_eq_map, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq,
        Bool.or_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem, List.length_map,
        List.length_range, hpos, List.getElem_map, List.getElem_range, hdiv, hmod,
        List.getD_eq_getElem _ _ hi, capAssign_apply]
      by_cases hia : A₀[i] = a
      · simp only [hia, beq_self_eq_true, ↓reduceIte, Finset.mem_coe]
        exact hbitInS_iff Sbits k hk
      · simp only [beq_iff_eq, hia, ↓reduceIte]; exact hC.2.2 i hi k hk
  -- Shared helper: `idxOf true` on a one-hot list equals the hot index.
  have hchoice_oneHot : ∀ (u : Fin (M.numWorlds + 1)),
      let y : List Bool := (List.range B).map fun j => decide (j = u.val)
      y.length = B ∧
      GeneralizedGeography.choice (y.take (M.numWorlds + 1)) = u.val := by
    intro u
    refine ⟨by simp, ?_⟩
    have htake : ((List.range B).map fun j => decide (j = u.val)).take (M.numWorlds + 1) =
        (List.range (M.numWorlds + 1)).map fun j => decide (j = u.val) := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hBn]
      · intro j hj1 hj2; simp
    have hidx_eq : ∀ (l : List Bool) (k : ℕ) (hk : k < l.length), l[k] = true →
        (∀ j (hj : j < k), l[j]'(by omega) = false) → l.idxOf true = k := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons b tl ih =>
        intro k hk hlk hlt
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero] at hlk
          subst hlk; simp [List.idxOf_cons_self]
        | succ k' =>
          have hb : b = false := hlt 0 (Nat.zero_lt_succ _)
          subst hb
          rw [List.idxOf_cons_ne _ (by decide)]
          exact congrArg (· + 1) (ih k' (by simpa using hk) (by simpa using hlk)
            (fun j hj => by simpa using hlt (j + 1) (Nat.succ_lt_succ hj)))
    change (((List.range B).map fun j => decide (j = u.val)).take (M.numWorlds + 1)).idxOf true =
      u.val
    rw [htake]
    exact hidx_eq _ u.val (by simp [u.isLt]) (by simp)
      (fun j hj => by simp [Nat.ne_of_lt hj])
  -- Shared modal helper for tags 3, 4, 5, 6, 7.
  have hmodal : ∀ (t : FinToken) (φ : FinFormula) (r' : ℕ) (pre suf : List FinToken)
      (w : Fin (M.numWorlds + 1)) (pol : Bool) (c : List Bool) (C : ℕ → Set ℕ)
      (R : Fin (M.numWorlds + 1) → Prop) (acc : ℕ → Bool),
      (∀ u : Fin (M.numWorlds + 1), acc u.val = true ↔ R u) →
      (∀ z : List Bool,
        ((GeneralizedGeography.blocks B (r' + 1) z).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (t :: φ.tokens) ++ suf) B)
          (none, pre.length, w.val, pol, c)).1.getD false =
        ((GeneralizedGeography.blocks B r' (z.drop (2 * B))).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (t :: φ.tokens) ++ suf) B)
          (let y := GeneralizedGeography.moverBits B (!pol) z
           let u := GeneralizedGeography.choice (y.take (M.numWorlds + 1))
           if decide (u < M.numWorlds + 1) && acc u then (none, pre.length + 1, u, pol, c)
           else (some pol, pre.length, w.val, pol, c))).1.getD false) →
      (∀ u : Fin (M.numWorlds + 1),
        Alternation true (List.replicate (2 * B * r') 1)
          (fun rest => ((GeneralizedGeography.blocks B r' rest).foldl
            (mcStepBlock M A₀ S₁ ((pre ++ [t]) ++ φ.tokens ++ suf) B)
            (none, (pre ++ [t]).length, u.val, pol, c)).1.getD false = true) ↔
        if pol then SatisfiesBounded (insert s' (insert s S₁.toFinset))
            { M.toModel with cap := C } u φ.toFormula
        else ¬ SatisfiesBounded (insert s' (insert s S₁.toFinset))
            { M.toModel with cap := C } u φ.toFormula) →
      (Alternation true (List.replicate (2 * B * (r' + 1)) 1)
          (fun z => ((GeneralizedGeography.blocks B (r' + 1) z).foldl
            (mcStepBlock M A₀ S₁ (pre ++ (t :: φ.tokens) ++ suf) B)
            (none, pre.length, w.val, pol, c)).1.getD false = true) ↔
        if pol then ∀ u, R u → SatisfiesBounded (insert s' (insert s S₁.toFinset))
            { M.toModel with cap := C } u φ.toFormula
        else ¬ ∀ u, R u → SatisfiesBounded (insert s' (insert s S₁.toFinset))
            { M.toModel with cap := C } u φ.toFormula) := by
    intro t φ r' pre suf w pol c C R acc hacc hstep hih
    have hsplit : List.replicate (2 * B * (r' + 1)) 1 =
        List.replicate (2 * B) 1 ++ List.replicate (2 * B * r') 1 := by
      rw [← List.replicate_add]; congr 1; ring
    have hpre : pre ++ (t :: φ.tokens) ++ suf = (pre ++ [t]) ++ φ.tokens ++ suf := by
      simp [List.append_assoc]
    have hlen : (pre ++ [t]).length = pre.length + 1 := by simp
    rw [hsplit]
    simp only [hstep]
    cases pol <;> simp only [Bool.not_false, Bool.not_true]
    · rw [GeneralizedGeography.alternation_moverBits_true (B := B) (F := fun y rest =>
        ((GeneralizedGeography.blocks B r' rest).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (t :: φ.tokens) ++ suf) B)
          (let u := GeneralizedGeography.choice (y.take (M.numWorlds + 1))
           if decide (u < M.numWorlds + 1) && acc u then (none, pre.length + 1, u, false, c)
           else (some false, pre.length, w.val, false, c))).1.getD false = true)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨y, -, hy⟩
        split_ifs at hy with hc
        · obtain ⟨hu, ha⟩ := Bool.and_eq_true_iff.1 hc
          have hu' : GeneralizedGeography.choice (y.take (M.numWorlds + 1)) < M.numWorlds + 1 :=
            of_decide_eq_true hu
          rw [hpre, ← hlen] at hy
          have hnsat := (hih ⟨_, hu'⟩).1 hy
          simp only [Bool.false_eq_true, ↓reduceIte] at hnsat
          exact fun hall => hnsat (hall ⟨_, hu'⟩ ((hacc ⟨_, hu'⟩).1 ha))
        · simp [hfold_some, alternation_const] at hy
      · intro hnot
        push Not at hnot
        obtain ⟨u, hRu, hnsat⟩ := hnot
        obtain ⟨hylen, hch⟩ := hchoice_oneHot u
        refine ⟨_, hylen, ?_⟩
        rw [hch]
        have hc : (decide (u.val < M.numWorlds + 1) && acc u.val) = true := by
          simp [u.isLt, (hacc u).2 hRu]
        simp only [hc, ↓reduceIte, hpre, ← hlen]
        exact (hih u).2 (by simpa using hnsat)
    · rw [GeneralizedGeography.alternation_moverBits_false (B := B) (F := fun y rest =>
        ((GeneralizedGeography.blocks B r' rest).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (t :: φ.tokens) ++ suf) B)
          (let u := GeneralizedGeography.choice (y.take (M.numWorlds + 1))
           if decide (u < M.numWorlds + 1) && acc u then (none, pre.length + 1, u, true, c)
           else (some true, pre.length, w.val, true, c))).1.getD false = true)]
      simp only [↓reduceIte]
      constructor
      · intro hall u hRu
        obtain ⟨hylen, hch⟩ := hchoice_oneHot u
        have hy := hall _ hylen
        rw [hch] at hy
        have hc : (decide (u.val < M.numWorlds + 1) && acc u.val) = true := by
          simp [u.isLt, (hacc u).2 hRu]
        simp only [hc, ↓reduceIte, hpre, ← hlen] at hy
        exact (by simpa using (hih u).1 hy)
      · intro hall y _
        split_ifs with hc
        · obtain ⟨hu, ha⟩ := Bool.and_eq_true_iff.1 hc
          have hu' : GeneralizedGeography.choice (y.take (M.numWorlds + 1)) < M.numWorlds + 1 :=
            of_decide_eq_true hu
          rw [hpre, ← hlen]
          exact (hih ⟨_, hu'⟩).2 (by simpa using hall ⟨_, hu'⟩ ((hacc ⟨_, hu'⟩).1 ha))
        · simp [hfold_some, alternation_const]
  -- Shared quantifier helper for tags 12, 13, 14.
  have hquant : ∀ (t : FinToken) (φ : FinFormula) (r' : ℕ) (pre suf : List FinToken)
      (w : Fin (M.numWorlds + 1)) (pol : Bool) (c : List Bool) (C : ℕ → Set ℕ)
      (upd : Set ℕ → (ℕ → Set ℕ)),
      (∀ Sbits : List Bool,
        PoolCapAgrees A₀ S₁ s s' (mcUpdateCap A₀ S₁ c t Sbits) (upd (mkSfin Sbits : Set ℕ))) →
      (∀ z : List Bool,
        ((GeneralizedGeography.blocks B (r' + 1) z).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (t :: φ.tokens) ++ suf) B)
          (none, pre.length, w.val, pol, c)).1.getD false =
        ((GeneralizedGeography.blocks B r' (z.drop (2 * B))).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (t :: φ.tokens) ++ suf) B)
          (let Sbits := (GeneralizedGeography.moverBits B (!pol) z).take (mcPoolWidth S₁)
           if Sbits.any id then (none, pre.length + 1, w.val, pol, mcUpdateCap A₀ S₁ c t Sbits)
           else (some pol, pre.length, w.val, pol, c))).1.getD false) →
      (∀ (c' : List Bool) (C' : ℕ → Set ℕ), PoolCapAgrees A₀ S₁ s s' c' C' →
        (Alternation true (List.replicate (2 * B * r') 1)
          (fun rest => ((GeneralizedGeography.blocks B r' rest).foldl
            (mcStepBlock M A₀ S₁ ((pre ++ [t]) ++ φ.tokens ++ suf) B)
            (none, (pre ++ [t]).length, w.val, pol, c')).1.getD false = true) ↔
        if pol then SatisfiesBounded (insert s' (insert s S₁.toFinset))
            { M.toModel with cap := C' } w φ.toFormula
        else ¬ SatisfiesBounded (insert s' (insert s S₁.toFinset))
            { M.toModel with cap := C' } w φ.toFormula)) →
      (Alternation true (List.replicate (2 * B * (r' + 1)) 1)
          (fun z => ((GeneralizedGeography.blocks B (r' + 1) z).foldl
            (mcStepBlock M A₀ S₁ (pre ++ (t :: φ.tokens) ++ suf) B)
            (none, pre.length, w.val, pol, c)).1.getD false = true) ↔
        if pol then ∀ S : Finset ℕ, S.Nonempty → S ⊆ insert s' (insert s S₁.toFinset) →
            SatisfiesBounded (insert s' (insert s S₁.toFinset))
              { M.toModel with cap := upd (S : Set ℕ) } w φ.toFormula
        else ¬ ∀ S : Finset ℕ, S.Nonempty → S ⊆ insert s' (insert s S₁.toFinset) →
            SatisfiesBounded (insert s' (insert s S₁.toFinset))
              { M.toModel with cap := upd (S : Set ℕ) } w φ.toFormula) := by
    intro t φ r' pre suf w pol c C upd hupd hstep hih
    have hsplit : List.replicate (2 * B * (r' + 1)) 1 =
        List.replicate (2 * B) 1 ++ List.replicate (2 * B * r') 1 := by
      rw [← List.replicate_add]; congr 1; ring
    have hpre : pre ++ (t :: φ.tokens) ++ suf = (pre ++ [t]) ++ φ.tokens ++ suf := by
      simp [List.append_assoc]
    have hlen : (pre ++ [t]).length = pre.length + 1 := by simp
    rw [hsplit]
    simp only [hstep]
    cases pol <;> simp only [Bool.not_false, Bool.not_true]
    · rw [GeneralizedGeography.alternation_moverBits_true (B := B) (F := fun y rest =>
        ((GeneralizedGeography.blocks B r' rest).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (t :: φ.tokens) ++ suf) B)
          (let Sbits := y.take (mcPoolWidth S₁)
           if Sbits.any id then (none, pre.length + 1, w.val, false, mcUpdateCap A₀ S₁ c t Sbits)
           else (some false, pre.length, w.val, false, c))).1.getD false = true)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨y, hylen, hy⟩
        have htlen : (y.take (mcPoolWidth S₁)).length = mcPoolWidth S₁ := by
          simp [hylen, Nat.min_eq_left hBW]
        split_ifs at hy with hany
        · rw [hpre, ← hlen] at hy
          have hnsat := (hih _ _ (hupd _)).1 hy
          simp only [Bool.false_eq_true, ↓reduceIte] at hnsat
          exact fun hall => hnsat (hall (mkSfin (y.take (mcPoolWidth S₁)))
            ((hSfin_ne _ htlen).1 hany) (hSfin_sub _))
        · simp [hfold_some, alternation_const] at hy
      · intro hnot
        push Not at hnot
        obtain ⟨S, hSne, hSsub, hnsat⟩ := hnot
        obtain ⟨y, hylen, hyS⟩ := hSfin_surj S hSsub
        refine ⟨y, hylen, ?_⟩
        have htlen : (y.take (mcPoolWidth S₁)).length = mcPoolWidth S₁ := by
          simp [hylen, Nat.min_eq_left hBW]
        have hany : (y.take (mcPoolWidth S₁)).any id = true :=
          (hSfin_ne _ htlen).2 (hyS.symm ▸ hSne)
        simp only [hany, ↓reduceIte, hpre, ← hlen]
        have hih' := hih _ _ (hupd (y.take (mcPoolWidth S₁)))
        rw [hyS] at hih'
        exact hih'.2 (by simpa using hnsat)
    · rw [GeneralizedGeography.alternation_moverBits_false (B := B) (F := fun y rest =>
        ((GeneralizedGeography.blocks B r' rest).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (t :: φ.tokens) ++ suf) B)
          (let Sbits := y.take (mcPoolWidth S₁)
           if Sbits.any id then (none, pre.length + 1, w.val, true, mcUpdateCap A₀ S₁ c t Sbits)
           else (some true, pre.length, w.val, true, c))).1.getD false = true)]
      simp only [↓reduceIte]
      constructor
      · intro hall S hSne hSsub
        obtain ⟨y, hylen, hyS⟩ := hSfin_surj S hSsub
        have hy := hall y hylen
        have htlen : (y.take (mcPoolWidth S₁)).length = mcPoolWidth S₁ := by
          simp [hylen, Nat.min_eq_left hBW]
        have hany : (y.take (mcPoolWidth S₁)).any id = true :=
          (hSfin_ne _ htlen).2 (hyS.symm ▸ hSne)
        simp only [hany, ↓reduceIte, hpre, ← hlen] at hy
        have hih' := hih _ _ (hupd (y.take (mcPoolWidth S₁)))
        rw [hyS] at hih'
        exact (by simpa using hih'.1 hy)
      · intro hall y hylen
        have htlen : (y.take (mcPoolWidth S₁)).length = mcPoolWidth S₁ := by
          simp [hylen, Nat.min_eq_left hBW]
        split_ifs with hany
        · rw [hpre, ← hlen]
          exact (hih _ _ (hupd _)).2 (by
            simpa using hall (mkSfin (y.take (mcPoolWidth S₁)))
              ((hSfin_ne _ htlen).1 hany) (hSfin_sub _))
        · simp [hfold_some, alternation_const]
  have halt_drop : ∀ (ns : List ℕ) (P : List Bool → Prop),
      Alternation true (List.replicate (2 * B) 1 ++ ns) (fun z => P (z.drop (2 * B))) ↔
        Alternation true ns P := by
    intro ns P
    rw [GeneralizedGeography.alternation_moverBits_true (B := B) (F := fun _ rest => P rest)]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨List.replicate B false, List.length_replicate .., h⟩⟩
  -- Now prove by structural induction on `ψ`!
  intro ψ
  induction ψ with
  | atom p =>
    intro r pre suf w pol c C hr _ _
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hsplit : List.replicate (2 * B * (r' + 1)) 1 =
        List.replicate (2 * B) 1 ++ List.replicate (2 * B * r') 1 := by
      rw [← List.replicate_add]; congr 1; ring
    rw [hsplit]
    have hstep : ∀ z : List Bool,
        ((GeneralizedGeography.blocks B (r' + 1) z).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (FinFormula.atom p).tokens ++ suf) B)
          (none, pre.length, w.val, pol, c)).1.getD false =
        ((M.vals.any fun q => q.1 == w.val && q.2.contains p) == pol) := by
      intro z
      simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, FinFormula.tokens_atom, mcNextMove_eq_ite, hget_head]
      simp [hfold_some]
    simp only [hstep, alternation_const]
    have hval : (M.vals.any fun q => q.1 == w.val && q.2.contains p) = true ↔
        p ∈ M.toModel.val w := by
      simp only [FinModel.toModel_val_eq, Set.mem_ofPred_eq, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq]
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte, FinFormula.toFormula_atom, satisfiesBounded_atom,
        ← hval]
      cases M.vals.any (fun q => q.1 == w.val && q.2.contains p) <;> simp
    · simp only [↓reduceIte, FinFormula.toFormula_atom, satisfiesBounded_atom, ← hval, beq_true]
  | neg φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hsplit : List.replicate (2 * B * (r' + 1)) 1 =
        List.replicate (2 * B) 1 ++ List.replicate (2 * B * r') 1 := by
      rw [← List.replicate_add]; congr 1; ring
    rw [hsplit]
    have hstep : ∀ z : List Bool,
        ((GeneralizedGeography.blocks B (r' + 1) z).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (FinFormula.neg φ).tokens ++ suf) B)
          (none, pre.length, w.val, pol, c)).1.getD false =
        ((GeneralizedGeography.blocks B r' (z.drop (2 * B))).foldl
          (mcStepBlock M A₀ S₁ ((pre ++ [(1, 0, 0, [])]) ++ φ.tokens ++ suf) B)
          (none, (pre ++ [(1, 0, 0, [])]).length, w.val, !pol, c)).1.getD false := by
      intro z
      simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, FinFormula.tokens_neg, mcNextMove_eq_ite, hget_head]
      simp [List.append_assoc]
    simp only [hstep]
    have hdrop := halt_drop (List.replicate (2 * B * r') 1) (fun rest =>
      ((GeneralizedGeography.blocks B r' rest).foldl
        (mcStepBlock M A₀ S₁ ((pre ++ [(1, 0, 0, [])]) ++ φ.tokens ++ suf) B)
        (none, (pre ++ [(1, 0, 0, [])]).length, w.val, !pol, c)).1.getD false = true)
    rw [hdrop, ih r' (pre ++ [(1, 0, 0, [])]) suf w (!pol) c C
      (by simp at hr; omega)
      (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) hC]
    cases pol <;> simp [satisfiesBounded_neg]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hsplit : List.replicate (2 * B * (r' + 1)) 1 =
        List.replicate (2 * B) 1 ++ List.replicate (2 * B * r') 1 := by
      rw [← List.replicate_add]; congr 1; ring
    rw [hsplit]
    have hact : mcActivePlayer (pre ++ (FinFormula.imp φ₁ φ₂).tokens ++ suf) pre.length pol =
      pol := by
      simp only [mcActivePlayer_eq_ite]; simp only [FinFormula.tokens_imp, hget_head]; simp
    have hstep : ∀ z : List Bool,
        ((GeneralizedGeography.blocks B (r' + 1) z).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (FinFormula.imp φ₁ φ₂).tokens ++ suf) B)
          (none, pre.length, w.val, pol, c)).1.getD false =
        ((GeneralizedGeography.blocks B r' (z.drop (2 * B))).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (FinFormula.imp φ₁ φ₂).tokens ++ suf) B)
          (if (GeneralizedGeography.moverBits B pol z).headD false then
            (none, pre.length + 1 + φ₁.tokens.length, w.val, pol, c)
          else (none, pre.length + 1, w.val, !pol, c))).1.getD false := by
      intro z
      simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, hact, hmover_take, mcNextMove_eq_ite]
      simp only [FinFormula.tokens_imp, hget_head]
      rw [show pre ++ ((2, 0, 0, []) :: (φ₁.tokens ++ φ₂.tokens)) ++ suf =
        pre ++ (FinFormula.imp φ₁ φ₂).tokens ++ suf from rfl, rightChildPos_imp]
      simp
    simp only [hstep]
    have hpre1 : pre ++ (FinFormula.imp φ₁ φ₂).tokens ++ suf =
        (pre ++ [(2, 0, 0, [])]) ++ φ₁.tokens ++ (φ₂.tokens ++ suf) := by
      simp [List.append_assoc]
    have hpre2 : pre ++ (FinFormula.imp φ₁ φ₂).tokens ++ suf =
        (pre ++ [(2, 0, 0, [])] ++ φ₁.tokens) ++ φ₂.tokens ++ suf := by
      simp [List.append_assoc]
    have hlen1 : (pre ++ [(2, 0, 0, [])]).length = pre.length + 1 := by simp
    have hlen2 : (pre ++ [(2, 0, 0, [])] ++ φ₁.tokens).length =
      pre.length + 1 + φ₁.tokens.length := by
      simp; omega
    have hih1 := ih₁ r' (pre ++ [(2, 0, 0, [])]) (φ₂.tokens ++ suf) w (!pol) c C
      (by simp at hr; omega)
      (fun t ht => hpool t (List.mem_cons_of_mem _ (List.mem_append_left _ ht))) hC
    have hih2 := ih₂ r' (pre ++ [(2, 0, 0, [])] ++ φ₁.tokens) suf w pol c C
      (by simp at hr; omega)
      (fun t ht => hpool t (List.mem_cons_of_mem _ (List.mem_append_right _ ht))) hC
    have hBpos : 0 < B := by have := hBn; omega
    cases pol <;> simp only [Bool.not_false, Bool.not_true] at hih1 hih2 ⊢
    · rw [GeneralizedGeography.alternation_moverBits_false (B := B) (F := fun y rest =>
        ((GeneralizedGeography.blocks B r' rest).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (FinFormula.imp φ₁ φ₂).tokens ++ suf) B)
          (if y.headD false then (none, pre.length + 1 + φ₁.tokens.length, w.val, false, c)
          else (none, pre.length + 1, w.val, true, c))).1.getD false = true)]
      simp only [Bool.false_eq_true, ↓reduceIte] at hih1 hih2 ⊢
      constructor
      · intro hall
        have h1 := hall (List.replicate B false) (List.length_replicate ..)
        have h2 := hall (List.replicate B true) (List.length_replicate ..)
        have hf0 : (List.replicate B false).headD false = false := by
          cases B with | zero => omega | succ _ => rfl
        have ht0 : (List.replicate B true).headD false = true := by
          cases B with | zero => omega | succ _ => rfl
        rw [hf0] at h1; rw [ht0] at h2
        simp only [Bool.false_eq_true, ↓reduceIte, ← hlen1, hpre1] at h1
        simp only [↓reduceIte, ← hlen2, hpre2] at h2
        rw [hih1] at h1; rw [hih2] at h2
        exact fun h => h2 (h h1)
      · intro hnot y _
        by_cases hy : y.headD false = true
        · simp only [hy, ↓reduceIte, ← hlen2, hpre2]
          rw [hih2]; exact fun h2 => hnot fun _ => h2
        · simp only [hy, Bool.false_eq_true, ↓reduceIte, ← hlen1, hpre1]
          rw [hih1]; by_contra h1; exact hnot (fun h => absurd h h1)
    · rw [GeneralizedGeography.alternation_moverBits_true (B := B) (F := fun y rest =>
        ((GeneralizedGeography.blocks B r' rest).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (FinFormula.imp φ₁ φ₂).tokens ++ suf) B)
          (if y.headD false then (none, pre.length + 1 + φ₁.tokens.length, w.val, true, c)
          else (none, pre.length + 1, w.val, false, c))).1.getD false = true)]
      simp only [Bool.false_eq_true, ↓reduceIte] at hih1 hih2 ⊢
      constructor
      · rintro ⟨y, -, hy⟩
        by_cases hb : y.headD false = true
        · simp only [hb, ↓reduceIte, ← hlen2, hpre2] at hy
          rw [hih2] at hy; exact fun _ => hy
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, ← hlen1, hpre1] at hy
          rw [hih1] at hy; exact fun h => absurd h hy
      · intro himp
        by_cases h1 : SatisfiesBounded (insert s' (insert s S₁.toFinset))
            { M.toModel with cap := C } w φ₁.toFormula
        · refine ⟨List.replicate B true, List.length_replicate .., ?_⟩
          have ht0 : (List.replicate B true).headD false = true := by
            cases B with | zero => omega | succ _ => rfl
          simp only [ht0, ↓reduceIte, ← hlen2, hpre2]
          exact hih2.2 (himp h1)
        · refine ⟨List.replicate B false, List.length_replicate .., ?_⟩
          have hf0 : (List.replicate B false).headD false = false := by
            cases B with | zero => omega | succ _ => rfl
          simp only [hf0, Bool.false_eq_true, ↓reduceIte, ← hlen1, hpre1]
          exact hih1.2 h1
  | know a φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have ha : a ∈ A₀ := (hpool _ List.mem_cons_self).1 a (by simp [mcTokenAgents_eq_match])
    refine hmodal (3, a, 0, []) φ r' pre suf w pol c C (fun u => C a ⊆ M.toModel.edge w u)
      (fun u => mcCapSubEdge M A₀ S₁ c a w.val u) (hcapSub_iff hC ha w)
      (fun z => by
        simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, mcActivePlayer_eq_ite, hget_head, hmover_take,
            mcNextMove_eq_ite]
        by_cases hlt : GeneralizedGeography.choice
            ((GeneralizedGeography.moverBits B (!pol) z).take (M.numWorlds + 1)) <
            M.numWorlds + 1 <;>
          simp [hlt])
      (fun u => ih r' (pre ++ [(3, a, 0, [])]) suf u pol c C
        (by simp at hr; omega)
        (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) hC)
  | common G φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hG : ∀ a ∈ G.1 :: G.2, a ∈ A₀ := fun a ha =>
      (hpool _ List.mem_cons_self).1 a (by simp [mcTokenAgents_eq_match, ha])
    let n := M.numWorlds + 1
    let R : Fin n → Fin n → Prop := fun x y =>
      ∃ a ∈ (insert G.1 G.2.toFinset : Finset ℕ), C a ⊆ M.toModel.edge x y
    let adj := (List.range (n * n)).map fun p =>
      (G.1 :: G.2).any fun a => mcCapSubEdge M A₀ S₁ c a (p / n) (p % n)
    have hadj : ∀ x y : Fin n, adj.getD (x.val * n + y.val) false = true ↔ R x y := by
      intro x y
      have hpos : x.val * n + y.val < n * n := by
        have : (x.val + 1) * n ≤ n * n := Nat.mul_le_mul_right _ x.isLt
        have hmul : (x.val + 1) * n = x.val * n + n := by ring
        omega
      have hdiv : (x.val * n + y.val) / n = x.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt y.isLt, add_zero]
      have hmod : (x.val * n + y.val) % n = y.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
      simp only [adj, List.getD_eq_getElem, List.length_map, List.length_range, hpos,
        List.getElem_map,
        List.getElem_range, hdiv, hmod, List.any_eq_true, R, Finset.mem_insert, List.mem_toFinset]
      exact ⟨fun ⟨a, ha, hs⟩ => ⟨a, by simpa [List.mem_cons] using ha,
          (hcapSub_iff hC (hG a ha) x y).1 hs⟩,
        fun ⟨a, ha, hs⟩ => ⟨a, by simpa [List.mem_cons] using ha,
          (hcapSub_iff hC (hG a (by simpa [List.mem_cons] using ha)) x y).2 hs⟩⟩
    have htc := (transClosure_iff (R := R) (by simp [adj]) hadj).2 w
    simp only [FinFormula.tokens_common, FinFormula.toFormula_common, satisfiesBounded_common,
      List.toFinset_cons]
    refine hmodal (4, G.1, 0, G.2) φ r' pre suf w pol c C (fun u => Relation.TransGen R w u)
      (fun u => (transClosure n adj).getD (w.val * n + u) false) htc
      (fun z => by
        simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, mcActivePlayer_eq_ite, hget_head, hmover_take,
            mcNextMove_eq_ite]
        by_cases hlt : GeneralizedGeography.choice
            ((GeneralizedGeography.moverBits B (!pol) z).take (M.numWorlds + 1)) <
            M.numWorlds + 1 <;>
          simp [n, adj, hlt])
      (fun u => ih r' (pre ++ [(4, G.1, 0, G.2)]) suf u pol c C
        (by simp at hr; omega)
        (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) hC)
  | distrib G φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hG : ∀ a ∈ G.1 :: G.2, a ∈ A₀ := fun a ha =>
      (hpool _ List.mem_cons_self).1 a (by simp [mcTokenAgents_eq_match, ha])
    simp only [FinFormula.tokens_distrib, FinFormula.toFormula_distrib, satisfiesBounded_distrib,
      List.toFinset_cons]
    refine hmodal (5, G.1, 0, G.2) φ r' pre suf w pol c C
      (fun u => (⋃ a ∈ (insert G.1 G.2.toFinset : Finset ℕ), C a) ⊆ M.toModel.edge w u)
      (fun u => (G.1 :: G.2).all fun a => mcCapSubEdge M A₀ S₁ c a w.val u)
      (fun u => by
        simp only [List.all_eq_true, Set.iUnion_subset_iff, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun h a ha => (hcapSub_iff hC (hG a (by simpa [List.mem_cons] using ha)) w u).1
            (h a (by simpa [List.mem_cons] using ha)),
          fun h a ha => (hcapSub_iff hC (hG a ha) w u).2
            (h a (by simpa [List.mem_cons] using ha))⟩)
      (fun z => by
        simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, mcActivePlayer_eq_ite, hget_head, hmover_take,
            mcNextMove_eq_ite]
        by_cases hlt : GeneralizedGeography.choice
            ((GeneralizedGeography.moverBits B (!pol) z).take (M.numWorlds + 1)) <
            M.numWorlds + 1 <;>
          simp [hlt])
      (fun u => ih r' (pre ++ [(5, G.1, 0, G.2)]) suf u pol c C
        (by simp at hr; omega)
        (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) hC)
  | everybody G φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hG : ∀ a ∈ G.1 :: G.2, a ∈ A₀ := fun a ha =>
      (hpool _ List.mem_cons_self).1 a (by simp [mcTokenAgents_eq_match, ha])
    have hm := hmodal (6, G.1, 0, G.2) φ r' pre suf w pol c C
      (fun u => ∃ a ∈ (insert G.1 G.2.toFinset : Finset ℕ), C a ⊆ M.toModel.edge w u)
      (fun u => (G.1 :: G.2).any fun a => mcCapSubEdge M A₀ S₁ c a w.val u)
      (fun u => by
        simp only [List.any_eq_true, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun ⟨a, ha, hs⟩ => ⟨a, by simpa [List.mem_cons] using ha,
            (hcapSub_iff hC (hG a ha) w u).1 hs⟩,
          fun ⟨a, ha, hs⟩ => ⟨a, by simpa [List.mem_cons] using ha,
            (hcapSub_iff hC (hG a (by simpa [List.mem_cons] using ha)) w u).2 hs⟩⟩)
      (fun z => by
        simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, mcActivePlayer_eq_ite, hget_head, hmover_take,
            mcNextMove_eq_ite]
        by_cases hlt : GeneralizedGeography.choice
            ((GeneralizedGeography.moverBits B (!pol) z).take (M.numWorlds + 1)) <
            M.numWorlds + 1 <;>
          simp [hlt])
      (fun u => ih r' (pre ++ [(6, G.1, 0, G.2)]) suf u pol c C
        (by simp at hr; omega)
        (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) hC)
    simp only [FinFormula.tokens_everybody]
    rw [hm]
    have hswap : (∀ u, (∃ a ∈ (insert G.1 G.2.toFinset : Finset ℕ), C a ⊆ M.toModel.edge w u) →
          SatisfiesBounded (insert s' (insert s S₁.toFinset))
            { M.toModel with cap := C } u φ.toFormula) ↔
        (∀ a ∈ (insert G.1 G.2.toFinset : Finset ℕ), ∀ u, C a ⊆ M.toModel.edge w u →
          SatisfiesBounded (insert s' (insert s S₁.toFinset))
            { M.toModel with cap := C } u φ.toFormula) :=
      ⟨fun h a ha u hu => h u ⟨a, ha, hu⟩, fun h u ⟨a, ha, hu⟩ => h a ha u hu⟩
    simp only [FinFormula.toFormula_everybody, satisfiesBounded_everybody, List.toFinset_cons,
      hswap]
  | field G φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hG : ∀ a ∈ G.1 :: G.2, a ∈ A₀ := fun a ha =>
      (hpool _ List.mem_cons_self).1 a (by simp [mcTokenAgents_eq_match, ha])
    simp only [FinFormula.tokens_field, FinFormula.toFormula_field, satisfiesBounded_field,
      List.toFinset_cons]
    refine hmodal (7, G.1, 0, G.2) φ r' pre suf w pol c C
      (fun u => (⋂ a ∈ (insert G.1 G.2.toFinset : Finset ℕ), C a) ⊆ M.toModel.edge w u)
      (fun u => mcFieldSubEdge M A₀ S₁ c (G.1 :: G.2) w.val u)
      (hfieldSub_iff hC hG w)
      (fun z => by
        simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, mcActivePlayer_eq_ite, hget_head, hmover_take,
            mcNextMove_eq_ite]
        by_cases hlt : GeneralizedGeography.choice
            ((GeneralizedGeography.moverBits B (!pol) z).take (M.numWorlds + 1)) <
            M.numWorlds + 1 <;>
          simp [hlt])
      (fun u => ih r' (pre ++ [(7, G.1, 0, G.2)]) suf u pol c C
        (by simp at hr; omega)
        (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) hC)
  | upskill S a φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hS : ∀ t ∈ S.1 :: S.2, t ∈ S₁ := fun t ht =>
      (hpool _ List.mem_cons_self).2 t (by simp [mcTokenSkills_eq_match, ht])
    have hsplit : List.replicate (2 * B * (r' + 1)) 1 =
        List.replicate (2 * B) 1 ++ List.replicate (2 * B * r') 1 := by
      rw [← List.replicate_add]; congr 1; ring
    rw [hsplit]
    have hstep : ∀ z : List Bool,
        ((GeneralizedGeography.blocks B (r' + 1) z).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (FinFormula.upskill S a φ).tokens ++ suf) B)
          (none, pre.length, w.val, pol, c)).1.getD false =
        ((GeneralizedGeography.blocks B r' (z.drop (2 * B))).foldl
          (mcStepBlock M A₀ S₁ ((pre ++ [(8, S.1, a, S.2)]) ++ φ.tokens ++ suf) B)
          (none, (pre ++ [(8, S.1, a, S.2)]).length, w.val, pol,
            mcUpdateCap A₀ S₁ c (8, S.1, a, S.2) [])).1.getD false := by
      intro z
      simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, FinFormula.tokens_upskill, mcNextMove_eq_ite, hget_head]
      simp [List.append_assoc]
    simp only [hstep, FinFormula.toFormula_upskill, satisfiesBounded_upskill, List.toFinset_cons]
    have hdrop := halt_drop (List.replicate (2 * B * r') 1) (fun rest =>
      ((GeneralizedGeography.blocks B r' rest).foldl
        (mcStepBlock M A₀ S₁ ((pre ++ [(8, S.1, a, S.2)]) ++ φ.tokens ++ suf) B)
        (none, (pre ++ [(8, S.1, a, S.2)]).length, w.val, pol,
          mcUpdateCap A₀ S₁ c (8, S.1, a, S.2) [])).1.getD false = true)
    rw [hdrop]
    exact ih r' (pre ++ [(8, S.1, a, S.2)]) suf w pol _ _
      (by simp at hr; omega)
      (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) ((hupd_agree hC).1 S a hS)
  | downskill S a φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hS : ∀ t ∈ S.1 :: S.2, t ∈ S₁ := fun t ht =>
      (hpool _ List.mem_cons_self).2 t (by simp [mcTokenSkills_eq_match, ht])
    have hsplit : List.replicate (2 * B * (r' + 1)) 1 =
        List.replicate (2 * B) 1 ++ List.replicate (2 * B * r') 1 := by
      rw [← List.replicate_add]; congr 1; ring
    rw [hsplit]
    have hstep : ∀ z : List Bool,
        ((GeneralizedGeography.blocks B (r' + 1) z).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (FinFormula.downskill S a φ).tokens ++ suf) B)
          (none, pre.length, w.val, pol, c)).1.getD false =
        ((GeneralizedGeography.blocks B r' (z.drop (2 * B))).foldl
          (mcStepBlock M A₀ S₁ ((pre ++ [(9, S.1, a, S.2)]) ++ φ.tokens ++ suf) B)
          (none, (pre ++ [(9, S.1, a, S.2)]).length, w.val, pol,
            mcUpdateCap A₀ S₁ c (9, S.1, a, S.2) [])).1.getD false := by
      intro z
      simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, FinFormula.tokens_downskill, mcNextMove_eq_ite, hget_head]
      simp [List.append_assoc]
    simp only [hstep, FinFormula.toFormula_downskill, satisfiesBounded_downskill,
      List.toFinset_cons]
    have hdrop := halt_drop (List.replicate (2 * B * r') 1) (fun rest =>
      ((GeneralizedGeography.blocks B r' rest).foldl
        (mcStepBlock M A₀ S₁ ((pre ++ [(9, S.1, a, S.2)]) ++ φ.tokens ++ suf) B)
        (none, (pre ++ [(9, S.1, a, S.2)]).length, w.val, pol,
          mcUpdateCap A₀ S₁ c (9, S.1, a, S.2) [])).1.getD false = true)
    rw [hdrop]
    exact ih r' (pre ++ [(9, S.1, a, S.2)]) suf w pol _ _
      (by simp at hr; omega)
      (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) ((hupd_agree hC).2.1 S a hS)
  | reskill S a φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hS : ∀ t ∈ S.1 :: S.2, t ∈ S₁ := fun t ht =>
      (hpool _ List.mem_cons_self).2 t (by simp [mcTokenSkills_eq_match, ht])
    have hsplit : List.replicate (2 * B * (r' + 1)) 1 =
        List.replicate (2 * B) 1 ++ List.replicate (2 * B * r') 1 := by
      rw [← List.replicate_add]; congr 1; ring
    rw [hsplit]
    have hstep : ∀ z : List Bool,
        ((GeneralizedGeography.blocks B (r' + 1) z).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (FinFormula.reskill S a φ).tokens ++ suf) B)
          (none, pre.length, w.val, pol, c)).1.getD false =
        ((GeneralizedGeography.blocks B r' (z.drop (2 * B))).foldl
          (mcStepBlock M A₀ S₁ ((pre ++ [(10, S.1, a, S.2)]) ++ φ.tokens ++ suf) B)
          (none, (pre ++ [(10, S.1, a, S.2)]).length, w.val, pol,
            mcUpdateCap A₀ S₁ c (10, S.1, a, S.2) [])).1.getD false := by
      intro z
      simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, FinFormula.tokens_reskill, mcNextMove_eq_ite, hget_head]
      simp [List.append_assoc]
    simp only [hstep, FinFormula.toFormula_reskill, satisfiesBounded_reskill, List.toFinset_cons]
    have hdrop := halt_drop (List.replicate (2 * B * r') 1) (fun rest =>
      ((GeneralizedGeography.blocks B r' rest).foldl
        (mcStepBlock M A₀ S₁ ((pre ++ [(10, S.1, a, S.2)]) ++ φ.tokens ++ suf) B)
        (none, (pre ++ [(10, S.1, a, S.2)]).length, w.val, pol,
          mcUpdateCap A₀ S₁ c (10, S.1, a, S.2) [])).1.getD false = true)
    rw [hdrop]
    exact ih r' (pre ++ [(10, S.1, a, S.2)]) suf w pol _ _
      (by simp at hr; omega)
      (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) ((hupd_agree hC).2.2.1 S a hS)
  | learn b a φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hb : b ∈ A₀ := (hpool _ List.mem_cons_self).1 b (by simp [mcTokenAgents_eq_match])
    have hsplit : List.replicate (2 * B * (r' + 1)) 1 =
        List.replicate (2 * B) 1 ++ List.replicate (2 * B * r') 1 := by
      rw [← List.replicate_add]; congr 1; ring
    rw [hsplit]
    have hstep : ∀ z : List Bool,
        ((GeneralizedGeography.blocks B (r' + 1) z).foldl
          (mcStepBlock M A₀ S₁ (pre ++ (FinFormula.learn b a φ).tokens ++ suf) B)
          (none, pre.length, w.val, pol, c)).1.getD false =
        ((GeneralizedGeography.blocks B r' (z.drop (2 * B))).foldl
          (mcStepBlock M A₀ S₁ ((pre ++ [(11, b, a, [])]) ++ φ.tokens ++ suf) B)
          (none, (pre ++ [(11, b, a, [])]).length, w.val, pol,
            mcUpdateCap A₀ S₁ c (11, b, a, []) [])).1.getD false := by
      intro z
      simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, FinFormula.tokens_learn, mcNextMove_eq_ite, hget_head]
      simp [List.append_assoc]
    simp only [hstep, FinFormula.toFormula_learn, satisfiesBounded_learn]
    have hdrop := halt_drop (List.replicate (2 * B * r') 1) (fun rest =>
      ((GeneralizedGeography.blocks B r' rest).foldl
        (mcStepBlock M A₀ S₁ ((pre ++ [(11, b, a, [])]) ++ φ.tokens ++ suf) B)
        (none, (pre ++ [(11, b, a, [])]).length, w.val, pol,
          mcUpdateCap A₀ S₁ c (11, b, a, []) [])).1.getD false = true)
    rw [hdrop]
    exact ih r' (pre ++ [(11, b, a, [])]) suf w pol _ _
      (by simp at hr; omega)
      (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) ((hupd_agree hC).2.2.2.1 b a hb)
  | boxplus a φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    refine hquant (12, a, 0, []) φ r' pre suf w pol c C (capAdd C a)
      ((hupd_agree hC).2.2.2.2.1 a)
      (fun z => by
        simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, mcActivePlayer_eq_ite, hget_head, hmover_take,
            mcNextMove_eq_ite]
        simp)
      (fun c' C' hC' => ih r' (pre ++ [(12, a, 0, [])]) suf w pol c' C'
        (by simp at hr; omega)
        (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) hC')
  | boxminus a φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    refine hquant (13, a, 0, []) φ r' pre suf w pol c C (capSub C a)
      ((hupd_agree hC).2.2.2.2.2.1 a)
      (fun z => by
        simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, mcActivePlayer_eq_ite, hget_head, hmover_take,
            mcNextMove_eq_ite]
        simp)
      (fun c' C' hC' => ih r' (pre ++ [(13, a, 0, [])]) suf w pol c' C'
        (by simp at hr; omega)
        (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) hC')
  | box a φ ih =>
    intro r pre suf w pol c C hr hpool hC
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    refine hquant (14, a, 0, []) φ r' pre suf w pol c C (capAssign C a)
      ((hupd_agree hC).2.2.2.2.2.2 a)
      (fun z => by
        simp only [hblocks_succ, List.foldl_cons, mcStepBlock_eq_ite, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, mcActivePlayer_eq_ite, hget_head, hmover_take,
            mcNextMove_eq_ite]
        simp)
      (fun c' C' hC' => ih r' (pre ++ [(14, a, 0, [])]) suf w pol c' C'
        (by simp at hr; omega)
        (fun t ht => hpool t (List.mem_cons_of_mem _ ht)) hC')


end Papers.arxiv_2410_22763
