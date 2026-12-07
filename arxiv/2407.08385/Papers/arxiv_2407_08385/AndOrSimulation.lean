module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.Defs
import CslibFrontier.Computability.QueryComplexity.Threshold
import Mathlib.Tactic.Linarith

/-!
# Simulating `AND_2` and `OR_2` from general Boolean base functions

This module proves the combinatorial structure lemmas of Section 4.1 of the source paper:

* **Lemma 4.2** (`lemma_4_2_structure_boolean`): every Boolean function `h : {0,1}^t → {0,1}`
  (`t ≥ 2`) depending on all `t` variables other than `PARITY` and `¬PARITY` admits a minimal
  sensitive block of size `2`.
* **Claim 4.3** (`claim_4_3_counterexample_and2`, `claim_4_3_monotone_repaired`): `AND_2` refutes
  the literal strict-inequality phrasing `weight > 2`, and the repaired condition (`weight ≥ 2`)
  characterizes `OR_t` among monotone functions depending on all variables.
* **Lemma 4.1** (`lemma_4_1_simulate_and_or`): every `h : {0,1}^t → {0,1}` (`t ≥ 2`) depending on
  all variables and not equal to `PARITY`, `¬PARITY`, `OR_t`, or `AND_t` simulates both `AND_2` and
  `OR_2` as restrictions of `h^k` for some `1 ≤ k ≤ 3`.

## Main definitions

* `Papers.arxiv_2407_08385.IsMonotone`: coordinatewise monotonicity of a Boolean function.
* `Papers.arxiv_2407_08385.IsMinimalOneInput`: minimal `1`-inputs of a Boolean function.

## Main results

* `Papers.arxiv_2407_08385.lemma_4_2_structure_boolean`: Lemma 4.2.
* `Papers.arxiv_2407_08385.claim_4_3_counterexample_and2`,
  `Papers.arxiv_2407_08385.claim_4_3_monotone_repaired`: Claim 4.3.
* `Papers.arxiv_2407_08385.lemma_4_1_simulate_and_or`: Lemma 4.1.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

/-- Single-bit flip at coordinate `i`, definitionally matching `IsSensitiveCoord`. -/
private abbrev flipBit {t : ℕ} (x : BitString t) (i : Fin t) : BitString t :=
  Function.update x i (!x i)

private theorem flipBit_self {t : ℕ} (x : BitString t) (i : Fin t) :
    flipBit (flipBit x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

/-! ### Lemma 4.2: Minimal sensitive blocks of size 2 -/

private theorem flipBlock_pair_minimal_iff {t : ℕ} (h : BooleanFunction t) (x : BitString t)
    {i j : Fin t} (hij : i ≠ j) :
    IsMinimalSensitiveBlock h x {i, j} ↔
      h (flipBlock {i, j} x) ≠ h x ∧ h (flipBlock {i} x) = h x ∧ h (flipBlock {j} x) = h x := by
  constructor
  · rintro ⟨hflip, hmin⟩
    refine ⟨hflip, not_not.mp (hmin {i} ?_), not_not.mp (hmin {j} ?_)⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨by simp, fun heq => hij ?_⟩
      have hj : j ∈ ({i} : Finset (Fin t)) := heq ▸ by simp
      exact (Finset.mem_singleton.1 hj).symm
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨by simp, fun heq => hij ?_⟩
      have hi : i ∈ ({j} : Finset (Fin t)) := heq ▸ by simp
      exact Finset.mem_singleton.1 hi
  · rintro ⟨hflip, hi, hj⟩
    refine ⟨hflip, fun T hT => not_not.mpr ?_⟩
    have hsub : T ⊆ {i, j} := hT.1
    have hne : T ≠ {i, j} := ne_of_lt hT
    by_cases him : i ∈ T <;> by_cases hjm : j ∈ T
    · exfalso; apply hne
      ext k; simp only [mem_insert, mem_singleton]
      exact ⟨fun hk => by simpa using hsub hk, fun hk => hk.elim (· ▸ him) (· ▸ hjm)⟩
    · have hTeq : T = {i} := by
        ext k; simp only [mem_singleton]
        refine ⟨fun hk => ?_, fun hk => hk ▸ him⟩
        have := hsub hk; simp only [mem_insert, mem_singleton] at this
        exact this.resolve_right fun hkj => hjm (hkj ▸ hk)
      rw [hTeq]; exact hi
    · have hTeq : T = {j} := by
        ext k; simp only [mem_singleton]
        refine ⟨fun hk => ?_, fun hk => hk ▸ hjm⟩
        have := hsub hk; simp only [mem_insert, mem_singleton] at this
        exact this.resolve_left fun hki => him (hki ▸ hk)
      rw [hTeq]; exact hj
    · have hTeq : T = ∅ := by
        ext k; simp only [notMem_empty, iff_false]
        intro hk
        have := hsub hk; simp only [mem_insert, mem_singleton] at this
        exact this.elim (fun hki => him (hki ▸ hk)) (fun hkj => hjm (hkj ▸ hk))
      rw [hTeq, flipBlock_empty]

private theorem exists_adj_diff_bool {t : ℕ} (P : BitString t → Bool)
    {u v : BitString t} (huv : P u ≠ P v) :
    ∃ (a : BitString t) (j : Fin t), P a ≠ P (flipBit a j) ∧ P a = P u := by
  classical
  have key : ∀ k : ℕ, ∀ u v : BitString t,
      #{i : Fin t | u i ≠ v i} = k → P u ≠ P v →
      ∃ (a : BitString t) (j : Fin t), P a ≠ P (flipBit a j) ∧ P a = P u := by
    intro k
    induction k with
    | zero =>
      intro u v hk hne
      have heq : u = v := by
        funext i
        by_contra hi
        have : i ∈ (univ.filter fun i : Fin t => u i ≠ v i) := by simp [hi]
        have hpos : 0 < #{i : Fin t | u i ≠ v i} := Finset.card_pos.2 ⟨i, this⟩
        omega
      exact absurd (congrArg P heq) hne
    | succ k ih =>
      intro u v hk hne
      have hne_set : (univ.filter fun i : Fin t => u i ≠ v i).Nonempty :=
        Finset.card_pos.1 (by omega)
      obtain ⟨j, hj⟩ := hne_set
      have huj : u j ≠ v j := (mem_filter.1 hj).2
      set w := flipBit u j
      by_cases hPw : P w = P u
      · have hdist : #{i : Fin t | w i ≠ v i} = k := by
          have hsub : (univ.filter fun i : Fin t => w i ≠ v i) =
              (univ.filter fun i : Fin t => u i ≠ v i).erase j := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_erase]
            by_cases hij : i = j
            · subst hij
              simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_not, w, flipBit,
                Function.update_self]
              cases hu : u i <;> cases hv : v i <;> simp_all
            · simp [w, flipBit, hij]
          rw [hsub, card_erase_of_mem hj, hk, Nat.add_sub_cancel]
        obtain ⟨a, l, hal, ha⟩ := ih w v hdist (by rw [hPw]; exact hne)
        exact ⟨a, l, hal, ha.trans hPw⟩
      · exact ⟨u, j, fun h => hPw h.symm, rfl⟩
  exact key _ u v rfl huv

/-- **Lemma 4.2 (`lem:structure_boolean`)**: every Boolean function `h : {0,1}^t → {0,1}` (`t ≥ 2`)
depending on all `t` variables and not equal to `PARITY` or `¬PARITY` has a minimal sensitive block
of size `2` at some input `x`. -/
theorem lemma_4_2_structure_boolean :
    ∀ {t : ℕ}, 2 ≤ t → ∀ (h : BooleanFunction t),
      DependsOnAll h → h ≠ parity t → h ≠ (fun x => !parity t x) →
      ∃ (x : BitString t) (S : Finset (Fin t)), #S = 2 ∧ IsMinimalSensitiveBlock h x S := by
  intro t
  induction t with
  | zero => intro h0; omega
  | succ t ih =>
    intro ht
    rcases Nat.eq_or_lt_of_le (show 1 ≤ t by omega) with rfl | ht2
    · -- Base case `t + 1 = 2`: check the 4 inputs `00, 01, 10, 11`.
      intro h hdep hnp hnnp
      let b00 := h (fun i => match i.1 with | 0 => false | _ => false)
      let b01 := h (fun i => match i.1 with | 0 => false | _ => true)
      let b10 := h (fun i => match i.1 with | 0 => true | _ => false)
      let b11 := h (fun i => match i.1 with | 0 => true | _ => true)
      have heval (x : BitString 2) :
          h x = match x 0, x 1 with
            | false, false => b00
            | false, true => b01
            | true, false => b10
            | true, true => b11 := by
        cases hx0 : x 0 <;> cases hx1 : x 1 <;>
          exact congrArg h (funext fun i => by fin_cases i <;> simp [hx0, hx1])
      have h01_ne : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
      have hcard : #({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) = 2 := by decide
      have hcheck (a b : Bool)
          (h1 : h (fun i => match i.1 with | 0 => !a | _ => !b) ≠
                h (fun i => match i.1 with | 0 => a | _ => b))
          (h2 : h (fun i => match i.1 with | 0 => !a | _ => b) =
                h (fun i => match i.1 with | 0 => a | _ => b))
          (h3 : h (fun i => match i.1 with | 0 => a | _ => !b) =
                h (fun i => match i.1 with | 0 => a | _ => b)) :
          ∃ (x : BitString 2) (S : Finset (Fin 2)), #S = 2 ∧ IsMinimalSensitiveBlock h x S := by
        refine ⟨fun i => match i.1 with | 0 => a | _ => b, {0, 1}, hcard,
          (flipBlock_pair_minimal_iff h _ h01_ne).2 ⟨?_, ?_, ?_⟩⟩
        · convert h1 using 2; funext i; fin_cases i <;> simp [flipBlock]
        · convert h2 using 2; funext i; fin_cases i <;> simp [flipBlock]
        · convert h3 using 2; funext i; fin_cases i <;> simp [flipBlock]
      have hdep0 : b00 ≠ b10 ∨ b01 ≠ b11 := by
        obtain ⟨x, hx⟩ := hdep 0
        rw [IsSensitiveCoord, heval, heval] at hx
        cases hx0 : x 0 <;> cases hx1 : x 1
        · exact Or.inl (Ne.symm (by simpa [Function.update, hx0, hx1] using hx))
        · exact Or.inr (Ne.symm (by simpa [Function.update, hx0, hx1] using hx))
        · exact Or.inl (by simpa [Function.update, hx0, hx1] using hx)
        · exact Or.inr (by simpa [Function.update, hx0, hx1] using hx)
      have hdep1 : b00 ≠ b01 ∨ b10 ≠ b11 := by
        obtain ⟨x, hx⟩ := hdep 1
        rw [IsSensitiveCoord, heval, heval] at hx
        cases hx0 : x 0 <;> cases hx1 : x 1
        · exact Or.inl (Ne.symm (by simpa [Function.update, hx0, hx1] using hx))
        · exact Or.inl (by simpa [Function.update, hx0, hx1] using hx)
        · exact Or.inr (Ne.symm (by simpa [Function.update, hx0, hx1] using hx))
        · exact Or.inr (by simpa [Function.update, hx0, hx1] using hx)
      have hpar : ¬(b00 = false ∧ b01 = true ∧ b10 = true ∧ b11 = false) := by
        rintro ⟨h00, h01, h10, h11⟩
        apply hnp; funext x; rw [heval]
        have hp : parity 2 x = xor (x 0) (x 1) := by
          rw [parity, parityOn_eq_sum, Fin.sum_univ_two, Bool.add_eq_xor]
        rw [hp, h00, h01, h10, h11]
        cases x 0 <;> cases x 1 <;> rfl
      have hnpar : ¬(b00 = true ∧ b01 = false ∧ b10 = false ∧ b11 = true) := by
        rintro ⟨h00, h01, h10, h11⟩
        apply hnnp; funext x; rw [heval]
        have hp : parity 2 x = xor (x 0) (x 1) := by
          rw [parity, parityOn_eq_sum, Fin.sum_univ_two, Bool.add_eq_xor]
        rw [hp, h00, h01, h10, h11]
        cases x 0 <;> cases x 1 <;> rfl
      cases h00 : b00 <;> cases h01 : b01 <;> cases h10 : b10 <;> cases h11 : b11
      · simp [h00, h01, h10, h11] at hdep0
      · exact hcheck false false (by change b11 ≠ b00; simp [h00, h11])
          (by change b10 = b00; simp [h00, h10]) (by change b01 = b00; simp [h00, h01])
      · exact hcheck false true (by change b10 ≠ b01; simp [h01, h10])
          (by change b11 = b01; simp [h01, h11]) (by change b00 = b01; simp [h01, h00])
      · simp [h00, h01, h10, h11] at hdep1
      · exact hcheck true false (by change b01 ≠ b10; simp [h10, h01])
          (by change b00 = b10; simp [h10, h00]) (by change b11 = b10; simp [h10, h11])
      · simp [h00, h01, h10, h11] at hdep0
      · exact absurd ⟨h00, h01, h10, h11⟩ hpar
      · exact hcheck true true (by change b00 ≠ b11; simp [h11, h00])
          (by change b01 = b11; simp [h11, h01]) (by change b10 = b11; simp [h11, h10])
      · exact hcheck true true (by change b00 ≠ b11; simp [h11, h00])
          (by change b01 = b11; simp [h11, h01]) (by change b10 = b11; simp [h11, h10])
      · exact absurd ⟨h00, h01, h10, h11⟩ hnpar
      · simp [h00, h01, h10, h11] at hdep0
      · exact hcheck true false (by change b01 ≠ b10; simp [h10, h01])
          (by change b00 = b10; simp [h10, h00]) (by change b11 = b10; simp [h10, h11])
      · simp [h00, h01, h10, h11] at hdep1
      · exact hcheck false true (by change b10 ≠ b01; simp [h01, h10])
          (by change b11 = b01; simp [h01, h11]) (by change b00 = b01; simp [h01, h00])
      · exact hcheck false false (by change b11 ≠ b00; simp [h00, h11])
          (by change b10 = b00; simp [h00, h10]) (by change b01 = b00; simp [h00, h01])
      · simp [h00, h01, h10, h11] at hdep0
    · -- Inductive step: `t ≥ 2`, split on the last variable `Fin.last t`.
      intro h hdep hnp hnnp
      let g₀ : BooleanFunction t := fun y => h (Fin.snoc y false)
      let g₁ : BooleanFunction t := fun y => h (Fin.snoc y true)
      have hblue : ∃ y : BitString t, g₀ y ≠ g₁ y := by
        obtain ⟨x, hx⟩ := hdep (Fin.last t)
        rw [IsSensitiveCoord] at hx
        refine ⟨Fin.init x, ?_⟩
        have hsnoc : Fin.snoc (Fin.init x) (x (Fin.last t)) = x := Fin.snoc_init_self x
        have hflip : Fin.snoc (Fin.init x) (!x (Fin.last t)) = flipBit x (Fin.last t) := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [flipBit]
          · simp [flipBit, Fin.init, Fin.castSucc_ne_last]
        cases hxl : x (Fin.last t)
        · rw [hxl] at hsnoc hflip
          simp only [Bool.not_false] at hflip
          simpa only [g₀, g₁, hsnoc, hflip] using Ne.symm hx
        · rw [hxl] at hsnoc hflip
          simp only [Bool.not_true] at hflip
          simpa only [g₀, g₁, hsnoc, hflip] using hx
      by_cases hall_blue : ∀ y : BitString t, g₀ y ≠ g₁ y
      · -- Every edge along the last coordinate is blue, so `h(y, b) = g₀(y) ⊕ b`.
        have hg₁_eq : ∀ y : BitString t, g₁ y = !g₀ y := fun y => by
          have hy := hall_blue y
          cases h0 : g₀ y <;> cases h1 : g₁ y <;> simp_all
        have hh_eq (y : BitString t) (b : Bool) : h (Fin.snoc y b) = xor (g₀ y) b := by
          cases b
          · simp [g₀]
          · simp [← hg₁_eq y, g₁]
        have hg₀_dep : DependsOnAll g₀ := by
          intro i
          obtain ⟨x, hx⟩ := hdep i.castSucc
          refine ⟨Fin.init x, ?_⟩
          have h1 : x = Fin.snoc (Fin.init x) (x (Fin.last t)) := (Fin.snoc_init_self x).symm
          have h2 : flipBit x i.castSucc =
              Fin.snoc (flipBit (Fin.init x) i) (x (Fin.last t)) := by
            funext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp [flipBit, (Fin.castSucc_ne_last i).symm]
            · simp only [Fin.snoc_castSucc, flipBit, Fin.init]
              by_cases hji : j = i
              · subst hji; simp
              · have : j.castSucc ≠ i.castSucc := fun hc => hji (Fin.castSucc_inj.1 hc)
                simp [Function.update, Fin.init, hji, this]
          rw [IsSensitiveCoord] at hx ⊢
          change h (flipBit x i.castSucc) ≠ h x at hx
          rw [h2, hh_eq] at hx
          conv_rhs at hx => rw [h1, hh_eq]
          intro heq
          exact hx (by rw [heq])
        have hg₀_np : g₀ ≠ parity t := by
          intro heq; apply hnp; funext x
          rw [← Fin.snoc_init_self x, hh_eq, heq, parity_snoc]
        have hg₀_nnp : g₀ ≠ (fun y => !parity t y) := by
          intro heq; apply hnnp; funext x
          rw [← Fin.snoc_init_self x, hh_eq, heq, parity_snoc]
          change xor (!parity t (Fin.init x)) (x (Fin.last t)) =
            !xor (parity t (Fin.init x)) (x (Fin.last t))
          cases parity t (Fin.init x) <;> cases x (Fin.last t) <;> rfl
        obtain ⟨y, S, hScard, hSmin⟩ := ih ht2 g₀ hg₀_dep hg₀_np hg₀_nnp
        refine ⟨Fin.snoc y false, S.map Fin.castSuccEmb, by simpa using hScard, ?_, ?_⟩
        · have hfl : flipBlock (S.map Fin.castSuccEmb) (Fin.snoc y false) =
              Fin.snoc (flipBlock S y) false := by
            funext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp [flipBlock, Fin.castSucc_ne_last]
            · simp [flipBlock]
          dsimp only [IsSensitiveBlock]
          rw [hfl]
          exact hSmin.1
        · intro T hT
          have hsub : T ⊆ S.map Fin.castSuccEmb := hT.1
          let T' : Finset (Fin t) := univ.filter fun j => j.castSucc ∈ T
          have hTmap : T = T'.map Fin.castSuccEmb := by
            ext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp only [mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last, and_false,
                exists_false, iff_false]
              intro hmem
              have := hsub hmem
              simp [Fin.castSucc_ne_last] at this
            · simp [T']
          have hT'ss : T' ⊂ S := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun j hj => ?_, fun heq => ne_of_lt hT (by rw [hTmap, heq])⟩
            have : j.castSucc ∈ S.map Fin.castSuccEmb := hsub (mem_filter.1 hj).2
            simpa using this
          have hfl : flipBlock T (Fin.snoc y false) = Fin.snoc (flipBlock T' y) false := by
            rw [hTmap]
            funext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp [flipBlock, Fin.castSucc_ne_last]
            · simp [flipBlock]
          dsimp only [IsSensitiveBlock]
          rw [hfl]
          exact hSmin.2 T' hT'ss
      · -- There exist both a red edge (`g₀ u = g₁ u`) and a blue edge (`g₀ v ≠ g₁ v`).
        push Not at hall_blue
        obtain ⟨u₀, hu₀⟩ := hall_blue
        obtain ⟨v₀, hv₀⟩ := hblue
        let isBlue : BitString t → Bool := fun y => decide (g₀ y ≠ g₁ y)
        have huv : isBlue u₀ ≠ isBlue v₀ := by
          simp [isBlue, hu₀, hv₀]
        obtain ⟨a, j, haj, ha_red⟩ := exists_adj_diff_bool isBlue huv
        have ha_false : isBlue a = false := by
          have hu0_false : isBlue u₀ = false := by simp [isBlue, hu₀]
          exact ha_red.trans hu0_false
        have hred : g₀ a = g₁ a := by
          simpa [isBlue] using ha_false
        have hblue_adj : g₀ (flipBit a j) ≠ g₁ (flipBit a j) := by
          have htrue : isBlue (flipBit a j) = true := by
            cases hb : isBlue (flipBit a j)
            · exact absurd (ha_false.trans hb.symm) haj
            · rfl
          simpa [isBlue] using htrue
        have hj_ne : j.castSucc ≠ Fin.last t := Fin.castSucc_ne_last j
        have hcard : #({j.castSucc, Fin.last t} : Finset (Fin (t + 1))) = 2 :=
          Finset.card_pair hj_ne
        have hfl_j (b : Bool) :
            flipBlock {j.castSucc} (Fin.snoc a b) = Fin.snoc (flipBit a j) b := by
          funext k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · simp [flipBlock, hj_ne.symm]
          · simp only [flipBlock, mem_singleton, Fin.castSucc_inj, Fin.snoc_castSucc, flipBit]
            by_cases hij : i = j <;> simp [hij]
        have hfl_last (b : Bool) :
            flipBlock {Fin.last t} (Fin.snoc a b) = Fin.snoc a (!b) := by
          funext k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · simp [flipBlock]
          · simp [flipBlock, Fin.castSucc_ne_last]
        have hfl_both (b : Bool) :
            flipBlock {j.castSucc, Fin.last t} (Fin.snoc a b) = Fin.snoc (flipBit a j) (!b) := by
          funext k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · simp [flipBlock]
          · simp only [flipBlock, mem_insert, mem_singleton, Fin.castSucc_inj,
              Fin.castSucc_ne_last, or_false, Fin.snoc_castSucc, flipBit]
            by_cases hij : i = j <;> simp [hij]
        by_cases hcase : g₀ (flipBit a j) = g₀ a
        · refine ⟨Fin.snoc a false, {j.castSucc, Fin.last t}, hcard,
            (flipBlock_pair_minimal_iff h _ hj_ne).2 ⟨?_, ?_, ?_⟩⟩
          · rw [hfl_both]; simp only [Bool.not_false]
            intro heq; exact hblue_adj (hcase.trans heq.symm)
          · rw [hfl_j]; exact hcase
          · rw [hfl_last]; simp only [Bool.not_false]; exact hred.symm
        · have hg1_eq : g₁ (flipBit a j) = g₁ a := by
            rw [← hred]
            cases h0 : g₀ a <;> cases h1 : g₀ (flipBit a j) <;> cases h2 : g₁ (flipBit a j) <;>
              simp_all
          refine ⟨Fin.snoc a true, {j.castSucc, Fin.last t}, hcard,
            (flipBlock_pair_minimal_iff h _ hj_ne).2 ⟨?_, ?_, ?_⟩⟩
          · rw [hfl_both]; simp only [Bool.not_true]
            intro heq; exact hcase (heq.trans hred.symm)
          · rw [hfl_j]; exact hg1_eq
          · rw [hfl_last]; simp only [Bool.not_true]; exact hred

/-! ### Claim 4.3: Monotone functions and minimal 1-inputs -/

/-- Coordinatewise monotonicity of a Boolean function: flipping `0 → 1` never decreases `h`. -/
@[expose] def IsMonotone {t : ℕ} (h : BooleanFunction t) : Prop :=
  ∀ x y : BitString t, (∀ i, x i = true → y i = true) → h x = true → h y = true

/-- A minimal `1`-input of `h`: `h(x) = 1` and flipping any `1`-coordinate of `x` to `0` yields
`0`. -/
@[expose] def IsMinimalOneInput {t : ℕ} (h : BooleanFunction t) (x : BitString t) : Prop :=
  h x = true ∧ ∀ i : Fin t, x i = true → h (flipBlock {i} x) = false

/-- Counterexample to the literal strict inequality `weight > 2` in Claim 4.3 (`main.tex:1138`):
`AND_2` is monotone, depends on both variables, has no minimal `1`-input of Hamming weight `> 2`,
and yet is not equal to `OR_2`. -/
theorem claim_4_3_counterexample_and2 :
    IsMonotone and2 ∧ DependsOnAll and2 ∧
      (∀ x : BitString 2, IsMinimalOneInput and2 x → ¬2 < weight x) ∧
      and2 ≠ threshold 2 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy hx
    rw [and2_apply, Bool.and_eq_true] at hx ⊢
    exact ⟨hxy 0 hx.1, hxy 1 hx.2⟩
  · intro i
    fin_cases i
    · refine ⟨fun _ => true, ?_⟩
      simp [IsSensitiveCoord, and2_apply, Function.update]
    · refine ⟨fun _ => true, ?_⟩
      simp [IsSensitiveCoord, and2_apply, Function.update]
  · intro x _ hgt
    have := weight_le x
    simp only [Fintype.card_fin] at this
    omega
  · intro heq
    have h := congrFun heq (fun i => decide (i = 0))
    rw [and2_apply, threshold_one_right] at h
    have hL : (decide ((0 : Fin 2) = 0) && decide ((1 : Fin 2) = 0)) = false := by decide
    have hR : decide (∃ i : Fin 2, decide (i = 0) = true) = true := by decide
    rw [hL, hR] at h
    exact Bool.false_ne_true h

private theorem exists_minimalOneInput_le {t : ℕ} {h : BooleanFunction t}
    (h0 : h (fun _ => false) = false) {y : BitString t} (hy : h y = true) :
    ∃ x : BitString t, (∀ i, x i = true → y i = true) ∧ IsMinimalOneInput h x := by
  have key : ∀ k : ℕ, ∀ y : BitString t, weight y = k → h y = true →
      ∃ x : BitString t, (∀ i, x i = true → y i = true) ∧ IsMinimalOneInput h x := by
    intro k
    induction k with
    | zero =>
      intro y hk hy
      have hy0 : y = fun _ => false := by
        funext i
        by_contra hne
        have hi : y i = true := by cases h : y i <;> simp_all
        have hpos : 0 < weight y := Finset.card_pos.2 ⟨i, by simp [hi]⟩
        omega
      rw [hy0, h0] at hy
      exact absurd hy Bool.false_ne_true
    | succ k ih =>
      intro y hk hy
      by_cases hmin : ∀ i : Fin t, y i = true → h (flipBlock {i} y) = false
      · exact ⟨y, fun _ hi => hi, hy, hmin⟩
      · push Not at hmin
        obtain ⟨i, hi, hfl⟩ := hmin
        rw [flipBlock_singleton] at hfl
        have hfl_t : h (flipBit y i) = true := by
          cases hf : h (flipBit y i)
          · exact absurd hf hfl
          · rfl
        have hwt : weight (flipBit y i) = k := by
          have heq : (univ.filter fun j : Fin t => flipBit y i j = true) =
              (univ.filter fun j : Fin t => y j = true).erase i := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [flipBit, hi]
            · simp [flipBit, hji]
          change #(univ.filter fun j : Fin t => flipBit y i j = true) = k
          rw [heq, card_erase_of_mem (by simp [hi])]
          change weight y - 1 = k
          omega
        obtain ⟨x, hxy, hxmin⟩ := ih (flipBit y i) hwt hfl_t
        refine ⟨x, fun j hj => ?_, hxmin⟩
        have h1 := hxy j hj
        by_cases hji : j = i
        · subst hji; exact hi
        · simpa [flipBit, hji] using h1
  exact key (weight y) y rfl hy

/-- **Claim 4.3 (repaired to `weight ≥ 2`)**: if `h : {0,1}^t → {0,1}` (`t ≥ 1`) is monotone,
depends on all `t` variables, and has no minimal `1`-input of Hamming weight `≥ 2`, then
`h = OR_t`. -/
theorem claim_4_3_monotone_repaired {t : ℕ} (ht : 1 ≤ t) {h : BooleanFunction t}
    (hmono : IsMonotone h) (hdep : DependsOnAll h)
    (hno : ∀ x : BitString t, IsMinimalOneInput h x → weight x < 2) :
    h = threshold t 1 := by
  have h0 : h (fun _ => false) = false := by
    by_contra hne
    have ht0 : h (fun _ => false) = true := by cases hf : h (fun _ => false) <;> simp_all
    obtain ⟨x, hx⟩ := hdep ⟨0, ht⟩
    have h1 : h x = true := hmono (fun _ => false) x (fun _ h => absurd h Bool.false_ne_true) ht0
    have h2 : h (flipBit x ⟨0, ht⟩) = true :=
      hmono (fun _ => false) _ (fun _ h => absurd h Bool.false_ne_true) ht0
    exact hx (by rw [h1, h2])
  have hsingle : ∀ i : Fin t, h (flipBit (fun _ => false) i) = true := by
    intro i
    by_contra hne
    have hfi : h (flipBit (fun _ => false) i) = false := by
      cases hf : h (flipBit (fun _ => false) i) <;> simp_all
    obtain ⟨y, hy⟩ := hdep i
    have hex : ∃ z : BitString t, z i = true ∧ h z = true ∧ h (flipBit z i) = false := by
      cases hyi : y i
      · have hfy : flipBit y i i = true := by simp [flipBit, hyi]
        cases hzy : h y
        · exact ⟨flipBit y i, hfy, by
            rw [IsSensitiveCoord, hzy] at hy
            cases hf : h (flipBit y i)
            · exact absurd hf hy
            · rfl,
            by simpa [flipBit_self] using hzy⟩
        · have hle : ∀ j, y j = true → flipBit y i j = true := fun j hj => by
            by_cases hji : j = i
            · subst hji; exact hfy
            · simpa [flipBit, hji] using hj
          exact absurd (hmono y (flipBit y i) hle hzy) (by
            rw [IsSensitiveCoord, hzy] at hy; exact hy)
      · cases hzy : h y
        · have hle : ∀ j, flipBit y i j = true → y j = true := fun j hj => by
            by_cases hji : j = i
            · subst hji; exact hyi
            · simpa [flipBit, hji] using hj
          have hfl : h (flipBit y i) = true := by
            rw [IsSensitiveCoord, hzy] at hy
            cases hf : h (flipBit y i)
            · exact absurd hf hy
            · rfl
          exact absurd (hmono (flipBit y i) y hle hfl) (by simp [hzy])
        · exact ⟨y, hyi, hzy, by
            rw [IsSensitiveCoord, hzy] at hy
            cases hf : h (flipBit y i)
            · rfl
            · exact absurd hf hy⟩
    obtain ⟨z, _, hz1, hzf⟩ := hex
    obtain ⟨x, hxz, hxmin⟩ := exists_minimalOneInput_le h0 hz1
    have hwt : weight x < 2 := hno x hxmin
    have hx_ne0 : weight x ≠ 0 := by
      intro hw0
      have hx0 : x = fun _ => false := by
        funext j; by_contra hne'
        have hj : x j = true := by cases hf : x j <;> simp_all
        have : 0 < weight x := Finset.card_pos.2 ⟨j, by simp [hj]⟩
        omega
      have hx1 := hxmin.1
      rw [hx0, h0] at hx1
      exact Bool.false_ne_true hx1
    have hwt1 : weight x = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hwt1
    have hx_eq : x = flipBit (fun _ => false) j := by
      funext k
      by_cases hkj : k = j
      · subst hkj
        have : k ∈ (univ.filter fun l : Fin t => x l = true) := by rw [hj]; simp
        simpa [flipBit] using (mem_filter.1 this).2
      · have : k ∉ (univ.filter fun l : Fin t => x l = true) := by rw [hj]; simp [hkj]
        have hk' : x k ≠ true := by simpa using this
        cases hf : x k <;> simp_all [flipBit]
    by_cases hji : j = i
    · subst hji
      have hx1 := hxmin.1
      rw [hx_eq, hfi] at hx1
      exact Bool.false_ne_true hx1
    · have hle : ∀ k, x k = true → flipBit z i k = true := fun k hk => by
        rw [hx_eq] at hk
        have hkj : k = j := by
          by_contra hne'
          simp [flipBit, hne'] at hk
        subst hkj
        have hzj : z k = true := hxz k (by simp [hx_eq, flipBit])
        simpa [flipBit, hji] using hzj
      have := hmono x (flipBit z i) hle hxmin.1
      rw [hzf] at this
      exact Bool.false_ne_true this
  funext y
  rw [threshold_one_right]
  by_cases hex : ∃ i : Fin t, y i = true
  · obtain ⟨i, hi⟩ := hex
    have hle : ∀ j, flipBit (fun _ => false) i j = true → y j = true := fun j hj => by
      by_cases hji : j = i
      · subst hji; exact hi
      · simp [flipBit, hji] at hj
    rw [decide_eq_true ⟨i, hi⟩]
    exact hmono _ y hle (hsingle i)
  · have hy0 : y = fun _ => false := by
      funext i; by_contra hne
      have hi : y i = true := by cases h : y i <;> simp_all
      exact hex ⟨i, hi⟩
    rw [decide_eq_false hex, hy0, h0]

/-! ### Lemma 4.1: Simulating `AND_2` and `OR_2` in `h^k` (`k ≤ 3`) -/

private theorem recBool_succ_outer {t : ℕ} (h : BooleanFunction t) (k : ℕ)
    (x : BitString (t ^ (k + 1))) :
    recBool h (k + 1) x =
      h (fun a : Fin t =>
        recBool h k (fun b : Fin (t ^ k) =>
          x ((finCongr (pow_succ' t k)).symm (finProdFinEquiv (a, b))))) := by
  induction k with
  | zero =>
    change h (splitBlock (x : BitString (t ^ 0 * t)) ⟨0, Nat.one_pos⟩) =
      h fun a => x ((finCongr (pow_succ' t 0)).symm (finProdFinEquiv (a, ⟨0, Nat.one_pos⟩)))
    congr 1; funext a
    change x (finProdFinEquiv (⟨0, Nat.one_pos⟩, a)) =
      x ((finCongr (pow_succ' t 0)).symm (finProdFinEquiv (a, ⟨0, Nat.one_pos⟩)))
    congr 1; apply Fin.ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk,
      pow_zero]
    ring
  | succ k ih =>
    change recBool h (k + 1) (fun i => h (splitBlock (x : BitString (t ^ (k + 1) * t)) i)) = _
    rw [ih (fun i => h (splitBlock x i))]
    congr 1; funext a
    symm
    rw [recBool_succ]
    change recBool h k (fun j => h (splitBlock (fun b : Fin (t ^ k * t) =>
      x ((finCongr (pow_succ' t (k + 1))).symm (finProdFinEquiv (a, b)))) j)) = _
    congr 1; funext j; congr 1; funext l
    change x ((finCongr (pow_succ' t (k + 1))).symm (finProdFinEquiv (a, finProdFinEquiv (j, l)))) =
      x (finProdFinEquiv ((finCongr (pow_succ' t k)).symm (finProdFinEquiv (a, j)), l))
    congr 1; apply Fin.ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk,
      pow_succ]
    ring

private theorem isRestriction_comp_recBool_succ {t k : ℕ} (h : BooleanFunction t)
    {n₁ n₂ : ℕ} {f : BooleanFunction n₁} {g : Fin n₁ → BooleanFunction n₂}
    (hf : IsRestriction f h)
    (hg : ∀ i, IsRestriction (g i) (recBool h k))
    (hsurj : (∃ x₀, recBool h k x₀ = false) ∧ (∃ x₁, recBool h k x₁ = true)) :
    IsRestriction (genComp f g) (recBool h (k + 1)) := by
  classical
  obtain ⟨e_f, σ_f, hσf_e, hσf_c, hf_eq⟩ := hf
  choose e_g σ_g hσg_e hσg_c hg_eq using hg
  obtain ⟨x₀, hx₀⟩ := hsurj.1
  obtain ⟨x₁, hx₁⟩ := hsurj.2
  let E : Fin (n₁ * n₂) ↪ Fin (t ^ (k + 1)) :=
    { toFun := fun p =>
        let q := finProdFinEquiv.symm p
        (finCongr (pow_succ' t k)).symm (finProdFinEquiv (e_f q.1, e_g q.1 q.2))
      inj' := by
        intro p₁ p₂ hp
        have hp' := (finCongr (pow_succ' t k)).symm.injective hp
        have hp'' := finProdFinEquiv.injective hp'
        have h1 : (finProdFinEquiv.symm p₁).1 = (finProdFinEquiv.symm p₂).1 :=
          e_f.injective (congrArg Prod.fst hp'')
        have h2 : (finProdFinEquiv.symm p₁).2 = (finProdFinEquiv.symm p₂).2 := by
          have hsnd := congrArg Prod.snd hp''
          dsimp only at hsnd
          rw [h1] at hsnd
          exact (e_g _).injective hsnd
        exact finProdFinEquiv.symm.injective (Prod.ext h1 h2) }
  let σ : Fin (t ^ (k + 1)) → Bool ⊕ Fin (n₁ * n₂) := fun idx =>
    let ab := finProdFinEquiv.symm (finCongr (pow_succ' t k) idx)
    match σ_f ab.1 with
    | Sum.inl false => Sum.inl (x₀ ab.2)
    | Sum.inl true => Sum.inl (x₁ ab.2)
    | Sum.inr i =>
      match σ_g i ab.2 with
      | Sum.inl b => Sum.inl b
      | Sum.inr j => Sum.inr (finProdFinEquiv (i, j))
  have hE (p : Fin (n₁ * n₂)) : E p =
      (finCongr (pow_succ' t k)).symm
        (finProdFinEquiv (e_f (finProdFinEquiv.symm p).1,
          e_g (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)) := rfl
  refine ⟨E, σ, ?_, ?_, ?_⟩
  · intro p
    dsimp only [σ]
    rw [hE, Equiv.apply_symm_apply, finProdFinEquiv.symm_apply_apply, hσf_e]
    dsimp only
    rw [hσg_e]
    dsimp only
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  · intro idx hne
    dsimp only [σ]
    set ab := finProdFinEquiv.symm (finCongr (pow_succ' t k) idx)
    cases hsf : σ_f ab.1 with
    | inl b => cases b <;> exact ⟨_, rfl⟩
    | inr i =>
      dsimp only
      cases hsg : σ_g i ab.2 with
      | inl b => exact ⟨b, rfl⟩
      | inr j =>
        exfalso
        have ha : ab.1 = e_f i := by
          by_contra hne_a
          have hnot : ∀ i', ab.1 ≠ e_f i' := by
            intro i' heq
            rw [heq, hσf_e] at hsf
            exact hne_a (heq.trans (congrArg e_f (Sum.inr.inj hsf)))
          obtain ⟨b, hb⟩ := hσf_c ab.1 hnot
          rw [hb] at hsf; cases hsf
        have hb : ab.2 = e_g i j := by
          by_contra hne_b
          have hnot : ∀ j', ab.2 ≠ e_g i j' := by
            intro j' heq
            rw [heq, hσg_e] at hsg
            exact hne_b (heq.trans (congrArg (e_g i) (Sum.inr.inj hsg)))
          obtain ⟨b, hb⟩ := hσg_c i ab.2 hnot
          rw [hb] at hsg; cases hsg
        apply hne (finProdFinEquiv (i, j))
        rw [hE, finProdFinEquiv.symm_apply_apply, ← ha, ← hb]
        simp only [ab, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · intro x
    rw [recBool_succ_outer]
    simp only [genComp_apply]
    rw [hf_eq]
    congr 1; funext a
    have hblk : (fun b : Fin (t ^ k) =>
        Sum.elim id x (σ ((finCongr (pow_succ' t k)).symm (finProdFinEquiv (a, b))))) =
        match σ_f a with
        | Sum.inl false => x₀
        | Sum.inl true => x₁
        | Sum.inr i => fun b => Sum.elim id (splitBlock x i) (σ_g i b) := by
      funext b
      dsimp only [σ]
      rw [Equiv.apply_symm_apply, finProdFinEquiv.symm_apply_apply]
      cases σ_f a with
      | inl c => cases c <;> rfl
      | inr i =>
        dsimp only
        cases σ_g i b with
        | inl c => rfl
        | inr j => rfl
    rw [hblk]
    cases σ_f a with
    | inl c => cases c <;> [exact hx₀.symm; exact hx₁.symm]
    | inr i => exact hg_eq i (splitBlock x i)

private theorem isRestriction_trans {n m k : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}
    {h : BooleanFunction k} (hfg : IsRestriction f g) (hgh : IsRestriction g h) :
    IsRestriction f h := by
  obtain ⟨e₁, σ₁, h1e, h1c, hf⟩ := hfg
  obtain ⟨e₂, σ₂, h2e, h2c, hg⟩ := hgh
  refine ⟨e₁.trans e₂, fun l => Sum.elim Sum.inl σ₁ (σ₂ l), ?_, ?_, ?_⟩
  · intro i
    simp [h2e, h1e]
  · intro l hl
    by_cases hex : ∃ j : Fin m, l = e₂ j
    · obtain ⟨j, rfl⟩ := hex
      dsimp only
      rw [h2e]
      obtain ⟨b, hb⟩ := h1c j (fun i hij => hl i (by simp [hij]))
      exact ⟨b, by simp [hb]⟩
    · push Not at hex
      obtain ⟨b, hb⟩ := h2c l hex
      exact ⟨b, by simp [hb]⟩
  · intro x
    rw [hf x, hg]
    congr 1; funext l
    dsimp only
    cases hσ₂ : σ₂ l with
    | inl b => rfl
    | inr j => cases hσ₁ : σ₁ j <;> rfl

private theorem isRestriction_of_equiv {n m : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}
    (e : Fin m ≃ Fin n) (h : ∀ x : BitString n, f x = g (fun j => x (e j))) :
    IsRestriction f g :=
  ⟨e.symm.toEmbedding, fun j => Sum.inr (e j), fun i => by simp, fun j hj =>
    absurd (e.symm_apply_apply j).symm (hj (e j)), h⟩

private theorem isRestriction_recBool_one {t n : ℕ} {f : BooleanFunction n}
    {h : BooleanFunction t} (hf : IsRestriction f h) :
    IsRestriction f (recBool h 1) := by
  refine isRestriction_trans hf (isRestriction_of_equiv (finCongr (Nat.one_mul t)) fun x => ?_)
  change h x = h _
  congr 1

private theorem isRestriction_const_one_comp {t k : ℕ} {f : BooleanFunction 2}
    {g₁ g₂ : BooleanFunction 1} {h : BooleanFunction t}
    (hf : IsRestriction f h)
    (hg₁ : IsRestriction g₁ (recBool h k)) (hg₂ : IsRestriction g₂ (recBool h k))
    (hsurj : (∃ x₀, recBool h k x₀ = false) ∧ (∃ x₁, recBool h k x₁ = true)) :
    IsRestriction (fun x : BitString 2 => f (fun i => if i = 0 then g₁ (fun _ => x 0)
      else g₂ (fun _ => x 1))) (recBool h (k + 1)) := by
  let gs : Fin 2 → BooleanFunction 1 := fun i => if i = 0 then g₁ else g₂
  have hgs : ∀ i, IsRestriction (gs i) (recBool h k) := fun i => by
    fin_cases i <;> simp [gs, hg₁, hg₂]
  have hcomp := isRestriction_comp_recBool_succ h hf hgs hsurj
  have heq : IsRestriction (fun x : BitString 2 => f (fun i => if i = 0 then g₁ (fun _ => x 0)
      else g₂ (fun _ => x 1))) (genComp f gs) := by
    refine isRestriction_of_equiv (finCongr (mul_one 2)) fun x => ?_
    simp only [genComp_apply]
    congr 1; funext i
    fin_cases i
    · change g₁ (fun _ => x 0) = g₁ (splitBlock (fun j => x (finCongr (mul_one 2) j)) 0)
      congr 1; funext j; fin_cases j
      change x 0 = x (finCongr (mul_one 2) (finProdFinEquiv (0, 0)))
      congr 1
    · change g₂ (fun _ => x 1) = g₂ (splitBlock (fun j => x (finCongr (mul_one 2) j)) 1)
      congr 1; funext j; fin_cases j
      change x 1 = x (finCongr (mul_one 2) (finProdFinEquiv (1, 0)))
      congr 1
  exact isRestriction_trans heq hcomp

private theorem isRestriction_unary_comp {t k n : ℕ} {u : BooleanFunction 1}
    {f : BooleanFunction n} {h : BooleanFunction t}
    (hu : IsRestriction u h) (hf : IsRestriction f (recBool h k))
    (hsurj : (∃ x₀, recBool h k x₀ = false) ∧ (∃ x₁, recBool h k x₁ = true)) :
    IsRestriction (fun x : BitString n => u (fun _ => f x)) (recBool h (k + 1)) := by
  have hcomp := isRestriction_comp_recBool_succ h hu (g := fun _ : Fin 1 => f) (fun _ => hf) hsurj
  have heq : IsRestriction (fun x : BitString n => u (fun _ => f x))
      (genComp u (fun _ : Fin 1 => f)) := by
    refine isRestriction_of_equiv (finCongr (one_mul n)) fun x => ?_
    simp only [genComp_apply]
    congr 1; funext i; fin_cases i; congr 1
  exact isRestriction_trans heq hcomp

private theorem monotone_and2_restriction {t : ℕ} (ht : 1 ≤ t) {h : BooleanFunction t}
    (hmono : IsMonotone h) (hdep : DependsOnAll h) (hne : h ≠ threshold t 1) :
    IsRestriction and2 h := by
  classical
  have hex : ∃ x : BitString t, IsMinimalOneInput h x ∧ 2 ≤ weight x := by
    by_contra hno
    push Not at hno
    exact hne (claim_4_3_monotone_repaired ht hmono hdep hno)
  obtain ⟨x, ⟨hx1, hxmin⟩, hwt⟩ := hex
  have hcard : 1 < #(univ.filter fun i : Fin t => x i = true) := by
    change 1 < weight x; omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hij⟩ := Finset.one_lt_card.1 hcard
  have hx₁ : x i₁ = true := (mem_filter.1 hi₁).2
  have hx₂ : x i₂ = true := (mem_filter.1 hi₂).2
  let e : Fin 2 ↪ Fin t :=
    ⟨fun k => if k = 0 then i₁ else i₂, by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  let σ : Fin t → Bool ⊕ Fin 2 := fun j =>
    if j = i₁ then Sum.inr 0 else if j = i₂ then Sum.inr 1 else Sum.inl (x j)
  refine ⟨e, σ, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · change σ i₁ = Sum.inr 0; simp [σ]
    · change σ i₂ = Sum.inr 1; simp [σ, hij.symm]
  · intro j hj
    have h1 : j ≠ i₁ := hj 0
    have h2 : j ≠ i₂ := hj 1
    exact ⟨x j, by simp [σ, h1, h2]⟩
  · intro y
    set z : BitString t := fun j => Sum.elim id y (σ j)
    rw [and2_apply]
    cases hy0 : y 0 <;> cases hy1 : y 1
    · have hle : ∀ j, z j = true → flipBit x i₁ j = true := fun j hj => by
        by_cases h1 : j = i₁
        · subst h1; simp [z, σ, hy0] at hj
        · by_cases h2 : j = i₂
          · subst h2; simp [z, σ, hij.symm, hy1] at hj
          · simpa [z, σ, h1, h2, flipBit] using hj
      cases hz : h z
      · rfl
      · have hmin1 : h (flipBit x i₁) = false := by simpa [flipBlock_singleton] using hxmin i₁ hx₁
        exact absurd (hmono z (flipBit x i₁) hle hz) (by rw [hmin1]; decide)
    · have hz : z = flipBit x i₁ := by
        funext j
        by_cases h1 : j = i₁
        · subst h1; simp [z, σ, hy0, flipBit, hx₁]
        · by_cases h2 : j = i₂
          · subst h2; simp [z, σ, hij.symm, hy1, flipBit, hx₂]
          · simp [z, σ, h1, h2, flipBit]
      have hmin1 : h (flipBit x i₁) = false := by simpa [flipBlock_singleton] using hxmin i₁ hx₁
      rw [hz, hmin1]; rfl
    · have hz : z = flipBit x i₂ := by
        funext j
        by_cases h1 : j = i₁
        · subst h1; simp [z, σ, hy0, flipBit, hij, hx₁]
        · by_cases h2 : j = i₂
          · subst h2; simp [z, σ, hij.symm, hy1, flipBit, hx₂]
          · simp [z, σ, h1, h2, flipBit]
      have hmin2 : h (flipBit x i₂) = false := by simpa [flipBlock_singleton] using hxmin i₂ hx₂
      rw [hz, hmin2]; rfl
    · have hz : z = x := by
        funext j
        by_cases h1 : j = i₁
        · subst h1; simp [z, σ, hy0, hx₁]
        · by_cases h2 : j = i₂
          · subst h2; simp [z, σ, hij.symm, hy1, hx₂]
          · simp [z, σ, h1, h2]
      rw [hz, hx1]; rfl

private theorem monotone_or2_restriction {t : ℕ} (ht : 1 ≤ t) {h : BooleanFunction t}
    (hmono : IsMonotone h) (hdep : DependsOnAll h) (hne : h ≠ threshold t t) :
    IsRestriction or2 h := by
  let h' : BooleanFunction t := fun x => !h (fun i => !x i)
  have h'mono : IsMonotone h' := by
    intro x y hxy hx
    simp only [h', Bool.not_eq_true'] at hx ⊢
    cases hy : h (fun i => !y i)
    · rfl
    · have hle : ∀ i, (!y i) = true → (!x i) = true := fun i hi => by
        cases hxi : x i <;> cases hyi : y i <;> simp_all
      have := hmono _ _ hle hy
      rw [hx] at this; exact absurd this Bool.false_ne_true
  have h'dep : DependsOnAll h' := by
    intro i
    obtain ⟨x, hx⟩ := hdep i
    refine ⟨fun j => !x j, ?_⟩
    have hfl : (fun j => !(flipBit (fun l => !x l) i j)) = flipBit x i := by
      funext j; by_cases hji : j = i <;> simp [flipBit, hji]
    rw [IsSensitiveCoord] at hx ⊢
    change (!(h (fun j => !(flipBit (fun l => !x l) i j)))) ≠ (!(h (fun j => !(!x j))))
    rw [hfl]
    simp only [Bool.not_not]
    exact fun heq => hx (Bool.not_inj heq)
  have h'ne : h' ≠ threshold t 1 := by
    intro heq; apply hne; funext x
    have h1 := congrFun heq (fun i => !x i)
    simp only [h', Bool.not_not, threshold_one_right] at h1
    rw [threshold_self]
    have h2 : h x = !decide (∃ i : Fin t, (!x i) = true) := by
      cases hx : h x <;> cases hd : decide (∃ i : Fin t, (!x i) = true) <;> simp_all
    rw [h2]
    by_cases hall : ∀ i : Fin t, x i = true
    · rw [decide_eq_true hall, decide_eq_false (by push Not; intro i; simp [hall i])]; rfl
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hxi : x i = false := by cases hf : x i <;> simp_all
      rw [decide_eq_true ⟨i, by simp [hxi]⟩,
        decide_eq_false (by push Not; exact ⟨i, by simp [hxi]⟩)]
      rfl
  obtain ⟨e, σ, hσe, hσc, h'eq⟩ := monotone_and2_restriction ht h'mono h'dep h'ne
  let σ' : Fin t → Bool ⊕ Fin 2 := fun j =>
    match σ j with | Sum.inl b => Sum.inl (!b) | Sum.inr i => Sum.inr i
  refine ⟨e, σ', fun i => by simp [σ', hσe], fun j hj => by
    obtain ⟨b, hb⟩ := hσc j hj; exact ⟨!b, by simp [σ', hb]⟩, fun y => ?_⟩
  have h1 := h'eq (fun k => !y k)
  rw [and2_apply] at h1
  simp only [h'] at h1
  have harg : (fun j => !Sum.elim id (fun k => !y k) (σ j)) =
      fun j => Sum.elim id y (σ' j) := by
    funext j; dsimp only [σ']; cases σ j <;> simp
  rw [harg] at h1
  rw [or2_apply]
  have := congrArg (!·) h1
  simp only [Bool.not_not, Bool.not_and] at this
  exact this

private theorem nonmonotone_exists_not1_restriction {t : ℕ} {h : BooleanFunction t}
    (hnm : ¬IsMonotone h) :
    IsRestriction (fun x : BitString 1 => !x 0) h := by
  classical
  simp only [IsMonotone, not_forall] at hnm
  obtain ⟨x, y, hxy, hx1, hy0⟩ := hnm
  have hyf : h y = false := by cases hf : h y <;> simp_all
  have hex : ∃ (a : BitString t) (i : Fin t),
      a i = false ∧ h a = true ∧ h (flipBit a i) = false := by
    have key : ∀ k : ℕ, ∀ x : BitString t,
        (∀ i, x i = true → y i = true) → #{i : Fin t | x i ≠ y i} = k → h x = true →
        ∃ (a : BitString t) (i : Fin t), a i = false ∧ h a = true ∧ h (flipBit a i) = false := by
      intro k
      induction k with
      | zero =>
        intro x _ hk hx
        have heq : x = y := by
          funext i; by_contra hne
          have : 0 < #{i : Fin t | x i ≠ y i} := Finset.card_pos.2 ⟨i, by simp [hne]⟩
          omega
        rw [heq, hyf] at hx; exact absurd hx Bool.false_ne_true
      | succ k ih =>
        intro x hxy hk hx
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < #{i : Fin t | x i ≠ y i})
        have hne : x i ≠ y i := (mem_filter.1 hi).2
        have hxi : x i = false := by
          cases hf : x i
          · rfl
          · exact absurd (hxy i hf) (by rw [← hf]; exact hne.symm)
        have hyi : y i = true := by cases hf : y i <;> simp_all
        cases hfl : h (flipBit x i)
        · exact ⟨x, i, hxi, hx, hfl⟩
        · have hle' : ∀ j, flipBit x i j = true → y j = true := fun j hj => by
            by_cases hji : j = i
            · subst hji; exact hyi
            · exact hxy j (by simpa [flipBit, hji] using hj)
          have hdist : #{j : Fin t | flipBit x i j ≠ y j} = k := by
            have hsub : (univ.filter fun j : Fin t => flipBit x i j ≠ y j) =
                (univ.filter fun j : Fin t => x j ≠ y j).erase i := by
              ext j
              by_cases hji : j = i
              · subst hji; simp [flipBit, hxi, hyi]
              · simp [flipBit, hji]
            rw [hsub, card_erase_of_mem hi, hk, Nat.add_sub_cancel]
          exact ih (flipBit x i) hle' hdist hfl
    exact key _ x hxy rfl hx1
  obtain ⟨a, i, hai, ha1, ha0⟩ := hex
  refine ⟨⟨fun _ => i, fun u v _ => Subsingleton.elim u v⟩,
    fun j => if j = i then Sum.inr 0 else Sum.inl (a j),
    fun k => by
      fin_cases k
      change (if i = i then Sum.inr (0 : Fin 1) else Sum.inl (a i)) = Sum.inr 0
      simp,
    fun j hj => ⟨a j, by simp [show j ≠ i from hj 0]⟩,
    fun z => ?_⟩
  cases hz : z 0
  · have heq : (fun j => Sum.elim id z (if j = i then Sum.inr 0 else Sum.inl (a j))) = a := by
      funext j; by_cases hji : j = i <;> simp [hji, hz, hai]
    dsimp only; rw [heq, ha1, hz]; rfl
  · have heq : (fun j => Sum.elim id z (if j = i then Sum.inr 0 else Sum.inl (a j))) =
        flipBit a i := by
      funext j; by_cases hji : j = i <;> simp [hji, hz, hai, flipBit]
    dsimp only; rw [heq, ha0, hz]; rfl

/-- **Lemma 4.1 (`thm:simulate_AND-OR`)**: let `h : {0,1}^t → {0,1}` (`t ≥ 2`) depend on all `t`
variables and not equal `PARITY`, `¬PARITY`, `OR_t`, or `AND_t`. Then both `AND_2` and `OR_2` can
be obtained as restrictions of `h^k` for some `1 ≤ k ≤ 3`. -/
theorem lemma_4_1_simulate_and_or {t : ℕ} (ht : 2 ≤ t) {h : BooleanFunction t}
    (hdep : DependsOnAll h) (hnp : h ≠ parity t) (hnnp : h ≠ fun x => !parity t x)
    (hnor : h ≠ threshold t 1) (hnand : h ≠ threshold t t) :
    (∃ k₁, 1 ≤ k₁ ∧ k₁ ≤ 3 ∧ IsRestriction and2 (recBool h k₁)) ∧
    (∃ k₂, 1 ≤ k₂ ∧ k₂ ≤ 3 ∧ IsRestriction or2 (recBool h k₂)) := by
  have ht1 : 1 ≤ t := by omega
  by_cases hmono : IsMonotone h
  · exact ⟨⟨1, le_rfl, by decide,
        isRestriction_recBool_one (monotone_and2_restriction ht1 hmono hdep hnor)⟩,
      ⟨1, le_rfl, by decide,
        isRestriction_recBool_one (monotone_or2_restriction ht1 hmono hdep hnand)⟩⟩
  · have hsurj : (∃ x₀, h x₀ = false) ∧ (∃ x₁, h x₁ = true) := by
      obtain ⟨x, hx⟩ := hdep ⟨0, ht1⟩
      cases h1 : h x <;> cases h2 : h (flipBit x ⟨0, ht1⟩)
      · exact absurd (h1.trans h2.symm) hx.symm
      · exact ⟨⟨x, h1⟩, ⟨flipBit x ⟨0, ht1⟩, h2⟩⟩
      · exact ⟨⟨flipBit x ⟨0, ht1⟩, h2⟩, ⟨x, h1⟩⟩
      · exact absurd (h1.trans h2.symm) hx.symm
    have hsurj_rec (k : ℕ) := exists_recBool_eq hsurj.1 hsurj.2 k
    let not1 : BooleanFunction 1 := fun x => !x 0
    let id1 : BooleanFunction 1 := fun x => x 0
    have hnot1 : IsRestriction not1 h := nonmonotone_exists_not1_restriction hmono
    have hnot1_r1 : IsRestriction not1 (recBool h 1) := isRestriction_recBool_one hnot1
    obtain ⟨b, S, hScard, hSmin⟩ := lemma_4_2_structure_boolean ht h hdep hnp hnnp
    obtain ⟨i₁, i₂, hij, rfl⟩ := Finset.card_eq_two.1 hScard
    obtain ⟨hflip12, hflip1, hflip2⟩ := (flipBlock_pair_minimal_iff h b hij).1 hSmin
    let e2 : Fin 2 ↪ Fin t :=
      ⟨fun k => if k = 0 then i₁ else i₂, by
        intro u v huv; fin_cases u <;> fin_cases v <;> simp_all⟩
    let σ2 : Fin t → Bool ⊕ Fin 2 := fun j =>
      if j = i₁ then Sum.inr 0 else if j = i₂ then Sum.inr 1 else Sum.inl (b j)
    let f2 : BooleanFunction 2 := fun y => h (fun j => Sum.elim id y (σ2 j))
    have hf2_restr : IsRestriction f2 h :=
      ⟨e2, σ2, fun k => by
        fin_cases k
        · change σ2 i₁ = Sum.inr 0; simp [σ2]
        · change σ2 i₂ = Sum.inr 1; simp [σ2, hij.symm],
       fun j hj => ⟨b j, by simp [σ2, show j ≠ i₁ from hj 0, show j ≠ i₂ from hj 1]⟩,
       fun _ => rfl⟩
    have hf2_val (u v : Bool) :
        f2 (fun k => if k = 0 then u else v) =
          if u = !b i₁ ∧ v = !b i₂ then !h b else h b := by
      have harg (c₁ c₂ : Bool) :
          (fun j => Sum.elim id (fun k : Fin 2 => if k = 0 then c₁ else c₂) (σ2 j)) =
            if c₁ = b i₁ then
              if c₂ = b i₂ then b else flipBlock {i₂} b
            else
              if c₂ = b i₂ then flipBlock {i₁} b else flipBlock {i₁, i₂} b := by
        funext j
        by_cases h1 : j = i₁
        · subst h1
          cases hc1 : c₁ <;> cases hbj : b j <;> by_cases hc2 : c₂ = b i₂ <;>
            simp [σ2, flipBlock, hij, hc2, hbj]
        · by_cases h2 : j = i₂
          · subst h2
            cases hc2 : c₂ <;> cases hbj : b j <;> by_cases hc1 : c₁ = b i₁ <;>
              simp [σ2, flipBlock, h1, hc1, hbj]
          · split_ifs <;> simp [σ2, flipBlock, h1, h2]
      dsimp only [f2]
      rw [harg u v]
      have hbool_ne (x y : Bool) (hxy : x ≠ y) : x = !y := by
        cases x <;> cases y <;> simp_all
      have hne_self (x : Bool) : x ≠ !x := by cases x <;> decide
      have hne_val : h (flipBlock {i₁, i₂} b) = !h b := hbool_ne _ _ hflip12
      by_cases hu : u = b i₁ <;> by_cases hv : v = b i₂
      · simp only [hu, hv, ite_true, hne_self, false_and, ite_false]
      · simp only [hu, hv, ite_true, ite_false, hne_self, false_and, hflip2]
      · simp only [hu, hv, ite_true, ite_false, hne_self, and_false, hflip1]
      · simp only [hu, hv, ite_false]
        simp only [hbool_ne u (b i₁) hu, hbool_ne v (b i₂) hv, and_self, ite_true, hne_val]
    have hf2_eq (y : BitString 2) :
        f2 y = if y 0 = !b i₁ ∧ y 1 = !b i₂ then !h b else h b := by
      convert hf2_val (y 0) (y 1) using 2
      funext k; fin_cases k <;> rfl
    have mk_id1_from_0 (c : Bool) (hc : ∀ z : Bool, f2 (fun k => if k = 0 then z else c) = z) :
        IsRestriction id1 h := by
      have hid_f2 : IsRestriction id1 f2 :=
        ⟨⟨fun _ => 0, fun u v _ => Subsingleton.elim u v⟩,
         fun k => if k = 0 then Sum.inr 0 else Sum.inl c,
         fun u => by fin_cases u; rfl,
         fun k hk => ⟨c, by
           fin_cases k
           · exact absurd rfl (hk 0)
           · simp⟩,
         fun z => by
           have : (fun k : Fin 2 => Sum.elim id z (if k = 0 then Sum.inr 0 else Sum.inl c)) =
               fun k => if k = 0 then z 0 else c := by funext k; fin_cases k <;> rfl
           rw [this, hc (z 0)]⟩
      exact isRestriction_trans hid_f2 hf2_restr
    have mk_id1_from_1 (c : Bool) (hc : ∀ z : Bool, f2 (fun k => if k = 0 then c else z) = z) :
        IsRestriction id1 h := by
      have hid_f2 : IsRestriction id1 f2 :=
        ⟨⟨fun _ => 1, fun u v _ => Subsingleton.elim u v⟩,
         fun k => if k = 1 then Sum.inr 0 else Sum.inl c,
         fun u => by fin_cases u; rfl,
         fun k hk => ⟨c, by
           fin_cases k
           · simp
           · exact absurd rfl (hk 0)⟩,
         fun z => by
           have : (fun k : Fin 2 => Sum.elim id z (if k = 1 then Sum.inr 0 else Sum.inl c)) =
               fun k => if k = 0 then c else z 0 := by funext k; fin_cases k <;> rfl
           rw [this, hc (z 0)]⟩
      exact isRestriction_trans hid_f2 hf2_restr
    cases hhb : h b <;> cases hbi1 : b i₁ <;> cases hbi2 : b i₂
    · have hf2_and : f2 = and2 := by
        funext y; rw [hf2_eq, and2_apply, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      have hand1 : IsRestriction and2 (recBool h 1) :=
        isRestriction_recBool_one (hf2_and ▸ hf2_restr)
      have hor3 : IsRestriction or2 (recBool h 3) := by
        have hstep2 : IsRestriction (fun y : BitString 2 => and2 (fun k => !y k))
            (recBool h 2) := by
          have := isRestriction_const_one_comp (hf2_and ▸ hf2_restr) hnot1_r1 hnot1_r1
            (hsurj_rec 1)
          convert this using 1; funext y; congr 1; funext k; fin_cases k <;> rfl
        have hstep3 := isRestriction_unary_comp hnot1 hstep2 (hsurj_rec 2)
        convert hstep3 using 1; funext y
        simp only [not1, and2_apply, or2_apply]
        cases y 0 <;> cases y 1 <;> decide
      exact ⟨⟨1, le_rfl, by decide, hand1⟩, ⟨3, by decide, le_rfl, hor3⟩⟩
    · have hid1 : IsRestriction id1 h := mk_id1_from_0 false fun z => by
        rw [hf2_val, hhb, hbi1, hbi2]; cases z <;> decide
      have hid1_r1 : IsRestriction id1 (recBool h 1) := isRestriction_recBool_one hid1
      have hand2 : IsRestriction and2 (recBool h 2) := by
        have := isRestriction_const_one_comp hf2_restr hid1_r1 hnot1_r1 (hsurj_rec 1)
        convert this using 1; funext y
        rw [and2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      have hor3 : IsRestriction or2 (recBool h 3) := by
        have h2 := isRestriction_const_one_comp hf2_restr hnot1_r1 hid1_r1 (hsurj_rec 1)
        have h3 := isRestriction_unary_comp hnot1 h2 (hsurj_rec 2)
        convert h3 using 1; funext y
        simp only [not1, or2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      exact ⟨⟨2, by decide, by decide, hand2⟩, ⟨3, by decide, le_rfl, hor3⟩⟩
    · have hid1 : IsRestriction id1 h := mk_id1_from_1 false fun z => by
        rw [hf2_val, hhb, hbi1, hbi2]; cases z <;> decide
      have hid1_r1 : IsRestriction id1 (recBool h 1) := isRestriction_recBool_one hid1
      have hand2 : IsRestriction and2 (recBool h 2) := by
        have := isRestriction_const_one_comp hf2_restr hnot1_r1 hid1_r1 (hsurj_rec 1)
        convert this using 1; funext y
        rw [and2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      have hor3 : IsRestriction or2 (recBool h 3) := by
        have h2 := isRestriction_const_one_comp hf2_restr hid1_r1 hnot1_r1 (hsurj_rec 1)
        have h3 := isRestriction_unary_comp hnot1 h2 (hsurj_rec 2)
        convert h3 using 1; funext y
        simp only [not1, or2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      exact ⟨⟨2, by decide, by decide, hand2⟩, ⟨3, by decide, le_rfl, hor3⟩⟩
    · have hand2 : IsRestriction and2 (recBool h 2) := by
        have := isRestriction_const_one_comp hf2_restr hnot1_r1 hnot1_r1 (hsurj_rec 1)
        convert this using 1; funext y
        rw [and2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      have hor2 : IsRestriction or2 (recBool h 2) := by
        have h2 := isRestriction_unary_comp hnot1
          (isRestriction_recBool_one hf2_restr) (hsurj_rec 1)
        convert h2 using 1; funext y
        simp only [not1, or2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      exact ⟨⟨2, by decide, by decide, hand2⟩, ⟨2, by decide, by decide, hor2⟩⟩
    · have hand2 : IsRestriction and2 (recBool h 2) := by
        have h2 := isRestriction_unary_comp hnot1
          (isRestriction_recBool_one hf2_restr) (hsurj_rec 1)
        convert h2 using 1; funext y
        simp only [not1, and2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      have hor2 : IsRestriction or2 (recBool h 2) := by
        have := isRestriction_const_one_comp hf2_restr hnot1_r1 hnot1_r1 (hsurj_rec 1)
        convert this using 1; funext y
        rw [or2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      exact ⟨⟨2, by decide, by decide, hand2⟩, ⟨2, by decide, by decide, hor2⟩⟩
    · have hid1 : IsRestriction id1 h := mk_id1_from_1 true fun z => by
        rw [hf2_val, hhb, hbi1, hbi2]; cases z <;> decide
      have hid1_r1 : IsRestriction id1 (recBool h 1) := isRestriction_recBool_one hid1
      have hor2 : IsRestriction or2 (recBool h 2) := by
        have := isRestriction_const_one_comp hf2_restr hnot1_r1 hid1_r1 (hsurj_rec 1)
        convert this using 1; funext y
        rw [or2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      have hand3 : IsRestriction and2 (recBool h 3) := by
        have h2 := isRestriction_const_one_comp hf2_restr hid1_r1 hnot1_r1 (hsurj_rec 1)
        have h3 := isRestriction_unary_comp hnot1 h2 (hsurj_rec 2)
        convert h3 using 1; funext y
        simp only [not1, and2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      exact ⟨⟨3, by decide, le_rfl, hand3⟩, ⟨2, by decide, by decide, hor2⟩⟩
    · have hid1 : IsRestriction id1 h := mk_id1_from_0 true fun z => by
        rw [hf2_val, hhb, hbi1, hbi2]; cases z <;> decide
      have hid1_r1 : IsRestriction id1 (recBool h 1) := isRestriction_recBool_one hid1
      have hor2 : IsRestriction or2 (recBool h 2) := by
        have := isRestriction_const_one_comp hf2_restr hid1_r1 hnot1_r1 (hsurj_rec 1)
        convert this using 1; funext y
        rw [or2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      have hand3 : IsRestriction and2 (recBool h 3) := by
        have h2 := isRestriction_const_one_comp hf2_restr hnot1_r1 hid1_r1 (hsurj_rec 1)
        have h3 := isRestriction_unary_comp hnot1 h2 (hsurj_rec 2)
        convert h3 using 1; funext y
        simp only [not1, and2_apply, hf2_eq, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      exact ⟨⟨3, by decide, le_rfl, hand3⟩, ⟨2, by decide, by decide, hor2⟩⟩
    · have hf2_or : f2 = or2 := by
        funext y; rw [hf2_eq, or2_apply, hhb, hbi1, hbi2]
        cases y 0 <;> cases y 1 <;> decide
      have hor1 : IsRestriction or2 (recBool h 1) :=
        isRestriction_recBool_one (hf2_or ▸ hf2_restr)
      have hand3 : IsRestriction and2 (recBool h 3) := by
        have hstep2 : IsRestriction (fun y : BitString 2 => or2 (fun k => !y k))
            (recBool h 2) := by
          have := isRestriction_const_one_comp (hf2_or ▸ hf2_restr) hnot1_r1 hnot1_r1
            (hsurj_rec 1)
          convert this using 1; funext y; congr 1; funext k; fin_cases k <;> rfl
        have hstep3 := isRestriction_unary_comp hnot1 hstep2 (hsurj_rec 2)
        convert hstep3 using 1; funext y
        simp only [not1, and2_apply, or2_apply]
        cases y 0 <;> cases y 1 <;> decide
      exact ⟨⟨3, by decide, le_rfl, hand3⟩, ⟨1, le_rfl, by decide, hor1⟩⟩

end Papers.arxiv_2407_08385
