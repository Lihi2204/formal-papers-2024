module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06924.SmallBundles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric-Difference Walk Decomposition of Two Heavy Allocations

This module formalizes the edge-pairing walk decomposition of `H₁ ⊕ H₂` used in Section 2
(`main.tex:897–954`) and Section 3 (`main.tex:981–987`, `main.tex:1003–1010`) of Kurt Mehlhorn,
*"Maximizing Nash Social Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case"*
(`arXiv:2411.06924`).

Given any two heavy allocations `H₁, H₂ : HeavyAlloc I` and any set `HingeSet : Finset (Fin n)` of
agents whose heavy-degree parities agree (`H₁.hdeg v % 2 = H₂.hdeg v % 2`), we pair incident edges
of `H₁ ⊕ H₂` at every agent: first opposite-type `(H₁, H₂)` pairs (through-nodes), then on
`HingeSet` all remaining majority-type edges in pairs (hinges), leaving excess majority-type edges
outside `HingeSet` unpaired as walk endpoints.

## Main definitions

* `Papers.arxiv_2411_06924.DiffGood`: heavy goods assigned to different agents in `H₁` and `H₂`.
* `Papers.arxiv_2411_06924.Stub`: half-edges `(e, side)` of `H₁ ⊕ H₂` (`false` for `H₁`, `true`
  for `H₂`).
* `Papers.arxiv_2411_06924.SymDiffWalk`: maximal walk of pairwise-distinct stubs in `H₁ ⊕ H₂`
  with all interior transitions paired by through-pairs or hinge-pairs.

## Main results

* `Papers.arxiv_2411_06924.exists_symDiff_walk`: every agent `i ∉ HingeSet` with
  `H₁.hdeg i ≠ H₂.hdeg i` is the start endpoint of a maximal `SymDiffWalk`.
* `Papers.arxiv_2411_06924.SymDiffWalk.flipSegment`: flipping any contiguous segment `[a..b]`
  yields dual heavy allocations `(H₁', H₂')` with exact telescoping degree-change formulas,
  hinge-multiplicity bounds, and strictly reduced symmetric-difference distance.
-/

namespace Papers.arxiv_2411_06924

public section

section WalkDecomposition

variable {n m : ℕ} {I : HalfIntInstance n m}

/-- Heavy goods on which `H₁` and `H₂` disagree. -/
abbrev DiffGood (H₁ H₂ : HeavyAlloc I) : Type :=
  { g : { g : Fin m // I.IsHeavyGood g } // H₁.owner g ≠ H₂.owner g }

/-- A half-edge (stub) of `H₁ ⊕ H₂`: `(e, false)` is the `H₁`-endpoint of `e` and `(e, true)` is
the `H₂`-endpoint of `e`. -/
abbrev Stub (H₁ H₂ : HeavyAlloc I) : Type := DiffGood H₁ H₂ × Bool

/-- The agent incident to a stub. -/
@[expose] def stubAgent {H₁ H₂ : HeavyAlloc I} (s : Stub H₁ H₂) : Fin n :=
  if s.2 then H₂.owner s.1.1 else H₁.owner s.1.1

theorem stubAgent_eq {H₁ H₂ : HeavyAlloc I} (s : Stub H₁ H₂) :
    stubAgent s = if s.2 then H₂.owner s.1.1 else H₁.owner s.1.1 := rfl

/-- Traverse across the heavy good to the opposite stub. -/
@[expose] def flipGood {H₁ H₂ : HeavyAlloc I} (s : Stub H₁ H₂) : Stub H₁ H₂ :=
  (s.1, !s.2)

theorem flipGood_eq {H₁ H₂ : HeavyAlloc I} (s : Stub H₁ H₂) :
    flipGood s = (s.1, !s.2) := rfl

@[simp]
theorem flipGood_flipGood {H₁ H₂ : HeavyAlloc I} (s : Stub H₁ H₂) :
    flipGood (flipGood s) = s := by
  cases s with | mk e b => cases b <;> rfl

theorem flipGood_ne_self {H₁ H₂ : HeavyAlloc I} (s : Stub H₁ H₂) : flipGood s ≠ s := by
  cases s with | mk e b => cases b <;> simp [flipGood]

theorem flipGood_injective {H₁ H₂ : HeavyAlloc I} :
    Function.Injective (flipGood (H₁ := H₁) (H₂ := H₂)) :=
  Function.LeftInverse.injective flipGood_flipGood

/-- `H₁`-degree difference at `v` equals the difference between the number of `H₁`-stubs and
`H₂`-stubs of `H₁ ⊕ H₂` incident to `v`. -/
private theorem diff_card_sub_eq_hdeg_sub (H₁ H₂ : HeavyAlloc I) (v : Fin n) :
    let a := (Finset.univ.filter fun e : DiffGood H₁ H₂ => H₁.owner e.1 = v).card
    let o := (Finset.univ.filter fun e : DiffGood H₁ H₂ => H₂.owner e.1 = v).card
    (a : ℤ) - o = (H₁.hdeg v : ℤ) - H₂.hdeg v := by
  classical
  intro a o
  let sh := (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
    H₁.owner g = v ∧ H₂.owner g = v).card
  have h1 : H₁.hdeg v = a + sh := by
    have hsplit : Finset.univ.filter (fun g : { g : Fin m // I.IsHeavyGood g } => H₁.owner g = v) =
        (Finset.univ.filter fun g => H₁.owner g = v ∧ H₁.owner g ≠ H₂.owner g) ∪
        (Finset.univ.filter fun g => H₁.owner g = v ∧ H₂.owner g = v) := by
      ext g; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; by_cases h2 : H₂.owner g = v
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl ⟨h, by rw [h]; exact Ne.symm h2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint
        (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
          H₁.owner g = v ∧ H₁.owner g ≠ H₂.owner g)
        (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
          H₁.owner g = v ∧ H₂.owner g = v) :=
      Finset.disjoint_left.2 fun g ha hb => by
        have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; omega
    have ha_eq : a = (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
        H₁.owner g = v ∧ H₁.owner g ≠ H₂.owner g).card := by
      refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h)
        (fun g hg => ?_)
      · have h1e := (Finset.mem_filter.1 he).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1e, e.2⟩
      · have ⟨h1g, hne⟩ := (Finset.mem_filter.1 hg).2
        exact ⟨⟨g, hne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1g⟩, rfl⟩
    simp only [HeavyAlloc.hdeg_eq_card]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ha_eq]
  have h2 : H₂.hdeg v = o + sh := by
    have hsplit : Finset.univ.filter (fun g : { g : Fin m // I.IsHeavyGood g } => H₂.owner g = v) =
        (Finset.univ.filter fun g => H₂.owner g = v ∧ H₁.owner g ≠ H₂.owner g) ∪
        (Finset.univ.filter fun g => H₁.owner g = v ∧ H₂.owner g = v) := by
      ext g; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; by_cases h1g : H₁.owner g = v
        · exact Or.inr ⟨h1g, h⟩
        · exact Or.inl ⟨h, by rw [h]; exact h1g⟩
      · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact h
    have hdisj : Disjoint
        (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
          H₂.owner g = v ∧ H₁.owner g ≠ H₂.owner g)
        (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
          H₁.owner g = v ∧ H₂.owner g = v) :=
      Finset.disjoint_left.2 fun g ha hb => by
        have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; omega
    have ho_eq : o = (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
        H₂.owner g = v ∧ H₁.owner g ≠ H₂.owner g).card := by
      refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h)
        (fun g hg => ?_)
      · have h2e := (Finset.mem_filter.1 he).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2e, e.2⟩
      · have ⟨h2g, hne⟩ := (Finset.mem_filter.1 hg).2
        exact ⟨⟨g, hne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2g⟩, rfl⟩
    simp only [HeavyAlloc.hdeg_eq_card]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ho_eq]
  omega

/-- A maximal edge-pairing walk in `H₁ ⊕ H₂` with hinges restricted to `HingeSet`. Every step
`r < steps.length` traverses a distinct heavy good `(steps[r]).1` from stub `steps[r]` to
`flipGood steps[r]`. -/
structure SymDiffWalk (H₁ H₂ : HeavyAlloc I) (HingeSet : Finset (Fin n)) where
  /-- Nonempty sequence of entry stubs `s₀, s₁, …, s_L` along the walk. -/
  steps : List (Stub H₁ H₂)
  /-- The walk has at least one edge. -/
  nonempty : 0 < steps.length
  /-- All `2 * steps.length` traversed stubs (`s_r` and `flipGood s_r`) are pairwise distinct. -/
  nodup_stubs : (steps ++ steps.map flipGood).Nodup
  /-- Start agent lies outside `HingeSet` and has majority type `(steps[0]).2`. -/
  start_not_hinge : stubAgent (steps[0]'nonempty) ∉ HingeSet
  /-- Start stub has the strict majority type at its agent. -/
  start_majority :
    if (steps[0]'nonempty).2 then H₁.hdeg (stubAgent (steps[0]'nonempty)) <
      H₂.hdeg (stubAgent (steps[0]'nonempty))
    else H₂.hdeg (stubAgent (steps[0]'nonempty)) < H₁.hdeg (stubAgent (steps[0]'nonempty))
  /-- End agent lies outside `HingeSet`. -/
  end_not_hinge : stubAgent (flipGood (steps[steps.length - 1]'(by omega))) ∉ HingeSet
  /-- End stub has the strict majority type at its agent. -/
  end_majority :
    let t := flipGood (steps[steps.length - 1]'(by omega))
    if t.2 then H₁.hdeg (stubAgent t) < H₂.hdeg (stubAgent t)
    else H₂.hdeg (stubAgent t) < H₁.hdeg (stubAgent t)
  /-- Consecutive stubs meet at the same agent. -/
  trans_agent : ∀ (r : ℕ) (hr : r + 1 < steps.length),
    stubAgent (steps[r + 1]'hr) = stubAgent (flipGood (steps[r]'(by omega)))
  /-- Same-type interior transitions (hinges) occur only in `HingeSet` with the strict majority
  type. -/
  trans_hinge : ∀ (r : ℕ) (hr : r + 1 < steps.length),
    (flipGood (steps[r]'(by omega))).2 = (steps[r + 1]'hr).2 →
    let v := stubAgent (steps[r + 1]'hr)
    v ∈ HingeSet ∧
    (if (steps[r + 1]'hr).2 then H₁.hdeg v < H₂.hdeg v else H₂.hdeg v < H₁.hdeg v)
  /-- Excess-stub bound at every agent `v`: twice the number of `H₁`-hinges (resp. `H₂`-hinges)
  at `v` is bounded by `H₁.hdeg v - H₂.hdeg v` (resp. `H₂.hdeg v - H₁.hdeg v`). -/
  hinge_bound_left : ∀ v : Fin n,
    2 * ((Finset.range (steps.length - 1)).filter fun r =>
      if hr : r + 1 < steps.length then
        stubAgent (steps[r + 1]'hr) = v ∧ (flipGood (steps[r]'(by omega))).2 = false ∧
        (steps[r + 1]'hr).2 = false
      else False).card ≤ H₁.hdeg v - H₂.hdeg v
  /-- Symmetric excess-stub bound for `H₂`-hinges at `v`. -/
  hinge_bound_right : ∀ v : Fin n,
    2 * ((Finset.range (steps.length - 1)).filter fun r =>
      if hr : r + 1 < steps.length then
        stubAgent (steps[r + 1]'hr) = v ∧ (flipGood (steps[r]'(by omega))).2 = true ∧
        (steps[r + 1]'hr).2 = true
      else False).card ≤ H₂.hdeg v - H₁.hdeg v
  /-- If start and end occur at the same agent `v`, then `2 ≤ |H₁.hdeg v - H₂.hdeg v|`. -/
  same_endpoint_gap :
    stubAgent (steps[0]'nonempty) =
      stubAgent (flipGood (steps[steps.length - 1]'(by omega))) →
    let v := stubAgent (steps[0]'nonempty)
    (steps[0]'nonempty).2 = (flipGood (steps[steps.length - 1]'(by omega))).2 ∧
    (if (steps[0]'nonempty).2 then H₁.hdeg v + 2 ≤ H₂.hdeg v else H₂.hdeg v + 2 ≤ H₁.hdeg v)

/-- Every agent `i ∉ HingeSet` with `H₁.hdeg i ≠ H₂.hdeg i` is the start endpoint of a maximal
`SymDiffWalk H₁ H₂ HingeSet`. -/
theorem exists_symDiff_walk (H₁ H₂ : HeavyAlloc I) (HingeSet : Finset (Fin n))
    (hpar : ∀ v ∈ HingeSet, H₁.hdeg v % 2 = H₂.hdeg v % 2)
    {i : Fin n} (hi_not : i ∉ HingeSet) (hi_ne : H₁.hdeg i ≠ H₂.hdeg i) :
    ∃ W : SymDiffWalk H₁ H₂ HingeSet, stubAgent (W.steps[0]'W.nonempty) = i := by
  classical
  -- Enumerate `H₁`-stubs and `H₂`-stubs of `H₁ ⊕ H₂` at each agent `v`.
  let S₁ (v : Fin n) := { e : DiffGood H₁ H₂ // H₁.owner e.1 = v }
  let S₂ (v : Fin n) := { e : DiffGood H₁ H₂ // H₂.owner e.1 = v }
  let a (v : Fin n) : ℕ := Fintype.card (S₁ v)
  let o (v : Fin n) : ℕ := Fintype.card (S₂ v)
  let e₁ (v : Fin n) : S₁ v ≃ Fin (a v) := Fintype.equivFin (S₁ v)
  let e₂ (v : Fin n) : S₂ v ≃ Fin (o v) := Fintype.equivFin (S₂ v)
  have hdiff (v : Fin n) : (a v : ℤ) - o v = (H₁.hdeg v : ℤ) - H₂.hdeg v := by
    have ha : a v = (Finset.univ.filter fun e : DiffGood H₁ H₂ => H₁.owner e.1 = v).card := by
      dsimp only [a, S₁]; rw [Fintype.card_subtype]
    have ho : o v = (Finset.univ.filter fun e : DiffGood H₁ H₂ => H₂.owner e.1 = v).card := by
      dsimp only [o, S₂]; rw [Fintype.card_subtype]
    rw [ha, ho]; exact diff_card_sub_eq_hdeg_sub H₁ H₂ v
  -- Define the partial involution `pairAt : Stub H₁ H₂ → Option (Stub H₁ H₂)` at every agent.
  let pairAt : Stub H₁ H₂ → Option (Stub H₁ H₂) := fun s =>
    match s with
    | (e, false) =>
      let v := H₁.owner e.1
      let k := min (a v) (o v)
      let idx := (e₁ v ⟨e, rfl⟩).1
      if h : idx < k then
        some (((e₂ v).symm ⟨idx, lt_of_lt_of_le h (min_le_right _ _)⟩).1, true)
      else if hv : v ∈ HingeSet then
        have hpar_v : (a v - k) % 2 = 0 := by
          have := hdiff v; have := hpar v hv; omega
        have hidx_lt : idx < a v := (e₁ v ⟨e, rfl⟩).2
        if hev : (idx - k) % 2 = 0 then
          some (((e₁ v).symm ⟨idx + 1, by omega⟩).1, false)
        else
          some (((e₁ v).symm ⟨idx - 1, by omega⟩).1, false)
      else none
    | (e, true) =>
      let v := H₂.owner e.1
      let k := min (a v) (o v)
      let idx := (e₂ v ⟨e, rfl⟩).1
      if h : idx < k then
        some (((e₁ v).symm ⟨idx, lt_of_lt_of_le h (min_le_left _ _)⟩).1, false)
      else if hv : v ∈ HingeSet then
        have hpar_v : (o v - k) % 2 = 0 := by
          have := hdiff v; have := hpar v hv; omega
        have hidx_lt : idx < o v := (e₂ v ⟨e, rfl⟩).2
        if hev : (idx - k) % 2 = 0 then
          some (((e₂ v).symm ⟨idx + 1, by omega⟩).1, true)
        else
          some (((e₂ v).symm ⟨idx - 1, by omega⟩).1, true)
      else none
  -- Index-transport helpers for `e₁` and `e₂` across dependent `owner` equalities.
  have he1_val : ∀ (v : Fin n) (k : Fin (a v)),
      (e₁ (H₁.owner ((e₁ v).symm k).1.1) ⟨((e₁ v).symm k).1, rfl⟩).1 = k.1 := by
    intro v k
    generalize hx : (e₁ v).symm k = x
    rcases x with ⟨e, he⟩
    dsimp only at he ⊢
    subst he
    exact congrArg Fin.val ((Equiv.eq_symm_apply (e₁ (H₁.owner e.1))).1 hx.symm)
  have he2_val : ∀ (v : Fin n) (k : Fin (o v)),
      (e₂ (H₂.owner ((e₂ v).symm k).1.1) ⟨((e₂ v).symm k).1, rfl⟩).1 = k.1 := by
    intro v k
    generalize hx : (e₂ v).symm k = x
    rcases x with ⟨e, he⟩
    dsimp only at he ⊢
    subst he
    exact congrArg Fin.val ((Equiv.eq_symm_apply (e₂ (H₂.owner e.1))).1 hx.symm)
  have he1_symm_eq : ∀ (v w : Fin n) (hvw : w = v) (k : Fin (a w)) (e : DiffGood H₁ H₂)
      (he : H₁.owner e.1 = v), k.1 = (e₁ v ⟨e, he⟩).1 → ((e₁ w).symm k).1 = e := by
    intro v w hvw k e he hk
    subst hvw
    have hk' : k = e₁ w ⟨e, he⟩ := Fin.ext hk
    rw [hk', Equiv.symm_apply_apply]
  have he2_symm_eq : ∀ (v w : Fin n) (hvw : w = v) (k : Fin (o w)) (e : DiffGood H₁ H₂)
      (he : H₂.owner e.1 = v), k.1 = (e₂ v ⟨e, he⟩).1 → ((e₂ w).symm k).1 = e := by
    intro v w hvw k e he hk
    subst hvw
    have hk' : k = e₂ w ⟨e, he⟩ := Fin.ext hk
    rw [hk', Equiv.symm_apply_apply]
  -- Core properties of `pairAt`.
  have hpair_agent : ∀ s t : Stub H₁ H₂, pairAt s = some t → stubAgent t = stubAgent s := by
    rintro ⟨e, b⟩ t hst
    cases b
    · dsimp only [pairAt] at hst
      split_ifs at hst with h1 h2 h3
      · injection hst with ht; subst ht
        simpa [stubAgent] using ((e₂ (H₁.owner e.1)).symm _).2
      · injection hst with ht; subst ht
        simpa [stubAgent] using ((e₁ (H₁.owner e.1)).symm _).2
      · injection hst with ht; subst ht
        simpa [stubAgent] using ((e₁ (H₁.owner e.1)).symm _).2
    · dsimp only [pairAt] at hst
      split_ifs at hst with h1 h2 h3
      · injection hst with ht; subst ht
        simpa [stubAgent] using ((e₁ (H₂.owner e.1)).symm _).2
      · injection hst with ht; subst ht
        simpa [stubAgent] using ((e₂ (H₂.owner e.1)).symm _).2
      · injection hst with ht; subst ht
        simpa [stubAgent] using ((e₂ (H₂.owner e.1)).symm _).2
  have hpair_symm : ∀ s t : Stub H₁ H₂, pairAt s = some t → pairAt t = some s := by
    rintro ⟨e, b⟩ t hst
    cases b
    · dsimp only [pairAt] at hst
      split_ifs at hst with h1 h2 h3
      · injection hst with ht; subst ht
        let k : Fin (o (H₁.owner e.1)) :=
          ⟨(e₁ (H₁.owner e.1) ⟨e, rfl⟩).1, lt_of_lt_of_le h1 (min_le_right _ _)⟩
        have hxv : H₂.owner ((e₂ (H₁.owner e.1)).symm k).1.1 = H₁.owner e.1 :=
          ((e₂ (H₁.owner e.1)).symm k).2
        have hidx2 := he2_val (H₁.owner e.1) k
        have h1' : (e₂ (H₂.owner ((e₂ (H₁.owner e.1)).symm k).1.1)
            ⟨((e₂ (H₁.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (H₂.owner ((e₂ (H₁.owner e.1)).symm k).1.1))
                (o (H₂.owner ((e₂ (H₁.owner e.1)).symm k).1.1)) := by
          rw [hidx2, hxv]; exact h1
        dsimp only [pairAt]
        rw [dite_eq_left h1']
        congr 1; exact Prod.ext (he1_symm_eq (H₁.owner e.1) _ hxv _ e rfl hidx2) rfl
      · injection hst with ht; subst ht
        have hpar_v : (a (H₁.owner e.1) - min (a (H₁.owner e.1)) (o (H₁.owner e.1))) % 2 = 0 := by
          have := hdiff (H₁.owner e.1); have := hpar (H₁.owner e.1) h2; omega
        have hidx_lt : (e₁ (H₁.owner e.1) ⟨e, rfl⟩).1 < a (H₁.owner e.1) :=
          (e₁ (H₁.owner e.1) ⟨e, rfl⟩).2
        let k : Fin (a (H₁.owner e.1)) := ⟨(e₁ (H₁.owner e.1) ⟨e, rfl⟩).1 + 1, by omega⟩
        have hxv : H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1 = H₁.owner e.1 :=
          ((e₁ (H₁.owner e.1)).symm k).2
        have hidx2 := he1_val (H₁.owner e.1) k
        have hn1 : ¬ (e₁ (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1)
            ⟨((e₁ (H₁.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1))
                (o (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1)) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have h2' : H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1 ∈ HingeSet := hxv.symm ▸ h2
        have hn3 : ¬ ((e₁ (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1)
            ⟨((e₁ (H₁.owner e.1)).symm k).1, rfl⟩).1 -
            min (a (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1))
                (o (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1))) % 2 = 0 := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        dsimp only [pairAt]
        rw [dite_eq_right hn1, dite_eq_left h2', dite_eq_right hn3]
        congr 1; exact Prod.ext (he1_symm_eq (H₁.owner e.1) _ hxv _ e rfl
          (by dsimp only [k] at hidx2; dsimp only; rw [hidx2]; omega)) rfl
      · injection hst with ht; subst ht
        have hpar_v : (a (H₁.owner e.1) - min (a (H₁.owner e.1)) (o (H₁.owner e.1))) % 2 = 0 := by
          have := hdiff (H₁.owner e.1); have := hpar (H₁.owner e.1) h2; omega
        have hidx_lt : (e₁ (H₁.owner e.1) ⟨e, rfl⟩).1 < a (H₁.owner e.1) :=
          (e₁ (H₁.owner e.1) ⟨e, rfl⟩).2
        let k : Fin (a (H₁.owner e.1)) := ⟨(e₁ (H₁.owner e.1) ⟨e, rfl⟩).1 - 1, by omega⟩
        have hxv : H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1 = H₁.owner e.1 :=
          ((e₁ (H₁.owner e.1)).symm k).2
        have hidx2 := he1_val (H₁.owner e.1) k
        have hn1 : ¬ (e₁ (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1)
            ⟨((e₁ (H₁.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1))
                (o (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1)) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have h2' : H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1 ∈ HingeSet := hxv.symm ▸ h2
        have h3' : ((e₁ (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1)
            ⟨((e₁ (H₁.owner e.1)).symm k).1, rfl⟩).1 -
            min (a (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1))
                (o (H₁.owner ((e₁ (H₁.owner e.1)).symm k).1.1))) % 2 = 0 := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        dsimp only [pairAt]
        rw [dite_eq_right hn1, dite_eq_left h2', dite_eq_left h3']
        congr 1; exact Prod.ext (he1_symm_eq (H₁.owner e.1) _ hxv _ e rfl
          (by dsimp only [k] at hidx2; dsimp only; rw [hidx2]; omega)) rfl
    · dsimp only [pairAt] at hst
      split_ifs at hst with h1 h2 h3
      · injection hst with ht; subst ht
        let k : Fin (a (H₂.owner e.1)) :=
          ⟨(e₂ (H₂.owner e.1) ⟨e, rfl⟩).1, lt_of_lt_of_le h1 (min_le_left _ _)⟩
        have hxv : H₁.owner ((e₁ (H₂.owner e.1)).symm k).1.1 = H₂.owner e.1 :=
          ((e₁ (H₂.owner e.1)).symm k).2
        have hidx2 := he1_val (H₂.owner e.1) k
        have h1' : (e₁ (H₁.owner ((e₁ (H₂.owner e.1)).symm k).1.1)
            ⟨((e₁ (H₂.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (H₁.owner ((e₁ (H₂.owner e.1)).symm k).1.1))
                (o (H₁.owner ((e₁ (H₂.owner e.1)).symm k).1.1)) := by
          rw [hidx2, hxv]; exact h1
        dsimp only [pairAt]
        rw [dite_eq_left h1']
        congr 1; exact Prod.ext (he2_symm_eq (H₂.owner e.1) _ hxv _ e rfl hidx2) rfl
      · injection hst with ht; subst ht
        have hpar_v : (o (H₂.owner e.1) - min (a (H₂.owner e.1)) (o (H₂.owner e.1))) % 2 = 0 := by
          have := hdiff (H₂.owner e.1); have := hpar (H₂.owner e.1) h2; omega
        have hidx_lt : (e₂ (H₂.owner e.1) ⟨e, rfl⟩).1 < o (H₂.owner e.1) :=
          (e₂ (H₂.owner e.1) ⟨e, rfl⟩).2
        let k : Fin (o (H₂.owner e.1)) := ⟨(e₂ (H₂.owner e.1) ⟨e, rfl⟩).1 + 1, by omega⟩
        have hxv : H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1 = H₂.owner e.1 :=
          ((e₂ (H₂.owner e.1)).symm k).2
        have hidx2 := he2_val (H₂.owner e.1) k
        have hn1 : ¬ (e₂ (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1)
            ⟨((e₂ (H₂.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1))
                (o (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1)) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have h2' : H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1 ∈ HingeSet := hxv.symm ▸ h2
        have hn3 : ¬ ((e₂ (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1)
            ⟨((e₂ (H₂.owner e.1)).symm k).1, rfl⟩).1 -
            min (a (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1))
                (o (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1))) % 2 = 0 := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        dsimp only [pairAt]
        rw [dite_eq_right hn1, dite_eq_left h2', dite_eq_right hn3]
        congr 1; exact Prod.ext (he2_symm_eq (H₂.owner e.1) _ hxv _ e rfl
          (by dsimp only [k] at hidx2; dsimp only; rw [hidx2]; omega)) rfl
      · injection hst with ht; subst ht
        have hpar_v : (o (H₂.owner e.1) - min (a (H₂.owner e.1)) (o (H₂.owner e.1))) % 2 = 0 := by
          have := hdiff (H₂.owner e.1); have := hpar (H₂.owner e.1) h2; omega
        have hidx_lt : (e₂ (H₂.owner e.1) ⟨e, rfl⟩).1 < o (H₂.owner e.1) :=
          (e₂ (H₂.owner e.1) ⟨e, rfl⟩).2
        let k : Fin (o (H₂.owner e.1)) := ⟨(e₂ (H₂.owner e.1) ⟨e, rfl⟩).1 - 1, by omega⟩
        have hxv : H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1 = H₂.owner e.1 :=
          ((e₂ (H₂.owner e.1)).symm k).2
        have hidx2 := he2_val (H₂.owner e.1) k
        have hn1 : ¬ (e₂ (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1)
            ⟨((e₂ (H₂.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1))
                (o (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1)) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have h2' : H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1 ∈ HingeSet := hxv.symm ▸ h2
        have h3' : ((e₂ (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1)
            ⟨((e₂ (H₂.owner e.1)).symm k).1, rfl⟩).1 -
            min (a (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1))
                (o (H₂.owner ((e₂ (H₂.owner e.1)).symm k).1.1))) % 2 = 0 := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        dsimp only [pairAt]
        rw [dite_eq_right hn1, dite_eq_left h2', dite_eq_left h3']
        congr 1; exact Prod.ext (he2_symm_eq (H₂.owner e.1) _ hxv _ e rfl
          (by dsimp only [k] at hidx2; dsimp only; rw [hidx2]; omega)) rfl
  have hpair_ne_self : ∀ s : Stub H₁ H₂, pairAt s ≠ some s := by
    rintro ⟨e, b⟩ h
    cases b
    · dsimp only [pairAt] at h
      split_ifs at h with h1 h2 h3
      · simp at h
      · injection h with h'; have hval := congrArg Prod.fst h'
        have hidx := congrArg (fun x => (e₁ (H₁.owner e.1) x).1)
          (Subtype.ext hval : ((e₁ (H₁.owner e.1)).symm _) = ⟨e, rfl⟩)
        simp at hidx
      · injection h with h'; have hval := congrArg Prod.fst h'
        have hidx := congrArg (fun x => (e₁ (H₁.owner e.1) x).1)
          (Subtype.ext hval : ((e₁ (H₁.owner e.1)).symm _) = ⟨e, rfl⟩)
        simp at hidx; omega
    · dsimp only [pairAt] at h
      split_ifs at h with h1 h2 h3
      · simp at h
      · injection h with h'; have hval := congrArg Prod.fst h'
        have hidx := congrArg (fun x => (e₂ (H₂.owner e.1) x).1)
          (Subtype.ext hval : ((e₂ (H₂.owner e.1)).symm _) = ⟨e, rfl⟩)
        simp at hidx
      · injection h with h'; have hval := congrArg Prod.fst h'
        have hidx := congrArg (fun x => (e₂ (H₂.owner e.1) x).1)
          (Subtype.ext hval : ((e₂ (H₂.owner e.1)).symm _) = ⟨e, rfl⟩)
        simp at hidx; omega
  have hpair_none_props : ∀ s : Stub H₁ H₂, pairAt s = none →
      stubAgent s ∉ HingeSet ∧
      (if s.2 then H₁.hdeg (stubAgent s) < H₂.hdeg (stubAgent s)
       else H₂.hdeg (stubAgent s) < H₁.hdeg (stubAgent s)) := by
    rintro ⟨e, b⟩ hn
    cases b
    · dsimp only [pairAt] at hn
      split_ifs at hn with h1 h2 h3
      refine ⟨h2, ?_⟩
      have hlt : (e₁ (H₁.owner e.1) ⟨e, rfl⟩).1 < a (H₁.owner e.1) := (e₁ _ _).2
      have := hdiff (H₁.owner e.1)
      simpa [stubAgent] using (by omega : H₂.hdeg (H₁.owner e.1) < H₁.hdeg (H₁.owner e.1))
    · dsimp only [pairAt] at hn
      split_ifs at hn with h1 h2 h3
      refine ⟨h2, ?_⟩
      have hlt : (e₂ (H₂.owner e.1) ⟨e, rfl⟩).1 < o (H₂.owner e.1) := (e₂ _ _).2
      have := hdiff (H₂.owner e.1)
      simpa [stubAgent] using (by omega : H₁.hdeg (H₂.owner e.1) < H₂.hdeg (H₂.owner e.1))
  have hpair_same_props : ∀ s t : Stub H₁ H₂, pairAt s = some t → s.2 = t.2 →
      stubAgent t ∈ HingeSet ∧
      (if t.2 then H₁.hdeg (stubAgent t) < H₂.hdeg (stubAgent t)
       else H₂.hdeg (stubAgent t) < H₁.hdeg (stubAgent t)) := by
    rintro ⟨e, b⟩ t hst hsame
    have hag := hpair_agent (e, b) t hst
    cases b
    · dsimp only [pairAt] at hst
      split_ifs at hst with h1 h2 h3
      · injection hst with ht; subst ht; simp at hsame
      · injection hst with ht; subst ht
        have hlt : (e₁ (H₁.owner e.1) ⟨e, rfl⟩).1 < a (H₁.owner e.1) := (e₁ _ _).2
        have := hdiff (H₁.owner e.1)
        rw [hag]
        simpa [stubAgent] using ⟨h2, (by omega : H₂.hdeg (H₁.owner e.1) < H₁.hdeg (H₁.owner e.1))⟩
      · injection hst with ht; subst ht
        have hlt : (e₁ (H₁.owner e.1) ⟨e, rfl⟩).1 < a (H₁.owner e.1) := (e₁ _ _).2
        have := hdiff (H₁.owner e.1)
        rw [hag]
        simpa [stubAgent] using ⟨h2, (by omega : H₂.hdeg (H₁.owner e.1) < H₁.hdeg (H₁.owner e.1))⟩
    · dsimp only [pairAt] at hst
      split_ifs at hst with h1 h2 h3
      · injection hst with ht; subst ht; simp at hsame
      · injection hst with ht; subst ht
        have hlt : (e₂ (H₂.owner e.1) ⟨e, rfl⟩).1 < o (H₂.owner e.1) := (e₂ _ _).2
        have := hdiff (H₂.owner e.1)
        rw [hag]
        simpa [stubAgent] using ⟨h2, (by omega : H₁.hdeg (H₂.owner e.1) < H₂.hdeg (H₂.owner e.1))⟩
      · injection hst with ht; subst ht
        have hlt : (e₂ (H₂.owner e.1) ⟨e, rfl⟩).1 < o (H₂.owner e.1) := (e₂ _ _).2
        have := hdiff (H₂.owner e.1)
        rw [hag]
        simpa [stubAgent] using ⟨h2, (by omega : H₁.hdeg (H₂.owner e.1) < H₂.hdeg (H₂.owner e.1))⟩
  -- Excess-index characterization for `false` and `true` stubs in hinge-pairs or unpaired.
  have hexcess_false : ∀ (e : DiffGood H₁ H₂) (v : Fin n) (hv : H₁.owner e.1 = v),
      (pairAt (e, false) = none ∨ ∃ t, pairAt (e, false) = some t ∧ t.2 = false) →
      o v ≤ (e₁ v ⟨e, hv⟩).1 := by
    intro e v hv hcond
    subst hv
    rcases hcond with hn | ⟨t, hst, ht⟩
    · dsimp only [pairAt] at hn
      split_ifs at hn with h1 h2 h3
      have := (e₁ (H₁.owner e.1) ⟨e, rfl⟩).2; omega
    · dsimp only [pairAt] at hst
      split_ifs at hst with h1 h2 h3
      · injection hst with ht'; subst ht'; simp at ht
      · have := (e₁ (H₁.owner e.1) ⟨e, rfl⟩).2; omega
      · have := (e₁ (H₁.owner e.1) ⟨e, rfl⟩).2; omega
  have hexcess_true : ∀ (e : DiffGood H₁ H₂) (v : Fin n) (hv : H₂.owner e.1 = v),
      (pairAt (e, true) = none ∨ ∃ t, pairAt (e, true) = some t ∧ t.2 = true) →
      a v ≤ (e₂ v ⟨e, hv⟩).1 := by
    intro e v hv hcond
    subst hv
    rcases hcond with hn | ⟨t, hst, ht⟩
    · dsimp only [pairAt] at hn
      split_ifs at hn with h1 h2 h3
      have := (e₂ (H₂.owner e.1) ⟨e, rfl⟩).2; omega
    · dsimp only [pairAt] at hst
      split_ifs at hst with h1 h2 h3
      · injection hst with ht'; subst ht'; simp at ht
      · have := (e₂ (H₂.owner e.1) ⟨e, rfl⟩).2; omega
      · have := (e₂ (H₂.owner e.1) ⟨e, rfl⟩).2; omega
  -- Pick an unpaired starting stub `s₀` at `i`.
  have hex_s0 : ∃ s₀ : Stub H₁ H₂, stubAgent s₀ = i ∧ pairAt s₀ = none := by
    have hdi := hdiff i
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · have ho_gt : a i < o i := by omega
      let k : Fin (o i) := ⟨a i, ho_gt⟩
      refine ⟨(((e₂ i).symm k).1, true), ((e₂ i).symm k).2, ?_⟩
      dsimp only [pairAt]
      have hxv : H₂.owner ((e₂ i).symm k).1.1 = i := ((e₂ i).symm k).2
      have hidx : (e₂ (H₂.owner ((e₂ i).symm k).1.1) ⟨((e₂ i).symm k).1, rfl⟩).1 = a i :=
        he2_val i k
      have hn1 : ¬ (e₂ (H₂.owner ((e₂ i).symm k).1.1) ⟨((e₂ i).symm k).1, rfl⟩).1 <
          min (a (H₂.owner ((e₂ i).symm k).1.1)) (o (H₂.owner ((e₂ i).symm k).1.1)) := by
        rw [hidx, hxv]; omega
      have hn2 : H₂.owner ((e₂ i).symm k).1.1 ∉ HingeSet := hxv.symm ▸ hi_not
      rw [dite_eq_right hn1, dite_eq_right hn2]
    · have ha_gt : o i < a i := by omega
      let k : Fin (a i) := ⟨o i, ha_gt⟩
      refine ⟨(((e₁ i).symm k).1, false), ((e₁ i).symm k).2, ?_⟩
      dsimp only [pairAt]
      have hxv : H₁.owner ((e₁ i).symm k).1.1 = i := ((e₁ i).symm k).2
      have hidx : (e₁ (H₁.owner ((e₁ i).symm k).1.1) ⟨((e₁ i).symm k).1, rfl⟩).1 = o i :=
        he1_val i k
      have hn1 : ¬ (e₁ (H₁.owner ((e₁ i).symm k).1.1) ⟨((e₁ i).symm k).1, rfl⟩).1 <
          min (a (H₁.owner ((e₁ i).symm k).1.1)) (o (H₁.owner ((e₁ i).symm k).1.1)) := by
        rw [hidx, hxv]; omega
      have hn2 : H₁.owner ((e₁ i).symm k).1.1 ∉ HingeSet := hxv.symm ▸ hi_not
      rw [dite_eq_right hn1, dite_eq_right hn2]
  obtain ⟨s₀, hs₀_ag, hs₀_none⟩ := hex_s0
  -- Follow `step s := pairAt (flipGood s)` starting at `s₀`.
  let step : Stub H₁ H₂ → Option (Stub H₁ H₂) := fun s => pairAt (flipGood s)
  have hstep_inj : ∀ x y z : Stub H₁ H₂, step x = some z → step y = some z → x = y := by
    intro x y z hx hy
    have hx' := hpair_symm (flipGood x) z hx
    have hy' := hpair_symm (flipGood y) z hy
    have hfg : flipGood x = flipGood y := Option.some.inj (hx'.symm.trans hy')
    exact flipGood_injective hfg
  have hstep_ne_s0 : ∀ x : Stub H₁ H₂, step x ≠ some s₀ := by
    intro x hx
    have := hpair_symm (flipGood x) s₀ hx
    rw [hs₀_none] at this; simp at this
  -- Build the trajectory `seq : ℕ → Option (Stub H₁ H₂)` recursively.
  let seq : ℕ → Option (Stub H₁ H₂) :=
    Nat.rec (some s₀) fun _ cur => cur.bind step
  have hseq_some_prev : ∀ r s, seq (r + 1) = some s →
      ∃ p, seq r = some p ∧ step p = some s := by
    intro r s h
    have hstep_eq : seq (r + 1) = (seq r).bind step := rfl
    rw [hstep_eq] at h
    cases hcur : seq r with
    | none => rw [hcur] at h; simp at h
    | some p => rw [hcur] at h; exact ⟨p, rfl, h⟩
  have hseq_inj : ∀ p q s, seq p = some s → seq q = some s → p = q := by
    intro p
    induction p with
    | zero =>
      intro q s hp hq
      cases q with
      | zero => rfl
      | succ q' =>
        dsimp only [seq] at hp; injection hp with hs; subst hs
        obtain ⟨prev, _, hstep⟩ := hseq_some_prev q' s₀ hq
        exact absurd hstep (hstep_ne_s0 prev)
    | succ p' ih =>
      intro q s hp hq
      cases q with
      | zero =>
        dsimp only [seq] at hq; injection hq with hs; subst hs
        obtain ⟨prev, _, hstep⟩ := hseq_some_prev p' s₀ hp
        exact absurd hstep (hstep_ne_s0 prev)
      | succ q' =>
        obtain ⟨a1, ha1, hst1⟩ := hseq_some_prev p' s hp
        obtain ⟨a2, ha2, hst2⟩ := hseq_some_prev q' s hq
        have heq : a1 = a2 := hstep_inj a1 a2 s hst1 hst2
        subst heq
        exact congrArg Nat.succ (ih q' a1 ha1 ha2)
  -- Since `Stub H₁ H₂` is finite, `seq` must eventually hit `none`!
  have hex_none : ∃ k : ℕ, seq k = none := by
    refine Classical.byContradiction fun hall => ?_
    push Not at hall
    let f : Fin (Fintype.card (Stub H₁ H₂) + 1) → Stub H₁ H₂ :=
      fun idx => (seq idx.1).get (Option.isSome_iff_ne_none.2 (hall idx.1))
    have hfinj : Function.Injective f := by
      intro x y hxy
      have hx : seq x.1 = some (f x) := (Option.some_get _).symm
      have hy : seq y.1 = some (f y) := (Option.some_get _).symm
      rw [hxy] at hx
      exact Fin.ext (hseq_inj x.1 y.1 (f y) hx hy)
    have hcard := Fintype.card_le_of_injective f hfinj
    simp at hcard
  have hex_min : ∃ K : ℕ, seq K = none ∧ ∀ r < K, seq r ≠ none := by
    obtain ⟨k, hk⟩ := hex_none
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases Classical.em (∃ r < k, seq r = none) with hlt | hlt
      · obtain ⟨r, hrk, hr⟩ := hlt; exact ih r hrk hr
      · push Not at hlt; exact ⟨k, hk, hlt⟩
  obtain ⟨K, hK_none, hK_min⟩ := hex_min
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0] at hK_none; simp [seq] at hK_none
  have hseq_lt : ∀ r < K, (seq r).isSome := fun r hr =>
    Option.isSome_iff_ne_none.2 (hK_min r hr)
  -- Extract the list `steps` of length `K ≥ 1`.
  let steps : List (Stub H₁ H₂) :=
    List.ofFn fun idx : Fin K => (seq idx.1).get (hseq_lt idx.1 idx.2)
  have hlen : steps.length = K := List.length_ofFn
  have hget : ∀ (r : ℕ) (hr : r < steps.length),
      seq r = some (steps[r]'hr) := fun r hr => by
    have hr' : r < K := hlen ▸ hr
    have h1 : steps[r]'hr = (seq r).get (hseq_lt r hr') := by simp [steps]
    rw [h1]; exact (Option.some_get _).symm
  have hget0 : steps[0]'(by omega) = s₀ := by
    have := hget 0 (by omega); simp [seq] at this; exact this.symm
  have hstep_rel : ∀ (r : ℕ) (hr : r + 1 < steps.length),
      pairAt (flipGood (steps[r]'(by omega))) = some (steps[r + 1]'hr) := by
    intro r hr
    have h1 := hget r (by omega)
    have h2 := hget (r + 1) hr
    obtain ⟨p, hp, hst⟩ := hseq_some_prev r (steps[r + 1]'hr) h2
    have heq : p = steps[r]'(by omega) := Option.some.inj (hp.symm.trans h1)
    subst heq; exact hst
  have hlast_none : pairAt (flipGood (steps[steps.length - 1]'(by omega))) = none := by
    have h1 := hget (steps.length - 1) (by omega)
    have h2 : (seq (steps.length - 1)).bind step = none := by
      change seq ((steps.length - 1) + 1) = none
      rw [show (steps.length - 1) + 1 = K by omega]; exact hK_none
    rw [h1] at h2; exact h2
  -- Prove `steps[p] ≠ steps[q]` for `p ≠ q`, and `flipGood steps[p] ≠ steps[q]` for all `p, q`.
  have hsteps_inj : ∀ (p q : ℕ) (hp : p < steps.length) (hq : q < steps.length),
      steps[p]'hp = steps[q]'hq → p = q := by
    intro p q hp hq heq
    have h1 := hget p hp; have h2 := hget q hq; rw [heq] at h1
    exact hseq_inj p q (steps[q]'hq) h1 h2
  have hflip_ne : ∀ (d : ℕ) (p q : ℕ) (hp : p < steps.length) (hq : q < steps.length),
      p ≤ q → q - p = d → flipGood (steps[p]'hp) ≠ steps[q]'hq := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro p q hp hq hpq hd heq
      by_cases h0 : d = 0
      · have heq_pq : p = q := by omega
        subst heq_pq; exact flipGood_ne_self (steps[p]'hp) heq
      · by_cases h1 : d = 1
        · have hq_eq : q = p + 1 := by omega
          subst hq_eq
          have hst := hstep_rel p hq
          rw [heq] at hst
          exact hpair_ne_self (steps[p + 1]'hq) hst
        · have hge2 : p + 2 ≤ q := by omega
          have hst_p := hstep_rel p (by omega)
          have hst_q := hstep_rel (q - 1) (by omega)
          have hq_sub : q - 1 + 1 = q := by omega
          have hst_q' : pairAt (steps[q]'hq) = some (flipGood (steps[q - 1]'(by omega))) := by
            have := hpair_symm _ _ hst_q
            simpa [hq_sub] using this
          rw [heq] at hst_p
          have hmid : steps[p + 1]'(by omega) = flipGood (steps[q - 1]'(by omega)) :=
            Option.some.inj (hst_p.symm.trans hst_q')
          exact ih (d - 2) (by omega) (p + 1) (q - 1) (by omega) (by omega) (by omega) (by omega)
            (by rw [hmid, flipGood_flipGood])
  have hflip_ne_all : ∀ (p q : ℕ) (hp : p < steps.length) (hq : q < steps.length),
      flipGood (steps[p]'hp) ≠ steps[q]'hq := by
    intro p q hp hq heq
    rcases le_total p q with hpq | hqp
    · exact hflip_ne (q - p) p q hp hq hpq rfl heq
    · exact hflip_ne (p - q) q p hq hp hqp rfl (by rw [← heq, flipGood_flipGood])
  -- Hence `(steps ++ steps.map flipGood).Nodup`!
  have hnodup_steps : steps.Nodup := List.nodup_iff_injective_getElem.2 fun i j h => by
    exact Fin.ext (hsteps_inj i.1 j.1 i.2 j.2 h)
  have hnodup_map : (steps.map flipGood).Nodup := hnodup_steps.map flipGood_injective
  have hnodup_all : (steps ++ steps.map flipGood).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup_steps, hnodup_map, fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨z, hz, hfz⟩ := List.mem_map.1 hy
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hz
    exact hflip_ne_all p q hp hq hfz
  -- Prove the hinge-multiplicity bounds via injection into the excess indices `{idx ≥ min(a,o)}`.
  have hbound_left (v : Fin n) :
      2 * ((Finset.range (steps.length - 1)).filter fun r =>
        if hr : r + 1 < steps.length then
          stubAgent (steps[r + 1]'hr) = v ∧ (flipGood (steps[r]'(by omega))).2 = false ∧
          (steps[r + 1]'hr).2 = false
        else False).card ≤ H₁.hdeg v - H₂.hdeg v := by
    set R := (Finset.range (steps.length - 1)).filter fun r =>
      if hr : r + 1 < steps.length then
        stubAgent (steps[r + 1]'hr) = v ∧ (flipGood (steps[r]'(by omega))).2 = false ∧
        (steps[r + 1]'hr).2 = false
      else False
    rcases R.eq_empty_or_nonempty with hR0 | ⟨r₀, hr₀⟩
    · rw [hR0]; simp
    -- Build an injection `R × Bool → { idx : Fin (a v) // o v ≤ idx.1 }`!
    have hr_prop (r : ℕ) (hr : r ∈ R) :
        ∃ hlt : r + 1 < steps.length,
          stubAgent (steps[r + 1]'hlt) = v ∧ (flipGood (steps[r]'(by omega))).2 = false ∧
          (steps[r + 1]'hlt).2 = false := by
      have h1 := Finset.mem_filter.1 hr
      have hlt : r + 1 < steps.length := by have := Finset.mem_range.1 h1.1; omega
      have h2 := h1.2; rw [dite_eq_left hlt] at h2
      exact ⟨hlt, h2⟩
    let mkStub : (r : ℕ) → r ∈ R → Bool → Stub H₁ H₂ := fun r hr b =>
      let hlt : r + 1 < steps.length := (hr_prop r hr).1
      if b then steps[r + 1]'hlt else flipGood (steps[r]'(by omega))
    have hmk_agent (r : ℕ) (hr : r ∈ R) (b : Bool) : stubAgent (mkStub r hr b) = v := by
      obtain ⟨hlt, hv, _, _⟩ := hr_prop r hr
      cases b
      · simp only [mkStub, Bool.false_eq_true, ↓reduceIte]
        rw [← hpair_agent _ _ (hstep_rel r hlt)]; exact hv
      · simp only [mkStub, ↓reduceIte]; exact hv
    have hmk_false (r : ℕ) (hr : r ∈ R) (b : Bool) : (mkStub r hr b).2 = false := by
      obtain ⟨hlt, _, hf1, hf2⟩ := hr_prop r hr
      cases b
      · dsimp only [mkStub]; exact hf1
      · dsimp only [mkStub]; exact hf2
    have hmk_inj : ∀ r₁ hr₁ b₁ r₂ hr₂ b₂,
        mkStub r₁ hr₁ b₁ = mkStub r₂ hr₂ b₂ → r₁ = r₂ ∧ b₁ = b₂ := by
      intro r₁ hr₁ b₁ r₂ hr₂ b₂ heq
      have hlt₁ := (hr_prop r₁ hr₁).1; have hlt₂ := (hr_prop r₂ hr₂).1
      cases b₁ <;> cases b₂ <;> simp only [mkStub, Bool.false_eq_true, ↓reduceIte] at heq
      · exact ⟨hsteps_inj r₁ r₂ (by omega) (by omega) (flipGood_injective heq), rfl⟩
      · exact absurd heq (hflip_ne_all r₁ (r₂ + 1) (by omega) hlt₂)
      · exact absurd heq.symm (hflip_ne_all r₂ (r₁ + 1) (by omega) hlt₁)
      · have := hsteps_inj (r₁ + 1) (r₂ + 1) hlt₁ hlt₂ heq; exact ⟨by omega, rfl⟩
    let φ : (R ×ˢ ({false, true} : Finset Bool)) → Fin (a v) := fun x =>
      let s := mkStub x.1.1 (Finset.mem_product.1 x.2).1 x.1.2
      have hv : H₁.owner s.1.1 = v := by
        have hag := hmk_agent x.1.1 (Finset.mem_product.1 x.2).1 x.1.2
        have hfb := hmk_false x.1.1 (Finset.mem_product.1 x.2).1 x.1.2
        simpa [stubAgent, hfb] using hag
      e₁ v ⟨s.1, hv⟩
    have hφ_ge (x : (R ×ˢ ({false, true} : Finset Bool))) : o v ≤ (φ x).1 := by
      rcases x with ⟨⟨r, b⟩, hx⟩
      have hr : r ∈ R := (Finset.mem_product.1 hx).1
      obtain ⟨hlt, hv, hf1, hf2⟩ := hr_prop r hr
      set s := mkStub r hr b
      have hfb := hmk_false r hr b
      have hs_eq : s = (s.1, false) := Prod.ext rfl hfb
      have hpair_f : ∃ t, pairAt (s.1, false) = some t ∧ t.2 = false := by
        cases b
        · have hs_val : s = flipGood (steps[r]'(by omega)) := rfl
          refine ⟨steps[r + 1]'hlt, ?_, hf2⟩
          rw [← hs_eq, hs_val]; exact hstep_rel r hlt
        · have hs_val : s = steps[r + 1]'hlt := rfl
          refine ⟨flipGood (steps[r]'(by omega)), ?_, hf1⟩
          rw [← hs_eq, hs_val]; exact hpair_symm _ _ (hstep_rel r hlt)
      exact hexcess_false s.1 v (by simpa [stubAgent, hfb] using hmk_agent r hr b) (Or.inr hpair_f)
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      have hsub := (e₁ v).injective hxy
      have hfst : (mkStub x.1.1 (Finset.mem_product.1 x.2).1 x.1.2).1 =
          (mkStub y.1.1 (Finset.mem_product.1 y.2).1 y.1.2).1 := congrArg Subtype.val hsub
      have hsnd : (mkStub x.1.1 (Finset.mem_product.1 x.2).1 x.1.2).2 =
          (mkStub y.1.1 (Finset.mem_product.1 y.2).1 y.1.2).2 :=
        (hmk_false x.1.1 (Finset.mem_product.1 x.2).1 x.1.2).trans
          (hmk_false y.1.1 (Finset.mem_product.1 y.2).1 y.1.2).symm
      have ⟨hr_eq, hb_eq⟩ := hmk_inj x.1.1 (Finset.mem_product.1 x.2).1 x.1.2
        y.1.1 (Finset.mem_product.1 y.2).1 y.1.2 (Prod.ext hfst hsnd)
      exact Subtype.ext (Prod.ext hr_eq hb_eq)
    -- Map `φ` into `Finset.Ico (o v) (a v)`!
    let img := (Finset.univ : Finset (R ×ˢ ({false, true} : Finset Bool))).image (fun x => (φ x).1)
    have himg_sub : img ⊆ Finset.Ico (o v) (a v) := by
      intro idx hidx
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hidx
      exact Finset.mem_Ico.2 ⟨hφ_ge x, (φ x).2⟩
    have hcard_img : img.card = 2 * R.card := by
      rw [Finset.card_image_of_injective _ (fun x y h => hφ_inj (Fin.ext h)), Finset.card_univ,
        Fintype.card_coe, Finset.card_product]
      simp [mul_comm]
    have hcard_le : 2 * R.card ≤ a v - o v := by
      rw [← hcard_img, ← Nat.card_Ico (o v) (a v)]
      exact Finset.card_le_card himg_sub
    have := hdiff v; omega
  have hbound_right (v : Fin n) :
      2 * ((Finset.range (steps.length - 1)).filter fun r =>
        if hr : r + 1 < steps.length then
          stubAgent (steps[r + 1]'hr) = v ∧ (flipGood (steps[r]'(by omega))).2 = true ∧
          (steps[r + 1]'hr).2 = true
        else False).card ≤ H₂.hdeg v - H₁.hdeg v := by
    set R := (Finset.range (steps.length - 1)).filter fun r =>
      if hr : r + 1 < steps.length then
        stubAgent (steps[r + 1]'hr) = v ∧ (flipGood (steps[r]'(by omega))).2 = true ∧
        (steps[r + 1]'hr).2 = true
      else False
    rcases R.eq_empty_or_nonempty with hR0 | ⟨r₀, hr₀⟩
    · rw [hR0]; simp
    have hr_prop (r : ℕ) (hr : r ∈ R) :
        ∃ hlt : r + 1 < steps.length,
          stubAgent (steps[r + 1]'hlt) = v ∧ (flipGood (steps[r]'(by omega))).2 = true ∧
          (steps[r + 1]'hlt).2 = true := by
      have h1 := Finset.mem_filter.1 hr
      have hlt : r + 1 < steps.length := by have := Finset.mem_range.1 h1.1; omega
      have h2 := h1.2; rw [dite_eq_left hlt] at h2
      exact ⟨hlt, h2⟩
    let mkStub : (r : ℕ) → r ∈ R → Bool → Stub H₁ H₂ := fun r hr b =>
      let hlt : r + 1 < steps.length := (hr_prop r hr).1
      if b then steps[r + 1]'hlt else flipGood (steps[r]'(by omega))
    have hmk_agent (r : ℕ) (hr : r ∈ R) (b : Bool) : stubAgent (mkStub r hr b) = v := by
      obtain ⟨hlt, hv, _, _⟩ := hr_prop r hr
      cases b
      · simp only [mkStub, Bool.false_eq_true, ↓reduceIte]
        rw [← hpair_agent _ _ (hstep_rel r hlt)]; exact hv
      · simp only [mkStub, ↓reduceIte]; exact hv
    have hmk_true (r : ℕ) (hr : r ∈ R) (b : Bool) : (mkStub r hr b).2 = true := by
      obtain ⟨hlt, _, hf1, hf2⟩ := hr_prop r hr
      cases b
      · dsimp only [mkStub]; exact hf1
      · dsimp only [mkStub]; exact hf2
    have hmk_inj : ∀ r₁ hr₁ b₁ r₂ hr₂ b₂,
        mkStub r₁ hr₁ b₁ = mkStub r₂ hr₂ b₂ → r₁ = r₂ ∧ b₁ = b₂ := by
      intro r₁ hr₁ b₁ r₂ hr₂ b₂ heq
      have hlt₁ := (hr_prop r₁ hr₁).1; have hlt₂ := (hr_prop r₂ hr₂).1
      cases b₁ <;> cases b₂ <;> simp only [mkStub, Bool.false_eq_true, ↓reduceIte] at heq
      · exact ⟨hsteps_inj r₁ r₂ (by omega) (by omega) (flipGood_injective heq), rfl⟩
      · exact absurd heq (hflip_ne_all r₁ (r₂ + 1) (by omega) hlt₂)
      · exact absurd heq.symm (hflip_ne_all r₂ (r₁ + 1) (by omega) hlt₁)
      · have := hsteps_inj (r₁ + 1) (r₂ + 1) hlt₁ hlt₂ heq; exact ⟨by omega, rfl⟩
    let φ : (R ×ˢ ({false, true} : Finset Bool)) → Fin (o v) := fun x =>
      let s := mkStub x.1.1 (Finset.mem_product.1 x.2).1 x.1.2
      have hv : H₂.owner s.1.1 = v := by
        have hag := hmk_agent x.1.1 (Finset.mem_product.1 x.2).1 x.1.2
        have htb := hmk_true x.1.1 (Finset.mem_product.1 x.2).1 x.1.2
        simpa [stubAgent, htb] using hag
      e₂ v ⟨s.1, hv⟩
    have hφ_ge (x : (R ×ˢ ({false, true} : Finset Bool))) : a v ≤ (φ x).1 := by
      rcases x with ⟨⟨r, b⟩, hx⟩
      have hr : r ∈ R := (Finset.mem_product.1 hx).1
      obtain ⟨hlt, hv, hf1, hf2⟩ := hr_prop r hr
      set s := mkStub r hr b
      have htb := hmk_true r hr b
      have hs_eq : s = (s.1, true) := Prod.ext rfl htb
      have hpair_t : ∃ t, pairAt (s.1, true) = some t ∧ t.2 = true := by
        cases b
        · have hs_val : s = flipGood (steps[r]'(by omega)) := rfl
          refine ⟨steps[r + 1]'hlt, ?_, hf2⟩
          rw [← hs_eq, hs_val]; exact hstep_rel r hlt
        · have hs_val : s = steps[r + 1]'hlt := rfl
          refine ⟨flipGood (steps[r]'(by omega)), ?_, hf1⟩
          rw [← hs_eq, hs_val]; exact hpair_symm _ _ (hstep_rel r hlt)
      exact hexcess_true s.1 v (by simpa [stubAgent, htb] using hmk_agent r hr b) (Or.inr hpair_t)
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      have hsub := (e₂ v).injective hxy
      have hfst : (mkStub x.1.1 (Finset.mem_product.1 x.2).1 x.1.2).1 =
          (mkStub y.1.1 (Finset.mem_product.1 y.2).1 y.1.2).1 := congrArg Subtype.val hsub
      have hsnd : (mkStub x.1.1 (Finset.mem_product.1 x.2).1 x.1.2).2 =
          (mkStub y.1.1 (Finset.mem_product.1 y.2).1 y.1.2).2 :=
        (hmk_true x.1.1 (Finset.mem_product.1 x.2).1 x.1.2).trans
          (hmk_true y.1.1 (Finset.mem_product.1 y.2).1 y.1.2).symm
      have ⟨hr_eq, hb_eq⟩ := hmk_inj x.1.1 (Finset.mem_product.1 x.2).1 x.1.2
        y.1.1 (Finset.mem_product.1 y.2).1 y.1.2 (Prod.ext hfst hsnd)
      exact Subtype.ext (Prod.ext hr_eq hb_eq)
    let img := (Finset.univ : Finset (R ×ˢ ({false, true} : Finset Bool))).image (fun x => (φ x).1)
    have himg_sub : img ⊆ Finset.Ico (a v) (o v) := by
      intro idx hidx
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hidx
      exact Finset.mem_Ico.2 ⟨hφ_ge x, (φ x).2⟩
    have hcard_img : img.card = 2 * R.card := by
      rw [Finset.card_image_of_injective _ (fun x y h => hφ_inj (Fin.ext h)), Finset.card_univ,
        Fintype.card_coe, Finset.card_product]
      simp [mul_comm]
    have hcard_le : 2 * R.card ≤ o v - a v := by
      rw [← hcard_img, ← Nat.card_Ico (a v) (o v)]
      exact Finset.card_le_card himg_sub
    have := hdiff v; omega
  -- Same-endpoint gap: if `stubAgent s₀ = stubAgent (flipGood s_L)`, they are two distinct
  -- unpaired stubs at the same agent, so they share the majority type and `|H₁ - H₂| ≥ 2`!
  have hsame_end :
      stubAgent (steps[0]'(by omega)) =
        stubAgent (flipGood (steps[steps.length - 1]'(by omega))) →
      let v := stubAgent (steps[0]'(by omega))
      (steps[0]'(by omega)).2 = (flipGood (steps[steps.length - 1]'(by omega))).2 ∧
      (if (steps[0]'(by omega)).2 then H₁.hdeg v + 2 ≤ H₂.hdeg v
       else H₂.hdeg v + 2 ≤ H₁.hdeg v) := by
    intro hsame
    set sA := steps[0]'(by omega)
    set sB := flipGood (steps[steps.length - 1]'(by omega))
    set v := stubAgent sA
    have hsA_none : pairAt sA = none := hget0.symm ▸ hs₀_none
    have hsB_none : pairAt sB = none := hlast_none
    have hA_maj := (hpair_none_props sA hsA_none).2
    have hB_maj := (hpair_none_props sB hsB_none).2
    have hv_eq : stubAgent sA = v := rfl
    rw [hv_eq] at hA_maj
    rw [← hsame] at hB_maj
    have htype_eq : sA.2 = sB.2 := by
      cases h1 : sA.2 <;> cases h2 : sB.2 <;> simp [h1, h2] at hA_maj hB_maj ⊢ <;> omega
    dsimp only
    refine ⟨htype_eq, ?_⟩
    have hsAB_ne : sA ≠ sB := (hflip_ne_all (steps.length - 1) 0 (by omega) (by omega)).symm
    have hfst_ne : sA.1 ≠ sB.1 := fun h => hsAB_ne (Prod.ext h htype_eq)
    cases htb : sA.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have htbB : sB.2 = false := htype_eq.symm.trans htb
      have h1v : H₁.owner sA.1.1 = v := by simpa [stubAgent, htb] using hv_eq
      have h2v : H₁.owner sB.1.1 = v := by simpa [stubAgent, htbB] using hsame.symm.trans hv_eq
      have hsA_p : sA = (sA.1, false) := Prod.ext rfl htb
      have hsB_p : sB = (sB.1, false) := Prod.ext rfl htbB
      have hi1 := hexcess_false sA.1 v h1v (Or.inl (hsA_p ▸ hsA_none))
      have hi2 := hexcess_false sB.1 v h2v (Or.inl (hsB_p ▸ hsB_none))
      have hidx_ne : (e₁ v ⟨sA.1, h1v⟩).1 ≠ (e₁ v ⟨sB.1, h2v⟩).1 := fun h =>
        hfst_ne (congrArg Subtype.val ((e₁ v).injective (Fin.ext h)))
      have hlt1 := (e₁ v ⟨sA.1, h1v⟩).2; have hlt2 := (e₁ v ⟨sB.1, h2v⟩).2
      have := hdiff v; omega
    · simp only [↓reduceIte]
      have htbB : sB.2 = true := htype_eq.symm.trans htb
      have h1v : H₂.owner sA.1.1 = v := by simpa [stubAgent, htb] using hv_eq
      have h2v : H₂.owner sB.1.1 = v := by simpa [stubAgent, htbB] using hsame.symm.trans hv_eq
      have hsA_p : sA = (sA.1, true) := Prod.ext rfl htb
      have hsB_p : sB = (sB.1, true) := Prod.ext rfl htbB
      have hi1 := hexcess_true sA.1 v h1v (Or.inl (hsA_p ▸ hsA_none))
      have hi2 := hexcess_true sB.1 v h2v (Or.inl (hsB_p ▸ hsB_none))
      have hidx_ne : (e₂ v ⟨sA.1, h1v⟩).1 ≠ (e₂ v ⟨sB.1, h2v⟩).1 := fun h =>
        hfst_ne (congrArg Subtype.val ((e₂ v).injective (Fin.ext h)))
      have hlt1 := (e₂ v ⟨sA.1, h1v⟩).2; have hlt2 := (e₂ v ⟨sB.1, h2v⟩).2
      have := hdiff v; omega
  -- Assemble the `SymDiffWalk`!
  refine ⟨{
    steps := steps
    nonempty := by omega
    nodup_stubs := hnodup_all
    start_not_hinge := by rw [hget0]; exact (hpair_none_props s₀ hs₀_none).1
    start_majority := by rw [hget0]; exact (hpair_none_props s₀ hs₀_none).2
    end_not_hinge := (hpair_none_props _ hlast_none).1
    end_majority := (hpair_none_props _ hlast_none).2
    trans_agent := fun r hr => hpair_agent _ _ (hstep_rel r hr)
    trans_hinge := fun r hr hsame => hpair_same_props _ _ (hstep_rel r hr) hsame
    hinge_bound_left := hbound_left
    hinge_bound_right := hbound_right
    same_endpoint_gap := hsame_end }, ?_⟩
  rw [hget0]; exact hs₀_ag

/-! ### Segment and full-walk flipping with exact telescoping degree-change formulas -/

/-- `H₁`-degree contribution at agent `v` of a stub `x` when its good is flipped in `H₁ ⊕ H₂`. -/
@[expose] def stubDelta (v : Fin n) {H₁ H₂ : HeavyAlloc I} (x : Stub H₁ H₂) : ℤ :=
  if stubAgent x = v then (if x.2 then 1 else -1) else 0

theorem stubDelta_eq (v : Fin n) {H₁ H₂ : HeavyAlloc I} (x : Stub H₁ H₂) :
    stubDelta v x = if stubAgent x = v then (if x.2 then 1 else -1) else 0 := rfl

/-- All heavy goods traversed by a `SymDiffWalk` are pairwise distinct. -/
theorem SymDiffWalk.goods_injective {H₁ H₂ : HeavyAlloc I} {HingeSet : Finset (Fin n)}
    (W : SymDiffWalk H₁ H₂ HingeSet) {p q : ℕ} (hp : p < W.steps.length) (hq : q < W.steps.length)
    (heq : (W.steps[p]'hp).1 = (W.steps[q]'hq).1) : p = q := by
  have hnd := W.nodup_stubs
  rw [List.nodup_append] at hnd
  have h1 := List.nodup_iff_injective_getElem.1 hnd.1
  rcases eq_or_ne (W.steps[p]'hp).2 (W.steps[q]'hq).2 with hb | hb
  · exact congrArg Fin.val (@h1 ⟨p, hp⟩ ⟨q, hq⟩ (Prod.ext heq hb))
  · exfalso
    have hfg : flipGood (W.steps[p]'hp) = W.steps[q]'hq := by
      refine Prod.ext heq ?_
      cases hbp : (W.steps[p]'hp).2 <;> cases hbq : (W.steps[q]'hq).2 <;> simp_all [flipGood]
    exact hnd.2.2 (W.steps[q]'hq) (List.getElem_mem hq)
      (W.steps[q]'hq) (List.mem_map.2 ⟨W.steps[p]'hp, List.getElem_mem hp, hfg⟩) rfl

/-- Flipping any contiguous segment `[a..b]` (`0 ≤ a ≤ b < W.steps.length`) of a `SymDiffWalk`
yields dual heavy allocations `(H₁', H₂')` with:
1. Exact telescoping `ℤ`-degree-change formula at every agent `v`;
2. `H₁'.dist H₂ < H₁.dist H₂` and `H₂'.dist H₁ < H₂.dist H₁`;
3. Preservation of all heavy goods outside `H₁ ⊕ H₂` (in particular, all goods agreed upon by
   `H₁` and `H₂`). -/
theorem SymDiffWalk.flipSegment {H₁ H₂ : HeavyAlloc I} {HingeSet : Finset (Fin n)}
    (W : SymDiffWalk H₁ H₂ HingeSet) {a b : ℕ} (hab : a ≤ b) (hb : b < W.steps.length) :
    ∃ H₁' H₂' : HeavyAlloc I,
      (∀ v : Fin n,
        (H₁'.hdeg v : ℤ) - H₁.hdeg v =
          stubDelta v (W.steps[a]'(by omega)) +
          stubDelta v (flipGood (W.steps[b]'hb)) +
          ∑ r ∈ Finset.Ico a b,
            (if hr : r + 1 < W.steps.length then
              stubDelta v (flipGood (W.steps[r]'(by omega))) + stubDelta v (W.steps[r + 1]'hr)
             else 0)) ∧
      (∀ v : Fin n, H₁'.hdeg v + H₂'.hdeg v = H₁.hdeg v + H₂.hdeg v) ∧
      H₁'.dist H₂ < H₁.dist H₂ ∧
      H₂'.dist H₁ < H₂.dist H₁ ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g },
        (H₁'.owner g = H₁.owner g ∨ H₁'.owner g = H₂.owner g) ∧
        (H₂'.owner g = H₂.owner g ∨ H₂'.owner g = H₁.owner g)) ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g },
        H₁.owner g = H₂.owner g → H₁'.owner g = H₁.owner g ∧ H₂'.owner g = H₂.owner g) := by
  classical
  let E : Finset { g : Fin m // I.IsHeavyGood g } :=
    (Finset.Icc a b).attach.image fun r =>
      (W.steps[r.1]'(by have := (Finset.mem_Icc.1 r.2).2; omega)).1.1
  let H₁' : HeavyAlloc I :=
    { owner := fun g => if g ∈ E then H₂.owner g else H₁.owner g
      heavy_mem := fun g => by
        split_ifs
        · exact H₂.heavy_mem g
        · exact H₁.heavy_mem g }
  have hor : ∀ g, H₁'.owner g = H₁.owner g ∨ H₁'.owner g = H₂.owner g := fun g => by
    dsimp only [H₁']; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨H₂', hsum_deg, hdist2_eq, hor2, hkeep⟩ := symDiff_dual_heavyAlloc H₁ H₂ H₁' hor
  -- First show `H₁'.dist H₂ < H₁.dist H₂` (since `a ∈ [a..b]` gives an edge flipped onto `H₂`).
  have hdist1 : H₁'.dist H₂ < H₁.dist H₂ := by
    simp only [HeavyAlloc.dist_eq_card]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun g hg => ?_).2 ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, H₁'] at hg ⊢
      split_ifs at hg with hge
      · exact absurd rfl hg
      · exact hg
    · let g₀ := (W.steps[a]'(by omega)).1.1
      have hg₀_E : g₀ ∈ E :=
        Finset.mem_image.2 ⟨⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩, Finset.mem_attach _ _, rfl⟩
      refine ⟨g₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, (W.steps[a]'(by omega)).1.2⟩,
        fun hm => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, H₁', hg₀_E, ↓reduceIte] at hm
      exact hm rfl
  have hdist2 : H₂'.dist H₁ < H₂.dist H₁ := by
    rw [hdist2_eq]
    have hsym : H₁.dist H₂ = H₂.dist H₁ := by
      simp only [HeavyAlloc.dist_eq_card]; congr 1; ext g; simp [ne_comm]
    omega
  -- Now prove the exact `ℤ`-degree-change formula for `H₁'`.
  have hdeg_formula (v : Fin n) :
      (H₁'.hdeg v : ℤ) - H₁.hdeg v =
        stubDelta v (W.steps[a]'(by omega)) +
        stubDelta v (flipGood (W.steps[b]'hb)) +
        ∑ r ∈ Finset.Ico a b,
          (if hr : r + 1 < W.steps.length then
            stubDelta v (flipGood (W.steps[r]'(by omega))) + stubDelta v (W.steps[r + 1]'hr)
           else 0) := by
    have hsum_step : (H₁'.hdeg v : ℤ) - H₁.hdeg v =
        ∑ r ∈ (Finset.Icc a b).attach,
          (stubDelta v (W.steps[r.1]'(by have := (Finset.mem_Icc.1 r.2).2; omega)) +
           stubDelta v (flipGood (W.steps[r.1]'(by have := (Finset.mem_Icc.1 r.2).2; omega)))) := by
      have hcard_int (K : HeavyAlloc I) :
          (K.hdeg v : ℤ) =
            ∑ g : { g : Fin m // I.IsHeavyGood g }, if K.owner g = v then 1 else 0 := by
        simp only [HeavyAlloc.hdeg_eq_card, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
          Nat.cast_one,
          Nat.cast_zero]
      rw [hcard_int H₁', hcard_int H₁, ← Finset.sum_sub_distrib]
      have hterm_zero (g : { g : Fin m // I.IsHeavyGood g }) (hg : g ∉ E) :
          (if H₁'.owner g = v then (1 : ℤ) else 0) - (if H₁.owner g = v then 1 else 0) = 0 := by
        simp [H₁', hg]
      rw [← Finset.sum_subset (Finset.subset_univ E) (fun g _ hg => hterm_zero g hg)]
      have hinj : Function.Injective (fun r : { r // r ∈ Finset.Icc a b } =>
          (W.steps[r.1]'(by have := (Finset.mem_Icc.1 r.2).2; omega)).1.1) := by
        intro x y hxy
        have hx := (Finset.mem_Icc.1 x.2).2; have hy := (Finset.mem_Icc.1 y.2).2
        exact Subtype.ext (W.goods_injective (by omega) (by omega) (Subtype.ext hxy))
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrb := (Finset.mem_Icc.1 r.2).2
      have hgE : (W.steps[r.1]'(by omega)).1.1 ∈ E :=
        Finset.mem_image.2 ⟨r, Finset.mem_attach _ _, rfl⟩
      simp only [H₁', hgE, ↓reduceIte, stubDelta, flipGood, stubAgent]
      rcases W.steps[r.1]'(by omega) with ⟨e, b⟩
      cases b <;> simp <;> split_ifs <;> omega
    -- Now telescope `∑ r ∈ Icc a b, (f r + g r) = f a + g b + ∑ r ∈ Ico a b, (g r + f (r + 1))`!
    let f : ℕ → ℤ := fun r =>
      if hr : r < W.steps.length then stubDelta v (W.steps[r]'hr) else 0
    let g : ℕ → ℤ := fun r =>
      if hr : r < W.steps.length then stubDelta v (flipGood (W.steps[r]'hr)) else 0
    have hlhs_eq : ∑ r ∈ (Finset.Icc a b).attach,
        (stubDelta v (W.steps[r.1]'(by have := (Finset.mem_Icc.1 r.2).2; omega)) +
         stubDelta v (flipGood (W.steps[r.1]'(by have := (Finset.mem_Icc.1 r.2).2; omega)))) =
        ∑ r ∈ Finset.Icc a b, (f r + g r) := by
      rw [← Finset.sum_attach (Finset.Icc a b)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : r.1 < W.steps.length := by have := (Finset.mem_Icc.1 r.2).2; omega
      simp [f, g, hr]
    have hrhs_eq : ∑ r ∈ Finset.Ico a b,
        (if hr : r + 1 < W.steps.length then
          stubDelta v (flipGood (W.steps[r]'(by omega))) + stubDelta v (W.steps[r + 1]'hr)
         else 0) =
        ∑ r ∈ Finset.Ico a b, (g r + f (r + 1)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrb : r < b := (Finset.mem_Ico.1 hr).2
      have h1 : r < W.steps.length := by omega
      have h2 : r + 1 < W.steps.length := by omega
      simp [f, g, h1, h2]
    have htele : ∀ d : ℕ, ∑ r ∈ Finset.Icc a (a + d), (f r + g r) =
        f a + g (a + d) + ∑ r ∈ Finset.Ico a (a + d), (g r + f (r + 1)) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hIcc : Finset.Icc a (a + (d + 1)) = insert (a + (d + 1)) (Finset.Icc a (a + d)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : a + (d + 1) ∉ Finset.Icc a (a + d) := by simp
        have hIco : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot2 : a + d ∉ Finset.Ico a (a + d) := by simp
        rw [hIcc, Finset.sum_insert hnot1, ih, hIco, Finset.sum_insert hnot2]
        have heq : a + d + 1 = a + (d + 1) := by omega
        rw [heq]; ring
    have hb_eq : a + (b - a) = b := by omega
    have htele_b := htele (b - a)
    rw [hb_eq] at htele_b
    rw [hsum_step, hlhs_eq, hrhs_eq, htele_b]
    have ha_lt : a < W.steps.length := by omega
    simp [f, g, ha_lt, hb]
  exact ⟨H₁', H₂', hdeg_formula, hsum_deg, hdist1, hdist2, fun g => ⟨hor g, hor2 g⟩, hkeep⟩

/-- At any through-transition `(flipGood steps[r]).2 ≠ (steps[r+1]).2`, the degree-change
contribution vanishes identically for every agent `v`. -/
theorem SymDiffWalk.through_delta_zero {H₁ H₂ : HeavyAlloc I} {HingeSet : Finset (Fin n)}
    (W : SymDiffWalk H₁ H₂ HingeSet) (v : Fin n) {r : ℕ} (hr : r + 1 < W.steps.length)
    (hthrough : (flipGood (W.steps[r]'(by omega))).2 ≠ (W.steps[r + 1]'hr).2) :
    stubDelta v (flipGood (W.steps[r]'(by omega))) + stubDelta v (W.steps[r + 1]'hr) = 0 := by
  have hag := W.trans_agent r hr
  simp only [stubDelta, hag]
  cases h1 : (flipGood (W.steps[r]'(by omega))).2 <;>
    cases h2 : (W.steps[r + 1]'hr).2 <;> simp_all <;> split_ifs <;> omega

/-- At any hinge transition `(flipGood steps[r]).2 = (steps[r+1]).2`, the degree-change
contribution is `+2` for an `H₂`-hinge (`true`) and `-2` for an `H₁`-hinge (`false`) at the
hinge agent, and `0` elsewhere. -/
theorem SymDiffWalk.hinge_delta_eq {H₁ H₂ : HeavyAlloc I} {HingeSet : Finset (Fin n)}
    (W : SymDiffWalk H₁ H₂ HingeSet) (v : Fin n) {r : ℕ} (hr : r + 1 < W.steps.length)
    (hhinge : (flipGood (W.steps[r]'(by omega))).2 = (W.steps[r + 1]'hr).2) :
    stubDelta v (flipGood (W.steps[r]'(by omega))) + stubDelta v (W.steps[r + 1]'hr) =
      if stubAgent (W.steps[r + 1]'hr) = v then
        (if (W.steps[r + 1]'hr).2 then 2 else -2)
      else 0 := by
  have hag := W.trans_agent r hr
  simp only [stubDelta, hag, hhinge]
  split_ifs <;> omega

/-- Parity propagation along an alternating segment with no interior hinges: `(steps[k]).2` stays
constant across every through-transition, so `flipGood (steps[b])` has the OPPOSITE type from
`steps[a]`! -/
theorem SymDiffWalk.alternating_segment_types {H₁ H₂ : HeavyAlloc I} {HingeSet : Finset (Fin n)}
    (W : SymDiffWalk H₁ H₂ HingeSet) {a b : ℕ} (hab : a ≤ b) (hb : b < W.steps.length)
    (hno_hinge : ∀ (r : ℕ) (hr : r ∈ Finset.Ico a b),
      (flipGood (W.steps[r]'(by have := (Finset.mem_Ico.1 hr).2; omega))).2 ≠
        (W.steps[r + 1]'(by have := (Finset.mem_Ico.1 hr).2; omega)).2) :
    (W.steps[b]'hb).2 = (W.steps[a]'(by omega)).2 ∧
    (flipGood (W.steps[b]'hb)).2 = !(W.steps[a]'(by omega)).2 := by
  have hind : ∀ d : ℕ, ∀ (hd : a + d ≤ b),
      (W.steps[a + d]'(by omega)).2 = (W.steps[a]'(by omega)).2 := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hne := hno_hinge (a + d) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hfg : (flipGood (W.steps[a + d]'(by omega))).2 = !(W.steps[a + d]'(by omega)).2 := rfl
      rw [hfg, hprev] at hne
      have heq : a + d + 1 = a + (d + 1) := by omega
      cases h1 : (W.steps[a]'(by omega)).2 <;> cases h2 : (W.steps[a + (d + 1)]'(by omega)).2 <;>
        simp_all
  have h1 : (W.steps[b]'hb).2 = (W.steps[a]'(by omega)).2 := by
    have := hind (b - a) (by omega)
    simpa [show a + (b - a) = b by omega] using this
  exact ⟨h1, by simp [flipGood, h1]⟩

end WalkDecomposition

end

end Papers.arxiv_2411_06924
