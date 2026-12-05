module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.StarArmWalk

/-!
# Star-Shaped Simply-Laced Supernova Graphs: Lemma 9 (§4)

This module proves Lemma 9 (`counting.tex:1244–1257`) of Philip Boalch,
*Counting the fission trees and nonabelian Hodge graphs* (`arXiv:2410.23358v3`):

* **Lemma 9 (`lemma9_N2_star_shaped_count`)**: for every $n \ge 2$, the number $N_2(n)$ of
  isomorphism classes of star-shaped simply-laced supernova graphs with $n$ nodes satisfies
  $$N_2(n) = p(n - 1) - \lfloor (n - 1)/2 \rfloor.$$
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

/-! ### Path graphs $A_n$ and star graphs with $\ge 3$ arms -/

/-- The Dynkin path fission graph $A_n$ on `Fin n` with unit edge multiplicities. -/
def pathFissionGraph (n : ℕ) : FissionGraph where
  V := Fin n
  finiteV := inferInstance
  mult i j := if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
  symm i j := by
    by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have h' : j.val + 1 = i.val ∨ i.val + 1 = j.val := h.symm
      simp [h, h']
    · have h' : ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := fun e ↦ h e.symm
      simp [h, h']
  loopless i := by simp

private theorem card_pathFissionGraph_V (n : ℕ) :
    Nat.card (pathFissionGraph n).V = n := by
  change Nat.card (Fin n) = n
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem maxMult_pathFissionGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathFissionGraph n).maxMult = 1 := by
  apply le_antisymm
  · rw [(pathFissionGraph n).maxMult_le_iff]
    intro i j
    change (if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) ≤ 1
    split_ifs <;> omega
  · have h := (pathFissionGraph n).mult_le_maxMult ⟨0, by omega⟩ ⟨1, by omega⟩
    change (if (0 : ℕ) + 1 = 1 ∨ (1 : ℕ) + 1 = 0 then 1 else 0) ≤ _ at h
    simp only [zero_add, true_or, ↓reduceIte] at h
    exact h

private theorem isSupernovaGraph_pathFissionGraph {n : ℕ} (hn : 2 ≤ n) :
    IsSupernovaGraph (pathFissionGraph n) := by
  let W₂ := canonTwoLeafWeightedTree 1 1
  let G₂ := fissionGraphOfTree W₂.toFissionTree
  have hs₂ : W₂.toFissionTree.slope = 2 :=
    slope_slopeTwoTree (id : Fin 2 → Fin 2) Function.surjective_id (by simp)
  have hJ1 : G₂.V = Fin 2 := by
    change W₂.J 1 = Fin 2
    rw [canonTwoLeafWeightedTree_J, slopeTwoJ_def]
    rfl
  let _ := Fintype.ofFinite G₂.V
  let heq : G₂.V ≃ Fin 2 := Equiv.cast hJ1
  have hmult01 : G₂.mult (heq.symm 0) (heq.symm 1) = 1 := by
    have h0 : heq.symm 0 = ((0 : Fin 2) : W₂.J 1) := cast_eq hJ1.symm (0 : Fin 2)
    have h1 : heq.symm 1 = ((1 : Fin 2) : W₂.J 1) := cast_eq hJ1.symm (1 : Fin 2)
    change treeEdgeMult W₂.toFissionTree (heq.symm 0) (heq.symm 1) = 1
    have hne : heq.symm 0 ≠ heq.symm 1 := fun e ↦ by
      have := congrArg heq e
      simp only [Equiv.apply_symm_apply] at this
      exact absurd this (by decide)
    rw [treeEdgeMult_of_ne W₂.toFissionTree hne]
    have hbh : branchHeight W₂.toFissionTree (heq.symm 0) (heq.symm 1) = 3 := by
      apply le_antisymm
      · have hle := branchHeight_le_slope_succ W₂.toFissionTree (heq.symm 0) (heq.symm 1)
        change branchHeight W₂.toFissionTree _ _ ≤ W₂.toFissionTree.slope + 1 at hle
        omega
      · by_contra hlt
        have hle2 : branchHeight W₂.toFissionTree (heq.symm 0) (heq.symm 1) ≤ 2 := by omega
        have hanc := (branchHeight_le_iff W₂.toFissionTree _ _ 2 (by omega)).mp hle2
        have hpi0 := congrFun (canonTwoLeafWeightedTree_pi 1 1 1) (0 : Fin 2)
        have hpi1 := congrFun (canonTwoLeafWeightedTree_pi 1 1 1) (1 : Fin 2)
        have hanc' : W₂.π 1 (heq.symm 0) = W₂.π 1 (heq.symm 1) := hanc
        rw [h0, h1, hpi0, hpi1] at hanc'
        have hheq := (heq_slopeTwoPi_one (id : Fin 2 → Fin 2) (0 : Fin 2)).symm.trans
          ((heq_of_eq hanc').trans (heq_slopeTwoPi_one (id : Fin 2 → Fin 2) (1 : Fin 2)))
        exact absurd (eq_of_heq hheq) (by decide)
    omega
  let legLen : G₂.V → ℕ := fun i ↦ if heq i = 0 then 0 else n - 2
  have hleg0 : legLen (heq.symm 0) = 0 := by
    dsimp only [legLen]; simp only [Equiv.apply_symm_apply, ↓reduceIte]
  have hleg1 : legLen (heq.symm 1) = n - 2 := by
    dsimp only [legLen]
    simp only [Equiv.apply_symm_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  let toSup : Fin n → Σ i : G₂.V, Fin (legLen i + 1) := fun i ↦
    if hi : i.val = 0 then ⟨heq.symm 0, ⟨0, Nat.succ_pos _⟩⟩
    else ⟨heq.symm 1, ⟨i.val - 1, by rw [hleg1]; omega⟩⟩
  let ofSup : (Σ i : G₂.V, Fin (legLen i + 1)) → Fin n := fun p ↦
    if hp : heq p.1 = 0 then ⟨0, by omega⟩
    else ⟨p.2.val + 1, by
      have hlt := p.2.isLt
      dsimp only [legLen] at hlt
      simp only [hp, ↓reduceIte] at hlt
      omega⟩
  refine ⟨G₂, legLen, ⟨W₂.toFissionTree, by omega, ⟨FissionGraph.Iso.refl _⟩⟩, ⟨?_⟩⟩
  refine
    { equiv := by
        change Fin n ≃ (Σ i : G₂.V, Fin (legLen i + 1))
        refine
          { toFun := toSup
            invFun := ofSup
            left_inv := fun i ↦ by
              dsimp only [toSup, ofSup]
              by_cases hi : i.val = 0
              · rw [dite_eq_left hi]
                simp only [Equiv.apply_symm_apply]
                exact Fin.ext hi.symm
              · rw [dite_eq_right hi]
                simp only [Equiv.apply_symm_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceDIte]
                exact Fin.ext (by dsimp only; omega)
            right_inv := fun p ↦ by
              rcases p with ⟨v, m⟩
              dsimp only [toSup, ofSup]
              by_cases hp : heq v = 0
              · rw [dite_eq_left hp]
                simp only [↓reduceDIte]
                have hm0 : m.val = 0 := by
                  have hlt := m.isLt
                  dsimp only [legLen] at hlt
                  simp only [hp, ↓reduceIte] at hlt
                  omega
                ext
                · exact heq.injective (by simp [hp])
                · rw [Fin.heq_ext_iff]
                  · exact hm0.symm
                  · rw [hleg0]; dsimp only [legLen]; simp only [hp, ↓reduceIte]
              · rw [dite_eq_right hp]
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                  Nat.add_sub_cancel]
                have hv1 : heq v = 1 := by
                  have h2 := (heq v).isLt
                  have h0 : (heq v).val ≠ 0 := fun e ↦ hp (Fin.ext e)
                  exact Fin.ext (by omega)
                ext
                · exact heq.injective (by simp [hv1])
                · rw [Fin.heq_ext_iff]
                  rw [hleg1]; dsimp only [legLen]; simp only [hp, ↓reduceIte] }
      mult_comm := fun (i j : Fin n) ↦ by
        classical
        change supernovaMult G₂ legLen (toSup i) (toSup j) =
          if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
        have hne01 : heq.symm 0 ≠ heq.symm 1 := fun e ↦ by
          have := congrArg heq e; simp only [Equiv.apply_symm_apply] at this
          exact absurd this (by decide)
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · have hti : toSup i = ⟨heq.symm 0, ⟨0, Nat.succ_pos _⟩⟩ := by
            simp only [toSup, hi, ↓reduceDIte]
          have htj : toSup j = ⟨heq.symm 0, ⟨0, Nat.succ_pos _⟩⟩ := by
            simp only [toSup, hj, ↓reduceDIte]
          rw [hti, htj, supernovaMult_def]
          dsimp only
          simp only [↓reduceIte, hi, hj]
        · have hti : toSup i = ⟨heq.symm 0, ⟨0, Nat.succ_pos _⟩⟩ := by
            simp only [toSup, hi, ↓reduceDIte]
          have htj : toSup j = ⟨heq.symm 1, ⟨j.val - 1, by rw [hleg1]; omega⟩⟩ := by
            simp only [toSup, hj, ↓reduceDIte]
          rw [hti, htj, supernovaMult_def]
          dsimp only
          simp only [hne01, ↓reduceIte, true_and]
          by_cases hj1 : j.val - 1 = 0
          · have hjv : j.val = 1 := by omega
            simp [hi, hjv, hmult01]
          · have hjv : 1 ≠ j.val := by omega
            simp [hj1, hi, hjv]
        · have hti : toSup i = ⟨heq.symm 1, ⟨i.val - 1, by rw [hleg1]; omega⟩⟩ := by
            simp only [toSup, hi, ↓reduceDIte]
          have htj : toSup j = ⟨heq.symm 0, ⟨0, Nat.succ_pos _⟩⟩ := by
            simp only [toSup, hj, ↓reduceDIte]
          rw [hti, htj, supernovaMult_def]
          dsimp only
          simp only [hne01.symm, ↓reduceIte, and_true]
          by_cases hi1 : i.val - 1 = 0
          · have hiv : i.val = 1 := by omega
            simp [hj, hiv, G₂.symm, hmult01]
          · have hiv : 1 ≠ i.val := by omega
            simp [hi1, hj, hiv]
        · have hti : toSup i = ⟨heq.symm 1, ⟨i.val - 1, by rw [hleg1]; omega⟩⟩ := by
            simp only [toSup, hi, ↓reduceDIte]
          have htj : toSup j = ⟨heq.symm 1, ⟨j.val - 1, by rw [hleg1]; omega⟩⟩ := by
            simp only [toSup, hj, ↓reduceDIte]
          rw [hti, htj, supernovaMult_def]
          dsimp only
          simp only [↓reduceIte]
          split_ifs <;> omega }

private theorem isStarShapedTree_pathFissionGraph {n : ℕ} (hn : 1 ≤ n) :
    IsStarShapedTree (pathFissionGraph n).supportSimpleGraph := by
  have hadj : ∀ i j : Fin n,
      (pathFissionGraph n).supportSimpleGraph.Adj i j ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    intro i j
    change 0 < (if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) ↔ _
    split_ifs with h <;> simp [h]
  have hreach : ∀ k (hk : k < n),
      (pathFissionGraph n).supportSimpleGraph.Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj' : (pathFissionGraph n).supportSimpleGraph.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
        (hadj _ _).mpr (Or.inl rfl)
      exact (ih (by omega)).trans hadj'.reachable
  let idx : (pathFissionGraph n).V → ℕ := fun x ↦ (x : Fin n).val
  have hne_nil : ∀ {u : (pathFissionGraph n).V}
      (w : (pathFissionGraph n).supportSimpleGraph.Walk u u),
      w.support.map idx ≠ [] := by
    intro u w
    have hsup := w.support_ne_nil
    cases h : w.support <;> simp_all
  let _ : Nonempty (pathFissionGraph n).V := ⟨(⟨0, hn⟩ : Fin n)⟩
  refine ⟨⟨⟨fun u v ↦
      (hreach (u : Fin n).val (u : Fin n).isLt).symm.trans
        (hreach (v : Fin n).val (v : Fin n).isLt)⟩, ?_⟩,
    (⟨0, hn⟩ : Fin n), ?_⟩
  · intro u w hw
    obtain ⟨M, hM_mem, hM_max⟩ := exists_max_mem_of_ne_nil (hne_nil w)
    rw [List.mem_map] at hM_mem
    obtain ⟨v, hv_mem, rfl⟩ := hM_mem
    obtain ⟨a, b, ha_mem, hb_mem, hab, hva, hvb⟩ := walk_isCycle_exists_two_adj hw hv_mem
    have ha_le : (a : Fin n).val ≤ (v : Fin n).val := hM_max (idx a) (List.mem_map_of_mem ha_mem)
    have hb_le : (b : Fin n).val ≤ (v : Fin n).val := hM_max (idx b) (List.mem_map_of_mem hb_mem)
    have ha1 : (a : Fin n).val + 1 = (v : Fin n).val := by
      rcases (hadj v a).mp hva with h1 | h2 <;> omega
    have hb1 : (b : Fin n).val + 1 = (v : Fin n).val := by
      rcases (hadj v b).mp hvb with h1 | h2 <;> omega
    exact hab (Fin.ext (by omega))
  · intro v _
    let vf : Fin n := v
    refine card_neighborSet_le_two_of_mem_pair
      (a := (⟨vf.val - 1, by omega⟩ : Fin n))
      (b := (⟨min (n - 1) (vf.val + 1), by omega⟩ : Fin n)) ?_
    intro w hw
    let wf : Fin n := w
    rcases (hadj vf wf).mp hw with h1 | h2
    · exact Or.inr (Fin.ext (by dsimp only; omega))
    · exact Or.inl (Fin.ext (by dsimp only; omega))

/-- Adjacency multiplicities of a star-shaped tree with arm lengths `L`. -/
def starMultOfLengths (L : List ℕ+) :
    (Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)) →
      (Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)) → ℕ
  | Sum.inl (), Sum.inl () => 0
  | Sum.inl (), Sum.inr ⟨_, m⟩ => if m.val = 0 then 1 else 0
  | Sum.inr ⟨_, m⟩, Sum.inl () => if m.val = 0 then 1 else 0
  | Sum.inr ⟨j₁, m₁⟩, Sum.inr ⟨j₂, m₂⟩ =>
      if j₁ = j₂ ∧ (m₁.val + 1 = m₂.val ∨ m₂.val + 1 = m₁.val) then 1 else 0

/-- Definitional equation for `starMultOfLengths`. -/
theorem starMultOfLengths_def (L : List ℕ+)
    (u v : Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)) :
    starMultOfLengths L u v =
      Sum.elim (fun _ ↦ Sum.elim (fun _ ↦ 0) (fun p ↦ if p.2.val = 0 then 1 else 0) v)
        (fun p₁ ↦ Sum.elim (fun _ ↦ if p₁.2.val = 0 then 1 else 0)
          (fun p₂ ↦ if p₁.1 = p₂.1 ∧ (p₁.2.val + 1 = p₂.2.val ∨ p₂.2.val + 1 = p₁.2.val)
            then 1 else 0) v) u := by
  rcases u with u0 | ⟨j₁, m₁⟩ <;> rcases v with v0 | ⟨j₂, m₂⟩
  · cases u0; cases v0; rfl
  · cases u0; rfl
  · cases v0; rfl
  · rfl

/-- The star-shaped simply-laced fission graph with central vertex and arm lengths `L`. -/
def starFissionGraphOfLengths (L : List ℕ+) : FissionGraph where
  V := Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)
  finiteV := inferInstance
  mult := starMultOfLengths L
  symm u v := by
    rcases u with ⟨⟩ | ⟨j₁, m₁⟩ <;> rcases v with ⟨⟩ | ⟨j₂, m₂⟩
    · rfl
    · rfl
    · rfl
    · dsimp only [starMultOfLengths]
      by_cases hj : j₁ = j₂
      · subst hj
        by_cases hm : m₁.val + 1 = m₂.val ∨ m₂.val + 1 = m₁.val
        · have hm' : m₂.val + 1 = m₁.val ∨ m₁.val + 1 = m₂.val := hm.symm
          simp only [true_and, hm, hm', ↓reduceIte]
        · have hm' : ¬ (m₂.val + 1 = m₁.val ∨ m₁.val + 1 = m₂.val) := fun e ↦ hm e.symm
          simp only [true_and, hm, hm', ↓reduceIte]
      · have hj' : j₂ ≠ j₁ := Ne.symm hj
        simp only [hj, hj', false_and, ↓reduceIte]
  loopless u := by
    rcases u with ⟨⟩ | ⟨j, m⟩
    · rfl
    · simp [starMultOfLengths]

private theorem card_starFissionGraphOfLengths_V (L : List ℕ+) :
    Nat.card (starFissionGraphOfLengths L).V = 1 + ∑ j : Fin L.length, (L[j] : ℕ) := by
  change Nat.card (Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
  simp only [Fintype.card_fin]

private theorem maxMult_starFissionGraphOfLengths {L : List ℕ+} (hL : 0 < L.length) :
    (starFissionGraphOfLengths L).maxMult = 1 := by
  apply le_antisymm
  · rw [(starFissionGraphOfLengths L).maxMult_le_iff]
    intro u v
    rcases u with ⟨⟩ | ⟨j₁, m₁⟩ <;> rcases v with ⟨⟩ | ⟨j₂, m₂⟩
    · simp [starFissionGraphOfLengths, starMultOfLengths]
    · change (if m₂.val = 0 then 1 else 0) ≤ 1; split_ifs <;> omega
    · change (if m₁.val = 0 then 1 else 0) ≤ 1; split_ifs <;> omega
    · change (if j₁ = j₂ ∧ (m₁.val + 1 = m₂.val ∨ m₂.val + 1 = m₁.val) then 1 else 0) ≤ 1
      split_ifs <;> omega
  · let j₀ : Fin L.length := ⟨0, hL⟩
    let m₀ : Fin (L[j₀] : ℕ) := ⟨0, (L[j₀]).pos⟩
    have h := (starFissionGraphOfLengths L).mult_le_maxMult (Sum.inl ()) (Sum.inr ⟨j₀, m₀⟩)
    change (if m₀.val = 0 then 1 else 0) ≤ _ at h
    simp only [m₀, ↓reduceIte] at h
    exact h

private theorem card_neighborSet_inr_le_two (L : List ℕ+)
    (j : Fin L.length) (m : Fin (L[j] : ℕ)) :
    Nat.card ((starFissionGraphOfLengths L).supportSimpleGraph.neighborSet
      (Sum.inr ⟨j, m⟩)) ≤ 2 := by
  let a : (starFissionGraphOfLengths L).V :=
    if hm : m.val = 0 then Sum.inl () else Sum.inr ⟨j, ⟨m.val - 1, by omega⟩⟩
  let b : (starFissionGraphOfLengths L).V :=
    Sum.inr ⟨j, ⟨min ((L[j] : ℕ) - 1) (m.val + 1), by have := (L[j]).pos; omega⟩⟩
  refine card_neighborSet_le_two_of_mem_pair (a := a) (b := b) ?_
  intro x hx
  have hxv : (starFissionGraphOfLengths L).supportSimpleGraph.Adj (Sum.inr ⟨j, m⟩) x := hx
  rcases x with u0 | ⟨jx, mx⟩
  · have hm0 : m.val = 0 := by
      change 0 < (if m.val = 0 then 1 else 0) at hxv
      split_ifs at hxv with h <;> omega
    left
    dsimp only [a]
    simp only [hm0, ↓reduceDIte]
    cases u0
    rfl
  · have h1 : j = jx ∧ (m.val + 1 = mx.val ∨ mx.val + 1 = m.val) := by
      change 0 < (if j = jx ∧ (m.val + 1 = mx.val ∨ mx.val + 1 = m.val) then 1 else 0) at hxv
      split_ifs at hxv with h <;> omega
    rcases h1 with ⟨rfl, hup | hdn⟩
    · right
      dsimp only [b]
      congr 1; congr 1; apply Fin.ext; dsimp only; omega
    · left
      have hm0 : m.val ≠ 0 := by omega
      dsimp only [a]
      simp only [hm0, ↓reduceDIte]
      congr 1; congr 1; apply Fin.ext; dsimp only; omega

private theorem isStarShapedTree_starFissionGraphOfLengths (L : List ℕ+) :
    IsStarShapedTree (starFissionGraphOfLengths L).supportSimpleGraph := by
  let depth : (starFissionGraphOfLengths L).V → ℕ := fun x ↦
    match (x : Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)) with
    | Sum.inl () => 0
    | Sum.inr ⟨_, m⟩ => m.val + 1
  have hadj_depth : ∀ u v : (starFissionGraphOfLengths L).V,
      (starFissionGraphOfLengths L).supportSimpleGraph.Adj u v →
      depth u + 1 = depth v ∨ depth v + 1 = depth u := by
    intro u v huv
    rcases u with u0 | ⟨j₁, m₁⟩ <;> rcases v with v0 | ⟨j₂, m₂⟩
    · cases u0; cases v0; change 0 < (0 : ℕ) at huv; omega
    · cases u0; change 0 < (if m₂.val = 0 then 1 else 0) at huv
      split_ifs at huv with hm
      · left; simp [depth, hm]
      · omega
    · cases v0; change 0 < (if m₁.val = 0 then 1 else 0) at huv
      split_ifs at huv with hm
      · right; simp [depth, hm]
      · omega
    · change 0 < (if j₁ = j₂ ∧ (m₁.val + 1 = m₂.val ∨ m₂.val + 1 = m₁.val) then 1 else 0) at huv
      split_ifs at huv with h
      · rcases h.2 with h1 | h2
        · left; simp [depth, h1]
        · right; simp [depth, h2]
      · omega
  have hparent_uniq : ∀ (v : (starFissionGraphOfLengths L).V) (hv : 1 ≤ depth v)
      (a b : (starFissionGraphOfLengths L).V),
      (starFissionGraphOfLengths L).supportSimpleGraph.Adj v a → depth a < depth v →
      (starFissionGraphOfLengths L).supportSimpleGraph.Adj v b → depth b < depth v → a = b := by
    intro v hv a b hva hda hvb hdb
    rcases v with v0 | ⟨j, m⟩
    · cases v0; simp [depth] at hv
    · have huniq : ∀ x : (starFissionGraphOfLengths L).V,
          (starFissionGraphOfLengths L).supportSimpleGraph.Adj (Sum.inr ⟨j, m⟩) x →
          depth x < depth (Sum.inr ⟨j, m⟩) →
          x = if hm : m.val = 0 then Sum.inl () else Sum.inr ⟨j, ⟨m.val - 1, by omega⟩⟩ := by
        intro x hvx hdx
        rcases x with x0 | ⟨jx, mx⟩
        · have hm0 : m.val = 0 := by
            change 0 < (if m.val = 0 then 1 else 0) at hvx
            split_ifs at hvx with h <;> omega
          simp only [hm0, ↓reduceDIte]
          cases x0
          rfl
        · have h1 : j = jx ∧ (m.val + 1 = mx.val ∨ mx.val + 1 = m.val) := by
            change 0 < (if j = jx ∧ (m.val + 1 = mx.val ∨ mx.val + 1 = m.val) then 1 else 0) at hvx
            split_ifs at hvx with h <;> omega
          simp only [depth] at hdx
          have hm0 : m.val ≠ 0 := by omega
          simp only [hm0, ↓reduceDIte]
          congr 1
          rcases h1 with ⟨rfl, h12⟩
          congr 1; apply Fin.ext; dsimp only; omega
      exact (huniq a hva hda).trans (huniq b hvb hdb).symm
  have hreach : ∀ x : (starFissionGraphOfLengths L).V,
      (starFissionGraphOfLengths L).supportSimpleGraph.Reachable (Sum.inl ()) x := by
    intro x
    rcases x with u0 | ⟨j, m⟩
    · cases u0; exact SimpleGraph.Reachable.refl _
    · rcases m with ⟨r, hr⟩
      induction r with
      | zero =>
        have hadj : (starFissionGraphOfLengths L).supportSimpleGraph.Adj
            (Sum.inl ()) (Sum.inr ⟨j, ⟨0, hr⟩⟩) := by
          change 0 < (if (0 : ℕ) = 0 then 1 else 0); simp
        exact hadj.reachable
      | succ r ih =>
        have hadj : (starFissionGraphOfLengths L).supportSimpleGraph.Adj
            (Sum.inr ⟨j, ⟨r, by omega⟩⟩) (Sum.inr ⟨j, ⟨r + 1, hr⟩⟩) := by
          change 0 < (if j = j ∧ (r + 1 = r + 1 ∨ r + 1 + 1 = r) then 1 else 0); simp
        exact (ih (by omega)).trans hadj.reachable
  have hne_nil : ∀ {u : (starFissionGraphOfLengths L).V}
      (w : (starFissionGraphOfLengths L).supportSimpleGraph.Walk u u),
      w.support.map depth ≠ [] := by
    intro u w
    have hsup := w.support_ne_nil
    cases h : w.support <;> simp_all
  let _ : Nonempty (starFissionGraphOfLengths L).V :=
    ⟨(Sum.inl () : Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ))⟩
  refine ⟨⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩,
    (Sum.inl () : Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)), ?_⟩
  · intro u w hw
    obtain ⟨M, hM_mem, hM_max⟩ := exists_max_mem_of_ne_nil (hne_nil w)
    rw [List.mem_map] at hM_mem
    obtain ⟨v, hv_mem, rfl⟩ := hM_mem
    obtain ⟨a, b, ha_mem, hb_mem, hab, hva, hvb⟩ := walk_isCycle_exists_two_adj hw hv_mem
    have ha_le : depth a ≤ depth v := hM_max (depth a) (List.mem_map_of_mem ha_mem)
    have hb_le : depth b ≤ depth v := hM_max (depth b) (List.mem_map_of_mem hb_mem)
    have ha_lt : depth a < depth v := by
      rcases hadj_depth v a hva with h1 | h2 <;> omega
    have hb_lt : depth b < depth v := by
      rcases hadj_depth v b hvb with h1 | h2 <;> omega
    exact hab (hparent_uniq v (by omega) a b hva ha_lt hvb hb_lt)
  · intro v hv
    rcases (v : Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)) with v0 | ⟨j, m⟩
    · cases v0; exact absurd rfl hv
    · exact card_neighborSet_inr_le_two L j m

private theorem isSupernovaGraph_starFissionGraphOfLengths {L : List ℕ+} (hL : 3 ≤ L.length) :
    IsSupernovaGraph (starFissionGraphOfLengths L) := by
  let m := L.length - 1
  have hm_len : (List.replicate m (1 : ℕ+)).length = m := List.length_replicate
  have hm_pos : 0 < (List.replicate m (1 : ℕ+)).length := by omega
  let W_s := canonStarWeightedTree 1 (List.replicate m 1) hm_pos
  let G_s := fissionGraphOfTree W_s.toFissionTree
  have hs_s : W_s.toFissionTree.slope = 2 := by
    refine slope_slopeTwoTree
      (fun x : Option (Fin (List.replicate m (1 : ℕ+)).length) ↦
        match x with | none => false | some _ => true)
      (fun b ↦ match b with | false => ⟨none, rfl⟩ | true => ⟨some ⟨0, hm_pos⟩, rfl⟩) ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have hJ1 : G_s.V = Option (Fin (List.replicate m (1 : ℕ+)).length) := by
    change W_s.J 1 = _
    rw [canonStarWeightedTree_J, slopeTwoJ_def]
    rfl
  let _ := Fintype.ofFinite G_s.V
  let heq : G_s.V ≃ Option (Fin (List.replicate m (1 : ℕ+)).length) := Equiv.cast hJ1
  let f_s : Option (Fin (List.replicate m (1 : ℕ+)).length) → Bool := fun x ↦
    match x with | none => false | some _ => true
  have hpi_one : ∀ z : Option (Fin (List.replicate m (1 : ℕ+)).length),
      HEq (W_s.π 1 (heq.symm z)) (f_s z) := by
    intro z
    have hz : heq.symm z = (z : W_s.J 1) := cast_eq hJ1.symm z
    rw [hz]
    have h1 := congrFun (canonStarWeightedTree_pi 1 (List.replicate m 1) hm_pos 1) z
    rw [h1]
    exact (heq_slopeTwoPi_one _ z).trans (heq_of_eq (by cases z <;> rfl))
  have hmult_none_some : ∀ i : Fin (List.replicate m (1 : ℕ+)).length,
      G_s.mult (heq.symm none) (heq.symm (some i)) = 1 := by
    intro i
    change treeEdgeMult W_s.toFissionTree (heq.symm none) (heq.symm (some i)) = 1
    have hne : heq.symm none ≠ heq.symm (some i) := fun e ↦ by
      have := congrArg heq e
      simp only [Equiv.apply_symm_apply] at this
      exact absurd this (by intro h; cases h)
    rw [treeEdgeMult_of_ne W_s.toFissionTree hne]
    have hbh : branchHeight W_s.toFissionTree (heq.symm none) (heq.symm (some i)) = 3 := by
      apply le_antisymm
      · have hle := branchHeight_le_slope_succ W_s.toFissionTree (heq.symm none) (heq.symm (some i))
        change branchHeight W_s.toFissionTree _ _ ≤ W_s.toFissionTree.slope + 1 at hle
        omega
      · by_contra hlt
        have hle2 : branchHeight W_s.toFissionTree (heq.symm none) (heq.symm (some i)) ≤ 2 := by
          omega
        have hanc := (branchHeight_le_iff W_s.toFissionTree _ _ 2 (by omega)).mp hle2
        have hanc' : W_s.π 1 (heq.symm none) = W_s.π 1 (heq.symm (some i)) := hanc
        have hheq : HEq (false : Bool) (true : Bool) :=
          (hpi_one none).symm.trans ((heq_of_eq hanc').trans (hpi_one (some i)))
        exact absurd (eq_of_heq hheq) (by decide)
    omega
  have hmult_some_some : ∀ i₁ i₂ : Fin (List.replicate m (1 : ℕ+)).length,
      G_s.mult (heq.symm (some i₁)) (heq.symm (some i₂)) = 0 := by
    intro i₁ i₂
    by_cases hi : i₁ = i₂
    · subst hi; exact G_s.loopless _
    · change treeEdgeMult W_s.toFissionTree (heq.symm (some i₁)) (heq.symm (some i₂)) = 0
      have hne : heq.symm (some i₁) ≠ heq.symm (some i₂) := fun e ↦ hi (Option.some.inj (by
        have := congrArg heq e; simpa only [Equiv.apply_symm_apply] using this))
      rw [treeEdgeMult_of_ne W_s.toFissionTree hne]
      have hle2 : branchHeight W_s.toFissionTree (heq.symm (some i₁)) (heq.symm (some i₂)) ≤ 2 := by
        rw [branchHeight_le_iff W_s.toFissionTree (heq.symm (some i₁)) (heq.symm (some i₂))
          2 (by omega)]
        exact eq_of_heq ((hpi_one (some i₁)).trans (hpi_one (some i₂)).symm)
      have h2 := two_le_branchHeight W_s.toFissionTree hne
      omega
  let legLen : G_s.V → ℕ := fun v ↦
    match heq v with
    | none => (L[0]'(by omega) : ℕ)
    | some i => (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega) : ℕ) - 1
  have hleg_none : legLen (heq.symm none) = (L[0]'(by omega) : ℕ) := by
    dsimp only [legLen]; rw [Equiv.apply_symm_apply]
  have hleg_some : ∀ i : Fin (List.replicate m (1 : ℕ+)).length,
      legLen (heq.symm (some i)) =
        (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega) : ℕ) - 1 := by
    intro i; dsimp only [legLen]; rw [Equiv.apply_symm_apply]
  let toSup : (Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)) →
      (Σ v : G_s.V, Fin (legLen v + 1)) := fun x ↦
    match x with
    | Sum.inl () => ⟨heq.symm none, ⟨0, Nat.succ_pos _⟩⟩
    | Sum.inr ⟨j, r⟩ =>
      if hj : j.val = 0 then
        ⟨heq.symm none, ⟨r.val + 1, by
          rw [hleg_none]
          have hr : r.val < (L[j.val]'j.isLt : ℕ) := r.isLt
          have hj0 : (L[j.val]'j.isLt : ℕ) = (L[0]'(by omega) : ℕ) := by
            simp only [hj]
          rw [hj0] at hr; clear hj0
          omega⟩⟩
      else
        let i : Fin (List.replicate m (1 : ℕ+)).length :=
          ⟨j.val - 1, by rw [hm_len]; have := j.isLt; omega⟩
        ⟨heq.symm (some i), ⟨r.val, by
          rw [hleg_some i]
          have hr : r.val < (L[j.val]'j.isLt : ℕ) := r.isLt
          have hji : (L[j.val]'j.isLt : ℕ) =
              (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega) : ℕ) := by
            have hidx : j.val = i.val + 1 := by dsimp only [i]; omega
            simp only [hidx]
          rw [hji] at hr; clear hji
          have hpos := (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega)).pos
          omega⟩⟩
  let ofSup : (Σ v : G_s.V, Fin (legLen v + 1)) →
      (Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)) := fun p ↦
    match hq : heq p.1 with
    | none =>
      if hr : p.2.val = 0 then Sum.inl ()
      else Sum.inr ⟨⟨0, by omega⟩, ⟨p.2.val - 1, by
        have hlt : p.2.val < legLen p.1 + 1 := p.2.isLt
        have hleg0 : legLen p.1 = (L[0]'(by omega) : ℕ) := by
          dsimp only [legLen]; rw [hq]
        have hlt' : p.2.val < (L[0]'(by omega) : ℕ) + 1 := hleg0 ▸ hlt
        simp only [Fin.getElem_fin]
        omega⟩⟩
    | some i =>
      Sum.inr ⟨⟨i.val + 1, by rw [hm_len] at i; have := i.isLt; omega⟩,
        ⟨p.2.val, by
          have hlt : p.2.val < legLen p.1 + 1 := p.2.isLt
          have hlegi : legLen p.1 =
              (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega) : ℕ) - 1 := by
            dsimp only [legLen]; rw [hq]
          have hlt' : p.2.val <
              (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega) : ℕ) - 1 + 1 :=
            hlegi ▸ hlt
          have hpos := (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega)).pos
          simp only [Fin.getElem_fin]
          omega⟩⟩
  refine ⟨G_s, legLen, ⟨W_s.toFissionTree, by omega, ⟨FissionGraph.Iso.refl _⟩⟩, ⟨?_⟩⟩
  refine
    { equiv := by
        change (Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)) ≃
          (Σ v : G_s.V, Fin (legLen v + 1))
        refine
          { toFun := toSup
            invFun := ofSup
            left_inv := fun x ↦ by
              rcases x with u0 | ⟨j, r⟩
              · cases u0
                dsimp only [toSup, ofSup]
                split <;> rename_i hq
                · simp only [↓reduceDIte]
                · rw [Equiv.apply_symm_apply] at hq
                  cases hq
              · by_cases hj : j.val = 0
                · have hts : toSup (Sum.inr ⟨j, r⟩) =
                      ⟨heq.symm none, ⟨r.val + 1, by
                        rw [hleg_none]
                        have hr : r.val < (L[j.val]'j.isLt : ℕ) := r.isLt
                        have hj0 : (L[j.val]'j.isLt : ℕ) = (L[0]'(by omega) : ℕ) := by
                          simp only [hj]
                        rw [hj0] at hr; omega⟩⟩ := by
                    simp only [toSup, hj, ↓reduceDIte]
                  rw [hts]
                  dsimp only [ofSup]
                  split <;> rename_i hq
                  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                      Nat.add_sub_cancel]
                    congr 1
                    have hj0_eq : (⟨0, by omega⟩ : Fin L.length) = j := Fin.ext hj.symm
                    refine Sigma.ext hj0_eq ?_
                    dsimp only
                    rw [Fin.heq_ext_iff (congrArg (fun k : Fin L.length ↦ (L[k] : ℕ)) hj0_eq)]
                  · rw [Equiv.apply_symm_apply] at hq
                    cases hq
                · let i : Fin (List.replicate m (1 : ℕ+)).length :=
                    ⟨j.val - 1, by rw [hm_len]; have := j.isLt; omega⟩
                  have hts : toSup (Sum.inr ⟨j, r⟩) =
                      ⟨heq.symm (some i), ⟨r.val, by
                        rw [hleg_some i]
                        have hr : r.val < (L[j.val]'j.isLt : ℕ) := r.isLt
                        have hidx : j.val = i.val + 1 := by dsimp only [i]; omega
                        have hji : (L[j.val]'j.isLt : ℕ) =
                            (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega) : ℕ) := by
                          simp only [hidx]
                        rw [hji] at hr
                        have hpos := (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega)).pos
                        omega⟩⟩ := by
                    simp only [toSup, hj, ↓reduceDIte]; rfl
                  rw [hts]
                  dsimp only [ofSup]
                  split <;> rename_i hq
                  · rw [Equiv.apply_symm_apply] at hq
                    cases hq
                  · rw [Equiv.apply_symm_apply] at hq
                    have hi_eq : _ = i := Option.some.inj hq.symm
                    subst hi_eq
                    congr 1
                    have hj_eq : (⟨i.val + 1, by
                        rw [hm_len] at i; have := i.isLt; omega⟩ : Fin L.length) = j :=
                      Fin.ext (by dsimp only [i]; omega)
                    refine Sigma.ext hj_eq ?_
                    dsimp only
                    rw [Fin.heq_ext_iff (congrArg (fun k : Fin L.length ↦ (L[k] : ℕ)) hj_eq)]
            right_inv := fun p ↦ by
              rcases p with ⟨v, r⟩
              obtain ⟨z, rfl⟩ := heq.symm.surjective v
              rcases z with _ | i
              · have hos : ofSup ⟨heq.symm none, r⟩ =
                    if hr : r.val = 0 then Sum.inl ()
                    else Sum.inr ⟨⟨0, by omega⟩, ⟨r.val - 1, by
                      have hlt' := lt_of_lt_of_eq r.isLt (congrArg (· + 1) hleg_none)
                      simp only [Fin.getElem_fin]
                      omega⟩⟩ := by
                  dsimp only [ofSup]
                  split <;> rename_i hq
                  · rfl
                  · rw [Equiv.apply_symm_apply] at hq; cases hq
                rw [hos]
                by_cases hr : r.val = 0
                · simp only [hr, ↓reduceDIte, toSup]
                  exact congrArg (Sigma.mk (heq.symm none)) (Fin.ext hr.symm)
                · simp only [hr, ↓reduceDIte, toSup]
                  exact congrArg (Sigma.mk (heq.symm none)) (Fin.ext (by dsimp only; omega))
              · have hos : ofSup ⟨heq.symm (some i), r⟩ =
                    Sum.inr ⟨⟨i.val + 1, by rw [hm_len] at i; have := i.isLt; omega⟩,
                      ⟨r.val, by
                        have hlt' := lt_of_lt_of_eq r.isLt (congrArg (· + 1) (hleg_some i))
                        have hpos := (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega)).pos
                        simp only [Fin.getElem_fin]
                        omega⟩⟩ := by
                  dsimp only [ofSup]
                  split <;> rename_i hq
                  · rw [Equiv.apply_symm_apply] at hq; cases hq
                  · rw [Equiv.apply_symm_apply] at hq
                    have hi_eq := Option.some.inj hq.symm
                    subst hi_eq
                    rfl
                rw [hos]
                have hne0 : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
                simp only [toSup, hne0, ↓reduceDIte]
                have hi' : (⟨i.val + 1 - 1, by have := i.isLt; omega⟩ :
                    Fin (List.replicate m (1 : ℕ+)).length) = i :=
                  Fin.ext (Nat.add_sub_cancel i.val 1)
                have hv_eq : heq.symm (some ⟨i.val + 1 - 1, by have := i.isLt; omega⟩) =
                    heq.symm (some i) :=
                  congrArg (fun x ↦ heq.symm (some x)) hi'
                refine Sigma.ext hv_eq ?_
                dsimp only
                rw [Fin.heq_ext_iff (congrArg (fun v ↦ legLen v + 1) hv_eq)] }
      mult_comm := fun (u v : Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)) ↦ by
        classical
        change supernovaMult G_s legLen (toSup u) (toSup v) = starMultOfLengths L u v
        rcases u with u₁ | ⟨j₁, r₁⟩ <;> rcases v with v₂ | ⟨j₂, r₂⟩
        · cases u₁; cases v₂
          have h0 : toSup (Sum.inl ()) = ⟨heq.symm none, ⟨0, Nat.succ_pos _⟩⟩ := rfl
          rw [h0, supernovaMult_def]
          dsimp only [starMultOfLengths]
          simp
        · cases u₁
          have hu : toSup (Sum.inl ()) = ⟨heq.symm none, ⟨0, Nat.succ_pos _⟩⟩ := rfl
          dsimp only [starMultOfLengths]
          by_cases hj₂ : j₂.val = 0
          · have hv : toSup (Sum.inr ⟨j₂, r₂⟩) = ⟨heq.symm none, ⟨r₂.val + 1, by
                rw [hleg_none]
                have hr : r₂.val < (L[j₂.val]'j₂.isLt : ℕ) := r₂.isLt
                have hj0 : (L[j₂.val]'j₂.isLt : ℕ) = (L[0]'(by omega) : ℕ) := by simp only [hj₂]
                rw [hj0] at hr; omega⟩⟩ := by
              simp only [toSup, hj₂, ↓reduceDIte]
            rw [hu, hv, supernovaMult_def]
            by_cases hr₂ : r₂.val = 0 <;> simp [hr₂]
          · let i₂ : Fin (List.replicate m (1 : ℕ+)).length :=
              ⟨j₂.val - 1, by rw [hm_len]; have := j₂.isLt; omega⟩
            have hv : toSup (Sum.inr ⟨j₂, r₂⟩) = ⟨heq.symm (some i₂), ⟨r₂.val, by
                rw [hleg_some i₂]
                have hr : r₂.val < (L[j₂.val]'j₂.isLt : ℕ) := r₂.isLt
                have hidx : j₂.val = i₂.val + 1 := by dsimp only [i₂]; omega
                have hji : (L[j₂.val]'j₂.isLt : ℕ) =
                    (L[i₂.val + 1]'(by rw [hm_len] at i₂; have := i₂.isLt; omega) : ℕ) := by
                  simp only [hidx]
                rw [hji] at hr
                have hpos := (L[i₂.val + 1]'(by rw [hm_len] at i₂; have := i₂.isLt; omega)).pos
                omega⟩⟩ := by
              simp only [toSup, hj₂, ↓reduceDIte]; rfl
            have hne : heq.symm none ≠ heq.symm (some i₂) := fun e ↦ by
              have := congrArg heq e; simp only [Equiv.apply_symm_apply] at this; cases this
            rw [hu, hv, supernovaMult_def]
            dsimp only
            simp only [hne, ↓reduceIte, true_and]
            split_ifs
            · exact hmult_none_some i₂
            · rfl
        · cases v₂
          have hv : toSup (Sum.inl ()) = ⟨heq.symm none, ⟨0, Nat.succ_pos _⟩⟩ := rfl
          dsimp only [starMultOfLengths]
          by_cases hj₁ : j₁.val = 0
          · have hu : toSup (Sum.inr ⟨j₁, r₁⟩) = ⟨heq.symm none, ⟨r₁.val + 1, by
                rw [hleg_none]
                have hr : r₁.val < (L[j₁.val]'j₁.isLt : ℕ) := r₁.isLt
                have hj0 : (L[j₁.val]'j₁.isLt : ℕ) = (L[0]'(by omega) : ℕ) := by simp only [hj₁]
                rw [hj0] at hr; omega⟩⟩ := by
              simp only [toSup, hj₁, ↓reduceDIte]
            rw [hu, hv, supernovaMult_def]
            by_cases hr₁ : r₁.val = 0 <;> simp [hr₁]
          · let i₁ : Fin (List.replicate m (1 : ℕ+)).length :=
              ⟨j₁.val - 1, by rw [hm_len]; have := j₁.isLt; omega⟩
            have hu : toSup (Sum.inr ⟨j₁, r₁⟩) = ⟨heq.symm (some i₁), ⟨r₁.val, by
                rw [hleg_some i₁]
                have hr : r₁.val < (L[j₁.val]'j₁.isLt : ℕ) := r₁.isLt
                have hidx : j₁.val = i₁.val + 1 := by dsimp only [i₁]; omega
                have hji : (L[j₁.val]'j₁.isLt : ℕ) =
                    (L[i₁.val + 1]'(by rw [hm_len] at i₁; have := i₁.isLt; omega) : ℕ) := by
                  simp only [hidx]
                rw [hji] at hr
                have hpos := (L[i₁.val + 1]'(by rw [hm_len] at i₁; have := i₁.isLt; omega)).pos
                omega⟩⟩ := by
              simp only [toSup, hj₁, ↓reduceDIte]; rfl
            have hne : heq.symm (some i₁) ≠ heq.symm none := fun e ↦ by
              have := congrArg heq e; simp only [Equiv.apply_symm_apply] at this; cases this
            rw [hu, hv, supernovaMult_def]
            dsimp only
            simp only [hne, ↓reduceIte, and_true]
            split_ifs
            · rw [G_s.symm]; exact hmult_none_some i₁
            · rfl
        · have htoSup_inr_zero : ∀ (j : Fin L.length) (r : Fin (L[j] : ℕ)) (hj : j.val = 0),
              (toSup (Sum.inr ⟨j, r⟩)).1 = heq.symm none ∧
              (toSup (Sum.inr ⟨j, r⟩)).2.val = r.val + 1 := by
            intro j r hj
            have h : toSup (Sum.inr ⟨j, r⟩) = ⟨heq.symm none, ⟨r.val + 1, by
                rw [hleg_none]
                have hr : r.val < (L[j.val]'j.isLt : ℕ) := r.isLt
                have hj0 : (L[j.val]'j.isLt : ℕ) = (L[0]'(by omega) : ℕ) := by simp only [hj]
                rw [hj0] at hr; omega⟩⟩ := by
              simp only [toSup, hj, ↓reduceDIte]
            rw [h]; exact ⟨rfl, rfl⟩
          have htoSup_inr_ne : ∀ (j : Fin L.length) (r : Fin (L[j] : ℕ)) (hj : j.val ≠ 0),
              (toSup (Sum.inr ⟨j, r⟩)).1 =
                heq.symm (some ⟨j.val - 1, by rw [hm_len]; have := j.isLt; omega⟩) ∧
              (toSup (Sum.inr ⟨j, r⟩)).2.val = r.val := by
            intro j r hj
            have h : toSup (Sum.inr ⟨j, r⟩) =
                ⟨heq.symm (some ⟨j.val - 1, by rw [hm_len]; have := j.isLt; omega⟩), ⟨r.val, by
                  let i : Fin (List.replicate m (1 : ℕ+)).length :=
                    ⟨j.val - 1, by rw [hm_len]; have := j.isLt; omega⟩
                  rw [hleg_some i]
                  have hr : r.val < (L[j.val]'j.isLt : ℕ) := r.isLt
                  have hidx : j.val = i.val + 1 := by dsimp only [i]; omega
                  have hji : (L[j.val]'j.isLt : ℕ) =
                      (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega) : ℕ) := by
                    simp only [hidx]
                  rw [hji] at hr
                  have hpos := (L[i.val + 1]'(by rw [hm_len] at i; have := i.isLt; omega)).pos
                  omega⟩⟩ := by
              simp only [toSup, hj, ↓reduceDIte]
            rw [h]; exact ⟨rfl, rfl⟩
          rw [supernovaMult_def]
          dsimp only [starMultOfLengths]
          by_cases hj₁ : j₁.val = 0 <;> by_cases hj₂ : j₂.val = 0
          · simp only [(htoSup_inr_zero j₁ r₁ hj₁).1, (htoSup_inr_zero j₁ r₁ hj₁).2,
              (htoSup_inr_zero j₂ r₂ hj₂).1, (htoSup_inr_zero j₂ r₂ hj₂).2]
            have hj_eq : j₁ = j₂ := Fin.ext (hj₁.trans hj₂.symm)
            simp only [hj_eq, true_and, ↓reduceIte]
            split_ifs <;> omega
          · simp only [(htoSup_inr_zero j₁ r₁ hj₁).1, (htoSup_inr_zero j₁ r₁ hj₁).2,
              (htoSup_inr_ne j₂ r₂ hj₂).1, (htoSup_inr_ne j₂ r₂ hj₂).2]
            have hj_ne : j₁ ≠ j₂ := fun e ↦ hj₂ (e ▸ hj₁)
            have hne : heq.symm none ≠
                heq.symm (some ⟨j₂.val - 1, by rw [hm_len]; have := j₂.isLt; omega⟩) :=
              fun e ↦ by
                have := congrArg heq e; simp only [Equiv.apply_symm_apply] at this; cases this
            simp [hne, hj_ne]
          · simp only [(htoSup_inr_ne j₁ r₁ hj₁).1, (htoSup_inr_ne j₁ r₁ hj₁).2,
              (htoSup_inr_zero j₂ r₂ hj₂).1, (htoSup_inr_zero j₂ r₂ hj₂).2]
            have hj_ne : j₁ ≠ j₂ := fun e ↦ hj₁ (e.symm ▸ hj₂)
            have hne : heq.symm (some ⟨j₁.val - 1, by rw [hm_len]; have := j₁.isLt; omega⟩) ≠
                heq.symm none :=
              fun e ↦ by
                have := congrArg heq e; simp only [Equiv.apply_symm_apply] at this; cases this
            simp [hne, hj_ne]
          · simp only [(htoSup_inr_ne j₁ r₁ hj₁).1, (htoSup_inr_ne j₁ r₁ hj₁).2,
              (htoSup_inr_ne j₂ r₂ hj₂).1, (htoSup_inr_ne j₂ r₂ hj₂).2]
            by_cases hj_eq : j₁ = j₂
            · subst hj_eq
              simp only [true_and, ↓reduceIte]
            · have hi_ne : (⟨j₁.val - 1, by rw [hm_len]; have := j₁.isLt; omega⟩ :
                  Fin (List.replicate m (1 : ℕ+)).length) ≠
                  ⟨j₂.val - 1, by rw [hm_len]; have := j₂.isLt; omega⟩ :=
                fun e ↦ hj_eq (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega))
              have hne : heq.symm (some ⟨j₁.val - 1, by rw [hm_len]; have := j₁.isLt; omega⟩) ≠
                  heq.symm (some ⟨j₂.val - 1, by rw [hm_len]; have := j₂.isLt; omega⟩) :=
                fun e ↦ hi_ne (Option.some.inj (by
                  have := congrArg heq e; simpa only [Equiv.apply_symm_apply] using this))
              simp only [hne, ↓reduceIte, hj_eq, false_and]
              split_ifs
              · exact hmult_some_some _ _
              · rfl }

/-- Converts a list of positive natural numbers into `List ℕ+`. -/
def posListOfSorted : ∀ (s : List ℕ), (∀ x ∈ s, 0 < x) → List ℕ+
  | [], _ => []
  | x :: xs, hx =>
    ⟨x, hx x (by simp)⟩ :: posListOfSorted xs fun y hy ↦ hx y (List.mem_cons_of_mem x hy)

private theorem length_posListOfSorted (s : List ℕ) (hx : ∀ x ∈ s, 0 < x) :
    (posListOfSorted s hx).length = s.length := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [posListOfSorted, List.length_cons]
    exact congrArg (· + 1) (ih _)

private theorem map_val_posListOfSorted (s : List ℕ) (hx : ∀ x ∈ s, 0 < x) :
    (posListOfSorted s hx).map PNat.val = s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [posListOfSorted]
    exact congrArg (x :: ·) (ih _)

/-- Sorted positive parts of a partition as `List ℕ+`. -/
noncomputable def partitionPosList {m : ℕ} (P : m.Partition) : List ℕ+ :=
  posListOfSorted (P.parts.sort (· ≤ ·)) fun _ hx ↦
    P.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)

/-- Definitional equation for `partitionPosList`. -/
theorem partitionPosList_def {m : ℕ} (P : m.Partition) :
    partitionPosList P =
      posListOfSorted (P.parts.sort (· ≤ ·)) fun _ hx ↦
        P.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx) :=
  rfl

/-- Length of `partitionPosList P` equals `P.parts.card`. -/
theorem length_partitionPosList {m : ℕ} (P : m.Partition) :
    (partitionPosList P).length = P.parts.card := by
  dsimp only [partitionPosList]
  rw [length_posListOfSorted, Multiset.length_sort]

/-- Sum of `partitionPosList P` equals `m`. -/
theorem sum_partitionPosList {m : ℕ} (P : m.Partition) :
    (∑ j : Fin (partitionPosList P).length, ((partitionPosList P)[j] : ℕ)) = m := by
  rw [← List.sum_ofFn (f := fun j : Fin (partitionPosList P).length ↦
    ((partitionPosList P)[j] : ℕ))]
  have hmap : (List.ofFn fun j : Fin (partitionPosList P).length ↦
      ((partitionPosList P)[j] : ℕ)) = (partitionPosList P).map PNat.val :=
    List.ext_getElem (by simp) fun i hi1 _ ↦ by simp
  rw [hmap]
  dsimp only [partitionPosList]
  rw [map_val_posListOfSorted]
  have hcoe : ((P.parts.sort (· ≤ ·)).sum) = ((P.parts.sort (· ≤ ·) : Multiset ℕ)).sum :=
    (Multiset.sum_coe _).symm
  rw [hcoe, Multiset.sort_eq]
  exact P.parts_sum

/-- Parameter type for star-shaped simply-laced supernova graphs on `n` nodes: `none` for $A_n$
and `some P` for a star with `≥ 3` arms of lengths given by a partition `P` of `n - 1`. -/
abbrev StarSupernovaData (n : ℕ) : Type :=
  Option {P : (n - 1).Partition // 3 ≤ P.parts.card}

/-- Realizes `StarSupernovaData n` as a concrete simply-laced supernova `FissionGraph`. -/
noncomputable def starSupernovaDataToFissionGraph {n : ℕ} :
    StarSupernovaData n → FissionGraph
  | none => pathFissionGraph n
  | some P => starFissionGraphOfLengths (partitionPosList P.1)

/-- `starSupernovaDataToFissionGraph d` has `n` vertices for `n ≥ 2`. -/
theorem card_starSupernovaDataToFissionGraph_V {n : ℕ} (hn : 2 ≤ n)
    (d : StarSupernovaData n) :
    Nat.card (starSupernovaDataToFissionGraph d).V = n := by
  rcases d with _ | P
  · exact card_pathFissionGraph_V n
  · dsimp only [starSupernovaDataToFissionGraph]
    rw [card_starFissionGraphOfLengths_V, sum_partitionPosList]
    omega

/-- `starSupernovaDataToFissionGraph d` is simply-laced (`maxMult = 1`) for `n ≥ 2`. -/
theorem maxMult_starSupernovaDataToFissionGraph {n : ℕ} (hn : 2 ≤ n)
    (d : StarSupernovaData n) :
    (starSupernovaDataToFissionGraph d).maxMult = 1 := by
  rcases d with _ | P
  · exact maxMult_pathFissionGraph hn
  · dsimp only [starSupernovaDataToFissionGraph]
    refine maxMult_starFissionGraphOfLengths ?_
    rw [length_partitionPosList]; have := P.2; omega

/-- `starSupernovaDataToFissionGraph d` is a supernova graph for `n ≥ 2`. -/
theorem isSupernovaGraph_starSupernovaDataToFissionGraph {n : ℕ} (hn : 2 ≤ n)
    (d : StarSupernovaData n) :
    IsSupernovaGraph (starSupernovaDataToFissionGraph d) := by
  rcases d with _ | P
  · exact isSupernovaGraph_pathFissionGraph hn
  · dsimp only [starSupernovaDataToFissionGraph]
    refine isSupernovaGraph_starFissionGraphOfLengths ?_
    rw [length_partitionPosList]; exact P.2

/-- `starSupernovaDataToFissionGraph d` has star-shaped tree support for `n ≥ 2`. -/
theorem isStarShapedTree_starSupernovaDataToFissionGraph {n : ℕ} (hn : 2 ≤ n)
    (d : StarSupernovaData n) :
    IsStarShapedTree (starSupernovaDataToFissionGraph d).supportSimpleGraph := by
  rcases d with _ | P
  · exact isStarShapedTree_pathFissionGraph (by omega)
  · exact isStarShapedTree_starFissionGraphOfLengths _

/-- Cardinality of `StarSupernovaData n` is $p(n - 1) - \lfloor (n - 1)/2 \rfloor$ for $n \ge 2$. -/
theorem card_starSupernovaData {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (StarSupernovaData n) = Fintype.card (n - 1).Partition - (n - 1) / 2 := by
  classical
  unfold StarSupernovaData
  have hm_ge : 1 ≤ n - 1 := by omega
  generalize n - 1 = m at hm_ge ⊢
  have hopt : Nat.card (Option {P : m.Partition // 3 ≤ P.parts.card}) =
      Nat.card {P : m.Partition // 3 ≤ P.parts.card} + 1 := by
    let _ := Fintype.ofFinite {P : m.Partition // 3 ≤ P.parts.card}
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  have hsum : Nat.card {P : m.Partition // P.parts.card = 1} +
      Nat.card {P : m.Partition // P.parts.card = 2} +
      Nat.card {P : m.Partition // 3 ≤ P.parts.card} = Fintype.card m.Partition := by
    rw [← Nat.card_sum, ← Nat.card_sum, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun x ↦ match x with
          | Sum.inl (Sum.inl p) => p.1
          | Sum.inl (Sum.inr p) => p.1
          | Sum.inr p => p.1
        invFun := fun P ↦
          if h1 : P.parts.card = 1 then Sum.inl (Sum.inl ⟨P, h1⟩)
          else if h2 : P.parts.card = 2 then Sum.inl (Sum.inr ⟨P, h2⟩)
          else Sum.inr ⟨P, by
            have hpos : 0 < P.parts.card := by
              by_contra h0
              have hemp : P.parts = 0 := Multiset.card_eq_zero.mp (by omega)
              have hs := P.parts_sum
              rw [hemp, Multiset.sum_zero] at hs
              omega
            omega⟩
        left_inv := fun x ↦ by
          rcases x with (⟨P, h⟩ | ⟨P, h⟩) | ⟨P, h⟩
          · simp [h]
          · dsimp only
            split_ifs with h1
            · exact absurd h1 (by omega)
            · rfl
          · dsimp only
            split_ifs with h1 h2
            · exact absurd h1 (by omega)
            · exact absurd h2 (by omega)
            · rfl
        right_inv := fun P ↦ by
          dsimp only; split_ifs <;> rfl }
  rw [card_partition_parts_eq_one hm_ge, card_partition_parts_eq_two m] at hsum
  omega

private def starCenter (L : List ℕ+) : (starFissionGraphOfLengths L).V := Sum.inl ()

private theorem card_neighborSet_starCenter (L : List ℕ+) :
    Nat.card ((starFissionGraphOfLengths L).supportSimpleGraph.neighborSet (starCenter L)) =
      L.length := by
  let f : Fin L.length →
      (starFissionGraphOfLengths L).supportSimpleGraph.neighborSet (starCenter L) :=
    fun j ↦ ⟨(Sum.inr ⟨j, ⟨0, (L[j]).pos⟩⟩ :
      Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ)), by
      change 0 < (if (0 : ℕ) = 0 then 1 else 0); simp⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ h
    exact (Sigma.mk.inj_iff.mp (Sum.inr.inj (Subtype.mk.inj h))).1
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    rcases v with u0 | ⟨j, m⟩
    · cases u0; change 0 < (0 : ℕ) at hv; omega
    · have hm0 : m.val = 0 := by
        change 0 < (if m.val = 0 then 1 else 0) at hv
        split_ifs at hv with h <;> omega
      have hm_eq : (⟨0, (L[j]).pos⟩ : Fin (L[j] : ℕ)) = m := Fin.ext hm0.symm
      refine ⟨j, Subtype.ext (congrArg (fun k : Fin (L[j] : ℕ) ↦
        (Sum.inr ⟨j, k⟩ : Unit ⊕ Σ j : Fin L.length, Fin (L[j] : ℕ))) hm_eq)⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem card_neighborSet_le_two_of_iso_path {S : FissionGraph} {n : ℕ}
    (e : S.Iso (pathFissionGraph n)) (v : S.V) :
    Nat.card (S.supportSimpleGraph.neighborSet v) ≤ 2 := by
  let giso : S.supportSimpleGraph ≃g (pathFissionGraph n).supportSimpleGraph :=
    { toEquiv := e.equiv
      map_rel_iff' := fun {a b} ↦ by
        change 0 < (pathFissionGraph n).mult (e.equiv a) (e.equiv b) ↔ 0 < S.mult a b
        rw [e.mult_comm] }
  have hcard : Nat.card (S.supportSimpleGraph.neighborSet v) =
      Nat.card ((pathFissionGraph n).supportSimpleGraph.neighborSet (e.equiv v)) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨giso x.1, giso.map_rel_iff.mpr x.2⟩
        invFun := fun y ↦ ⟨giso.symm y.1,
          giso.map_rel_iff.mp (by rw [giso.apply_symm_apply]; exact y.2)⟩
        left_inv := fun x ↦ Subtype.ext (giso.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (giso.apply_symm_apply y.1) }
  rw [hcard]
  let w0 : Fin n := e.equiv v
  let f : (pathFissionGraph n).supportSimpleGraph.neighborSet (e.equiv v) → Bool :=
    fun x ↦ decide (w0.val + 1 = (x.1 : Fin n).val)
  have hinj : Function.Injective f := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
    let u₁ : Fin n := x₁
    let u₂ : Fin n := x₂
    have hadj1 : w0.val + 1 = u₁.val ∨ u₁.val + 1 = w0.val := by
      change 0 < (if w0.val + 1 = u₁.val ∨ u₁.val + 1 = w0.val then 1 else 0) at hx₁
      split_ifs at hx₁ with h <;> omega
    have hadj2 : w0.val + 1 = u₂.val ∨ u₂.val + 1 = w0.val := by
      change 0 < (if w0.val + 1 = u₂.val ∨ u₂.val + 1 = w0.val then 1 else 0) at hx₂
      split_ifs at hx₂ with h <;> omega
    apply Subtype.ext
    change u₁ = u₂
    apply Fin.ext
    dsimp only [f] at hfeq
    by_cases h1 : w0.val + 1 = u₁.val
    · have h2 : w0.val + 1 = u₂.val :=
        of_decide_eq_true ((decide_eq_true h1).symm.trans hfeq).symm
      omega
    · have h2 : ¬ (w0.val + 1 = u₂.val) := fun e2 ↦
        absurd ((decide_eq_false h1).symm.trans (hfeq.trans (decide_eq_true e2))) (by decide)
      omega
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  exact (Nat.card_le_card_of_injective f hinj).trans_eq hbool

private theorem list_count_eq_card_fin {α : Type*} [DecidableEq α] (L : List α) (x : α) :
    L.count x = (Finset.univ.filter fun j : Fin L.length ↦ L[j] = x).card := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter]
    simp only [List.length_cons, Fin.getElem_fin]
    rw [Fin.sum_univ_succ (n := L.length)]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    by_cases hax : a = x
    · subst hax; simp [Nat.add_comm]
    · simp [hax]

private theorem starFissionGraphOfLengths_iso_imp_perm {L₁ L₂ : List ℕ+}
    (hL₁_len : 3 ≤ L₁.length)
    (e : (starFissionGraphOfLengths L₁).Iso (starFissionGraphOfLengths L₂)) :
    L₁.Perm L₂ := by
  let giso : (starFissionGraphOfLengths L₁).supportSimpleGraph ≃g
      (starFissionGraphOfLengths L₂).supportSimpleGraph :=
    { toEquiv := e.equiv
      map_rel_iff' := fun {a b} ↦ by
        change 0 < (starFissionGraphOfLengths L₂).mult (e.equiv a) (e.equiv b) ↔
          0 < (starFissionGraphOfLengths L₁).mult a b
        rw [e.mult_comm] }
  have hdeg_eq : ∀ v : (starFissionGraphOfLengths L₁).V,
      Nat.card ((starFissionGraphOfLengths L₁).supportSimpleGraph.neighborSet v) =
        Nat.card ((starFissionGraphOfLengths L₂).supportSimpleGraph.neighborSet (e.equiv v)) :=
    fun v ↦ Nat.card_congr
      { toFun := fun x ↦ ⟨giso x.1, giso.map_rel_iff.mpr x.2⟩
        invFun := fun y ↦ ⟨giso.symm y.1,
          giso.map_rel_iff.mp (by rw [giso.apply_symm_apply]; exact y.2)⟩
        left_inv := fun x ↦ Subtype.ext (giso.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (giso.apply_symm_apply y.1) }
  have hcenter : e.equiv (starCenter L₁) = starCenter L₂ := by
    have h3 : 3 ≤ Nat.card ((starFissionGraphOfLengths L₂).supportSimpleGraph.neighborSet
        (e.equiv (starCenter L₁))) := by
      rw [← hdeg_eq (starCenter L₁), card_neighborSet_starCenter]
      exact hL₁_len
    rcases hq : e.equiv (starCenter L₁) with u0 | ⟨j, m⟩
    · cases u0; rfl
    · exfalso
      have hle := card_neighborSet_inr_le_two L₂ j m
      rw [hq] at h3
      omega
  have hcenter_symm : giso.symm (starCenter L₂) = starCenter L₁ :=
    giso.injective ((giso.apply_symm_apply (starCenter L₂)).trans hcenter.symm)
  have harm_map : ∀ (j : Fin L₁.length), ∃ φj : Fin L₂.length,
      e.equiv (Sum.inr ⟨j, ⟨0, (L₁[j]).pos⟩⟩) = Sum.inr ⟨φj, ⟨0, (L₂[φj]).pos⟩⟩ := by
    intro j
    have hadj1 : (starFissionGraphOfLengths L₁).supportSimpleGraph.Adj
        (starCenter L₁) (Sum.inr ⟨j, ⟨0, (L₁[j]).pos⟩⟩) := by
      change 0 < (if (0 : ℕ) = 0 then 1 else 0); simp
    have hadj2 : (starFissionGraphOfLengths L₂).supportSimpleGraph.Adj
        (starCenter L₂) (e.equiv (Sum.inr ⟨j, ⟨0, (L₁[j]).pos⟩⟩)) := by
      rw [← hcenter]; exact giso.map_rel_iff.mpr hadj1
    rcases hq : e.equiv (Sum.inr ⟨j, ⟨0, (L₁[j]).pos⟩⟩) with u0 | ⟨j', m'⟩
    · cases u0; rw [hq] at hadj2; change 0 < (0 : ℕ) at hadj2; omega
    · rw [hq] at hadj2
      have hm0 : m'.val = 0 := by
        change 0 < (if m'.val = 0 then 1 else 0) at hadj2
        split_ifs at hadj2 with h <;> omega
      have hsub : (⟨j', m'⟩ : Σ j : Fin L₂.length, Fin (L₂[j] : ℕ)) =
          ⟨j', ⟨0, (L₂[j']).pos⟩⟩ :=
        Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr hm0)
      refine ⟨j', ?_⟩
      exact congrArg Sum.inr hsub
  let φ : Fin L₁.length → Fin L₂.length := fun j ↦ (harm_map j).choose
  have hφ0 : ∀ j : Fin L₁.length,
      e.equiv (Sum.inr ⟨j, ⟨0, (L₁[j]).pos⟩⟩) = Sum.inr ⟨φ j, ⟨0, (L₂[φ j]).pos⟩⟩ :=
    fun j ↦ (harm_map j).choose_spec
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ hφ
    have heq1 := hφ0 j₁; have heq2 := hφ0 j₂
    have hsub : (⟨φ j₁, ⟨0, (L₂[φ j₁]).pos⟩⟩ : Σ j : Fin L₂.length, Fin (L₂[j] : ℕ)) =
        ⟨φ j₂, ⟨0, (L₂[φ j₂]).pos⟩⟩ :=
      Sigma.ext hφ ((Fin.heq_ext_iff (congrArg (fun k : Fin L₂.length ↦ (L₂[k] : ℕ)) hφ)).mpr rfl)
    have hinj := e.equiv.injective (heq1.trans ((congrArg Sum.inr hsub).trans heq2.symm))
    exact (Sigma.mk.inj_iff.mp (Sum.inr.inj hinj)).1
  have hwalk_le : ∀ (L_a L_b : List ℕ+)
      (f : (starFissionGraphOfLengths L_a).supportSimpleGraph ≃g
        (starFissionGraphOfLengths L_b).supportSimpleGraph)
      (hfc : f (starCenter L_a) = starCenter L_b)
      (ja : Fin L_a.length) (jb : Fin L_b.length)
      (hf0 : f (Sum.inr ⟨ja, ⟨0, (L_a[ja]).pos⟩⟩) = Sum.inr ⟨jb, ⟨0, (L_b[jb]).pos⟩⟩)
      (r : ℕ) (hr : r < (L_a[ja] : ℕ)),
      ∃ hrb : r < (L_b[jb] : ℕ),
        f (Sum.inr ⟨ja, ⟨r, hr⟩⟩) = Sum.inr ⟨jb, ⟨r, hrb⟩⟩ := by
    intro L_a L_b f hfc ja jb hf0 r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      cases r with
      | zero => intro _; exact ⟨(L_b[jb]).pos, hf0⟩
      | succ r =>
        intro hr
        obtain ⟨hrb, ihr⟩ := ih r (by omega) (by omega)
        have hadj_a : (starFissionGraphOfLengths L_a).supportSimpleGraph.Adj
            (Sum.inr ⟨ja, ⟨r, by omega⟩⟩) (Sum.inr ⟨ja, ⟨r + 1, hr⟩⟩) := by
          change 0 < (if ja = ja ∧ (r + 1 = r + 1 ∨ r + 1 + 1 = r) then 1 else 0); simp
        have hadj_b := f.map_rel_iff.mpr hadj_a
        rw [ihr] at hadj_b
        rcases hq : f (Sum.inr ⟨ja, ⟨r + 1, hr⟩⟩) with u0 | ⟨jb', mb'⟩
        · cases u0; exfalso
          have hinj : (Sum.inr ⟨ja, ⟨r + 1, hr⟩⟩ : (starFissionGraphOfLengths L_a).V) =
              starCenter L_a := f.injective (hq.trans hfc.symm)
          cases hinj
        · rw [hq] at hadj_b
          change 0 < (starFissionGraphOfLengths L_b).mult _ _ at hadj_b
          dsimp only [starFissionGraphOfLengths, starMultOfLengths] at hadj_b
          have h1 : jb = jb' ∧ (r + 1 = mb'.val ∨ mb'.val + 1 = r) := by
            split_ifs at hadj_b with h
            · exact h
            · omega
          rcases h1 with ⟨hj_eq, hup | hdn⟩
          · subst hj_eq
            have hlt_mb := mb'.isLt
            have hrb' : r + 1 < (L_b[jb] : ℕ) := by omega
            have hsub : (⟨jb, mb'⟩ : Σ j : Fin L_b.length, Fin (L_b[j] : ℕ)) =
                ⟨jb, ⟨r + 1, hrb'⟩⟩ :=
              Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr hup.symm)
            refine ⟨hrb', ?_⟩
            exact congrArg Sum.inr hsub
          · subst hj_eq
            exfalso
            obtain ⟨_, hprev⟩ := ih mb'.val (by omega) (by omega)
            have hmb_eq : (⟨jb, ⟨mb'.val, by omega⟩⟩ : Σ j : Fin L_b.length, Fin (L_b[j] : ℕ)) =
                ⟨jb, mb'⟩ :=
              Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr rfl)
            have hprev' : f (Sum.inr ⟨ja, ⟨mb'.val, by omega⟩⟩) = Sum.inr ⟨jb, mb'⟩ :=
              hprev.trans (congrArg Sum.inr hmb_eq)
            have hinj := f.injective (hq.trans hprev'.symm)
            have hval := (Sigma.mk.inj_iff.mp (Sum.inr.inj hinj)).2
            have heq_val : r + 1 = mb'.val := (Fin.heq_ext_iff rfl).mp hval
            omega
  have hlen_le_each : ∀ j : Fin L₁.length, (L₁[j] : ℕ) ≤ (L₂[φ j] : ℕ) := by
    intro j; have hpos := (L₁[j]).pos
    obtain ⟨hrb, _⟩ := hwalk_le L₁ L₂ giso hcenter j (φ j) (hφ0 j) ((L₁[j] : ℕ) - 1) (by omega)
    omega
  have hL_len_eq : L₁.length = L₂.length := by
    apply le_antisymm
    · simpa using Fintype.card_le_of_injective φ hφ_inj
    · have h2 := card_neighborSet_starCenter L₂
      rw [← hcenter, ← hdeg_eq (starCenter L₁), card_neighborSet_starCenter] at h2
      omega
  let φe : Fin L₁.length ≃ Fin L₂.length :=
    Equiv.ofBijective φ
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hL_len_eq]⟩)
  have hL_eq_each : ∀ j : Fin L₁.length, L₁[j] = L₂[φe j] := by
    intro j; apply Subtype.ext; apply le_antisymm (hlen_le_each j)
    have hinv0 : giso.symm (Sum.inr ⟨φe j, ⟨0, (L₂[φe j]).pos⟩⟩) =
        Sum.inr ⟨j, ⟨0, (L₁[j]).pos⟩⟩ := by
      have h1 := giso.apply_symm_apply (Sum.inr ⟨φe j, ⟨0, (L₂[φe j]).pos⟩⟩)
      exact giso.injective (h1.trans (hφ0 j).symm)
    have hpos := (L₂[φe j]).pos
    obtain ⟨hrb, _⟩ := hwalk_le L₂ L₁ giso.symm hcenter_symm (φe j) j hinv0
      ((L₂[φe j] : ℕ) - 1) (by omega)
    have hrb' : (L₂[φ j] : ℕ) - 1 < (L₁[j] : ℕ) := hrb
    omega
  rw [List.perm_iff_count]
  intro x
  rw [list_count_eq_card_fin L₁ x, list_count_eq_card_fin L₂ x]
  refine Finset.card_bij (fun (j : Fin L₁.length) _ ↦ φe j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (hL_eq_each j).symm.trans hj
  · intro a _ b _ hab; exact φe.injective hab
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨φe.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φe.apply_symm_apply i⟩
    have h1 := hL_eq_each (φe.symm i)
    have h2 : L₂[φe (φe.symm i)] = L₂[i] :=
      congrArg (fun k : Fin L₂.length ↦ L₂[k]) (φe.apply_symm_apply i)
    exact h1.trans (h2.trans hi)

/-- Distinct elements of `StarSupernovaData n` yield non-isomorphic fission graphs. -/
theorem starSupernovaDataToFissionGraph_iso_imp_eq {n : ℕ}
    {d₁ d₂ : StarSupernovaData n}
    (e : (starSupernovaDataToFissionGraph d₁).Iso (starSupernovaDataToFissionGraph d₂)) :
    d₁ = d₂ := by
  rcases d₁ with _ | P₁ <;> rcases d₂ with _ | P₂
  · rfl
  · exfalso; dsimp only [starSupernovaDataToFissionGraph] at e
    have hdeg := card_neighborSet_le_two_of_iso_path e.symm (Sum.inl ())
    change Nat.card
      ((starFissionGraphOfLengths (partitionPosList P₂.1)).supportSimpleGraph.neighborSet
        (starCenter (partitionPosList P₂.1))) ≤ 2 at hdeg
    rw [card_neighborSet_starCenter, length_partitionPosList] at hdeg; have := P₂.2; omega
  · exfalso; dsimp only [starSupernovaDataToFissionGraph] at e
    have hdeg := card_neighborSet_le_two_of_iso_path e (Sum.inl ())
    change Nat.card
      ((starFissionGraphOfLengths (partitionPosList P₁.1)).supportSimpleGraph.neighborSet
        (starCenter (partitionPosList P₁.1))) ≤ 2 at hdeg
    rw [card_neighborSet_starCenter, length_partitionPosList] at hdeg; have := P₁.2; omega
  · congr 1; dsimp only [starSupernovaDataToFissionGraph] at e
    have hperm := starFissionGraphOfLengths_iso_imp_perm
      (by rw [length_partitionPosList]; exact P₁.2) e
    have hparts1 : P₁.1.parts = ((partitionPosList P₁.1).map PNat.val : Multiset ℕ) := by
      dsimp only [partitionPosList]; rw [map_val_posListOfSorted, Multiset.sort_eq]
    have hparts2 : P₂.1.parts = ((partitionPosList P₂.1).map PNat.val : Multiset ℕ) := by
      dsimp only [partitionPosList]; rw [map_val_posListOfSorted, Multiset.sort_eq]
    exact Subtype.ext (Nat.Partition.ext
      (hparts1.trans ((Multiset.coe_eq_coe.mpr (hperm.map PNat.val)).trans hparts2.symm)))

end Papers.arxiv_2410_23358
