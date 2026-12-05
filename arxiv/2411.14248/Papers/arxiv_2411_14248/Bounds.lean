module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Javier-Nol, Christian Rubio-Montiel,
   Ingrid Torres-Ramos, "The dib-chromatic number of digraphs", arXiv:2411.14248,
   https://arxiv.org/abs/2411.14248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14248.Basic
public import PaperLib.Combinatorics.Digraph.CliqueCover

/-!
# General Bounds and Nordhaus–Gaddum Relations for the Dib-Chromatic Number

This module formalizes Section 2 (`\label{section2}`) of Nahid Javier-Nol, Christian Rubio-Montiel,
and Ingrid Torres-Ramos, *The dib-chromatic number of digraphs* (`arXiv:2411.14248`):

1. **Clique number bound (`\label{section2}`, line 85)**: `ω(D) ≤ dc(D)`
   (`cliqueNum_le_chromaticNumber`).
2. **Degree-sequence upper bound (`\label{teo1}`, Theorem 1)**: `t⁺(D)`, `t⁻(D)`,
   `t(D) = min {t⁺(D), t⁻(D)}`, equivalence with sorted out-degree and in-degree orderings, and
   `dib(D) ≤ t(D)` (`dib_le_tMin`).
3. **Nordhaus–Gaddum upper bound (`\label{teo2}`, Theorem 2)**: loopless digraph complement
   `looplessCompl D` ($D^c$) and `dib(D) + dib(D^c) ≤ n + 1` (`dib_add_dib_looplessCompl_le`).
4. **Independence number bound (`\label{cor3}`, Corollary 3)**: `IsIndepSet`, `indepNum`
   ($\beta(D)$), `β(D) = ω(D^c)`, and `dib(D) ≤ n - β(D) + 1` (`dib_le_sub_indepNum_add_one`).
5. **Diachromatic clique bound (`\label{teo4}`, Theorem 4)**: `2 * dac(D) ≤ n + ω(D)`
   (`two_mul_dac_le_add_cliqueNum`) and `(dac(D) : ℝ) ≤ (n + ω(D)) / 2`.
6. **Acyclic number sandwich (`\label{teo5}`, Theorem 5)**: using canonical `Digraph.mais`
   ($\mathcal{A}(D)$) from `PaperLib.Combinatorics.Digraph.CliqueCover`, `β(D) ≤ A(D)`,
   `n ≤ dc(D) * A(D)`, `(n : ℝ) / A(D) ≤ dc(D)`, and `dc(D) ≤ n - A(D) + 1`.
7. **Diachromatic acyclic-number bound (`\label{cor6}`, Corollary 6)**:
   `2 * dac(D) ≤ 2 * n - A(D) + 1` (`two_mul_dac_le_two_mul_sub_mais_add_one`) and
   `(dac(D) : ℝ) ≤ ⌈n - A(D) / 2⌉`.

## Main declarations

- `cliqueNum_le_chromaticNumber`
- `tPlus`, `tMinus`, `tMin`, `dib_le_tPlus`, `dib_le_tMinus`, `dib_le_tMin`
- `looplessCompl`, `dib_add_dib_looplessCompl_le`
- `IsIndepSet`, `indepNum`, `Digraph.IsLoopless.indepNum_eq_cliqueNum_looplessCompl`,
  `dib_le_sub_indepNum_add_one`
- `two_mul_dac_le_add_cliqueNum`, `dac_le_add_cliqueNum_div_two`
- `indepNum_le_mais`, `natCard_le_chromaticNumber_mul_mais`, `div_mais_le_chromaticNumber`,
  `chromaticNumber_le_sub_mais_add_one`
- `two_mul_dac_le_two_mul_sub_mais_add_one`, `dac_le_ceil_sub_mais_div_two`

## Source correspondence

- `Dib20260309.tex` (Section 2, `\label{section2}`):
  - Clique bound `ω(D) ≤ dc(D)`: `cliqueNum_le_chromaticNumber`.
  - Theorem 1 (`\label{teo1}`): `tPlus`, `tMinus`, `tMin`, `dib_le_tMin`.
  - Theorem 2 (`\label{teo2}`): `looplessCompl`, `dib_add_dib_looplessCompl_le`.
  - Corollary 3 (`\label{cor3}`): `IsIndepSet`, `indepNum`, `dib_le_sub_indepNum_add_one`.
  - Theorem 4 (`\label{teo4}`): `two_mul_dac_le_add_cliqueNum`, `dac_le_add_cliqueNum_div_two`.
  - Theorem 5 (`\label{teo5}`): `natCard_le_chromaticNumber_mul_mais`,
    `div_mais_le_chromaticNumber`, `chromaticNumber_le_sub_mais_add_one`.
  - Corollary 6 (`\label{cor6}`): `two_mul_dac_le_two_mul_sub_mais_add_one`,
    `dac_le_ceil_sub_mais_div_two`.

-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2411_14248

/-! ### 1. Clique Number Lower Bound on Dichromatic Number (`ω(D) ≤ dc(D)`) -/

section CliqueBound

variable {V : Type*}

/-- In any acyclic coloring `c : V → α` of `D`, `c` is injective on every directed clique `C`. -/
theorem Digraph.IsClique.injOn_of_isAcyclicColoring {D : Digraph V} {C : Set V} (hC : D.IsClique C)
    {α : Type*} {c : V → α} (hc : D.IsAcyclicColoring c) : Set.InjOn c C := by
  intro u hu v hv huv
  by_contra hne
  obtain ⟨huv_adj, hvu_adj⟩ := hC hu hv hne
  have hvmem : v ∈ c ⁻¹' {c u} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr huv.symm)
  have h1 : (D.induce (c ⁻¹' {c u})).Adj ⟨u, rfl⟩ ⟨v, hvmem⟩ :=
    (@Digraph.induce_adj V D (c ⁻¹' {c u}) ⟨u, rfl⟩ ⟨v, hvmem⟩).mpr huv_adj
  have h2 : (D.induce (c ⁻¹' {c u})).Adj ⟨v, hvmem⟩ ⟨u, rfl⟩ :=
    (@Digraph.induce_adj V D (c ⁻¹' {c u}) ⟨v, hvmem⟩ ⟨u, rfl⟩).mpr hvu_adj
  exact hc (c u) ⟨u, rfl⟩ ((TransGen.single h1).tail h2)

/-- Every acyclically `k`-colorable digraph satisfies `ω(D) ≤ k`. -/
theorem Digraph.AcyclicColorable.cliqueNum_le {D : Digraph V} {k : ℕ}
    (hk : D.AcyclicColorable k) : D.cliqueNum ≤ k := by
  obtain ⟨c, hc⟩ := hk
  obtain ⟨s, hs, hcard⟩ := D.exists_finset_isClique_card_eq_cliqueNum
  rw [← hcard]
  simpa using Finset.card_le_card_of_injOn (f := c) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) (Digraph.IsClique.injOn_of_isAcyclicColoring hs hc)

/-- **Section 2 (line 85)**: `ω(D) ≤ dc(D)` for every finite loopless digraph `D`. -/
theorem cliqueNum_le_chromaticNumber [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.cliqueNum ≤ D.chromaticNumber := by
  obtain ⟨c, hc⟩ := (D.chromaticNumber_le_iff_acyclicColorable hD).mp le_rfl
  exact Digraph.AcyclicColorable.cliqueNum_le ⟨c, hc⟩

end CliqueBound

/-! ### 2. Degree-Sequence Upper Bound: Theorem 1 (`\label{teo1}`) -/

section DegreeSequenceBoundTeo1

variable {V : Type*}

/-- The out-degree index `t⁺(D)`: the largest `i : ℕ` such that `D` has at least `i` vertices
of out-degree at least `i - 1`. -/
noncomputable def tPlus [Fintype V] (D : Digraph V) : ℕ :=
  sSup {i : ℕ | i ≤ {v : V | i - 1 ≤ D.outDegree v}.ncard}

/-- Definitional unfolding of `tPlus`. -/
lemma tPlus_def [Fintype V] (D : Digraph V) :
    tPlus D = sSup {i : ℕ | i ≤ {v : V | i - 1 ≤ D.outDegree v}.ncard} := rfl

/-- The in-degree index `t⁻(D)`: the largest `i : ℕ` such that `D` has at least `i` vertices
of in-degree at least `i - 1`. -/
noncomputable def tMinus [Fintype V] (D : Digraph V) : ℕ :=
  sSup {i : ℕ | i ≤ {v : V | i - 1 ≤ D.inDegree v}.ncard}

/-- Definitional unfolding of `tMinus`. -/
lemma tMinus_def [Fintype V] (D : Digraph V) :
    tMinus D = sSup {i : ℕ | i ≤ {v : V | i - 1 ≤ D.inDegree v}.ncard} := rfl

/-- The combined degree-sequence bound `t(D) = min {t⁺(D), t⁻(D)}`. -/
noncomputable def tMin [Fintype V] (D : Digraph V) : ℕ :=
  min (tPlus D) (tMinus D)

/-- Definitional unfolding of `tMin`. -/
lemma tMin_def [Fintype V] (D : Digraph V) : tMin D = min (tPlus D) (tMinus D) := rfl

private lemma bddAbove_tPlus_set [Fintype V] (D : Digraph V) :
    BddAbove {i : ℕ | i ≤ {v : V | i - 1 ≤ D.outDegree v}.ncard} :=
  ⟨Fintype.card V, fun _ hi ↦
    le_trans hi ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans
      (by simp))⟩

private lemma bddAbove_tMinus_set [Fintype V] (D : Digraph V) :
    BddAbove {i : ℕ | i ≤ {v : V | i - 1 ≤ D.inDegree v}.ncard} :=
  ⟨Fintype.card V, fun _ hi ↦
    le_trans hi ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans
      (by simp))⟩

/-- Reversing all arcs swaps `tPlus` and `tMinus`. -/
@[simp]
theorem tPlus_reverse [Fintype V] (D : Digraph V) : tPlus D.reverse = tMinus D := by
  simp only [tPlus_def, tMinus_def, Digraph.outDegree_reverse]

/-- Reversing all arcs swaps `tMinus` and `tPlus`. -/
@[simp]
theorem tMinus_reverse [Fintype V] (D : Digraph V) : tMinus D.reverse = tPlus D := by
  simp only [tPlus_def, tMinus_def, Digraph.inDegree_reverse]

/-- Reversing all arcs preserves `tMin`. -/
@[simp]
theorem tMin_reverse [Fintype V] (D : Digraph V) : tMin D.reverse = tMin D := by
  simp [tMin_def, min_comm]

private theorem exists_equiv_antitone :
    ∀ (n : ℕ) {α : Type*} [Fintype α] (_hcard : Fintype.card α = n) (f : α → ℕ),
      ∃ σ : Fin n ≃ α, Antitone (f ∘ σ)
  | 0, α, _, hcard, _ => by
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) α, fun i ↦ Fin.elim0 i⟩
  | n + 1, α, _, hcard, f => by
    classical
    have hne : (Finset.univ : Finset α).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ f hne
    let β := {a : α // a ≠ a₀}
    have hcardβ : Fintype.card β = n := by
      simp [β, hcard]
    obtain ⟨σ', hanti'⟩ := exists_equiv_antitone n hcardβ (fun x : β ↦ f x.1)
    let σ : Fin (n + 1) ≃ α :=
      { toFun := fun i ↦ if hi : i.1 = 0 then a₀ else (σ' ⟨i.1 - 1, by omega⟩).1
        invFun := fun a ↦ if ha : a = a₀ then ⟨0, Nat.zero_lt_succ n⟩ else
          ⟨(σ'.symm ⟨a, ha⟩).1 + 1, by omega⟩
        left_inv := fun i ↦ by
          dsimp only
          by_cases hi : i.1 = 0
          · rw [dite_eq_left hi, dite_eq_left rfl]
            exact Fin.ext hi.symm
          · rw [dite_eq_right hi]
            have hne' : (σ' ⟨i.1 - 1, by omega⟩).1 ≠ a₀ := (σ' ⟨i.1 - 1, by omega⟩).2
            rw [dite_eq_right hne']
            ext
            dsimp only
            rw [Equiv.symm_apply_apply]
            dsimp; omega
        right_inv := fun a ↦ by
          dsimp only
          by_cases ha : a = a₀
          · rw [dite_eq_left ha, dite_eq_left rfl, ha]
          · rw [dite_eq_right ha]
            have hne0 : (σ'.symm ⟨a, ha⟩).1 + 1 ≠ 0 := Nat.succ_ne_zero _
            rw [dite_eq_right hne0]
            have hidx : (⟨(σ'.symm ⟨a, ha⟩).1 + 1 - 1, by omega⟩ : Fin n) = σ'.symm ⟨a, ha⟩ := by
              ext; simp
            rw [hidx, Equiv.apply_symm_apply] }
    have hσ (k : Fin (n + 1)) :
        σ k = if hk : k.1 = 0 then a₀ else (σ' ⟨k.1 - 1, by omega⟩).1 := rfl
    refine ⟨σ, fun i j hij ↦ ?_⟩
    change f (σ j) ≤ f (σ i)
    rw [hσ i, hσ j]
    by_cases hi : i.1 = 0
    · rw [dite_eq_left hi]
      exact ha₀ _ (Finset.mem_univ _)
    · have hj : j.1 ≠ 0 := by have := Fin.le_def.mp hij; omega
      rw [dite_eq_right hi, dite_eq_right hj]
      refine hanti' (Fin.le_def.mpr ?_)
      have := Fin.le_def.mp hij
      dsimp only
      omega

/-- Existence of a vertex enumeration `σ : Fin (Fintype.card V) ≃ V` with non-increasing
out-degrees `deg⁺(σ 0) ≥ deg⁺(σ 1) ≥ ⋯`. -/
theorem exists_equiv_antitone_outDegree [Fintype V] (D : Digraph V) :
    ∃ σ : Fin (Fintype.card V) ≃ V, Antitone (fun i ↦ D.outDegree (σ i)) :=
  exists_equiv_antitone (Fintype.card V) rfl D.outDegree

/-- Equivalence between `tPlus D` and the sorted vertex-order formula
`max {i | 1 ≤ i ∧ i ≤ n ∧ i - 1 ≤ deg⁺(u_i)}` in Theorem 1 (`\label{teo1}`). -/
theorem tPlus_eq_sSup_sorted [Fintype V] (D : Digraph V)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : Antitone (fun i ↦ D.outDegree (σ i))) :
    tPlus D = sSup {i : ℕ | ∃ (hi1 : 1 ≤ i) (hin : i ≤ Fintype.card V),
      i - 1 ≤ D.outDegree (σ ⟨i - 1, by omega⟩)} := by
  classical
  let S₁ := {i : ℕ | i ≤ {v : V | i - 1 ≤ D.outDegree v}.ncard}
  let S₂ := {i : ℕ | ∃ (hi1 : 1 ≤ i) (hin : i ≤ Fintype.card V),
    i - 1 ≤ D.outDegree (σ ⟨i - 1, by omega⟩)}
  have h12 : ∀ i ∈ S₁, 1 ≤ i → i ∈ S₂ := by
    intro i hi hipos
    simp only [S₁, Set.mem_ofPred_eq] at hi
    have hin : i ≤ Fintype.card V :=
      hi.trans ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp))
    refine ⟨hipos, hin, ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : {v : V | i - 1 ≤ D.outDegree v} ⊆
        (σ '' {j : Fin (Fintype.card V) | j.1 < i - 1}) := by
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv
      refine ⟨σ.symm v, ?_, σ.apply_symm_apply v⟩
      simp only [Set.mem_ofPred_eq]
      by_contra hge
      have hle : (⟨i - 1, by omega⟩ : Fin (Fintype.card V)) ≤ σ.symm v :=
        Fin.le_def.mpr (by dsimp; omega)
      have hdeg := hσ hle
      change D.outDegree (σ (σ.symm v)) ≤ D.outDegree (σ ⟨i - 1, by omega⟩) at hdeg
      rw [σ.apply_symm_apply] at hdeg
      omega
    have hcard_le : {v : V | i - 1 ≤ D.outDegree v}.ncard ≤ i - 1 := by
      calc
        {v : V | i - 1 ≤ D.outDegree v}.ncard ≤
            (σ '' {j : Fin (Fintype.card V) | j.1 < i - 1}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = {j : Fin (Fintype.card V) | j.1 < i - 1}.ncard :=
          Set.ncard_image_of_injective _ σ.injective
        _ = i - 1 := by
          have hbi : {j : Fin (Fintype.card V) | j.1 < i - 1}.ncard =
              (Finset.range (i - 1)).card := by
            rw [Set.ncard_eq_toFinset_card']
            refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
            · intro j hj
              simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hj
              exact Finset.mem_range.mpr hj
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro m hm
              rw [Finset.mem_range] at hm
              exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
          rw [hbi, Finset.card_range]
    omega
  have h21 : ∀ i ∈ S₂, i ∈ S₁ := by
    rintro i ⟨hipos, hin, hdeg⟩
    simp only [S₁, Set.mem_ofPred_eq]
    have hsub : (σ '' {j : Fin (Fintype.card V) | j.1 < i}) ⊆
        {v : V | i - 1 ≤ D.outDegree v} := by
      rintro v ⟨j, hj, rfl⟩
      simp only [Set.mem_ofPred_eq] at hj ⊢
      have hle : j ≤ ⟨i - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
      exact hdeg.trans (hσ hle)
    have hcard_eq : (σ '' {j : Fin (Fintype.card V) | j.1 < i}).ncard = i := by
      rw [Set.ncard_image_of_injective _ σ.injective, Set.ncard_eq_toFinset_card']
      have hbi : ({j : Fin (Fintype.card V) | j.1 < i}.toFinset).card =
          (Finset.range i).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
      rw [hbi, Finset.card_range]
    have hle_ncard : (σ '' {j : Fin (Fintype.card V) | j.1 < i}).ncard ≤
        {v : V | i - 1 ≤ D.outDegree v}.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [hcard_eq] at hle_ncard
  have hbdd2 : BddAbove S₂ := ⟨Fintype.card V, fun _ ⟨_, hin, _⟩ ↦ hin⟩
  rw [tPlus_def]
  change sSup S₁ = sSup S₂
  apply le_antisymm
  · refine csSup_le ⟨0, by simp [S₁]⟩ fun i hi ↦ ?_
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact Nat.zero_le _
    · exact le_csSup hbdd2 (h12 i hi hipos)
  · by_cases hne2 : S₂.Nonempty
    · exact csSup_le hne2 fun i hi ↦ le_csSup (bddAbove_tPlus_set D) (h21 i hi)
    · rw [Set.not_nonempty_iff_eq_empty] at hne2
      simp [hne2]

/-- Every `k`-`b`-colorable finite digraph satisfies `k ≤ t⁺(D)`. -/
theorem BColorable.le_tPlus [Fintype V] {D : Digraph V} {k : ℕ} (hk : BColorable D k) :
    k ≤ tPlus D := by
  classical
  obtain ⟨c, _, hb⟩ := hk
  let witness : Fin k → V := fun i ↦ (hb i).1.choose
  have hinj : Injective witness := by
    intro i j heq
    have hi : c (witness i) = i := (hb i).1.choose_spec.1
    have hj : c (witness j) = j := (hb j).1.choose_spec.1
    rw [← hi, ← hj]
    exact congrArg c heq
  have hsub : (Set.range witness) ⊆ {v : V | k - 1 ≤ D.outDegree v} := by
    rintro v ⟨i, rfl⟩
    simp only [Set.mem_ofPred_eq]
    exact (hb i).1.choose_spec.2.sub_one_le_outDegree
  have hle : k ≤ {v : V | k - 1 ≤ D.outDegree v}.ncard := by
    calc
      k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
      _ = Nat.card (Fin k) := Nat.card_eq_fintype_card.symm
      _ = (Set.range witness).ncard := (Set.ncard_range_of_injective hinj).symm
      _ ≤ {v : V | k - 1 ≤ D.outDegree v}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [tPlus_def]
  exact le_csSup (bddAbove_tPlus_set D) hle

/-- Every `k`-`b`-colorable finite digraph satisfies `k ≤ t⁻(D)`. -/
theorem BColorable.le_tMinus [Fintype V] {D : Digraph V} {k : ℕ} (hk : BColorable D k) :
    k ≤ tMinus D := by
  have h := (bColorable_reverse_iff.mpr hk).le_tPlus
  rwa [tPlus_reverse] at h

/-- `dib(D) ≤ t⁺(D)` for every finite digraph `D`. -/
theorem dib_le_tPlus [Fintype V] (D : Digraph V) : dib D ≤ tPlus D := by
  by_cases hne : {k : ℕ | BColorable D k}.Nonempty
  · exact csSup_le hne fun _ hk ↦ hk.le_tPlus
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [dib_def, hne]

/-- `dib(D) ≤ t⁻(D)` for every finite digraph `D`. -/
theorem dib_le_tMinus [Fintype V] (D : Digraph V) : dib D ≤ tMinus D := by
  by_cases hne : {k : ℕ | BColorable D k}.Nonempty
  · exact csSup_le hne fun _ hk ↦ hk.le_tMinus
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [dib_def, hne]

/-- **Theorem 1 (`\label{teo1}`)**: `dib(D) ≤ t(D) := min {t⁺(D), t⁻(D)}` for every finite digraph
`D`. -/
theorem dib_le_tMin [Fintype V] (D : Digraph V) : dib D ≤ tMin D :=
  le_min (dib_le_tPlus D) (dib_le_tMinus D)

end DegreeSequenceBoundTeo1

/-! ### 3. Loopless Complement and Nordhaus–Gaddum Bound: Theorem 2 (`\label{teo2}`) -/

section NordhausGaddumTeo2

variable {V : Type*}

/-- The loopless digraph complement `D^c` of a simple loopless digraph `D`: `(u, v)` is an arc
of `looplessCompl D` if and only if `u ≠ v` and `¬ D.Adj u v`. -/
def looplessCompl (D : Digraph V) : Digraph V := Dᶜ.loopless

/-- Definitional unfolding of `looplessCompl`. -/
lemma looplessCompl_def (D : Digraph V) : looplessCompl D = Dᶜ.loopless := rfl

/-- Adjacency in `looplessCompl D`. -/
@[simp, grind =]
theorem looplessCompl_adj (D : Digraph V) (u v : V) :
    (looplessCompl D).Adj u v ↔ u ≠ v ∧ ¬ D.Adj u v := by
  simp only [looplessCompl_def, Digraph.loopless_adj, Digraph.compl_adj, and_comm]

/-- `looplessCompl D` is always loopless. -/
theorem isLoopless_looplessCompl (D : Digraph V) : (looplessCompl D).IsLoopless :=
  Digraph.isLoopless_loopless Dᶜ

/-- On a loopless digraph `D`, `looplessCompl` is involutive. -/
theorem Digraph.IsLoopless.looplessCompl_looplessCompl {D : Digraph V} (hD : D.IsLoopless) :
    looplessCompl (looplessCompl D) = D := by
  ext u v
  simp only [looplessCompl_adj, not_and, Classical.not_not]
  exact ⟨fun ⟨hne, h⟩ ↦ h hne, fun huv ↦ ⟨hD.ne_of_adj huv, fun _ ↦ huv⟩⟩

/-- In a finite loopless digraph `D`, `deg⁺_D(u) + deg⁺_{D^c}(u) = n - 1` for every vertex `u`. -/
theorem Digraph.IsLoopless.outDegree_add_outDegree_looplessCompl [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (u : V) :
    D.outDegree u + (looplessCompl D).outDegree u = Fintype.card V - 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  have hdisj : Disjoint (Finset.univ.filter fun w ↦ D.Adj u w)
      (Finset.univ.filter fun w ↦ (looplessCompl D).Adj u w) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, looplessCompl_adj] at hw1 hw2
    exact hw2.2 hw1
  have hunion : (Finset.univ.filter fun w ↦ D.Adj u w) ∪
      (Finset.univ.filter fun w ↦ (looplessCompl D).Adj u w) =
      Finset.univ.filter fun w ↦ w ≠ u := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, looplessCompl_adj]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact (hD.ne_of_adj h).symm
      · exact hne.symm
    · intro hwu
      by_cases hadj : D.Adj u w
      · exact Or.inl hadj
      · exact Or.inr ⟨hwu.symm, hadj⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.filter_ne', Finset.card_erase_of_mem
    (Finset.mem_univ u), Finset.card_univ]

/-- **Theorem 2 (`\label{teo2}`)**: Nordhaus–Gaddum upper bound
`dib(D) + dib(D^c) ≤ n + 1` for every finite loopless digraph `D` of order `n`. -/
theorem dib_add_dib_looplessCompl_le [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    dib D + dib (looplessCompl D) ≤ Fintype.card V + 1 := by
  classical
  by_cases hV : IsEmpty V
  · simp
  · rw [not_isEmpty_iff] at hV
    have hne1 : {k : ℕ | BColorable D k}.Nonempty := exists_bColorable hD
    have hne2 : {k : ℕ | BColorable (looplessCompl D) k}.Nonempty :=
      exists_bColorable (isLoopless_looplessCompl D)
    obtain ⟨c₁, _, hb₁⟩ := Nat.sSup_mem hne1 (bddAbove_bColorable D)
    obtain ⟨c₂, _, hb₂⟩ := Nat.sSup_mem hne2 (bddAbove_bColorable (looplessCompl D))
    set k₁ := dib D
    set k₂ := dib (looplessCompl D)
    have hk₁_pos : 1 ≤ k₁ := (c₁ (Classical.arbitrary V)).pos
    have hk₂_pos : 1 ≤ k₂ := (c₂ (Classical.arbitrary V)).pos
    by_cases hcase1 : ∃ i : Fin k₁, ∀ u : V, c₁ u = i → IsBPlusVertex (looplessCompl D) c₂ u
    · obtain ⟨i, hi⟩ := hcase1
      obtain ⟨⟨uᵢ, huᵢ, hup₁⟩, -⟩ := hb₁ i
      have hup₂ : IsBPlusVertex (looplessCompl D) c₂ uᵢ := hi uᵢ huᵢ
      have hdeg1 : k₁ - 1 ≤ D.outDegree uᵢ := hup₁.sub_one_le_outDegree
      have hdeg2 : k₂ - 1 ≤ (looplessCompl D).outDegree uᵢ := hup₂.sub_one_le_outDegree
      have hsum := Digraph.IsLoopless.outDegree_add_outDegree_looplessCompl hD uᵢ
      have hposV : 1 ≤ Fintype.card V := Fintype.card_pos
      omega
    · push Not at hcase1
      let bad : Fin k₁ → V := fun i ↦ (hcase1 i).choose
      have hbad_col : ∀ i : Fin k₁, c₁ (bad i) = i := fun i ↦ (hcase1 i).choose_spec.1
      have hbad_not : ∀ i : Fin k₁, ¬ IsBPlusVertex (looplessCompl D) c₂ (bad i) :=
        fun i ↦ (hcase1 i).choose_spec.2
      have hbad_inj : Injective bad := fun i j heq ↦ by
        rw [← hbad_col i, ← hbad_col j, heq]
      let good : Fin k₂ → V := fun j ↦ (hb₂ j).1.choose
      have hgood_col : ∀ j : Fin k₂, c₂ (good j) = j := fun j ↦ (hb₂ j).1.choose_spec.1
      have hgood_bp : ∀ j : Fin k₂, IsBPlusVertex (looplessCompl D) c₂ (good j) :=
        fun j ↦ (hb₂ j).1.choose_spec.2
      have hgood_inj : Injective good := fun i j heq ↦ by
        rw [← hgood_col i, ← hgood_col j, heq]
      have hdisj : Disjoint (Finset.univ.image bad) (Finset.univ.image good) := by
        rw [Finset.disjoint_left]
        rintro v hv1 hv2
        rw [Finset.mem_image] at hv1 hv2
        obtain ⟨i, _, rfl⟩ := hv1
        obtain ⟨j, _, heq⟩ := hv2
        exact hbad_not i (heq ▸ hgood_bp j)
      have hunion_le : (Finset.univ.image bad ∪ Finset.univ.image good).card ≤ Fintype.card V :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hbad_inj,
        Finset.card_image_of_injective _ hgood_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin] at hunion_le
      omega

end NordhausGaddumTeo2

/-! ### 4. Independence Number Bound: Corollary 3 (`\label{cor3}`) -/

section IndependenceBoundCor3

variable {V : Type*}

/-- A subset `I ⊆ V` is independent in `D` if no arc of `D` joins two vertices of `I`. -/
def IsIndepSet (D : Digraph V) (I : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ D.Adj u v

/-- Definitional unfolding of `IsIndepSet`. -/
lemma isIndepSet_def (D : Digraph V) (I : Set V) :
    IsIndepSet D I = ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ D.Adj u v := rfl

/-- In a loopless digraph `D`, `I` is independent in `D` iff `I` is a clique in `looplessCompl D`.
-/
theorem Digraph.IsLoopless.isIndepSet_iff_isClique_looplessCompl {D : Digraph V} (hD : D.IsLoopless)
    (I : Set V) : IsIndepSet D I ↔ (looplessCompl D).IsClique I := by
  refine ⟨fun hI u hu v hv hne ↦ ?_, fun hC u hu v hv hadj ↦ ?_⟩
  · exact ⟨(looplessCompl_adj D u v).mpr ⟨hne, hI hu hv⟩,
      (looplessCompl_adj D v u).mpr ⟨hne.symm, hI hv hu⟩⟩
  · exact ((looplessCompl_adj D u v).mp (hC hu hv (hD.ne_of_adj hadj)).1).2 hadj

/-- The independence number `β(D)` of a digraph `D`: the maximum cardinality of a finite
independent vertex subset. -/
noncomputable def indepNum (D : Digraph V) : ℕ :=
  sSup {n : ℕ | ∃ s : Finset V, IsIndepSet D (s : Set V) ∧ s.card = n}

/-- Definitional unfolding of `indepNum`. -/
lemma indepNum_def (D : Digraph V) :
    indepNum D = sSup {n : ℕ | ∃ s : Finset V, IsIndepSet D (s : Set V) ∧ s.card = n} := rfl

/-- For every loopless digraph `D`, `β(D) = ω(D^c)`. -/
theorem Digraph.IsLoopless.indepNum_eq_cliqueNum_looplessCompl {D : Digraph V} (hD : D.IsLoopless) :
    indepNum D = (looplessCompl D).cliqueNum := by
  rw [indepNum_def, Digraph.cliqueNum_eq_sSup]
  congr 1; ext n
  refine exists_congr fun s ↦ and_congr_left' ?_
  exact Digraph.IsLoopless.isIndepSet_iff_isClique_looplessCompl hD (s : Set V)

/-- **Corollary 3 (`\label{cor3}`)**: `dib(D) + β(D) ≤ n + 1` for every finite loopless digraph
`D` of order `n`. -/
theorem dib_add_indepNum_le [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    dib D + indepNum D ≤ Fintype.card V + 1 := by
  have h1 : indepNum D ≤ dib (looplessCompl D) := by
    rw [Digraph.IsLoopless.indepNum_eq_cliqueNum_looplessCompl hD]
    exact (cliqueNum_le_chromaticNumber (isLoopless_looplessCompl D)).trans
      (chromaticNumber_le_dib (isLoopless_looplessCompl D))
  exact (Nat.add_le_add_left h1 _).trans (dib_add_dib_looplessCompl_le hD)

/-- **Corollary 3 (`\label{cor3}`)**: `dib(D) ≤ n - β(D) + 1` for every finite loopless digraph
`D` of order `n`. -/
theorem dib_le_sub_indepNum_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    dib D ≤ Fintype.card V - indepNum D + 1 := by
  have hsum := dib_add_indepNum_le hD
  have hle : indepNum D ≤ Fintype.card V := by
    rw [Digraph.IsLoopless.indepNum_eq_cliqueNum_looplessCompl hD, ← Nat.card_eq_fintype_card]
    exact (looplessCompl D).cliqueNum_le_natCard
  omega

end IndependenceBoundCor3

/-! ### 5. Diachromatic Clique Bound: Theorem 4 (`\label{teo4}`) -/

section DiachromaticCliqueBoundTeo4

variable {V : Type*}

/-- Every complete acyclic `l`-coloring on a nonempty finite vertex type satisfies
`2 * l ≤ Fintype.card V + D.cliqueNum`. -/
theorem CompleteAcyclicColorable.two_mul_le_add_cliqueNum [Fintype V] [Nonempty V]
    {D : Digraph V} {l : ℕ} (hl : CompleteAcyclicColorable D l) :
    2 * l ≤ Fintype.card V + D.cliqueNum := by
  classical
  obtain ⟨c, _, hcomp⟩ := hl
  have hl_pos : 1 ≤ l := (c (Classical.arbitrary V)).pos
  let fiber : Fin l → Finset V := fun i ↦ Finset.univ.filter fun v ↦ c v = i
  let singletons : Finset (Fin l) := Finset.univ.filter fun i ↦ (fiber i).card = 1
  have hclq : D.IsClique {v : V | ∃ i ∈ singletons, v ∈ fiber i} := by
    rintro u ⟨i, hi, hu⟩ v ⟨j, hj, hv⟩ huv
    simp only [singletons, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hu hv
    have hij : i ≠ j := by
      rintro rfl
      have h1 : ∀ a ∈ fiber i, ∀ b ∈ fiber i, a = b :=
        Finset.card_le_one.mp (by dsimp only [fiber]; omega)
      exact huv (h1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
        v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))
    obtain ⟨u', v', hu', hv', huv_adj⟩ := hcomp hij
    obtain ⟨w', u'', hw', hu'', hvu_adj⟩ := hcomp hij.symm
    have hi1 : ∀ a ∈ fiber i, ∀ b ∈ fiber i, a = b :=
      Finset.card_le_one.mp (by dsimp only [fiber]; omega)
    have hj1 : ∀ a ∈ fiber j, ∀ b ∈ fiber j, a = b :=
      Finset.card_le_one.mp (by dsimp only [fiber]; omega)
    have hequ : u' = u := hi1 u' (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩)
      u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
    have heqv : v' = v := hj1 v' (Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    have heqw : w' = v := hj1 w' (Finset.mem_filter.mpr ⟨Finset.mem_univ w', hw'⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    have hequ'' : u'' = u := hi1 u'' (Finset.mem_filter.mpr ⟨Finset.mem_univ u'', hu''⟩)
      u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
    exact ⟨hequ ▸ heqv ▸ huv_adj, heqw ▸ hequ'' ▸ hvu_adj⟩
  have hsingle_card : singletons.card ≤ D.cliqueNum := by
    let rep : Fin l → V := fun i ↦
      if h : (fiber i).Nonempty then h.choose else Classical.arbitrary V
    have hrep_mem : ∀ i ∈ singletons, rep i ∈ fiber i := by
      intro i hi
      simp only [singletons, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hne : (fiber i).Nonempty := Finset.card_pos.mp (by omega)
      dsimp only [rep]
      rw [dite_eq_left hne]
      exact hne.choose_spec
    have hinj : Set.InjOn rep (singletons : Set (Fin l)) := by
      intro i hi j hj heq
      have hmi := hrep_mem i hi
      have hmj := hrep_mem j hj
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hmi hmj
      rw [← hmi, ← hmj, heq]
    have hsub : (singletons.image rep : Set V) ⊆ {v : V | ∃ i ∈ singletons, v ∈ fiber i} := by
      rintro v hv
      rw [Finset.coe_image, Set.mem_image] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      exact ⟨i, hi, hrep_mem i hi⟩
    calc
      singletons.card = (singletons.image rep).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter fun v : V ↦ ∃ i ∈ singletons, v ∈ fiber i).card :=
        Finset.card_le_card (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsub hv⟩)
      _ ≤ D.cliqueNum := by
        refine Digraph.IsClique.card_le_cliqueNum ?_
        intro u hu v hv huv
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        exact hclq hu hv huv
  have hnonempty_fiber : ∀ i : Fin l, 1 ≤ (fiber i).card := by
    intro i
    rcases Nat.eq_or_lt_of_le hl_pos with rfl | hl2
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ v₀, Subsingleton.elim _ _⟩⟩
    · obtain ⟨v₀, hv₀⟩ := (hcomp.surjective hl2) i
      exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
  have hpart : Fintype.card V = ∑ i : Fin l, (fiber i).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext v; simp [fiber]
    · intro i _ j _ hij
      change Disjoint (fiber i) (fiber j)
      rw [Finset.disjoint_left]
      intro v hvi hvj
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
      exact hij (hvi.symm.trans hvj)
  have hsum_ge : 2 * l - singletons.card ≤ ∑ i : Fin l, (fiber i).card := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin l)))
      (p := fun i ↦ (fiber i).card = 1) (f := fun i ↦ (fiber i).card)
    have hs1 : ∑ i ∈ Finset.univ.filter (fun i ↦ (fiber i).card = 1), (fiber i).card =
        singletons.card := by
      rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2)]
      simp [singletons]
    have hs2 : 2 * (l - singletons.card) ≤
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (fiber i).card = 1), (fiber i).card := by
      have hcard_compl : (Finset.univ.filter (fun i : Fin l ↦ ¬ (fiber i).card = 1)).card =
          l - singletons.card := by
        have htot := Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ : Finset (Fin l))) (p := fun i ↦ (fiber i).card = 1) (f := fun _ ↦ 1)
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
          Fintype.card_fin] at htot
        change singletons.card + _ = l at htot
        omega
      calc
        2 * (l - singletons.card) =
            ∑ _ ∈ Finset.univ.filter (fun i : Fin l ↦ ¬ (fiber i).card = 1), 2 := by
          rw [Finset.sum_const, smul_eq_mul, hcard_compl, mul_comm]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ ¬ (fiber i).card = 1), (fiber i).card := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hne1 := (Finset.mem_filter.mp hi).2
          have hge1 := hnonempty_fiber i
          omega
    omega
  omega

/-- **Theorem 4 (`\label{teo4}`)**: `2 * dac(D) ≤ n + ω(D)` for every nonempty finite digraph
`D` of order `n`. -/
theorem two_mul_dac_le_add_cliqueNum [Fintype V] [Nonempty V] (D : Digraph V) :
    2 * dac D ≤ Fintype.card V + D.cliqueNum := by
  by_cases hne : {k : ℕ | CompleteAcyclicColorable D k}.Nonempty
  · obtain ⟨c, hc⟩ := Nat.sSup_mem hne (bddAbove_completeAcyclicColorable D)
    exact CompleteAcyclicColorable.two_mul_le_add_cliqueNum ⟨c, hc⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [dac_def, hne]

/-- **Theorem 4 (`\label{teo4}`)**: `(dac(D) : ℝ) ≤ (n + ω(D)) / 2` for every nonempty finite
digraph `D` of order `n`. -/
theorem dac_le_add_cliqueNum_div_two [Fintype V] [Nonempty V] (D : Digraph V) :
    (dac D : ℝ) ≤ ((Fintype.card V : ℝ) + (D.cliqueNum : ℝ)) / 2 := by
  have h := two_mul_dac_le_add_cliqueNum D
  have hreal : (2 : ℝ) * (dac D : ℝ) ≤ (Fintype.card V : ℝ) + (D.cliqueNum : ℝ) := by
    exact_mod_cast h
  linarith

end DiachromaticCliqueBoundTeo4

/-! ### 6. Acyclic Number Sandwich and Corollary 6 (`\label{teo5}`, `\label{cor6}`) -/

section AcyclicNumberTeo5Cor6

variable {V : Type*}

/-- Every independent set of a digraph induces an acyclic subdigraph, so `β(D) ≤ A(D)`. -/
theorem indepNum_le_mais [Finite V] (D : Digraph V) :
    indepNum D ≤ D.mais := by
  rw [indepNum_def, Digraph.mais_def]
  by_cases hne : {n : ℕ | ∃ s : Finset V, IsIndepSet D (s : Set V) ∧ s.card = n}.Nonempty
  · refine csSup_le hne ?_
    rintro n ⟨s, hs, rfl⟩
    have hbot : D.induce (s : Set V) = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [Digraph.induce_adj, Digraph.bot_adj, iff_false]
      exact hs hu hv
    have hacyc : (D.induce (s : Set V)).IsAcyclic := hbot ▸ Digraph.isAcyclic_bot
    exact hacyc.card_le_mais
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- **Theorem 5 (`\label{teo5}`), lower bound**: `n ≤ dc(D) * A(D)` for every finite loopless
digraph `D` of order `n`. -/
theorem natCard_le_chromaticNumber_mul_mais [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    Fintype.card V ≤ D.chromaticNumber * D.mais := by
  classical
  obtain ⟨c, hc⟩ := (D.chromaticNumber_le_iff_acyclicColorable hD).mp le_rfl
  let fiber : Fin D.chromaticNumber → Finset V := fun i ↦ Finset.univ.filter fun v ↦ c v = i
  have hpart : Fintype.card V = ∑ i : Fin D.chromaticNumber, (fiber i).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext v; simp [fiber]
    · intro i _ j _ hij
      change Disjoint (fiber i) (fiber j)
      rw [Finset.disjoint_left]
      intro v hvi hvj
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
      exact hij (hvi.symm.trans hvj)
  have hfiber_le : ∀ i : Fin D.chromaticNumber, (fiber i).card ≤ D.mais := by
    intro i
    have hsub : ((fiber i : Finset V) : Set V) ⊆ c ⁻¹' {i} := by
      intro v hv
      simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_preimage, Set.mem_singleton_iff] at hv ⊢
      exact hv
    have hacyc : (D.induce ((fiber i : Finset V) : Set V)).IsAcyclic := by
      let φ : (D.induce ((fiber i : Finset V) : Set V)).Hom (D.induce (c ⁻¹' {i})) :=
        ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun {x y} h ↦
          (@Digraph.induce_adj V D (c ⁻¹' {i}) ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩).mpr
            ((@Digraph.induce_adj V D ((fiber i : Finset V) : Set V) x y).mp h)⟩
      exact φ.isAcyclic_of_codomain (hc i)
    exact hacyc.card_le_mais
  calc
    Fintype.card V = ∑ i : Fin D.chromaticNumber, (fiber i).card := hpart
    _ ≤ ∑ _ : Fin D.chromaticNumber, D.mais := Finset.sum_le_sum fun i _ ↦ hfiber_le i
    _ = D.chromaticNumber * D.mais := by simp

/-- **Theorem 5 (`\label{teo5}`), real division form**: `n / A(D) ≤ dc(D)` for every finite
loopless digraph `D` of order `n`. -/
theorem div_mais_le_chromaticNumber [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    (Fintype.card V : ℝ) / (D.mais : ℝ) ≤ (D.chromaticNumber : ℝ) := by
  by_cases hV : IsEmpty V
  · simp
  · rw [not_isEmpty_iff] at hV
    have hpos : (0 : ℝ) < (D.mais : ℝ) := Nat.cast_pos.mpr hD.mais_pos
    rw [div_le_iff₀ hpos]
    exact_mod_cast natCard_le_chromaticNumber_mul_mais hD

/-- **Theorem 5 (`\label{teo5}`), upper bound**: `dc(D) ≤ n - A(D) + 1` for every finite loopless
digraph `D` of order `n`. -/
theorem chromaticNumber_le_sub_mais_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber ≤ Fintype.card V - D.mais + 1 := by
  classical
  obtain ⟨S, hS, hScard⟩ := D.exists_finset_isAcyclic_induce_card_eq_mais
  have hSle : D.mais ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]; exact D.mais_le_natCard
  let R := Finset.univ \ S
  have hRcard : Fintype.card R = Fintype.card V - D.mais := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, hScard]
  let e : R ≃ Fin (Fintype.card V - D.mais) := Fintype.equivFinOfCardEq hRcard
  let k := Fintype.card V - D.mais + 1
  let c : V → Fin k := fun v ↦
    if hv : v ∈ S then ⟨0, Nat.zero_lt_succ _⟩
    else ⟨(e ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1 + 1, by omega⟩
  have hacyc : D.IsAcyclicColoring c := by
    intro i x hxx
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hsub : c ⁻¹' {i} ⊆ (S : Set V) := by
        intro v hv
        simp only [Set.mem_preimage, Set.mem_singleton_iff, c] at hv
        by_cases hvS : v ∈ S
        · exact hvS
        · simp only [hvS, dite_false, Fin.ext_iff] at hv
          omega
      exact hS ⟨x.1, hsub x.2⟩ (hxx.lift (fun z : ↥(c ⁻¹' {i}) ↦ (⟨z.1, hsub z.2⟩ : ↥(S : Set V)))
        (fun {z w} h ↦ (@Digraph.induce_adj V D (S : Set V) ⟨z.1, hsub z.2⟩ ⟨w.1, hsub w.2⟩).mpr
          ((@Digraph.induce_adj V D (c ⁻¹' {i}) z w).mp h)))
    · obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hxx
      have hadj : D.Adj x.1 y.1 :=
        (@Digraph.induce_adj V D (c ⁻¹' {i}) x y).mp hxy
      have hx_col : c x.1 = i := x.2
      have hy_col : c y.1 = i := y.2
      have hx_notS : x.1 ∉ S := by
        intro hxS; simp [c, hxS, Fin.ext_iff] at hx_col; omega
      have hy_notS : y.1 ∉ S := by
        intro hyS; simp [c, hyS, Fin.ext_iff] at hy_col; omega
      dsimp only [c] at hx_col hy_col
      rw [dite_eq_right hx_notS] at hx_col
      rw [dite_eq_right hy_notS] at hy_col
      have hx1 : (e ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, hx_notS⟩⟩).1 + 1 = i.1 :=
        congrArg Fin.val hx_col
      have hy1 : (e ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, hy_notS⟩⟩).1 + 1 = i.1 :=
        congrArg Fin.val hy_col
      have heqR : (⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, hx_notS⟩⟩ : R) =
          ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, hy_notS⟩⟩ :=
        e.injective (Fin.ext (by omega))
      exact hD.ne_of_adj hadj (congrArg (Subtype.val : R → V) heqR)
  exact (D.chromaticNumber_le_iff_acyclicColorable hD).mpr ⟨c, hacyc⟩

/-- **Corollary 6 (`\label{cor6}`)**: `2 * dac(D) ≤ 2 * n - A(D) + 1` for every nonempty finite
loopless digraph `D` of order `n`. -/
theorem two_mul_dac_le_two_mul_sub_mais_add_one [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) : 2 * dac D ≤ 2 * Fintype.card V - D.mais + 1 := by
  have h1 := two_mul_dac_le_add_cliqueNum D
  have h2 := cliqueNum_le_chromaticNumber hD
  have h3 := chromaticNumber_le_sub_mais_add_one hD
  have h4 : D.mais ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]; exact D.mais_le_natCard
  calc
    2 * dac D ≤ Fintype.card V + D.cliqueNum := h1
    _ ≤ Fintype.card V + D.chromaticNumber := Nat.add_le_add_left h2 _
    _ ≤ Fintype.card V + (Fintype.card V - D.mais + 1) := Nat.add_le_add_left h3 _
    _ = 2 * Fintype.card V - D.mais + 1 := by omega

/-- **Corollary 6 (`\label{cor6}`)**: `(dac(D) : ℝ) ≤ ⌈n - A(D) / 2⌉` for every nonempty finite
loopless digraph `D` of order `n`. -/
theorem dac_le_ceil_sub_mais_div_two [Fintype V] [Nonempty V] {D : Digraph V} (hD : D.IsLoopless) :
    (dac D : ℝ) ≤ (Int.ceil ((Fintype.card V : ℝ) - (D.mais : ℝ) / 2) : ℝ) := by
  have h := two_mul_dac_le_two_mul_sub_mais_add_one hD
  have h4 : D.mais ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]; exact D.mais_le_natCard
  have hnat : 2 * dac D + D.mais ≤ 2 * Fintype.card V + 1 := by omega
  have hreal : (2 : ℝ) * (dac D : ℝ) + (D.mais : ℝ) ≤ 2 * (Fintype.card V : ℝ) + 1 := by
    exact_mod_cast hnat
  have hceil : (dac D : ℤ) ≤ Int.ceil ((Fintype.card V : ℝ) - (D.mais : ℝ) / 2) := by
    rw [Int.le_ceil_iff]
    have hcast : ((dac D : ℤ) : ℝ) = (dac D : ℝ) := by norm_cast
    linarith
  exact_mod_cast hceil

end AcyclicNumberTeo5Cor6

end Papers.arxiv_2411_14248
