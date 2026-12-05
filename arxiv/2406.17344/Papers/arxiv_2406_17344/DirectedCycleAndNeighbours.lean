module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17344.GraphComponents

import Mathlib.Tactic.FinCases

/-!
# Shortest Directed Paths, Unreversed Cycle Exclusion, and Neighbour Trichotomy

This module formalizes the combinatorial properties of directed random walks `realTransMat b U`
induced by weighted graphs over ordered fields:

1. **Shortest directed path symmetry**:
   the shortest directed path length `directedDist`, attainment of `directedDist` whenever
   `Reaches π x y` (`exists_isDirectedPath_directedDist`), and equality of shortest directed path
   lengths in both directions for communicating vertices in `U` (`directedDist_realTransMat_symm`).
2. **Exclusion of unreversed directed cycles and the directed `4`-cycle**:
   every directed cycle in `realTransMat b U` can be reversed step-by-step
   (`not_exists_unreversed_directed_cycle_realTransMat`), excluding any embedded unreversed
   directed `4`-cycle (`not_exists_realTransMat_embedded_four_cycle`) and in particular the
   canonical directed `4`-cycle transition matrix `directedFourCycleMat` on `Fin 4`
   (`not_exists_realTransMat_directed_four_cycle`).
3. **Exclusive neighbour and reachability trichotomies**:
   for distinct vertices `x ≠ y` in an ordered-field graph `b`, both one-step transitions
   `AdjStep (realTransMat b U) x y` (`adjStep_realTransMat_trichotomy`) and multi-step reachability
   `Reaches (realTransMat b U) x y` (`reaches_realTransMat_trichotomy`) split into three mutually
   exclusive cases: return transition inside `U`, absorption at `y ∉ U`, or strict vertex-weight
   growth `vertexWeight b x ≪ vertexWeight b y` across distinct strongly connected components with
   respect to `U`.

## Main declarations

- `directedDist`, `directedDist_def`, `directedDist_self`, `directedDist_le_of_isDirectedPath`,
  `exists_isDirectedPath_directedDist`, `directedDist_eq_zero_iff_of_reaches`,
  `directedDist_realTransMat_symm`
- `not_exists_unreversed_directed_cycle_realTransMat`, `directedFourCycleMat`,
  `isTransitionMatrix_directedFourCycleMat`, `not_exists_realTransMat_embedded_four_cycle`,
  `not_exists_realTransMat_directed_four_cycle`
- `adjStep_realTransMat_trichotomy`, `reaches_realTransMat_trichotomy`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 3.3, lines 710–784):
  - `\label{thm::directedpath}` (Theorem 3.16, lines 719–723): `directedDist`,
    `exists_isDirectedPath_directedDist`, `directedDist_realTransMat_symm`.
  - `\label{fig::C4}` (Example 3.17 and Figure 1, lines 729–758):
    `not_exists_unreversed_directed_cycle_realTransMat`, `directedFourCycleMat`,
    `not_exists_realTransMat_embedded_four_cycle`, `not_exists_realTransMat_directed_four_cycle`.
  - `\label{Cor:neighbours}` (Lemma 3.18, lines 762–784): `adjStep_realTransMat_trichotomy`,
    `reaches_realTransMat_trichotomy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17344

/-! ### Shortest directed path length and symmetry -/

section DirectedDistance

variable {V K : Type*}

/-- Shortest directed path length from `x` to `y` with respect to `π`, defined as the infimum of
lengths `n` of directed paths `γ : Fin (n + 1) → V` from `x` to `y` (defaulting to `0` when no
directed path from `x` to `y` exists). -/
noncomputable def directedDist (π : V → V → ℝ) (x y : V) : ℕ :=
  sInf {n : ℕ | ∃ γ : Fin (n + 1) → V, γ 0 = x ∧ γ (Fin.last n) = y ∧ IsDirectedPath π γ}

theorem directedDist_def (π : V → V → ℝ) (x y : V) :
    directedDist π x y =
      sInf {n : ℕ | ∃ γ : Fin (n + 1) → V,
        γ 0 = x ∧ γ (Fin.last n) = y ∧ IsDirectedPath π γ} := by
  rfl

/-- Every directed path `γ : Fin (n + 1) → V` from `x` to `y` bounds `directedDist π x y` above by
`n`. -/
theorem directedDist_le_of_isDirectedPath {π : V → V → ℝ} {x y : V} {n : ℕ}
    {γ : Fin (n + 1) → V} (h0 : γ 0 = x) (hlast : γ (Fin.last n) = y)
    (hdir : IsDirectedPath π γ) :
    directedDist π x y ≤ n := by
  rw [directedDist_def]
  exact Nat.sInf_le ⟨γ, h0, hlast, hdir⟩

@[simp]
theorem directedDist_self (π : V → V → ℝ) (x : V) : directedDist π x x = 0 :=
  Nat.eq_zero_of_le_zero
    (directedDist_le_of_isDirectedPath rfl rfl (isDirectedPath_zero π (fun _ ↦ x)))

/-- Whenever `Reaches π x y`, there exists a directed path from `x` to `y` attaining the minimum
length `directedDist π x y`. -/
theorem exists_isDirectedPath_directedDist {π : V → V → ℝ} {x y : V} (h : Reaches π x y) :
    ∃ γ : Fin (directedDist π x y + 1) → V,
      γ 0 = x ∧ γ (Fin.last (directedDist π x y)) = y ∧ IsDirectedPath π γ := by
  obtain ⟨n, γ, h0, hlast, hdir⟩ := reaches_iff_exists_directedPath.mp h
  let S : Set ℕ :=
    {m : ℕ | ∃ δ : Fin (m + 1) → V, δ 0 = x ∧ δ (Fin.last m) = y ∧ IsDirectedPath π δ}
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨n, γ, h0, hlast, hdir⟩
  rwa [← directedDist_def] at hmem

/-- Under `Reaches π x y`, the shortest directed path length `directedDist π x y` vanishes if and
only if `x = y`. -/
theorem directedDist_eq_zero_iff_of_reaches {π : V → V → ℝ} {x y : V} (h : Reaches π x y) :
    directedDist π x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact directedDist_self π x⟩
  obtain ⟨γ, hx, hy, -⟩ := exists_isDirectedPath_directedDist h
  have hlast : Fin.last (directedDist π x y) = 0 := by ext; simp [h0]
  exact hx.symm.trans (hlast ▸ hy)

section Symmetry

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- For communicating vertices `x, y ∈ U` of a locally finite weighted graph `b`, the shortest
directed paths from `x` to `y` and from `y` to `x` with respect to `realTransMat b U` have equal
length. -/
theorem directedDist_realTransMat_symm {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) (hcomm : Communicates (realTransMat b U) x y) :
    directedDist (realTransMat b U) x y = directedDist (realTransMat b U) y x := by
  have hle : ∀ {u v : V}, u ∈ U → Communicates (realTransMat b U) u v →
      directedDist (realTransMat b U) v u ≤ directedDist (realTransMat b U) u v := by
    intro u v hu huv
    obtain ⟨γ, h0, hlast, hdir⟩ := exists_isDirectedPath_directedDist (communicates_iff.mp huv).1
    have hrev := (isDirectedPath_reverse_of_communicates hb hlf (.inl hu) huv h0 hlast hdir).1
    refine directedDist_le_of_isDirectedPath (γ := fun i ↦ γ i.rev) ?_ ?_ hrev
    · simp [Fin.rev_zero, hlast]
    · simp [Fin.rev_last, h0]
  exact le_antisymm (hle hy hcomm.symm) (hle hx hcomm)

end Symmetry

end DirectedDistance

/-! ### Exclusion of unreversed directed cycles and the directed `4`-cycle -/

section DirectedCycles

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem adjStep_symm_of_adjStep_of_reaches {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V}
    (hxy : AdjStep (realTransMat b U) x y) (hyx : Reaches (realTransMat b U) y x) :
    AdjStep (realTransMat b U) y x := by
  by_cases heq : x = y
  · exact heq ▸ hxy
  · have hxU : x ∈ U := by
      rcases (adjStep_realTransMat_iff hb hlf).mp hxy with ⟨_, h⟩ | ⟨hx, _⟩
      · exact (heq h).elim
      · exact hx
    have hcomm : Communicates (realTransMat b U) x y := communicates_iff.mpr ⟨hxy.reaches, hyx⟩
    let γ : Fin 2 → V := ![x, y]
    have hdir : IsDirectedPath (realTransMat b U) γ :=
      isDirectedPath_iff.mpr fun i ↦ by fin_cases i; exact hxy
    have hrev := (isDirectedPath_reverse_of_communicates hb hlf (.inl hxU) hcomm rfl rfl hdir).1
    simpa [γ] using isDirectedPath_iff.mp hrev 0

/-- Every directed cycle in `realTransMat b U` is reversible step-by-step: if `c : Fin n → V`
(`0 < n`) satisfies `AdjStep (realTransMat b U) (c i) (c ((i + 1) mod n))` for every `i : Fin n`,
then `AdjStep (realTransMat b U) (c ((i + 1) mod n)) (c i)` holds for every `i : Fin n`. -/
theorem not_exists_unreversed_directed_cycle_realTransMat {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) (U : Set V)
    {n : ℕ} (hn : 0 < n) (c : Fin n → V)
    (hcyc : ∀ i : Fin n,
      AdjStep (realTransMat b U) (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩)) :
    ∀ i : Fin n,
      AdjStep (realTransMat b U) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩) (c i) := by
  intro i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let γ : Fin (m + 1) → V := fun k ↦ c ⟨(i.1 + 1 + k.1) % (m + 1), Nat.mod_lt _ hn⟩
  have hγ0 : γ 0 = c ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ hn⟩ := by simp [γ]
  have hγlast : γ (Fin.last m) = c i := by
    dsimp [γ, Fin.last]
    congr 1
    ext
    dsimp
    have hmod : (i.1 + 1 + m) % (m + 1) = i.1 % (m + 1) := by
      rw [show i.1 + 1 + m = i.1 + (m + 1) by omega, Nat.add_mod_right]
    rw [hmod, Nat.mod_eq_of_lt i.2]
  have hγdir : IsDirectedPath (realTransMat b U) γ := by
    refine isDirectedPath_iff.mpr fun k ↦ ?_
    let idx : Fin (m + 1) := ⟨(i.1 + 1 + k.1) % (m + 1), Nat.mod_lt _ hn⟩
    have hstep := hcyc idx
    have hnext : (⟨(idx.1 + 1) % (m + 1), Nat.mod_lt _ hn⟩ : Fin (m + 1)) =
        ⟨(i.1 + 1 + (k.1 + 1)) % (m + 1), Nat.mod_lt _ hn⟩ := by
      ext
      dsimp [idx]
      rw [Nat.mod_add_mod, Nat.add_assoc]
    change AdjStep (realTransMat b U) (c idx)
      (c ⟨(i.1 + 1 + (k.1 + 1)) % (m + 1), Nat.mod_lt _ hn⟩)
    rwa [← hnext]
  have hreach : Reaches (realTransMat b U) (c ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ hn⟩) (c i) :=
    reaches_iff_exists_directedPath.mpr ⟨m, γ, hγ0, hγlast, hγdir⟩
  exact adjStep_symm_of_adjStep_of_reaches hb hlf (hcyc i) hreach

/-- No locally finite weighted graph `b` and subset `U` can embed an unreversed directed `4`-cycle
into `realTransMat b U`. -/
theorem not_exists_realTransMat_embedded_four_cycle {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) (U : Set V) (emb : Fin 4 ↪ V)
    (hfwd : ∀ i : Fin 4, AdjStep (realTransMat b U) (emb i) (emb (i + 1))) :
    ¬ ∃ i : Fin 4, ¬ AdjStep (realTransMat b U) (emb (i + 1)) (emb i) := by
  rintro ⟨i, hnot⟩
  have hcyc : ∀ j : Fin 4,
      AdjStep (realTransMat b U) (emb j) (emb ⟨(j.1 + 1) % 4, by omega⟩) := fun j ↦ by
    have hj : (⟨(j.1 + 1) % 4, by omega⟩ : Fin 4) = j + 1 := by
      fin_cases j <;> rfl
    simpa [hj] using hfwd j
  have hrev := not_exists_unreversed_directed_cycle_realTransMat hb hlf U (by omega) emb hcyc i
  have hi : (⟨(i.1 + 1) % 4, by omega⟩ : Fin 4) = i + 1 := by
    fin_cases i <;> rfl
  exact hnot (hi ▸ hrev)

/-- Transition matrix of the deterministic directed `4`-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4`. -/
def directedFourCycleMat (i j : Fin 4) : ℝ :=
  if j = i + 1 then 1 else 0

theorem directedFourCycleMat_def (i j : Fin 4) :
    directedFourCycleMat i j = if j = i + 1 then 1 else 0 := by rfl

@[simp]
theorem directedFourCycleMat_apply (i j : Fin 4) :
    directedFourCycleMat i j = if j = i + 1 then 1 else 0 := by rfl

/-- `directedFourCycleMat` is a valid row-stochastic transition matrix on `Fin 4`. -/
theorem isTransitionMatrix_directedFourCycleMat : IsTransitionMatrix directedFourCycleMat := by
  refine isTransitionMatrix_iff.mpr ⟨fun i j ↦ by simp; split_ifs <;> norm_num, fun i ↦ ?_⟩
  refine ⟨hasSum_fintype (directedFourCycleMat i) |>.summable, ?_⟩
  rw [tsum_fintype, Fin.sum_univ_four]
  fin_cases i <;> simp

/-- The deterministic directed `4`-cycle transition matrix `directedFourCycleMat` on `Fin 4` cannot
arise as `realTransMat b U` for any locally finite weighted graph `b` over any ordered field `K`. -/
theorem not_exists_realTransMat_directed_four_cycle :
    IsTransitionMatrix directedFourCycleMat ∧
      ¬ ∃ (K : Type*) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
        (b : Fin 4 → Fin 4 → K) (U : Set (Fin 4)),
        IsWeightedGraph b ∧ IsLocallyFiniteGraph b ∧
          realTransMat b U = directedFourCycleMat := by
  refine ⟨isTransitionMatrix_directedFourCycleMat, ?_⟩
  rintro ⟨K, _, _, _, b, U, hb, hlf, heq⟩
  have hfwd : ∀ i : Fin 4,
      AdjStep (realTransMat b U) (Function.Embedding.refl (Fin 4) i)
        (Function.Embedding.refl (Fin 4) (i + 1)) := fun i ↦ by
    rw [heq, adjStep_iff]
    simp
  refine not_exists_realTransMat_embedded_four_cycle hb hlf U (Function.Embedding.refl (Fin 4))
    hfwd ⟨0, ?_⟩
  rw [heq, adjStep_iff]
  simp

end DirectedCycles

/-! ### Exclusive neighbour and reachability trichotomies -/

section NeighbourTrichotomy

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem mem_of_reaches_realTransMat_of_ne {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V}
    (hxy : x ≠ y) (hreach : Reaches (realTransMat b U) x y) : x ∈ U := by
  by_contra hxU
  obtain ⟨n, hn⟩ := (reaches_realTransMat_iff_exists_transMatPow_pos hb hlf).mp hreach
  rw [transMatPow_realTransMat_of_notMem_of_ne b hxU hxy n] at hn
  exact lt_irrefl 0 hn

/-- Exclusive three-way trichotomy for multi-step reachability `Reaches (realTransMat b U) x y`
between distinct vertices `x ≠ y` of an ordered-field graph `b`: either `y` reaches `x` with
`y ∈ U`, or `y ∉ U` is an absorbing state, or `y ∈ U` satisfies
`vertexWeight b x ≪ vertexWeight b y` with `x` and `y` in distinct irreducible classes and distinct
strongly connected components with respect to `U`. -/
theorem reaches_realTransMat_trichotomy {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {U : Set V} {x y : V} (hxy : x ≠ y)
    (hreach : Reaches (realTransMat b U) x y) :
    let Q₁ := Reaches (realTransMat b U) y x ∧ y ∈ U
    let P₂ := y ∉ U ∧ IsAbsorbingState (realTransMat b U) y
    let P₃ := y ∈ U ∧ AsympLt (vertexWeight b x) (vertexWeight b y) ∧
      irreducibleClass (realTransMat b U) x ≠ irreducibleClass (realTransMat b U) y ∧
      ∃ C₁ C₂, IsStronglyConnectedComponent b U C₁ ∧
        IsStronglyConnectedComponent b U C₂ ∧ x ∈ C₁ ∧ y ∈ C₂ ∧ C₁ ≠ C₂
    (Q₁ ∧ ¬ P₂ ∧ ¬ P₃) ∨ (¬ Q₁ ∧ P₂ ∧ ¬ P₃) ∨ (¬ Q₁ ∧ ¬ P₂ ∧ P₃) := by
  dsimp only
  let _ : Nontrivial V := ⟨⟨x, y, hxy⟩⟩
  have hb := hg.isWeighted
  have hlf := hg.isLocallyFinite
  have hxU : x ∈ U := mem_of_reaches_realTransMat_of_ne hb hlf hxy hreach
  by_cases hyU : y ∈ U
  · by_cases hyx : Reaches (realTransMat b U) y x
    · refine .inl ⟨⟨hyx, hyU⟩, fun h₂ ↦ h₂.1 hyU, fun h₃ ↦ ?_⟩
      exact not_asympLe_of_asympLt h₃.2.1 (asympLe_vertexWeight_of_reaches_realTransMat hb hlf hyx)
    · refine .inr (.inr ⟨fun h₁ ↦ hyx h₁.1, fun h₂ ↦ h₂.1 hyU, hyU, ?_, ?_, ?_⟩)
      · have hle := asympLe_vertexWeight_of_reaches_realTransMat hb hlf hreach
        have hnot_eq : ¬ AsympEq (vertexWeight b x) (vertexWeight b y) :=
          mt (reaches_realTransMat_symm_iff_asympEq hb hlf hxU hyU hreach).mpr hyx
        exact asympLt_iff_not_asympLe.mpr fun hge ↦ hnot_eq (asympEq_iff.mpr ⟨hle, hge⟩)
      · exact fun heq ↦ hyx (communicates_iff.mp (irreducibleClass_eq_iff.mp heq)).2
      · let C₁ := irreducibleClass (realTransMat b U) x
        let C₂ := irreducibleClass (realTransMat b U) y
        have hC₁_sub : C₁ ⊆ U := fun z hz ↦
          mem_of_reaches_realTransMat hxU (communicates_iff.mp (mem_irreducibleClass_iff.mp hz)).2
        have hC₂_sub : C₂ ⊆ U := fun z hz ↦
          mem_of_reaches_realTransMat hyU (communicates_iff.mp (mem_irreducibleClass_iff.mp hz)).2
        refine ⟨C₁, C₂,
          (isStronglyConnectedComponent_iff_isIrreducibleClass_and_subset hb hlf).mpr
            ⟨isIrreducibleClass_irreducibleClass _ x, hC₁_sub⟩,
          (isStronglyConnectedComponent_iff_isIrreducibleClass_and_subset hb hlf).mpr
            ⟨isIrreducibleClass_irreducibleClass _ y, hC₂_sub⟩,
          mem_irreducibleClass_self x, mem_irreducibleClass_self y,
          fun heq ↦ hyx (communicates_iff.mp (irreducibleClass_eq_iff.mp heq)).2⟩
  · refine .inr (.inl ⟨fun h₁ ↦ hyU h₁.2,
      ⟨hyU, (isAbsorbingState_realTransMat_iff hg U y).mpr hyU⟩, fun h₃ ↦ hyU h₃.1⟩)

/-- Exclusive three-way trichotomy for one-step transitions `AdjStep (realTransMat b U) x y`
between distinct vertices `x ≠ y` of an ordered-field graph `b`: either `y` transitions back to `x`
in one step with `y ∈ U`, or `y ∉ U` is an absorbing state, or `y ∈ U` satisfies
`vertexWeight b x ≪ vertexWeight b y` with `x` and `y` in distinct irreducible classes and distinct
strongly connected components with respect to `U`. -/
theorem adjStep_realTransMat_trichotomy {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {U : Set V} {x y : V} (hxy : x ≠ y)
    (hadj : AdjStep (realTransMat b U) x y) :
    let P₁ := AdjStep (realTransMat b U) y x ∧ y ∈ U
    let P₂ := y ∉ U ∧ IsAbsorbingState (realTransMat b U) y
    let P₃ := y ∈ U ∧ AsympLt (vertexWeight b x) (vertexWeight b y) ∧
      irreducibleClass (realTransMat b U) x ≠ irreducibleClass (realTransMat b U) y ∧
      ∃ C₁ C₂, IsStronglyConnectedComponent b U C₁ ∧
        IsStronglyConnectedComponent b U C₂ ∧ x ∈ C₁ ∧ y ∈ C₂ ∧ C₁ ≠ C₂
    (P₁ ∧ ¬ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ ¬ P₂ ∧ P₃) := by
  dsimp only
  have hb := hg.isWeighted
  have hlf := hg.isLocallyFinite
  have hiff : (AdjStep (realTransMat b U) y x ∧ y ∈ U) ↔
      (Reaches (realTransMat b U) y x ∧ y ∈ U) :=
    and_congr_left fun _ ↦
      ⟨AdjStep.reaches, adjStep_symm_of_adjStep_of_reaches hb hlf hadj⟩
  rcases reaches_realTransMat_trichotomy hg hxy hadj.reaches with
    ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact .inl ⟨hiff.mpr h₁, h₂, h₃⟩
  · exact .inr (.inl ⟨mt hiff.mp h₁, h₂, h₃⟩)
  · exact .inr (.inr ⟨mt hiff.mp h₁, h₂, h₃⟩)

end NeighbourTrichotomy

end Papers.arxiv_2406_17344

end
