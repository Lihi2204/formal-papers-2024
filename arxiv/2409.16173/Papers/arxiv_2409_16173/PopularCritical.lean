module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.Defs
public import Papers.arxiv_2409_16173.PopularBasics
public import Papers.arxiv_2409_16173.HalfIntegrality
public import Papers.arxiv_2409_16173.DoubleCover
public import Papers.arxiv_2409_16173.TanAlgorithm
public import Papers.arxiv_2409_16173.PairingCycle
public import Papers.arxiv_2409_16173.PairingDecomposition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.3 (Part 1): Popular Critical Fractional-Matching (`Crit-fPRI`) and Theorem 4

Formalizes the `Crit-fPRI` construction and Theorem 4 of Gergely Csáji, *Extending Stable and
Popular Matching Algorithms from Bipartite to Arbitrary Instances* (`arXiv:2409.16173`,
`main.tex:595-665`):

- `CritCopy`, `critLevel`, `critCopyInstance`: the fine-tuned multi-level parallel-copy strict
  roommates instance `I'` with signed levels `ℓ_v(c) ∈ [-|C|, |C|]` (`main.tex:595-599`).
- `popCrit_isCritical_of_stable`: **Theorem 4, Claim 1** (`main.tex:608-615`): if a critical
  fractional-matching exists, every stable half-matching `M'` of `I'` projects to a critical
  half-matching `M` saturating every `v ∈ C`.
- `claim_popmax_c1`–`claim_popmax_c7`: **Theorem 4, Claim 3** (`claim:popmax-cases`,
  `main.tex:630-658`), with the sharp repaired item 5 (`critLevel ≤ 0` at `v₀`, matching the
  proof at `main.tex:653`). See `PopularMaxWeight.lean` for the literal counterexample.
- `thm_popcrit_of_stable` & `thm_popcrit`: **Theorem 4** (`thm:popcrit`, `main.tex:601-603`):
  whenever a critical fractional-matching exists, the projection `M` of any stable half-matching
  of `I'` is half-integral, critical, and extra-popular (hence popular) among all critical
  fractional-matchings.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

universe u v

/-! ### Fine-Tuned First Step for `Crit-fPRI` (`main.tex:595-599`) -/

section CritCopy

variable {V : Type u} {E : Type v}

/-- Signed level `(k : ℤ) - |C| ∈ [-|C|, |C|]` corresponding to index `k : Fin (2 * |C| + 1)`. -/
@[expose] def critShift (C : Finset V) (k : Fin (2 * C.card + 1)) : ℤ :=
  (k.val : ℤ) - (C.card : ℤ)

/-- Formula for `critShift` as the integer difference `k - |C|`. -/
theorem critShift_eq (C : Finset V) (k : Fin (2 * C.card + 1)) :
    critShift C k = (k.val : ℤ) - (C.card : ℤ) := by rfl

/-- Validity predicate for a parallel edge copy `(e, k)` in the `Crit-fPRI` instance
(`main.tex:596`): middle copy `0` always exists; negative levels for `orient e` exist iff
`orient e ∈ C`; positive levels for `orient e` (negative for `otherEnd G e (orient e)`) exist iff
`otherEnd G e (orient e) ∈ C`. -/
@[expose] def validCritCopy (G : Multigraph V E) (C : Finset V) (orient : E → V)
    (p : E × Fin (2 * C.card + 1)) : Prop :=
  let lv := critShift C p.2
  lv = 0 ∨ (lv < 0 ∧ orient p.1 ∈ C) ∨ (0 < lv ∧ otherEnd G p.1 (orient p.1) ∈ C)

/-- Characterization of `validCritCopy` in terms of `critShift`. -/
theorem validCritCopy_iff (G : Multigraph V E) (C : Finset V) (orient : E → V)
    (p : E × Fin (2 * C.card + 1)) :
    validCritCopy G C orient p ↔
      critShift C p.2 = 0 ∨
      (critShift C p.2 < 0 ∧ orient p.1 ∈ C) ∨
      (0 < critShift C p.2 ∧ otherEnd G p.1 (orient p.1) ∈ C) := by rfl

/-- Parallel-copy edge type for `Crit-fPRI` (`main.tex:596`). -/
abbrev CritCopy (G : Multigraph V E) (C : Finset V) (orient : E → V) :=
  { p : E × Fin (2 * C.card + 1) // validCritCopy G C orient p }

/-- Projection from `CritCopy` back to the original edge set `E`. -/
@[expose] def critCopyProj {G : Multigraph V E} {C : Finset V} {orient : E → V}
    (c : CritCopy G C orient) : E := c.1.1

/-- Projection formula `critCopyProj c = c.1.1`. -/
theorem critCopyProj_eq {G : Multigraph V E} {C : Finset V} {orient : E → V}
    (c : CritCopy G C orient) : critCopyProj c = c.1.1 := by rfl

/-- Signed level `ℓ_v(c) ∈ [-|C|, |C|]` of a `CritCopy` from vertex `v`'s viewpoint
(`main.tex:598`). -/
noncomputable def critLevel {G : Multigraph V E} {C : Finset V} (orient : E → V)
    (v : V) (c : CritCopy G C orient) : ℤ := by
  classical
  exact if v = orient c.1.1 then critShift C c.1.2 else -critShift C c.1.2

theorem critLevel_of_eq {G : Multigraph V E} {C : Finset V} (orient : E → V)
    {v : V} {c : CritCopy G C orient} (hv : v = orient c.1.1) :
    critLevel orient v c = critShift C c.1.2 := by
  classical simp [critLevel, hv]

theorem critLevel_of_ne {G : Multigraph V E} {C : Finset V} (orient : E → V)
    {v : V} {c : CritCopy G C orient} (hv : v ≠ orient c.1.1) :
    critLevel orient v c = -critShift C c.1.2 := by
  classical simp [critLevel, hv]

theorem critLevel_bounds {G : Multigraph V E} {C : Finset V} {orient : E → V}
    (v : V) (c : CritCopy G C orient) :
    -(C.card : ℤ) ≤ critLevel orient v c ∧ critLevel orient v c ≤ (C.card : ℤ) := by
  classical
  unfold critLevel critShift
  have hk := c.1.2.isLt
  split_ifs <;> omega

/-- Two copies of the same edge with the same signed level at a vertex `v` are equal. -/
theorem critCopy_eq_of_edge_level {G : Multigraph V E} {C : Finset V} {orient : E → V}
    {v : V} {c₁ c₂ : CritCopy G C orient}
    (he : c₁.1.1 = c₂.1.1) (hl : critLevel orient v c₁ = critLevel orient v c₂) :
    c₁ = c₂ := by
  classical
  unfold critLevel critShift at hl
  rw [he] at hl
  have hk : c₁.1.2 = c₂.1.2 := by
    apply Fin.ext
    split_ifs at hl <;> omega
  exact Subtype.ext (Prod.ext he hk)

theorem critLevel_otherEnd {G : Multigraph V E} (hG : G.IsLoopless)
    {C : Finset V} {orient : E → V} (horient : ∀ e, G.Inc e (orient e))
    {u w : V} {c : CritCopy G C orient} (hlink : G.IsLink c.1.1 u w) :
    critLevel orient w c = -critLevel orient u c := by
  classical
  have huw : u ≠ w := hG.ne_of_isLink hlink
  have hmem : orient c.1.1 ∈ G.ends c.1.1 := (Multigraph.inc_iff G).mp (horient c.1.1)
  rw [hlink.ends_eq, Sym2.mem_iff] at hmem
  rcases hmem with h1 | h2
  · have hwn : w ≠ orient c.1.1 := fun h => huw (h1.symm.trans h.symm)
    simp only [critLevel, h1.symm, ↓reduceIte, hwn]
  · have hun : u ≠ orient c.1.1 := fun h => huw (h.trans h2)
    simp only [critLevel, h2.symm, ↓reduceIte, hun, neg_neg]

theorem mem_C_of_critLevel_neg {G : Multigraph V E} (hG : G.IsLoopless)
    {C : Finset V} {orient : E → V} (horient : ∀ e, G.Inc e (orient e))
    {u w : V} {c : CritCopy G C orient} (hlink : G.IsLink c.1.1 u w)
    (hneg : critLevel orient u c < 0) : u ∈ C := by
  classical
  have huw : u ≠ w := hG.ne_of_isLink hlink
  have hmem : orient c.1.1 ∈ G.ends c.1.1 := (Multigraph.inc_iff G).mp (horient c.1.1)
  rw [hlink.ends_eq, Sym2.mem_iff] at hmem
  rcases hmem with h1 | h2
  · simp only [critLevel, h1.symm, ↓reduceIte] at hneg
    rcases c.2 with h0 | ⟨_, hor⟩ | ⟨hpos, _⟩
    · omega
    · exact h1 ▸ hor
    · omega
  · have hun : u ≠ orient c.1.1 := fun h => huw (h.trans h2)
    simp only [critLevel, hun, ↓reduceIte] at hneg
    have hpos : 0 < critShift C c.1.2 := by omega
    rcases c.2 with h0 | ⟨hlt, _⟩ | ⟨_, hoth⟩
    · omega
    · omega
    · have hotheq : otherEnd G c.1.1 (orient c.1.1) = u := by
        have hl := isLink_otherEnd (horient c.1.1)
        rcases Sym2.eq_iff.mp (hl.ends_eq.symm.trans hlink.ends_eq) with ⟨h1', _⟩ | ⟨_, he⟩
        · exact absurd (h1'.symm.trans h2) huw
        · exact he
      exact hotheq ▸ hoth

theorem critLevel_nonneg_of_notMem_C {G : Multigraph V E} (hG : G.IsLoopless)
    {C : Finset V} {orient : E → V} (horient : ∀ e, G.Inc e (orient e))
    {u w : V} {c : CritCopy G C orient} (hlink : G.IsLink c.1.1 u w)
    (hnot : u ∉ C) : 0 ≤ critLevel orient u c := by
  by_contra hlt
  exact hnot (mem_C_of_critLevel_neg hG horient hlink (not_le.mp hlt))

theorem exists_critCopy_zero {G : Multigraph V E} {C : Finset V} {orient : E → V}
    (e : E) (v : V) :
    ∃ c : CritCopy G C orient, c.1.1 = e ∧ critLevel orient v c = 0 := by
  classical
  let k : Fin (2 * C.card + 1) := ⟨C.card, by omega⟩
  have hsh : critShift C k = 0 := by unfold critShift; dsimp only [k]; omega
  refine ⟨⟨(e, k), Or.inl hsh⟩, rfl, ?_⟩
  unfold critLevel; simp only [hsh, neg_zero, ite_self]

theorem exists_critCopy_of_neg {G : Multigraph V E} (hG : G.IsLoopless)
    {C : Finset V} {orient : E → V} (horient : ∀ e, G.Inc e (orient e))
    {e : E} {u w : V} (hlink : G.IsLink e u w)
    (huC : u ∈ C) {r : ℤ} (hr1 : -(C.card : ℤ) ≤ r) (hr2 : r < 0) :
    ∃ c : CritCopy G C orient, c.1.1 = e ∧ critLevel orient u c = r := by
  classical
  have huw : u ≠ w := hG.ne_of_isLink hlink
  have hmem : orient e ∈ G.ends e := (Multigraph.inc_iff G).mp (horient e)
  rw [hlink.ends_eq, Sym2.mem_iff] at hmem
  rcases hmem with h1 | h2
  · let k : Fin (2 * C.card + 1) := ⟨(r + (C.card : ℤ)).toNat, by omega⟩
    have hsh : critShift C k = r := by
      unfold critShift; dsimp only [k]
      have hto : ((r + (C.card : ℤ)).toNat : ℤ) = r + (C.card : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      omega
    have hval : validCritCopy G C orient (e, k) :=
      Or.inr (Or.inl ⟨hsh ▸ hr2, h1.symm ▸ huC⟩)
    refine ⟨⟨(e, k), hval⟩, rfl, ?_⟩
    simp only [critLevel, h1.symm, ↓reduceIte, hsh]
  · have hun : u ≠ orient e := fun h => huw (h.trans h2)
    let k : Fin (2 * C.card + 1) := ⟨((C.card : ℤ) - r).toNat, by omega⟩
    have hsh : critShift C k = -r := by
      unfold critShift; dsimp only [k]
      have hto : (((C.card : ℤ) - r).toNat : ℤ) = (C.card : ℤ) - r :=
        Int.toNat_of_nonneg (by omega)
      omega
    have hoth : otherEnd G e (orient e) = u := by
      have hl := isLink_otherEnd (horient e)
      rcases Sym2.eq_iff.mp (hl.ends_eq.symm.trans hlink.ends_eq) with ⟨h1', _⟩ | ⟨_, he⟩
      · exact absurd (h1'.symm.trans h2) huw
      · exact he
    have hval : validCritCopy G C orient (e, k) :=
      Or.inr (Or.inr ⟨by rw [hsh]; omega, hoth.symm ▸ huC⟩)
    refine ⟨⟨(e, k), hval⟩, rfl, ?_⟩
    simp only [critLevel, hun, ↓reduceIte, hsh, neg_neg]

theorem exists_critCopy_with_level {G : Multigraph V E} (hG : G.IsLoopless)
    {C : Finset V} {orient : E → V} (horient : ∀ e, G.Inc e (orient e))
    {e : E} {u w : V} (hlink : G.IsLink e u w) {r : ℤ}
    (hr_lo : -(C.card : ℤ) ≤ r) (hr_hi : r ≤ (C.card : ℤ))
    (hneg : r < 0 → u ∈ C) (hpos : 0 < r → w ∈ C) :
    ∃ c : CritCopy G C orient,
      c.1.1 = e ∧ critLevel orient u c = r ∧ critLevel orient w c = -r := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · obtain ⟨c, hce, hcu⟩ := exists_critCopy_of_neg hG horient hlink (hneg hlt) hr_lo hlt
    have hcw := critLevel_otherEnd hG horient (hce.symm ▸ hlink)
    rw [hcu] at hcw
    exact ⟨c, hce, hcu, hcw⟩
  · obtain ⟨c, hce, hcu⟩ := exists_critCopy_zero (G := G) (C := C) (orient := orient) e u
    have hcw := critLevel_otherEnd hG horient (hce.symm ▸ hlink)
    rw [hcu] at hcw
    exact ⟨c, hce, hcu, hcw⟩
  · obtain ⟨c, hce, hcw⟩ := exists_critCopy_of_neg hG horient hlink.symm (hpos hgt)
      (r := -r) (by omega) (by omega)
    have hcu := critLevel_otherEnd hG horient (hce.symm ▸ hlink.symm)
    rw [hcw, neg_neg] at hcu
    exact ⟨c, hce, hcu, hcw⟩

private noncomputable def critLt [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) (v : V) (c₁ c₂ : CritCopy I.graph C orient) : Prop :=
  let eIdx : E → ℕ := fun e => (Fintype.equivFin E e).val
  critLevel orient v c₁ < critLevel orient v c₂ ∨
  (critLevel orient v c₁ = critLevel orient v c₂ ∧
    (I.pref v c₁.1.1 < I.pref v c₂.1.1 ∨
      (I.pref v c₁.1.1 = I.pref v c₂.1.1 ∧ eIdx c₁.1.1 < eIdx c₂.1.1)))

private lemma critLt_irrefl [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) (v : V) (c : CritCopy I.graph C orient) :
    ¬ critLt I C orient v c c := by
  intro h
  rcases h with h1 | ⟨_, h2 | ⟨_, h3⟩⟩
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2
  · exact lt_irrefl _ h3

private lemma critLt_trans [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) (v : V) (c₁ c₂ c₃ : CritCopy I.graph C orient)
    (h12 : critLt I C orient v c₁ c₂) (h23 : critLt I C orient v c₂ c₃) :
    critLt I C orient v c₁ c₃ := by
  rcases h12 with hl12 | ⟨hl12, hp12 | ⟨hp12, hi12⟩⟩
  · rcases h23 with hl23 | ⟨hl23, _⟩
    · exact Or.inl (lt_trans hl12 hl23)
    · exact Or.inl (hl23 ▸ hl12)
  · rcases h23 with hl23 | ⟨hl23, hp23 | ⟨hp23, _⟩⟩
    · exact Or.inl (hl12.symm ▸ hl23)
    · exact Or.inr ⟨hl12.trans hl23, Or.inl (lt_trans hp12 hp23)⟩
    · exact Or.inr ⟨hl12.trans hl23, Or.inl (hp23 ▸ hp12)⟩
  · rcases h23 with hl23 | ⟨hl23, hp23 | ⟨hp23, hi23⟩⟩
    · exact Or.inl (hl12.symm ▸ hl23)
    · exact Or.inr ⟨hl12.trans hl23, Or.inl (hp12.symm ▸ hp23)⟩
    · exact Or.inr ⟨hl12.trans hl23, Or.inr ⟨hp12.trans hp23, lt_trans hi12 hi23⟩⟩

private lemma critLt_trich [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) (v : V) (c₁ c₂ : CritCopy I.graph C orient) :
    critLt I C orient v c₁ c₂ ∨ c₁ = c₂ ∨ critLt I C orient v c₂ c₁ := by
  rcases lt_trichotomy (critLevel orient v c₁) (critLevel orient v c₂) with hl | hl | hl
  · exact Or.inl (Or.inl hl)
  · rcases lt_trichotomy (I.pref v c₁.1.1) (I.pref v c₂.1.1) with hp | hp | hp
    · exact Or.inl (Or.inr ⟨hl, Or.inl hp⟩)
    · rcases lt_trichotomy (Fintype.equivFin E c₁.1.1).val (Fintype.equivFin E c₂.1.1).val
        with hi | hi | hi
      · exact Or.inl (Or.inr ⟨hl, Or.inr ⟨hp, hi⟩⟩)
      · right; left
        have he : c₁.1.1 = c₂.1.1 := (Fintype.equivFin E).injective (Fin.ext hi)
        apply Subtype.ext
        rcases c₁ with ⟨⟨e₁, k₁⟩, h₁⟩; rcases c₂ with ⟨⟨e₂, k₂⟩, h₂⟩
        dsimp only at he; subst he
        have hk : k₁ = k₂ := by
          classical
          dsimp only [critLevel, critShift] at hl
          by_cases hv : v = orient e₁
          · simp only [hv, ↓reduceIte] at hl; exact Fin.ext (by omega)
          · simp only [hv, ↓reduceIte] at hl; exact Fin.ext (by omega)
        subst hk; rfl
      · exact Or.inr (Or.inr (Or.inr ⟨hl.symm, Or.inr ⟨hp.symm, hi⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hl.symm, Or.inl hp⟩))
  · exact Or.inr (Or.inr (Or.inl hl))

/-- The multi-level parallel-copy strict roommates instance `I'` for `Crit-fPRI`
(`main.tex:595-599`): each vertex ranks copies strictly by `critLevel` descending, breaking ties
in the same level by its original strict order `I.pref`. -/
noncomputable def critCopyInstance [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) :
    StrictRoommatesInstance V (CritCopy I.graph C orient) := by
  classical
  exact {
    graph := copyMultigraph I.graph critCopyProj
    loopless := copyMultigraph_isLoopless I.loopless critCopyProj
    pref := fun v c => ordRank (critLt I C orient v) c
    pref_nonneg := fun _ c _ => le_of_lt (ordRank_pos _ c)
    prefEmpty := fun _ => 0
    prefEmpty_nonpos := fun _ => le_refl 0
    pref_strict := fun v _ _ _ _ hne =>
      ordRank_ne_of_ne (critLt_irrefl I C orient v) (critLt_trans I C orient v)
        (critLt_trich I C orient v) hne
    prefEmpty_lt_pref := fun _ c _ => ordRank_pos _ c
  }

theorem critCopyInstance_graph_eq [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) :
    (critCopyInstance I C orient).graph = copyMultigraph I.graph critCopyProj := by rfl

theorem critCopyInstance_isLink [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) {c : CritCopy I.graph C orient} {u w : V} :
    (critCopyInstance I C orient).graph.IsLink c u w ↔ I.graph.IsLink c.1.1 u w := by
  rw [critCopyInstance_graph_eq, copyMultigraph_isLink]; rfl

theorem critCopyInstance_inc [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) {c : CritCopy I.graph C orient} {v : V} :
    (critCopyInstance I C orient).graph.Inc c v ↔ I.graph.Inc c.1.1 v := by
  rw [critCopyInstance_graph_eq, copyMultigraph_inc]; rfl

private lemma critCopyInstance_pref_lt_iff [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) (v : V) (c₁ c₂ : CritCopy I.graph C orient) :
    (critCopyInstance I C orient).pref v c₁ < (critCopyInstance I C orient).pref v c₂ ↔
      critLt I C orient v c₁ c₂ := by
  classical
  dsimp only [critCopyInstance]
  exact ordRank_lt_iff (critLt_irrefl I C orient v) (critLt_trans I C orient v)
    (critLt_trich I C orient v) c₁ c₂

theorem critCopyInstance_pref_lt_of_level_lt [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) {v : V} {c₁ c₂ : CritCopy I.graph C orient}
    (hl : critLevel orient v c₁ < critLevel orient v c₂) :
    (critCopyInstance I C orient).pref v c₁ < (critCopyInstance I C orient).pref v c₂ := by
  rw [critCopyInstance_pref_lt_iff]; exact Or.inl hl

theorem critCopyInstance_level_le_of_pref_le [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) {v : V} {c₁ c₂ : CritCopy I.graph C orient}
    (hle : (critCopyInstance I C orient).pref v c₂ ≤ (critCopyInstance I C orient).pref v c₁) :
    critLevel orient v c₂ ≤ critLevel orient v c₁ := by
  by_contra hlt
  linarith [critCopyInstance_pref_lt_of_level_lt I C orient (not_le.mp hlt)]

theorem critCopyInstance_pref_le_of_same_level [Fintype E] (I : StrictRoommatesInstance V E)
    (C : Finset V) (orient : E → V) {v : V} {c₁ c₂ : CritCopy I.graph C orient}
    (hl : critLevel orient v c₁ = critLevel orient v c₂)
    (hle : (critCopyInstance I C orient).pref v c₂ ≤ (critCopyInstance I C orient).pref v c₁) :
    I.pref v c₂.1.1 ≤ I.pref v c₁.1.1 := by
  by_contra hlt
  have hstrict : (critCopyInstance I C orient).pref v c₁ <
      (critCopyInstance I C orient).pref v c₂ := by
    rw [critCopyInstance_pref_lt_iff]
    exact Or.inr ⟨hl, Or.inl (not_le.mp hlt)⟩
  linarith

end CritCopy

/-! ### Theorem 4, Claim 1: Criticality of the Output Matching (`main.tex:608-615`) -/

section Claim1Criticality

variable {V : Type u} {E : Type v}

private lemma exists_pos_critCopy
    {G : Multigraph V E} {C : Finset V} {orient : E → V}
    [Fintype (CritCopy G C orient)]
    {M' : CritCopy G C orient → ℝ} (hnn : ∀ c, 0 ≤ M' c)
    {e : E} (hpos : 0 < metaProjection critCopyProj M' e) :
    ∃ c : CritCopy G C orient, c.1.1 = e ∧ 0 < M' c := by
  classical
  rw [metaProjection_eq] at hpos
  obtain ⟨c, hmem, hcpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun x _ => hnn x)).mp hpos
  exact ⟨c, (Finset.mem_filter.mp hmem).2, hcpos⟩

private lemma critCopy_lt_one_of_ne_pos
    {G : Multigraph V E} {C : Finset V} {orient : E → V}
    [Fintype (CritCopy G C orient)]
    {M' : CritCopy G C orient → ℝ}
    (hM' : IsFractionalMatching (copyMultigraph G critCopyProj) M')
    {e f : E} {v : V} (he : G.Inc e v) (hf : G.Inc f v) (hne : e ≠ f)
    (hMe : 0 < metaProjection critCopyProj M' e)
    {c : CritCopy G C orient} (hcf : c.1.1 = f) : M' c < 1 := by
  classical
  obtain ⟨ce, hce_e, hce_pos⟩ := exists_pos_critCopy hM'.nonneg hMe
  have hne_c : ce ≠ c := fun h => hne (by rw [← hce_e, h, hcf])
  have hload := hM'.vertexLoad_le_one v
  rw [vertexLoad_eq] at hload
  have hsub : ({ce, c} : Finset (CritCopy G C orient)) ⊆
      incEdges (copyMultigraph G critCopyProj) v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_incEdges _).mpr
        ((copyMultigraph_inc G critCopyProj _ _).mpr (by change G.Inc x.1.1 v; rwa [hce_e]))
    · exact (mem_incEdges _).mpr
        ((copyMultigraph_inc G critCopyProj _ _).mpr (by change G.Inc x.1.1 v; rwa [hcf]))
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hM'.nonneg x)
  rw [Finset.sum_pair hne_c] at hsum
  linarith

private lemma critCopy_lt_one_of_unsat [Fintype E]
    {G : Multigraph V E} {C : Finset V} {orient : E → V}
    [Fintype (CritCopy G C orient)]
    {M' : CritCopy G C orient → ℝ}
    (hM' : IsFractionalMatching (copyMultigraph G critCopyProj) M')
    {f : E} {v : V} (hf : G.Inc f v)
    (hunsat : vertexLoad G (metaProjection critCopyProj M') v < 1)
    {c : CritCopy G C orient} (hcf : c.1.1 = f) : M' c < 1 := by
  classical
  have hM := isFractionalMatching_metaProjection G critCopyProj hM'
  have hf_le :
      metaProjection critCopyProj M' f ≤ vertexLoad G (metaProjection critCopyProj M') v := by
    rw [vertexLoad_eq]
    exact Finset.single_le_sum (fun x _ => hM.nonneg x) ((mem_incEdges G).mpr hf)
  have hle : M' c ≤ metaProjection critCopyProj M' f := by
    rw [metaProjection_eq]
    exact Finset.single_le_sum (fun x _ => hM'.nonneg x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcf⟩)
  linarith

/-- **Theorem 4, Claim 1 (`main.tex:608-615`)**: if `(I.graph, C)` admits any critical
fractional-matching, then the projection `M = metaProjection critCopyProj M'` of any weakly
stable half-matching `M'` of `critCopyInstance I C orient` saturates every vertex `v ∈ C`. -/
theorem popCrit_isCritical_of_stable [Finite V] [Fintype E]
    (I : StrictRoommatesInstance V E) (C : Finset V)
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : CritCopy I.graph C orient → ℝ}
    [Fintype (CritCopy I.graph C orient)]
    (hM'_half : IsHalfMatching (critCopyInstance I C orient).graph M')
    (hM'_stab : (critCopyInstance I C orient).toRoommatesInstance.IsWeaklyStable M')
    (hex : ∃ N₀, IsCriticalMatching I.graph C N₀) :
    IsCriticalMatching I.graph C (metaProjection critCopyProj M') := by
  classical
  let M := metaProjection critCopyProj M'
  have hM_half : IsHalfMatching I.graph M :=
    isHalfMatching_metaProjection I.graph critCopyProj hM'_half
  refine ⟨hM_half.toFractional, fun u₀ hu₀C => ?_⟩
  by_contra hunsat_u₀
  obtain ⟨N₀, hN₀⟩ := hex
  obtain ⟨N, hN_half, hN_crit⟩ := exists_halfMatching_critical I.loopless hN₀
  obtain ⟨M0, hM0_bip, _, hM0_edge, hM0_sat⟩ := exists_doubleCoverMatching I.loopless hM_half
  obtain ⟨N0, hN0_bip, _, hN0_edge, hN0_sat⟩ := exists_doubleCoverMatching I.loopless hN_half
  -- Orient `(M'', N'')` so `u₀` is NOT left-matched in `M''`.
  have hex_orient : ∃ (M'' N'' : Finset (V × V)),
      IsBipMatching M'' ∧ IsBipMatching N'' ∧
      (∀ p ∈ M'', ∃ e, I.graph.IsLink e p.1 p.2 ∧ 0 < M e) ∧
      (∀ p ∈ N'', ∃ e, I.graph.IsLink e p.1 p.2 ∧ 0 < N e) ∧
      (∀ w ∈ C, IsLeftMatched N'' w ∧ IsRightMatched N'' w) ∧
      (∀ w, IsSaturated I.graph M w → IsLeftMatched M'' w ∧ IsRightMatched M'' w) ∧
      ¬ IsLeftMatched M'' u₀ := by
    by_cases hL : IsLeftMatched M0 u₀
    · have hR : ¬ IsRightMatched M0 u₀ := fun hr => hunsat_u₀ ((hM0_sat u₀).mpr ⟨hL, hr⟩)
      refine ⟨swapBipMatching M0, swapBipMatching N0,
        isBipMatching_swap hM0_bip, isBipMatching_swap hN0_bip,
        fun p hp => by
          obtain ⟨e, hl, hpos⟩ := hM0_edge (p.2, p.1) (mem_swapBipMatching.mp hp)
          exact ⟨e, hl.symm, hpos⟩,
        fun p hp => by
          obtain ⟨e, hl, hpos⟩ := hN0_edge (p.2, p.1) (mem_swapBipMatching.mp hp)
          exact ⟨e, hl.symm, hpos⟩,
        fun w hwC => by
          have ⟨hl, hr⟩ := (hN0_sat w).mp (hN_crit.saturates w hwC)
          exact ⟨isLeftMatched_swap.mpr hr, isRightMatched_swap.mpr hl⟩,
        fun w hw => by
          have ⟨hl, hr⟩ := (hM0_sat w).mp hw
          exact ⟨isLeftMatched_swap.mpr hr, isRightMatched_swap.mpr hl⟩,
        fun h => hR (isLeftMatched_swap.mp h)⟩
    · exact ⟨M0, N0, hM0_bip, hN0_bip, hM0_edge, hN0_edge,
        fun w hwC => (hN0_sat w).mp (hN_crit.saturates w hwC),
        fun w hw => (hM0_sat w).mp hw, hL⟩
  obtain ⟨M'', N'', hM''_bip, hN''_bip, hM''_edge, hN''_edge, hN''_C, hM''_sat, hu₀_unm⟩ :=
    hex_orient
  -- Inductively build an alternating chain `u_0, v_0, u_1, v_1, ..., u_k` of length `k ≤ C.card`
  -- with `u_i ∈ C` and positive copy at `u_i` (`i ≥ 1`) of level `≤ i - 1 - |C|`.
  have hchain : ∀ k ≤ C.card,
      ∃ (u v : ℕ → V),
        u 0 = u₀ ∧
        (∀ i ≤ k, u i ∈ C) ∧
        (∀ i < k, (u i, v i) ∈ N'') ∧
        (∀ i < k, (u (i + 1), v i) ∈ M'') ∧
        (∀ i, 1 ≤ i → i ≤ k →
          ∃ c : CritCopy I.graph C orient,
            I.graph.IsLink c.1.1 (u i) (v (i - 1)) ∧ 0 < M' c ∧
            critLevel orient (u i) c ≤ (i : ℤ) - 1 - (C.card : ℤ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => u₀, fun _ => u₀, rfl, fun _ _ => hu₀C,
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h1 h0 => by omega⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨u, v, hu0, hmem, hNs, hMs, hlev⟩ := ih (by omega)
      have huk_C : u k ∈ C := hmem k (le_refl k)
      obtain ⟨vk, hvk_N⟩ := (hN''_C (u k) huk_C).1
      obtain ⟨ek, hek_link, _⟩ := hN''_edge (u k, vk) hvk_N
      -- Pick copy `ck` of `ek = (u k, vk)` with level `k - |C| < 0` at `u k` and `|C| - k > 0`
      -- at `vk`.
      obtain ⟨ck, hck_e, hck_u, hck_v⟩ := exists_critCopy_with_level I.loopless horient hek_link
        (r := (k : ℤ) - (C.card : ℤ)) (by omega) (by omega) (fun _ => huk_C) (fun h => by omega)
      have hck_lt1 : M' ck < 1 := by
        cases k with
        | zero =>
          have hunsat0 : vertexLoad I.graph M (u 0) < 1 := by
            rw [hu0]
            exact lt_of_le_of_ne (hM_half.toFractional.vertexLoad_le_one u₀)
              (by rwa [isSaturated_iff] at hunsat_u₀)
          exact critCopy_lt_one_of_unsat hM'_stab.toFractional
            (inc_left_of_isLink hek_link) hunsat0 hck_e
        | succ j =>
          obtain ⟨cprev, hcprev_link, hcprev_pos, _⟩ := hlev (j + 1) (by omega) (le_refl _)
          have hu_ne : u (j + 1) ≠ u j := by
            intro heq
            have hidx := bip_alternating_seq_injective hM''_bip hN''_bip
              (hu0.symm ▸ hu₀_unm) hNs hMs (j + 1) j (le_refl _) (by omega) heq
            omega
          have hv_ne : vk ≠ v j := fun heq =>
            hu_ne (hN''_bip.right_unique (u (j + 1)) (u j) vk hvk_N (heq ▸ hNs j (by omega)))
          have he_ne : cprev.1.1 ≠ ek := by
            intro heq
            rw [heq] at hcprev_link
            rcases Sym2.eq_iff.mp (hcprev_link.ends_eq.symm.trans hek_link.ends_eq) with
              ⟨_, hvj⟩ | ⟨huv, _⟩
            · exact hv_ne hvj.symm
            · exact I.loopless.ne_of_isLink hek_link huv
          have hMprev : 0 < M cprev.1.1 := by
            change 0 < metaProjection critCopyProj M' cprev.1.1
            rw [metaProjection_eq]
            exact lt_of_lt_of_le hcprev_pos
              (Finset.single_le_sum (fun x _ => hM'_stab.toFractional.nonneg x)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
          exact critCopy_lt_one_of_ne_pos hM'_stab.toFractional
            (inc_left_of_isLink hcprev_link) (inc_left_of_isLink hek_link) he_ne hMprev hck_e
      have hck_link' := (critCopyInstance_isLink I C orient).mpr (hck_e.symm ▸ hek_link)
      -- `u k` cannot dominate `ck`, so `vk` must be saturated and dominate `ck`!
      have hvk_dom : IsSaturated (critCopyInstance I C orient).graph M' vk ∧
          ∀ c, (critCopyInstance I C orient).graph.Inc c vk → 0 < M' c →
            (critCopyInstance I C orient).pref vk ck ≤ (critCopyInstance I C orient).pref vk c := by
        rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint
          hM'_stab hck_link' hck_lt1 with ⟨hsat_u, hdom_u⟩ | hdom_v
        · exfalso
          cases k with
          | zero =>
            have hsatM := (isSaturated_metaProjection_iff I.graph critCopyProj M' (u 0)).mpr hsat_u
            rw [hu0] at hsatM
            exact hunsat_u₀ hsatM
          | succ j =>
            obtain ⟨cprev, hcprev_link, hcprev_pos, hcprev_lev⟩ :=
              hlev (j + 1) (by omega) (le_refl _)
            have hle := hdom_u cprev
              ((critCopyInstance_inc I C orient).mpr (inc_left_of_isLink hcprev_link)) hcprev_pos
            have hlev_le := critCopyInstance_level_le_of_pref_le I C orient hle
            dsimp only at hlev_le
            have hck_u' : critLevel orient (u (j + 1)) ck = ((j + 1 : ℕ) : ℤ) - (C.card : ℤ) :=
              hck_u
            omega
        · exact hdom_v
      have hvk_satM : IsSaturated I.graph M vk :=
        (isSaturated_metaProjection_iff I.graph critCopyProj M' vk).mpr hvk_dom.1
      obtain ⟨uk1, huk1_M⟩ := (hM''_sat vk hvk_satM).2
      obtain ⟨fk, hfk_link, hMfk_pos⟩ := hM''_edge (uk1, vk) huk1_M
      obtain ⟨ck', hck'_e, hck'_pos⟩ := exists_pos_critCopy hM'_stab.toFractional.nonneg hMfk_pos
      have hck'_link : I.graph.IsLink ck'.1.1 uk1 vk := hck'_e.symm ▸ hfk_link
      have hck'_pref := hvk_dom.2 ck'
        ((critCopyInstance_inc I C orient).mpr (inc_right_of_isLink hck'_link)) hck'_pos
      have hck'_lev_v : (C.card : ℤ) - (k : ℤ) ≤ critLevel orient vk ck' := by
        have hlv := critCopyInstance_level_le_of_pref_le I C orient hck'_pref
        linarith
      have hck'_lev_u : critLevel orient uk1 ck' ≤ (k : ℤ) - (C.card : ℤ) := by
        have hfl := critLevel_otherEnd I.loopless horient hck'_link
        omega
      have huk1_C : uk1 ∈ C :=
        mem_C_of_critLevel_neg I.loopless horient hck'_link (by omega)
      -- Extend `u` and `v` at indices `k + 1` and `k`.
      let u' : ℕ → V := fun i => if i = k + 1 then uk1 else u i
      let v' : ℕ → V := fun i => if i = k then vk else v i
      refine ⟨u', v', ?_, ?_, ?_, ?_, ?_⟩
      · simp [u', hu0]
      · intro i hi
        dsimp only [u']
        split_ifs with h
        · exact huk1_C
        · exact hmem i (by omega)
      · intro i hi
        dsimp only [u', v']
        by_cases hik : i = k
        · subst hik; simp [hvk_N]
        · have hi1 : i ≠ k + 1 := by omega
          simp [hik, hi1, hNs i (by omega)]
      · intro i hi
        dsimp only [u', v']
        by_cases hik : i = k
        · subst hik; simp [huk1_M]
        · have hi1 : i + 1 ≠ k + 1 := by omega
          simp only [hik, hi1, ↓reduceIte]
          exact hMs i (by omega)
      · intro i hi1 hi_le
        by_cases hik : i = k + 1
        · subst hik
          refine ⟨ck', ?_, hck'_pos, ?_⟩
          · dsimp only [u', v']
            simp only [↓reduceIte, Nat.add_sub_cancel]
            exact hck'_link
          · dsimp only [u']; simp only [↓reduceIte]; push_cast; omega
        · obtain ⟨ci, hci_link, hci_pos, hci_lev⟩ := hlev i hi1 (by omega)
          refine ⟨ci, ?_, hci_pos, ?_⟩
          · have hsub : i - 1 ≠ k := by omega
            dsimp only [u', v']
            simp only [hik, hsub, ↓reduceIte]
            exact hci_link
          · dsimp only [u']; simp [hik, hci_lev]
  obtain ⟨u, v, hu0, hmem, hNs, hMs, _⟩ := hchain C.card (le_refl C.card)
  exact bip_alternating_contradiction hM''_bip hN''_bip
    (hu0.symm ▸ hu₀_unm) hmem hNs hMs

end Claim1Criticality

/-! ### Theorem 4, Claim 3 (`claim:popmax-cases`, `main.tex:630-658`) & Theorem 4 -/

section Claim3AndTheorem4

variable {V : Type u} {E : Type v}

private lemma pos_metaProjection_of_copy_pos {G : Multigraph V E} {C : Finset V}
    {orient : E → V} [Fintype (CritCopy G C orient)] {M' : CritCopy G C orient → ℝ}
    (hnn : ∀ x, 0 ≤ M' x) {c : CritCopy G C orient} {e : E}
    (hc_e : c.1.1 = e) (hc_pos : 0 < M' c) :
    0 < metaProjection critCopyProj M' e := by
  classical
  rw [metaProjection_eq]
  exact lt_of_lt_of_le hc_pos
    (Finset.single_le_sum (fun x _ => hnn x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_e⟩))

private lemma critCopy_dominated_at_walk_step [Fintype E] {I : StrictRoommatesInstance V E}
    {C : Finset V} {orient : E → V} {M' : CritCopy I.graph C orient → ℝ}
    [Fintype (CritCopy I.graph C orient)]
    (hM'_stab : (critCopyInstance I C orient).toRoommatesInstance.IsWeaklyStable M')
    {e₁ f e₂ : E} {u₁ v₁ u₂ v₂ : V}
    (he₁ : I.graph.IsLink e₁ u₁ v₁) (hf : I.graph.IsLink f v₁ u₂) (he₂ : I.graph.IsLink e₂ u₂ v₂)
    (hne₁ : e₁ ≠ f)
    {c₁ c₂ cf : CritCopy I.graph C orient}
    (hc₁_e : c₁.1.1 = e₁) (hc₁_pos : 0 < M' c₁)
    (hc₂_e : c₂.1.1 = e₂) (hc₂_pos : 0 < M' c₂)
    (hcf_e : cf.1.1 = f) :
    (critCopyInstance I C orient).pref v₁ cf ≤ (critCopyInstance I C orient).pref v₁ c₁ ∨
    (critCopyInstance I C orient).pref u₂ cf ≤ (critCopyInstance I C orient).pref u₂ c₂ := by
  have hMe₁ := pos_metaProjection_of_copy_pos hM'_stab.toFractional.nonneg hc₁_e hc₁_pos
  have hcf_lt1 := critCopy_lt_one_of_ne_pos hM'_stab.toFractional
    (inc_right_of_isLink he₁) (inc_left_of_isLink hf) hne₁ hMe₁ hcf_e
  have hcf_link' := (critCopyInstance_isLink I C orient).mpr (hcf_e.symm ▸ hf)
  rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint
    hM'_stab hcf_link' hcf_lt1 with ⟨_, hdom₁⟩ | ⟨_, hdom₂⟩
  · exact Or.inl (hdom₁ c₁ ((critCopyInstance_inc I C orient).mpr
      (inc_right_of_isLink (hc₁_e.symm ▸ he₁))) hc₁_pos)
  · exact Or.inr (hdom₂ c₂ ((critCopyInstance_inc I C orient).mpr
      (inc_left_of_isLink (hc₂_e.symm ▸ he₂))) hc₂_pos)

/-- **Claim 3, item 1 (`c1`, `main.tex:632`)**: along a walk step `e₁ = (u₁, v₁)`, `f = (v₁, u₂)`,
`e₂ = (u₂, v₂)`, the positive copy levels satisfy `q ≤ p + 1`. -/
theorem claim_popmax_c1 [Fintype E] {I : StrictRoommatesInstance V E} {C : Finset V}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : CritCopy I.graph C orient → ℝ} [Fintype (CritCopy I.graph C orient)]
    (hM'_stab : (critCopyInstance I C orient).toRoommatesInstance.IsWeaklyStable M')
    {e₁ f e₂ : E} {u₁ v₁ u₂ v₂ : V}
    (he₁ : I.graph.IsLink e₁ u₁ v₁) (hf : I.graph.IsLink f v₁ u₂) (he₂ : I.graph.IsLink e₂ u₂ v₂)
    (hne₁ : e₁ ≠ f)
    {c₁ c₂ : CritCopy I.graph C orient}
    (hc₁_e : c₁.1.1 = e₁) (hc₁_pos : 0 < M' c₁)
    (hc₂_e : c₂.1.1 = e₂) (hc₂_pos : 0 < M' c₂) :
    critLevel orient v₂ c₂ ≤ critLevel orient v₁ c₁ + 1 := by
  by_contra hgt
  have hp_b := critLevel_bounds v₁ c₁
  have hq_b := critLevel_bounds v₂ c₂
  have hc₁_link : I.graph.IsLink c₁.1.1 u₁ v₁ := hc₁_e.symm ▸ he₁
  have hc₂_link : I.graph.IsLink c₂.1.1 u₂ v₂ := hc₂_e.symm ▸ he₂
  have hcu₂ : critLevel orient u₂ c₂ = -critLevel orient v₂ c₂ := by
    have := critLevel_otherEnd I.loopless horient hc₂_link; omega
  obtain ⟨cf, hcf_e, hcf_v₁, hcf_u₂⟩ := exists_critCopy_with_level I.loopless horient hf
    (r := critLevel orient v₁ c₁ + 1) (by omega) (by omega)
    (fun hneg => mem_C_of_critLevel_neg I.loopless horient hc₁_link.symm (by omega))
    (fun hpos => mem_C_of_critLevel_neg I.loopless horient hc₂_link (by omega))
  rcases critCopy_dominated_at_walk_step hM'_stab he₁ hf he₂ hne₁
    hc₁_e hc₁_pos hc₂_e hc₂_pos hcf_e with hle | hle
  · have := critCopyInstance_level_le_of_pref_le I C orient hle; omega
  · have := critCopyInstance_level_le_of_pref_le I C orient hle; omega

/-- **Claim 3, item 2 (`c2`, `main.tex:633`)**: when `q = p + 1`,
`vote_{v₁}(e₁, f) + vote_{u₂}(e₂, f) = +2`. -/
theorem claim_popmax_c2 [Fintype E] {I : StrictRoommatesInstance V E} {C : Finset V}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : CritCopy I.graph C orient → ℝ} [Fintype (CritCopy I.graph C orient)]
    (hM'_stab : (critCopyInstance I C orient).toRoommatesInstance.IsWeaklyStable M')
    {e₁ f e₂ : E} {u₁ v₁ u₂ v₂ : V}
    (he₁ : I.graph.IsLink e₁ u₁ v₁) (hf : I.graph.IsLink f v₁ u₂) (he₂ : I.graph.IsLink e₂ u₂ v₂)
    (hne₁ : e₁ ≠ f) (hne₂ : e₂ ≠ f)
    {c₁ c₂ : CritCopy I.graph C orient}
    (hc₁_e : c₁.1.1 = e₁) (hc₁_pos : 0 < M' c₁)
    (hc₂_e : c₂.1.1 = e₂) (hc₂_pos : 0 < M' c₂)
    (hq : critLevel orient v₂ c₂ = critLevel orient v₁ c₁ + 1) :
    I.vote v₁ (some e₁) (some f) + I.vote u₂ (some e₂) (some f) = 2 := by
  have hp_b := critLevel_bounds v₁ c₁
  have hq_b := critLevel_bounds v₂ c₂
  have hc₁_link : I.graph.IsLink c₁.1.1 u₁ v₁ := hc₁_e.symm ▸ he₁
  have hc₂_link : I.graph.IsLink c₂.1.1 u₂ v₂ := hc₂_e.symm ▸ he₂
  have hcu₂ : critLevel orient u₂ c₂ = -critLevel orient v₂ c₂ := by
    have := critLevel_otherEnd I.loopless horient hc₂_link; omega
  have hvote₁ : I.vote v₁ (some e₁) (some f) = 1 := by
    obtain ⟨cf, hcf_e, hcf_v₁, hcf_u₂⟩ := exists_critCopy_with_level I.loopless horient hf
      (r := critLevel orient v₁ c₁) hp_b.1 hp_b.2
      (fun hneg => mem_C_of_critLevel_neg I.loopless horient hc₁_link.symm hneg)
      (fun hpos => mem_C_of_critLevel_neg I.loopless horient hc₂_link (by omega))
    rcases critCopy_dominated_at_walk_step hM'_stab he₁ hf he₂ hne₁
      hc₁_e hc₁_pos hc₂_e hc₂_pos hcf_e with hle | hle
    · have hple := critCopyInstance_pref_le_of_same_level I C orient hcf_v₁.symm hle
      rw [hc₁_e, hcf_e] at hple
      have hne_p := I.pref_strict v₁ e₁ f (inc_right_of_isLink he₁) (inc_left_of_isLink hf) hne₁
      exact I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_p))
    · have := critCopyInstance_level_le_of_pref_le I C orient hle; omega
  have hvote₂ : I.vote u₂ (some e₂) (some f) = 1 := by
    obtain ⟨cf, hcf_e, hcf_v₁, hcf_u₂⟩ := exists_critCopy_with_level I.loopless horient hf
      (r := critLevel orient v₂ c₂) hq_b.1 hq_b.2
      (fun hneg => mem_C_of_critLevel_neg I.loopless horient hc₁_link.symm (by omega))
      (fun hpos => mem_C_of_critLevel_neg I.loopless horient hc₂_link (by omega))
    rcases critCopy_dominated_at_walk_step hM'_stab he₁ hf he₂ hne₁
      hc₁_e hc₁_pos hc₂_e hc₂_pos hcf_e with hle | hle
    · have := critCopyInstance_level_le_of_pref_le I C orient hle; omega
    · have hple := critCopyInstance_pref_le_of_same_level I C orient (by omega) hle
      rw [hc₂_e, hcf_e] at hple
      have hne_p := I.pref_strict u₂ e₂ f (inc_left_of_isLink he₂) (inc_right_of_isLink hf) hne₂
      exact I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_p))
  linarith

/-- **Claim 3, item 3 (`c3`, `main.tex:634`)**: when `q = p`,
`vote_{v₁}(e₁, f) + vote_{u₂}(e₂, f) ≥ 0`. -/
theorem claim_popmax_c3 [Fintype E] {I : StrictRoommatesInstance V E} {C : Finset V}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : CritCopy I.graph C orient → ℝ} [Fintype (CritCopy I.graph C orient)]
    (hM'_stab : (critCopyInstance I C orient).toRoommatesInstance.IsWeaklyStable M')
    {e₁ f e₂ : E} {u₁ v₁ u₂ v₂ : V}
    (he₁ : I.graph.IsLink e₁ u₁ v₁) (hf : I.graph.IsLink f v₁ u₂) (he₂ : I.graph.IsLink e₂ u₂ v₂)
    (hne₁ : e₁ ≠ f) (hne₂ : e₂ ≠ f)
    {c₁ c₂ : CritCopy I.graph C orient}
    (hc₁_e : c₁.1.1 = e₁) (hc₁_pos : 0 < M' c₁)
    (hc₂_e : c₂.1.1 = e₂) (hc₂_pos : 0 < M' c₂)
    (hq : critLevel orient v₂ c₂ = critLevel orient v₁ c₁) :
    0 ≤ I.vote v₁ (some e₁) (some f) + I.vote u₂ (some e₂) (some f) := by
  have hp_b := critLevel_bounds v₁ c₁
  have hc₁_link : I.graph.IsLink c₁.1.1 u₁ v₁ := hc₁_e.symm ▸ he₁
  have hc₂_link : I.graph.IsLink c₂.1.1 u₂ v₂ := hc₂_e.symm ▸ he₂
  have hcu₂ : critLevel orient u₂ c₂ = -critLevel orient v₂ c₂ := by
    have := critLevel_otherEnd I.loopless horient hc₂_link; omega
  obtain ⟨cf, hcf_e, hcf_v₁, hcf_u₂⟩ := exists_critCopy_with_level I.loopless horient hf
    (r := critLevel orient v₁ c₁) hp_b.1 hp_b.2
    (fun hneg => mem_C_of_critLevel_neg I.loopless horient hc₁_link.symm hneg)
    (fun hpos => mem_C_of_critLevel_neg I.loopless horient hc₂_link (by omega))
  rcases critCopy_dominated_at_walk_step hM'_stab he₁ hf he₂ hne₁
    hc₁_e hc₁_pos hc₂_e hc₂_pos hcf_e with hle | hle
  · have hple := critCopyInstance_pref_le_of_same_level I C orient hcf_v₁.symm hle
    rw [hc₁_e, hcf_e] at hple
    have hne_p := I.pref_strict v₁ e₁ f (inc_right_of_isLink he₁) (inc_left_of_isLink hf) hne₁
    have hv₁ := I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_p))
    linarith [I.vote_ge_neg_one u₂ (some e₂) (some f)]
  · have hple := critCopyInstance_pref_le_of_same_level I C orient (by omega) hle
    rw [hc₂_e, hcf_e] at hple
    have hne_p := I.pref_strict u₂ e₂ f (inc_left_of_isLink he₂) (inc_right_of_isLink hf) hne₂
    have hv₂ := I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_p))
    linarith [I.vote_ge_neg_one v₁ (some e₁) (some f)]

/-- Telescoping potential step unifying Claim 3 items 1–3 (`c1`, `c2`, `c3`):
`2 * (ℓ_{v₂}(c₂) - ℓ_{v₁}(c₁)) ≤ vote_{v₁}(e₁, f) + vote_{u₂}(e₂, f)`. -/
private lemma claim_popmax_potential_step [Fintype E] {I : StrictRoommatesInstance V E}
    {C : Finset V} {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : CritCopy I.graph C orient → ℝ} [Fintype (CritCopy I.graph C orient)]
    (hM'_stab : (critCopyInstance I C orient).toRoommatesInstance.IsWeaklyStable M')
    {e₁ f e₂ : E} {u₁ v₁ u₂ v₂ : V}
    (he₁ : I.graph.IsLink e₁ u₁ v₁) (hf : I.graph.IsLink f v₁ u₂) (he₂ : I.graph.IsLink e₂ u₂ v₂)
    (hne₁ : e₁ ≠ f) (hne₂ : e₂ ≠ f)
    {c₁ c₂ : CritCopy I.graph C orient}
    (hc₁_e : c₁.1.1 = e₁) (hc₁_pos : 0 < M' c₁)
    (hc₂_e : c₂.1.1 = e₂) (hc₂_pos : 0 < M' c₂) :
    2 * ((critLevel orient v₂ c₂ : ℝ) - (critLevel orient v₁ c₁ : ℝ)) ≤
      I.vote v₁ (some e₁) (some f) + I.vote u₂ (some e₂) (some f) := by
  have hc1 := claim_popmax_c1 horient hM'_stab he₁ hf he₂ hne₁ hc₁_e hc₁_pos hc₂_e hc₂_pos
  rcases lt_trichotomy (critLevel orient v₂ c₂) (critLevel orient v₁ c₁) with hlt | heq | hgt
  · have hle : (critLevel orient v₂ c₂ : ℝ) - (critLevel orient v₁ c₁ : ℝ) ≤ -1 := by
      have : critLevel orient v₂ c₂ - critLevel orient v₁ c₁ ≤ -1 := by omega
      exact_mod_cast this
    linarith [I.vote_ge_neg_one v₁ (some e₁) (some f), I.vote_ge_neg_one u₂ (some e₂) (some f)]
  · have h0 : (critLevel orient v₂ c₂ : ℝ) - (critLevel orient v₁ c₁ : ℝ) = 0 := by
      rw [heq]; ring
    rw [h0, mul_zero]
    exact claim_popmax_c3 horient hM'_stab he₁ hf he₂ hne₁ hne₂ hc₁_e hc₁_pos hc₂_e hc₂_pos heq
  · have hq : critLevel orient v₂ c₂ = critLevel orient v₁ c₁ + 1 := by omega
    have h1 : (critLevel orient v₂ c₂ : ℝ) - (critLevel orient v₁ c₁ : ℝ) = 1 := by
      have : critLevel orient v₂ c₂ - critLevel orient v₁ c₁ = 1 := by omega
      exact_mod_cast this
    rw [h1, mul_one]
    linarith [claim_popmax_c2 horient hM'_stab he₁ hf he₂ hne₁ hne₂ hc₁_e hc₁_pos hc₂_e hc₂_pos hq]

/-- **Claim 3, item 4 (`c4`, `main.tex:635-636`)**: if `v₀` is unsaturated in `M` with
`f₁ = (v₀, u₁)` and `e₁ = (u₁, v₁)` (`e₁ ≠ f₁`), then every positive copy `c` of `e₁` in `M'` has
level `≤ 0` for `v₁`, and if level equals `0` then `vote_{u₁}(e₁, f₁) = +1`. -/
theorem claim_popmax_c4 [Fintype E] {I : StrictRoommatesInstance V E} {C : Finset V}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : CritCopy I.graph C orient → ℝ} [Fintype (CritCopy I.graph C orient)]
    (hM'_stab : (critCopyInstance I C orient).toRoommatesInstance.IsWeaklyStable M')
    {f₁ e₁ : E} {v₀ u₁ v₁ : V}
    (hf₁ : I.graph.IsLink f₁ v₀ u₁) (he₁ : I.graph.IsLink e₁ u₁ v₁) (hne : e₁ ≠ f₁)
    (hunsat : vertexLoad I.graph (metaProjection critCopyProj M') v₀ < 1)
    {c : CritCopy I.graph C orient} (hc_e : c.1.1 = e₁) (hc_pos : 0 < M' c) :
    critLevel orient v₁ c ≤ 0 ∧
    (critLevel orient v₁ c = 0 → I.vote u₁ (some e₁) (some f₁) = 1) := by
  obtain ⟨cf, hcf_e, hcf_v₀, hcf_u₁⟩ := exists_critCopy_with_level I.loopless horient hf₁
    (r := 0) (by omega) (by omega) (fun h => by omega) (fun h => by omega)
  have hcf_lt1 := critCopy_lt_one_of_unsat hM'_stab.toFractional
    (inc_left_of_isLink hf₁) hunsat hcf_e
  have hcf_link' := (critCopyInstance_isLink I C orient).mpr (hcf_e.symm ▸ hf₁)
  rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint
    hM'_stab hcf_link' hcf_lt1 with ⟨hsat0, _⟩ | ⟨_, hdom₁⟩
  · have hsatM := (isSaturated_metaProjection_iff I.graph critCopyProj M' v₀).mpr hsat0
    rw [isSaturated_iff] at hsatM; linarith
  · have hc_link : I.graph.IsLink c.1.1 u₁ v₁ := hc_e.symm ▸ he₁
    have hle := hdom₁ c ((critCopyInstance_inc I C orient).mpr (inc_left_of_isLink hc_link)) hc_pos
    have hlev_u₁ : 0 ≤ critLevel orient u₁ c := by
      have := critCopyInstance_level_le_of_pref_le I C orient hle; omega
    have hfl := critLevel_otherEnd I.loopless horient hc_link
    refine ⟨by omega, fun h0 => ?_⟩
    have hple := critCopyInstance_pref_le_of_same_level I C orient (by omega) hle
    rw [hc_e, hcf_e] at hple
    have hne_p := I.pref_strict u₁ e₁ f₁ (inc_left_of_isLink he₁) (inc_right_of_isLink hf₁) hne
    exact I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_p))

/-- **Claim 3, item 5 (repaired `c5`, `main.tex:637, 653`)**: if `u₀` has `φ_{u₀}(e₀, ∅) > 0`
under a sensible pairing with a critical matching `N` (so `u₀` is unsaturated in `N`, hence
`u₀ ∉ C`), then every copy `c` of `e₀ = (u₀, v₀)` (in particular every positive copy in `M'`) has
level **at most `0`** for `v₀` (matching the proof at `main.tex:653`). -/
theorem claim_popmax_c5 [Fintype E] {I : StrictRoommatesInstance V E} {C : Finset V}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M N : E → ℝ} (hN_crit : IsCriticalMatching I.graph C N)
    {φ : V → Option E → Option E → ℝ} (hφ : IsSensiblePairing I.graph M N φ)
    {e₀ : E} {u₀ v₀ : V} (he₀ : I.graph.IsLink e₀ u₀ v₀)
    (hphi : 0 < φ u₀ (some e₀) none)
    {c : CritCopy I.graph C orient} (hc_e : c.1.1 = e₀) :
    critLevel orient v₀ c ≤ 0 := by
  have hunsatN : vertexLoad I.graph N u₀ < 1 := by
    refine hφ.sens4 u₀ ?_
    exact lt_of_lt_of_le hphi (Finset.single_le_sum
      (fun x hx => hφ.nonneg u₀ x hx none (none_mem_optIncEdges I.graph u₀))
      ((some_mem_optIncEdges I.graph).mpr (inc_left_of_isLink he₀)))
  have hu₀_notC : u₀ ∉ C := fun hmem => by
    have hsat := (isSaturated_iff I.graph N u₀).mp (hN_crit.saturates u₀ hmem)
    linarith
  have hc_link : I.graph.IsLink c.1.1 u₀ v₀ := hc_e.symm ▸ he₀
  have hge := critLevel_nonneg_of_notMem_C I.loopless horient hc_link hu₀_notC
  have hfl := critLevel_otherEnd I.loopless horient hc_link
  omega

/-- **Claim 3, item 6 (`c6`, `main.tex:638`)**: symmetric to item 4 — if `u` is unsaturated in `M`
with `f = (v, u)` and `e = (u', v)` (`e ≠ f`), then every positive copy `c` of `e` in `M'` has
level `≥ 0` for `v`, and if level equals `0` then `vote_v(e, f) = +1`. -/
theorem claim_popmax_c6 [Fintype E] {I : StrictRoommatesInstance V E} {C : Finset V}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : CritCopy I.graph C orient → ℝ} [Fintype (CritCopy I.graph C orient)]
    (hM'_stab : (critCopyInstance I C orient).toRoommatesInstance.IsWeaklyStable M')
    {e f : E} {u' v u : V}
    (he : I.graph.IsLink e u' v) (hf : I.graph.IsLink f v u) (hne : e ≠ f)
    (hunsat : vertexLoad I.graph (metaProjection critCopyProj M') u < 1)
    {c : CritCopy I.graph C orient} (hc_e : c.1.1 = e) (hc_pos : 0 < M' c) :
    0 ≤ critLevel orient v c ∧
    (critLevel orient v c = 0 → I.vote v (some e) (some f) = 1) := by
  obtain ⟨hle, hv⟩ := claim_popmax_c4 horient hM'_stab hf.symm he.symm hne hunsat hc_e hc_pos
  have hc_link : I.graph.IsLink c.1.1 u' v := hc_e.symm ▸ he
  have hfl := critLevel_otherEnd I.loopless horient hc_link
  exact ⟨by omega, fun h0 => hv (by omega)⟩

/-- **Claim 3, item 7 (`c7`, `main.tex:639`)**: symmetric to item 5 — if `v` has
`φ_v(e, ∅) > 0` under a sensible pairing with a critical matching `N` (so `v ∉ C`), then every
copy `c` of `e = (u, v)` has level `≥ 0` for `v`. -/
theorem claim_popmax_c7 [Fintype E] {I : StrictRoommatesInstance V E} {C : Finset V}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M N : E → ℝ} (hN_crit : IsCriticalMatching I.graph C N)
    {φ : V → Option E → Option E → ℝ} (hφ : IsSensiblePairing I.graph M N φ)
    {e : E} {u v : V} (he : I.graph.IsLink e u v)
    (hphi : 0 < φ v (some e) none)
    {c : CritCopy I.graph C orient} (hc_e : c.1.1 = e) :
    0 ≤ critLevel orient v c := by
  have hle := claim_popmax_c5 horient hN_crit hφ he.symm hphi hc_e
  have hc_link : I.graph.IsLink c.1.1 u v := hc_e.symm ▸ he
  have hfl := critLevel_otherEnd I.loopless horient hc_link
  omega

private lemma sum_zmod_diff_zero_crit {m : ℕ} [NeZero m] (g : ZMod m → ℝ) :
    ∑ i : ZMod m, (g (i + 1) - g i) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h := Fintype.sum_equiv (Equiv.addRight (1 : ZMod m))
    (fun i : ZMod m => g (i + 1)) (fun i : ZMod m => g i) (fun _ => rfl)
  linarith

private lemma sum_fin_diff_telescope_crit (m : ℕ) (g : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcs : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ => rfl
    simp_rw [hcs]
    rw [ih (fun i => g i.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    ring

private lemma crit_unsat_of_phi_none_pos [Fintype E] {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (hφ : IsSensiblePairing G M N φ)
    {w : V} {f : E} (hf : G.Inc f w) (hpos : 0 < φ w none (some f)) :
    vertexLoad G M w < 1 := by
  refine hφ.sens3 w ?_
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (fun y hy => hφ.nonneg w none (none_mem_optIncEdges G w) y hy)
    ((some_mem_optIncEdges G).mpr hf))

/-- Every canonical alternating walk has nonnegative vote sum in Theorem 4 Claim 2
(`main.tex:617-662`). -/
theorem crit_altWalk_voteSum_nonneg [Fintype E] {I : StrictRoommatesInstance V E} {C : Finset V}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : CritCopy I.graph C orient → ℝ} [Fintype (CritCopy I.graph C orient)]
    (hM'_stab : (critCopyInstance I C orient).toRoommatesInstance.IsWeaklyStable M')
    {N : E → ℝ} (hN_crit : IsCriticalMatching I.graph C N)
    {φ : V → Option E → Option E → ℝ}
    (hφ : IsSensiblePairing I.graph (metaProjection critCopyProj M') N φ)
    (P : AltWalk I.graph (metaProjection critCopyProj M') N φ) :
    0 ≤ P.voteSum (I := I) := by
  classical
  cases P with
  | closed P =>
    change 0 ≤ P.voteSum (I := I)
    have : NeZero P.m := ⟨Nat.ne_of_gt P.hm⟩
    rw [P.voteSum_eq]
    have hex : ∀ i : ZMod P.m, ∃ c : CritCopy I.graph C orient, c.1.1 = P.e i ∧ 0 < M' c :=
      fun i => exists_pos_critCopy hM'_stab.toFractional.nonneg (P.e_pos i)
    let c : ZMod P.m → CritCopy I.graph C orient := fun i => (hex i).choose
    have hce : ∀ i, (c i).1.1 = P.e i := fun i => (hex i).choose_spec.1
    have hcpos : ∀ i, 0 < M' (c i) := fun i => (hex i).choose_spec.2
    have hle : ∑ i : ZMod P.m,
        2 * ((critLevel orient (P.v (i + 1)) (c (i + 1)) : ℝ) -
             (critLevel orient (P.v i) (c i) : ℝ)) ≤
        ∑ i : ZMod P.m,
          (I.vote (P.v i) (some (P.e i)) (some (P.f i)) +
           I.vote (P.u (i + 1)) (some (P.e (i + 1))) (some (P.f i))) :=
      Finset.sum_le_sum fun i _ =>
        claim_popmax_potential_step horient hM'_stab
          (P.e_link i) (P.f_link i) (P.e_link (i + 1))
          (P.e_ne_f_left i) (P.e_ne_f_right i) (hce i) (hcpos i) (hce (i + 1)) (hcpos (i + 1))
    rw [← Finset.mul_sum,
      sum_zmod_diff_zero_crit (fun i => (critLevel orient (P.v i) (c i) : ℝ)), mul_zero] at hle
    exact hle
  | mm P =>
    change 0 ≤ P.voteSum (I := I)
    rw [P.voteSum_eq]
    have hex : ∀ i : Fin (P.m + 1), ∃ c : CritCopy I.graph C orient, c.1.1 = P.e i ∧ 0 < M' c :=
      fun i => exists_pos_critCopy hM'_stab.toFractional.nonneg (P.e_pos i)
    let c : Fin (P.m + 1) → CritCopy I.graph C orient := fun i => (hex i).choose
    have hce : ∀ i, (c i).1.1 = P.e i := fun i => (hex i).choose_spec.1
    have hcpos : ∀ i, 0 < M' (c i) := fun i => (hex i).choose_spec.2
    have hle : ∑ i : Fin P.m,
        2 * ((critLevel orient (P.v i.succ) (c i.succ) : ℝ) -
             (critLevel orient (P.v i.castSucc) (c i.castSucc) : ℝ)) ≤
        ∑ i : Fin P.m,
          (I.vote (P.v i.castSucc) (some (P.e i.castSucc)) (some (P.f i)) +
           I.vote (P.u i.succ) (some (P.e i.succ)) (some (P.f i))) :=
      Finset.sum_le_sum fun i _ =>
        claim_popmax_potential_step horient hM'_stab
          (P.e_link i.castSucc) (P.f_link i) (P.e_link i.succ)
          (P.e_ne_f_left i) (P.e_ne_f_right i)
          (hce i.castSucc) (hcpos i.castSucc) (hce i.succ) (hcpos i.succ)
    rw [← Finset.mul_sum,
      sum_fin_diff_telescope_crit P.m (fun i => (critLevel orient (P.v i) (c i) : ℝ))] at hle
    have h0 : (critLevel orient (P.v 0) (c 0) : ℝ) ≤ 0 := by
      exact_mod_cast claim_popmax_c5 horient hN_crit hφ (P.e_link 0) P.phi_start (hce 0)
    have hm : (0 : ℝ) ≤ (critLevel orient (P.v (Fin.last P.m)) (c (Fin.last P.m)) : ℝ) := by
      exact_mod_cast claim_popmax_c7 horient hN_crit hφ (P.e_link (Fin.last P.m))
        P.phi_end (hce (Fin.last P.m))
    linarith
  | nn P =>
    change 0 ≤ P.voteSum (I := I)
    have hunsat0 : vertexLoad I.graph (metaProjection critCopyProj M') (P.v 0) < 1 :=
      crit_unsat_of_phi_none_pos hφ (inc_left_of_isLink (P.f_link 0)) P.phi_start
    have hunsatM : vertexLoad I.graph (metaProjection critCopyProj M') (P.u (Fin.last P.m)) < 1 :=
      crit_unsat_of_phi_none_pos hφ (inc_right_of_isLink (P.f_link (Fin.last P.m))) P.phi_end
    cases hm : P.m with
    | zero =>
      obtain ⟨cf, hcf_e, _, _⟩ := exists_critCopy_with_level I.loopless horient (P.f_link 0)
        (r := 0) (by omega) (by omega) (fun h => by omega) (fun h => by omega)
      have hlt := critCopy_lt_one_of_unsat hM'_stab.toFractional
        (inc_left_of_isLink (P.f_link 0)) hunsat0 hcf_e
      have hlink' := (critCopyInstance_isLink I C orient).mpr (hcf_e.symm ▸ P.f_link 0)
      rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint
        hM'_stab hlink' hlt with ⟨hs0, _⟩ | ⟨hs1, _⟩
      · have := (isSaturated_metaProjection_iff I.graph critCopyProj M' (P.v 0)).mpr hs0
        rw [isSaturated_iff] at this; linarith
      · have h0last : (0 : Fin (P.m + 1)) = Fin.last P.m := Fin.ext (by simp [hm])
        rw [h0last] at hs1
        have := (isSaturated_metaProjection_iff I.graph critCopyProj M'
          (P.u (Fin.last P.m))).mpr hs1
        rw [isSaturated_iff] at this; linarith
    | succ k =>
      have h0lt : 0 < P.m := by omega
      have hex : ∀ i : Fin P.m, ∃ c : CritCopy I.graph C orient, c.1.1 = P.e i ∧ 0 < M' c :=
        fun i => exists_pos_critCopy hM'_stab.toFractional.nonneg (P.e_pos i)
      let c : Fin P.m → CritCopy I.graph C orient := fun i => (hex i).choose
      have hce : ∀ i, (c i).1.1 = P.e i := fun i => (hex i).choose_spec.1
      have hcpos : ∀ i, 0 < M' (c i) := fun i => (hex i).choose_spec.2
      let i0 : Fin P.m := ⟨0, h0lt⟩
      let ilast : Fin P.m := ⟨P.m - 1, by omega⟩
      have hi0_cast : i0.castSucc = 0 := Fin.ext rfl
      have hilast_succ : ilast.succ = Fin.last P.m := Fin.ext (by dsimp [ilast]; omega)
      have hunsat0' :
          vertexLoad I.graph (metaProjection critCopyProj M') (P.v i0.castSucc) < 1 := by
        rwa [hi0_cast]
      have hunsatM' :
          vertexLoad I.graph (metaProjection critCopyProj M') (P.u ilast.succ) < 1 := by
        rwa [hilast_succ]
      have ⟨hc0_le, hc0_eq⟩ := claim_popmax_c4 horient hM'_stab
        (P.f_link i0.castSucc) (P.e_link i0) (P.e_ne_f_left i0) hunsat0' (hce i0) (hcpos i0)
      have ⟨hcM_ge, hcM_eq⟩ := claim_popmax_c6 horient hM'_stab
        (P.e_link ilast) (P.f_link ilast.succ) (P.e_ne_f_right ilast) hunsatM'
        (hce ilast) (hcpos ilast)
      have hbnd0 : 1 ≤ I.vote (P.u i0.castSucc) (some (P.e i0)) (some (P.f i0.castSucc)) -
          2 * (critLevel orient (P.v i0.succ) (c i0) : ℝ) := by
        by_cases h0 : critLevel orient (P.v i0.succ) (c i0) = 0
        · rw [hc0_eq h0, h0]; norm_num
        · have hle : (critLevel orient (P.v i0.succ) (c i0) : ℝ) ≤ -1 := by
            have : critLevel orient (P.v i0.succ) (c i0) ≤ -1 := by omega
            exact_mod_cast this
          linarith [I.vote_ge_neg_one (P.u i0.castSucc) (some (P.e i0)) (some (P.f i0.castSucc))]
      have hbndM : 1 ≤ I.vote (P.v ilast.succ) (some (P.e ilast)) (some (P.f ilast.succ)) +
          2 * (critLevel orient (P.v ilast.succ) (c ilast) : ℝ) := by
        by_cases h0 : critLevel orient (P.v ilast.succ) (c ilast) = 0
        · rw [hcM_eq h0, h0]; norm_num
        · have hge : (1 : ℝ) ≤ (critLevel orient (P.v ilast.succ) (c ilast) : ℝ) := by
            have : 1 ≤ critLevel orient (P.v ilast.succ) (c ilast) := by omega
            exact_mod_cast this
          linarith [I.vote_ge_neg_one (P.v ilast.succ) (some (P.e ilast)) (some (P.f ilast.succ))]
      cases k with
      | zero =>
        rw [P.voteSum_eq]
        have hi_eq : i0 = ilast := Fin.ext (by dsimp [i0, ilast]; omega)
        have hsum1 : ∑ i : Fin P.m,
            (I.vote (P.u i.castSucc) (some (P.e i)) (some (P.f i.castSucc)) +
             I.vote (P.v i.succ) (some (P.e i)) (some (P.f i.succ))) =
            I.vote (P.u i0.castSucc) (some (P.e i0)) (some (P.f i0.castSucc)) +
            I.vote (P.v ilast.succ) (some (P.e ilast)) (some (P.f ilast.succ)) := by
          rw [Finset.sum_eq_single i0]
          · rw [hi_eq]
          · intro b _ hb; exact absurd (Fin.ext (by dsimp [i0]; omega)) hb
          · intro h; exact absurd (Finset.mem_univ i0) h
        rw [hsum1]
        have hlev_eq : critLevel orient (P.v i0.succ) (c i0) =
            critLevel orient (P.v ilast.succ) (c ilast) := by rw [hi_eq]
        rw [hlev_eq] at hbnd0
        linarith
      | succ r =>
        rw [P.voteSum_eq, Finset.sum_add_distrib]
        have hmeq : P.m = (r + 1) + 1 := by omega
        have hU_split : ∑ i : Fin P.m,
            I.vote (P.u i.castSucc) (some (P.e i)) (some (P.f i.castSucc)) =
            I.vote (P.u i0.castSucc) (some (P.e i0)) (some (P.f i0.castSucc)) +
            ∑ j : Fin (r + 1),
              I.vote (P.u ⟨j.val + 1, by omega⟩) (some (P.e ⟨j.val + 1, by omega⟩))
                (some (P.f ⟨j.val + 1, by omega⟩)) := by
          have h1 : ∑ i : Fin P.m,
              I.vote (P.u i.castSucc) (some (P.e i)) (some (P.f i.castSucc)) =
              ∑ i : Fin ((r + 1) + 1),
                I.vote (P.u ⟨i.val, by omega⟩) (some (P.e ⟨i.val, by omega⟩))
                  (some (P.f ⟨i.val, by omega⟩)) :=
            Fintype.sum_equiv (finCongr hmeq) _ _ fun _ => rfl
          rw [h1, Fin.sum_univ_succ]; rfl
        have hV_split : ∑ i : Fin P.m,
            I.vote (P.v i.succ) (some (P.e i)) (some (P.f i.succ)) =
            (∑ j : Fin (r + 1),
              I.vote (P.v ⟨j.val + 1, by omega⟩) (some (P.e ⟨j.val, by omega⟩))
                (some (P.f ⟨j.val + 1, by omega⟩))) +
            I.vote (P.v ilast.succ) (some (P.e ilast)) (some (P.f ilast.succ)) := by
          have h1 : ∑ i : Fin P.m, I.vote (P.v i.succ) (some (P.e i)) (some (P.f i.succ)) =
              ∑ i : Fin ((r + 1) + 1),
                I.vote (P.v ⟨i.val + 1, by omega⟩) (some (P.e ⟨i.val, by omega⟩))
                  (some (P.f ⟨i.val + 1, by omega⟩)) :=
            Fintype.sum_equiv (finCongr hmeq) _ _ fun _ => rfl
          rw [h1, Fin.sum_univ_castSucc]
          congr 1
          simp only [Fin.val_last, ilast, Fin.succ_mk]
          have hr1 : r + 1 = P.m - 1 := by omega
          congr!
        let g : Fin (r + 2) → ℝ := fun j =>
          (critLevel orient (P.v ⟨j.val + 1, by omega⟩) (c ⟨j.val, by omega⟩) : ℝ)
        have hstep : ∑ j : Fin (r + 1), 2 * (g j.succ - g j.castSucc) ≤
            ∑ j : Fin (r + 1),
              (I.vote (P.v ⟨j.val + 1, by omega⟩) (some (P.e ⟨j.val, by omega⟩))
                (some (P.f ⟨j.val + 1, by omega⟩)) +
               I.vote (P.u ⟨j.val + 1, by omega⟩) (some (P.e ⟨j.val + 1, by omega⟩))
                (some (P.f ⟨j.val + 1, by omega⟩))) :=
          Finset.sum_le_sum fun j _ =>
            claim_popmax_potential_step horient hM'_stab
              (P.e_link ⟨j.val, by omega⟩) (P.f_link ⟨j.val + 1, by omega⟩)
              (P.e_link ⟨j.val + 1, by omega⟩)
              (P.e_ne_f_right ⟨j.val, by omega⟩) (P.e_ne_f_left ⟨j.val + 1, by omega⟩)
              (hce ⟨j.val, by omega⟩) (hcpos ⟨j.val, by omega⟩)
              (hce ⟨j.val + 1, by omega⟩) (hcpos ⟨j.val + 1, by omega⟩)
        rw [← Finset.mul_sum, sum_fin_diff_telescope_crit (r + 1) g,
          Finset.sum_add_distrib] at hstep
        have hg0 : g 0 = (critLevel orient (P.v i0.succ) (c i0) : ℝ) := rfl
        have hgM : g (Fin.last (r + 1)) = (critLevel orient (P.v ilast.succ) (c ilast) : ℝ) := by
          dsimp only [g, Fin.val_last]
          have he1 : (⟨r + 1, by omega⟩ : Fin P.m) = ilast := Fin.ext (by dsimp [ilast]; omega)
          have hv1 : (⟨r + 1 + 1, by omega⟩ : Fin (P.m + 1)) = ilast.succ :=
            Fin.ext (by dsimp [ilast]; omega)
          rw [he1, hv1]
        rw [hg0, hgM] at hstep
        rw [hU_split, hV_split]
        linarith
  | mn P =>
    change 0 ≤ P.voteSum (I := I)
    have hm := P.hm
    have hex : ∀ i : Fin P.m, ∃ c : CritCopy I.graph C orient, c.1.1 = P.e i ∧ 0 < M' c :=
      fun i => exists_pos_critCopy hM'_stab.toFractional.nonneg (P.e_pos i)
    let c : Fin P.m → CritCopy I.graph C orient := fun i => (hex i).choose
    have hce : ∀ i, (c i).1.1 = P.e i := fun i => (hex i).choose_spec.1
    have hcpos : ∀ i, 0 < M' (c i) := fun i => (hex i).choose_spec.2
    let i0 : Fin P.m := ⟨0, hm⟩
    let ilast : Fin P.m := ⟨P.m - 1, by omega⟩
    have hunsatEnd : vertexLoad I.graph (metaProjection critCopyProj M') P.wEnd < 1 :=
      crit_unsat_of_phi_none_pos hφ (inc_right_of_isLink P.f_link_last) P.phi_end
    have h0_le : (critLevel orient (P.v i0) (c i0) : ℝ) ≤ 0 := by
      exact_mod_cast claim_popmax_c5 horient hN_crit hφ (P.e_link i0) P.phi_start (hce i0)
    have ⟨hcEnd_ge, hcEnd_eq⟩ := claim_popmax_c6 horient hM'_stab
      (P.e_link ilast) P.f_link_last (P.e_ne_f_left ilast) hunsatEnd (hce ilast) (hcpos ilast)
    have hbndEnd : 1 ≤ I.vote (P.v ilast) (some (P.e ilast)) (some (P.f ilast)) +
        2 * (critLevel orient (P.v ilast) (c ilast) : ℝ) := by
      by_cases h0 : critLevel orient (P.v ilast) (c ilast) = 0
      · rw [hcEnd_eq h0, h0]; norm_num
      · have hge : (1 : ℝ) ≤ (critLevel orient (P.v ilast) (c ilast) : ℝ) := by
          have : 1 ≤ critLevel orient (P.v ilast) (c ilast) := by omega
          exact_mod_cast this
        linarith [I.vote_ge_neg_one (P.v ilast) (some (P.e ilast)) (some (P.f ilast))]
    rw [P.voteSum_eq]
    have hmeq : P.m = (P.m - 1) + 1 := by omega
    have hsplit : ∑ i : Fin P.m, I.vote (P.v i) (some (P.e i)) (some (P.f i)) =
        (∑ i : Fin (P.m - 1),
          I.vote (P.v ⟨i.val, by omega⟩) (some (P.e ⟨i.val, by omega⟩))
            (some (P.f ⟨i.val, by omega⟩))) +
        I.vote (P.v ilast) (some (P.e ilast)) (some (P.f ilast)) := by
      have h1 : ∑ i : Fin P.m, I.vote (P.v i) (some (P.e i)) (some (P.f i)) =
          ∑ i : Fin ((P.m - 1) + 1),
            I.vote (P.v ⟨i.val, by omega⟩) (some (P.e ⟨i.val, by omega⟩))
              (some (P.f ⟨i.val, by omega⟩)) :=
        Fintype.sum_equiv (finCongr hmeq) _ _ fun _ => rfl
      rw [h1, Fin.sum_univ_castSucc]; rfl
    rw [hsplit]
    let g : Fin ((P.m - 1) + 1) → ℝ := fun i =>
      (critLevel orient (P.v ⟨i.val, by omega⟩) (c ⟨i.val, by omega⟩) : ℝ)
    have hstep : ∑ i : Fin (P.m - 1), 2 * (g i.succ - g i.castSucc) ≤
        ∑ i : Fin (P.m - 1),
          (I.vote (P.v ⟨i.val, by omega⟩) (some (P.e ⟨i.val, by omega⟩))
            (some (P.f ⟨i.val, by omega⟩)) +
           I.vote (P.u ⟨i.val + 1, by omega⟩) (some (P.e ⟨i.val + 1, by omega⟩))
            (some (P.f ⟨i.val, by omega⟩))) :=
      Finset.sum_le_sum fun i _ =>
        claim_popmax_potential_step horient hM'_stab
          (P.e_link ⟨i.val, by omega⟩) (P.f_link_mid i) (P.e_link ⟨i.val + 1, by omega⟩)
          (P.e_ne_f_left ⟨i.val, by omega⟩) (P.e_ne_f_right i)
          (hce ⟨i.val, by omega⟩) (hcpos ⟨i.val, by omega⟩)
          (hce ⟨i.val + 1, by omega⟩) (hcpos ⟨i.val + 1, by omega⟩)
    rw [← Finset.mul_sum, sum_fin_diff_telescope_crit (P.m - 1) g, Finset.sum_add_distrib] at hstep
    have hg0 : g 0 = (critLevel orient (P.v i0) (c i0) : ℝ) := rfl
    have hgLast : g (Fin.last (P.m - 1)) = (critLevel orient (P.v ilast) (c ilast) : ℝ) := rfl
    rw [hg0, hgLast] at hstep
    linarith

private lemma crit_list_sum_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- **Theorem 4 (`thm:popcrit`, parameterized by any stable half-matching `M'` of `I'`,
`main.tex:601-603`)**: if a critical fractional-matching exists for `(I.graph, C)`, then the
projection `M = metaProjection critCopyProj M'` is a half-integral, extra-popular critical
fractional-matching (hence also a popular critical fractional-matching). -/
theorem thm_popcrit_of_stable [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (C : Finset V)
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : CritCopy I.graph C orient → ℝ} [Fintype (CritCopy I.graph C orient)]
    (hM'_half : IsHalfMatching (critCopyInstance I C orient).graph M')
    (hM'_stab : (critCopyInstance I C orient).toRoommatesInstance.IsWeaklyStable M')
    (hex : ∃ N₀, IsCriticalMatching I.graph C N₀) :
    let M := metaProjection critCopyProj M'
    IsHalfMatching I.graph M ∧
    I.IsExtraPopularCritical C M ∧
    I.IsPopularCritical C M := by
  let M := metaProjection critCopyProj M'
  have hM_half : IsHalfMatching I.graph M :=
    isHalfMatching_metaProjection I.graph critCopyProj hM'_half
  have hM_crit : IsCriticalMatching I.graph C M :=
    popCrit_isCritical_of_stable I C horient hM'_half hM'_stab hex
  have hExtra : I.IsExtraPopularCritical C M := by
    refine ⟨hM_crit, fun N hN φ hφ => ?_⟩
    obtain ⟨Ls, hpos, hdelta, _⟩ := exists_sensiblePairing_walkDecomposition I hφ.toNoSens4
    rw [hdelta]
    exact crit_list_sum_nonneg Ls (fun p => p.1 * p.2.voteSum (I := I)) fun p hp =>
      mul_nonneg (le_of_lt (hpos p hp))
        (crit_altWalk_voteSum_nonneg horient hM'_stab hN hφ p.2)
  exact ⟨hM_half, hExtra, hExtra.isPopularCritical⟩

/-- **Theorem 4 (`thm:popcrit`, `main.tex:601-603`)**: whenever a finite strict roommates instance
admits a critical fractional-matching for `C`, it admits a half-integral extra-popular (hence
popular) critical fractional-matching, constructed via Tan's algorithm on `critCopyInstance`.
See `PolyTime.lean` for polynomial-time computability. -/
theorem thm_popcrit [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (C : Finset V)
    (hex : ∃ N₀, IsCriticalMatching I.graph C N₀) :
    ∃ M : E → ℝ,
      IsHalfMatching I.graph M ∧
      I.IsExtraPopularCritical C M ∧
      I.IsPopularCritical C M := by
  classical
  let orient : E → V := fun e => (I.graph.exists_isLink e).choose
  have horient : ∀ e, I.graph.Inc e (orient e) := fun e =>
    inc_left_of_isLink (I.graph.exists_isLink e).choose_spec.choose_spec
  let I' := critCopyInstance I C orient
  let M' := tanHalfMatching I'
  exact ⟨metaProjection critCopyProj M',
    thm_popcrit_of_stable I C horient
      (tanHalfMatching_isHalfMatching I')
      (tanHalfMatching_isWeaklyStable I') hex⟩

end Claim3AndTheorem4

end Papers.arxiv_2409_16173
