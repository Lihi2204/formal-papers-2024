module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Lotfi, Ian McQuillan, Steven Rayan, "A
   Graph-Based Classical and Quantum Approach to Deterministic L-System Inference",
   arXiv:2411.19906, https://arxiv.org/abs/2411.19906. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2411_19906.LSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Characteristic Graph of D0LII, MIS Equivalence, and Classical Solver

This module formalizes Section 3 (`def-encode-l-MIS-SAT`, `main.tex:252–379`), Algorithm 3
(`alg:opt-2`, `main.tex:575–597`), and the bijection remark in Section 6 (`main.tex:708`) of
Lotfi, McQuillan, and Rayan, *"A Graph-Based Classical and Quantum Approach to Deterministic
L-System Inference"* (`arXiv:2411.19906`).

## Main definitions

* `Papers.arxiv_2411_19906.CharVertex`: vertex `(i, j, s, e)` of the characteristic graph `G_θ`
  satisfying the four boundary conditions of `main.tex:257–273`.
* `Papers.arxiv_2411_19906.charGraph`: the simple undirected characteristic graph `G_θ`
  (`main.tex:274–293`).
* `Papers.arxiv_2411_19906.targetSize`: target MIS cardinality `k = ∑_{i=0}^{m-1} |w_i|`.
* `Papers.arxiv_2411_19906.activeAlphabet`, `Papers.arxiv_2411_19906.extractedProductions`:
  alphabet `V` and production set `P` extracted from an independent set `I` (`main.tex:376–377`).
* `Papers.arxiv_2411_19906.classicalD0LSolver`: Algorithm 3 (`alg:opt-2`, `main.tex:575–597`).

## Main results

* `Papers.arxiv_2411_19906.exists_d0l_compatible_iff_exists_mis`: Theorem 3.1 (`MIS-encoding`,
  `main.tex:296–301`), repaired with the sharp empty-word propagation condition
  `∀ i < m, w_i = ε → w_{i+1} = ε`.
* `Papers.arxiv_2411_19906.extractedD0L_compatible_of_alphabet_closed`,
  `Papers.arxiv_2411_19906.extractedPartialD0L_compatible`: Corollary 3.2
  (`MIS-encoding-cor-1`, `main.tex:373–379`) in both exact alphabet-closed and general partial
  forms.
* `Papers.arxiv_2411_19906.d0lCompatEquivMis`: bijection between compatible D0L-systems (on an
  active alphabet) and MISs of size `k` (`main.tex:708`).
* `Papers.arxiv_2411_19906.classicalD0LSolver_sound`,
  `Papers.arxiv_2411_19906.classicalD0LSolver_isSome_iff`: correctness of Algorithm 3.
* `Papers.arxiv_2411_19906.mis_encoding_counterexample_empty_word`,
  `Papers.arxiv_2411_19906.mis_encoding_cor1_counterexample_new_symbol`: compiling
  counterexamples for the clarified hypotheses recorded in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2411_19906

universe u

/-! ### Vertices and edges of the characteristic graph `G_θ` -/

/-- A vertex `(i, j, start, end)` of the characteristic graph `G_θ` (`main.tex:255–275`), using
0-based `step : Fin m` for `0 ≤ i < m`, 0-based `pos : Fin |w_i|` for `1 ≤ j ≤ |w_i|`, and
1-based slice bounds `1 ≤ startIdx ≤ endIdx ≤ |w_{i+1}| + 1`. -/
structure CharVertex {V : Type u} {m : ℕ} (θ : Fin (m + 1) → List V) where
  /-- Transition index `0 ≤ i < m`. -/
  step : Fin m
  /-- Character position `0 ≤ j - 1 < |w_i|` within `w_i`. -/
  pos : Fin (θ step.castSucc).length
  /-- 1-based inclusive start index in `w_{i+1}`. -/
  startIdx : ℕ
  /-- 1-based exclusive end index in `w_{i+1}`. -/
  endIdx : ℕ
  /-- Lower bound `1 ≤ startIdx`. -/
  hstart_ge : 1 ≤ startIdx
  /-- Ordering `startIdx ≤ endIdx`. -/
  hstart_le_end : startIdx ≤ endIdx
  /-- Upper bound `endIdx ≤ |w_{i+1}| + 1`. -/
  hend_le : endIdx ≤ (θ step.succ).length + 1
  /-- Boundary condition for `j = 1`: `startIdx = 1` (`main.tex:259, 263`). -/
  hfirst : pos.val = 0 → startIdx = 1
  /-- Boundary condition for `j = |w_i|`: `endIdx = |w_{i+1}| + 1` (`main.tex:259, 267`). -/
  hlast : pos.val + 1 = (θ step.castSucc).length → endIdx = (θ step.succ).length + 1

namespace CharVertex

variable {V : Type u} {m : ℕ} {θ : Fin (m + 1) → List V}

@[ext]
theorem ext {v w : CharVertex θ} (hstep : v.step = w.step)
    (hpos : v.pos.val = w.pos.val) (hstart : v.startIdx = w.startIdx)
    (hend : v.endIdx = w.endIdx) : v = w := by
  cases v with
  | mk sv pv s₁ e₁ _ _ _ _ _ =>
    cases w with
    | mk sw pw s₂ e₂ _ _ _ _ _ =>
      dsimp at hstep hpos hstart hend
      subst hstep hstart hend
      have hp : pv = pw := Fin.ext hpos
      subst hp
      rfl

/-- The predecessor character `w_i[j]` at vertex `v`. -/
def symbol (v : CharVertex θ) : V :=
  (θ v.step.castSucc)[v.pos]

/-- The candidate successor substring `w_{i+1}[start:end]` at vertex `v`. -/
def substring (v : CharVertex θ) : List V :=
  slice (θ v.step.succ) v.startIdx v.endIdx

/-- The clique index `(i, j)` of vertex `v` as a dependent pair. -/
def cliqueIdx (v : CharVertex θ) : (i : Fin m) × Fin (θ i.castSucc).length :=
  ⟨v.step, v.pos⟩

theorem step_eq_of_cliqueIdx_eq {v : CharVertex θ} {i : Fin m} {j : Fin (θ i.castSucc).length}
    (h : v.cliqueIdx = ⟨i, j⟩) : v.step = i :=
  congrArg Sigma.fst h

theorem pos_val_eq_of_cliqueIdx_eq {v : CharVertex θ} {i : Fin m} {j : Fin (θ i.castSucc).length}
    (h : v.cliqueIdx = ⟨i, j⟩) : v.pos.val = j.val := by
  cases v with
  | mk sv pv _ _ _ _ _ _ _ =>
    dsimp [cliqueIdx] at h
    rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hpv⟩
    cases eq_of_heq hpv
    rfl

theorem symbol_eq_of_cliqueIdx_eq {v : CharVertex θ} {i : Fin m} {j : Fin (θ i.castSucc).length}
    (h : v.cliqueIdx = ⟨i, j⟩) : v.symbol = (θ i.castSucc)[j] := by
  cases v with
  | mk sv pv _ _ _ _ _ _ _ =>
    dsimp [cliqueIdx] at h
    rcases Sigma.mk.inj_iff.1 h with ⟨rfl, hpv⟩
    cases eq_of_heq hpv
    rfl

theorem symbol_eq_of_cliqueIdx_eq_vertex {v w : CharVertex θ} (h : v.cliqueIdx = w.cliqueIdx) :
    v.symbol = w.symbol :=
  symbol_eq_of_cliqueIdx_eq h

theorem symbol_eq_getElem_cliqueIdx (v : CharVertex θ) :
    v.symbol = (θ v.cliqueIdx.1.castSucc)[v.cliqueIdx.2] := by rfl

theorem cliqueIdx_eq_mk_iff {v : CharVertex θ} {i : Fin m} {j : Fin (θ i.castSucc).length} :
    v.cliqueIdx = ⟨i, j⟩ ↔ v.step = i ∧ v.pos.val = j.val := by
  constructor
  · intro h; exact ⟨step_eq_of_cliqueIdx_eq h, pos_val_eq_of_cliqueIdx_eq h⟩
  · rintro ⟨hs, hp⟩
    cases v with
    | mk sv pv _ _ _ _ _ _ _ =>
      dsimp only at hs hp
      subst hs
      exact congrArg (Sigma.mk sv) (Fin.ext hp)

theorem cliqueIdx_eq_iff {v w : CharVertex θ} :
    v.cliqueIdx = w.cliqueIdx ↔ v.step = w.step ∧ v.pos.val = w.pos.val :=
  cliqueIdx_eq_mk_iff

theorem pos_val_eq_of_cliqueIdx_eq_vertex {v w : CharVertex θ} (h : v.cliqueIdx = w.cliqueIdx) :
    v.pos.val = w.pos.val :=
  pos_val_eq_of_cliqueIdx_eq h

theorem substring_eq_slice (v : CharVertex θ) :
    v.substring = slice (θ v.step.succ) v.startIdx v.endIdx := by rfl

theorem mem_succ_of_mem_substring {v : CharVertex θ} {a : V} (ha : a ∈ v.substring) :
    a ∈ θ v.step.succ :=
  mem_of_mem_slice ha

instance instDecidableEq : DecidableEq (CharVertex θ) := fun v w ↦
  decidable_of_iff
    (v.step = w.step ∧ v.pos.val = w.pos.val ∧ v.startIdx = w.startIdx ∧ v.endIdx = w.endIdx)
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ext h1 h2 h3 h4,
     fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

instance instFintype : Fintype (CharVertex θ) := by
  let Raw := (i : Fin m) × Fin (θ i.castSucc).length ×
    Fin ((θ i.succ).length + 1) × Fin ((θ i.succ).length + 1)
  let valid : Raw → Prop := fun p ↦
    p.2.2.1.val ≤ p.2.2.2.val ∧
      (p.2.1.val = 0 → p.2.2.1.val = 0) ∧
      (p.2.1.val + 1 = (θ p.1.castSucc).length → p.2.2.2.val = (θ p.1.succ).length)
  have : DecidablePred valid := fun p ↦ by dsimp only [valid]; infer_instance
  refine Fintype.ofEquiv { p : Raw // valid p }
    { toFun := fun p ↦
        { step := p.1.1
          pos := p.1.2.1
          startIdx := p.1.2.2.1.val + 1
          endIdx := p.1.2.2.2.val + 1
          hstart_ge := by omega
          hstart_le_end := by have := p.2.1; omega
          hend_le := by have := p.1.2.2.2.isLt; omega
          hfirst := fun h ↦ by have := p.2.2.1 h; omega
          hlast := fun h ↦ by have := p.2.2.2 h; omega }
      invFun := fun v ↦
        have hs : v.startIdx - 1 < (θ v.step.succ).length + 1 := by
          have := v.hstart_ge; have := v.hstart_le_end; have := v.hend_le; omega
        have he : v.endIdx - 1 < (θ v.step.succ).length + 1 := by
          have := v.hstart_ge; have := v.hstart_le_end; have := v.hend_le; omega
        have hle : v.startIdx - 1 ≤ v.endIdx - 1 := by
          have := v.hstart_ge; have := v.hstart_le_end; omega
        ⟨⟨v.step, v.pos, ⟨v.startIdx - 1, hs⟩, ⟨v.endIdx - 1, he⟩⟩,
          ⟨hle,
           fun h ↦ by dsimp only at h ⊢; have := v.hfirst h; omega,
           fun h ↦ by dsimp only at h ⊢; have := v.hlast h; omega⟩⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        rcases p with ⟨⟨i, j, ⟨s, hs⟩, ⟨e, he⟩⟩, hp⟩
        rfl
      right_inv := fun v ↦ by
        dsimp only
        refine ext rfl rfl ?_ ?_
        · dsimp only; have := v.hstart_ge; omega
        · dsimp only; have := v.hstart_ge; have := v.hstart_le_end; omega }

end CharVertex

/-- Target MIS cardinality `k = ∑_{i=0}^{m-1} |w_i|` (`main.tex:299`). -/
def targetSize {V : Type u} {m : ℕ} (θ : Fin (m + 1) → List V) : ℕ :=
  ∑ i : Fin m, (θ i.castSucc).length

/-- The characteristic graph `G_θ` of a sequence `θ = (w_0, …, w_m)` (`main.tex:274–293`):
two distinct vertices `v ≠ w` are adjacent iff they lie in the same clique `G_{i,j}`, OR share
the same predecessor symbol with distinct substrings (Condition 1), OR sit at consecutive
positions `(i, j)` and `(i, j+1)` with mismatched boundaries `e_1 ≠ s_2` (Condition 2). -/
def charGraph {V : Type u} {m : ℕ} (θ : Fin (m + 1) → List V) :
    SimpleGraph (CharVertex θ) where
  Adj v w :=
    v ≠ w ∧
      (v.cliqueIdx = w.cliqueIdx ∨
        (v.symbol = w.symbol ∧ v.substring ≠ w.substring) ∨
        (v.step = w.step ∧ w.pos.val = v.pos.val + 1 ∧ v.endIdx ≠ w.startIdx) ∨
        (w.step = v.step ∧ v.pos.val = w.pos.val + 1 ∧ w.endIdx ≠ v.startIdx))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with hc | ⟨hsym, hsub⟩ | h2 | h2'
    · exact Or.inl hc.symm
    · exact Or.inr (Or.inl ⟨hsym.symm, hsub.symm⟩)
    · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inr (Or.inr (Or.inl h2'))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem charGraph_adj_iff {V : Type u} {m : ℕ} {θ : Fin (m + 1) → List V}
    {v w : CharVertex θ} :
    (charGraph θ).Adj v w ↔
      v ≠ w ∧
        (v.cliqueIdx = w.cliqueIdx ∨
          (v.symbol = w.symbol ∧ v.substring ≠ w.substring) ∨
          (v.step = w.step ∧ w.pos.val = v.pos.val + 1 ∧ v.endIdx ≠ w.startIdx) ∨
          (w.step = v.step ∧ v.pos.val = w.pos.val + 1 ∧ w.endIdx ≠ v.startIdx)) :=
  Iff.rfl

instance instDecidableRelCharGraphAdj {V : Type u} [DecidableEq V] {m : ℕ}
    (θ : Fin (m + 1) → List V) : DecidableRel (charGraph θ).Adj := fun _ _ ↦
  decidable_of_iff _ charGraph_adj_iff.symm

/-! ### Clique partition upper bound `|I| ≤ k` -/

theorem card_cliqueIdx_eq_targetSize {V : Type u} {m : ℕ} (θ : Fin (m + 1) → List V) :
    Fintype.card ((i : Fin m) × Fin (θ i.castSucc).length) = targetSize θ := by
  simp [targetSize]

/-- Because each `G_{i,j}` is a complete subgraph, `CharVertex.cliqueIdx` is injective on every
independent set of `charGraph θ`. -/
theorem injOn_cliqueIdx_of_isIndepSet {V : Type u} {m : ℕ} {θ : Fin (m + 1) → List V}
    {I : Finset (CharVertex θ)} (hI : (charGraph θ).IsIndepSet (I : Set (CharVertex θ))) :
    Set.InjOn CharVertex.cliqueIdx (I : Set (CharVertex θ)) := by
  intro v hv w hw hEq
  by_contra hne
  exact hI hv hw hne (charGraph_adj_iff.2 ⟨hne, Or.inl hEq⟩)

/-- Every independent set of `G_θ` has size at most `k = ∑_{i=0}^{m-1} |w_i|` (`main.tex:304`). -/
theorem card_le_targetSize_of_isIndepSet {V : Type u} {m : ℕ} {θ : Fin (m + 1) → List V}
    {I : Finset (CharVertex θ)} (hI : (charGraph θ).IsIndepSet (I : Set (CharVertex θ))) :
    I.card ≤ targetSize θ := by
  classical
  have hinj := injOn_cliqueIdx_of_isIndepSet hI
  calc I.card = (I.image CharVertex.cliqueIdx).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card ((i : Fin m) × Fin (θ i.castSucc).length) := Finset.card_le_univ _
    _ = targetSize θ := card_cliqueIdx_eq_targetSize θ

/-- An independent set of `G_θ` of size `k` is automatically a maximum independent set. -/
theorem isMaximumIndepSet_of_card_eq_targetSize {V : Type u} {m : ℕ} {θ : Fin (m + 1) → List V}
    {I : Finset (CharVertex θ)} (hI : (charGraph θ).IsIndepSet (I : Set (CharVertex θ)))
    (hcard : I.card = targetSize θ) :
    (charGraph θ).IsMaximumIndepSet I :=
  ⟨hI, fun _ hT ↦ hcard ▸ card_le_targetSize_of_isIndepSet hT⟩

/-- Every independent set `I` of size `k` picks a unique vertex `I_{i,j}` from each clique
`G_{i,j}` (`main.tex:336`). -/
theorem existsUnique_mem_of_isIndepSet_of_card_eq {V : Type u} {m : ℕ}
    {θ : Fin (m + 1) → List V} {I : Finset (CharVertex θ)}
    (hI : (charGraph θ).IsIndepSet (I : Set (CharVertex θ))) (hcard : I.card = targetSize θ)
    (i : Fin m) (j : Fin (θ i.castSucc).length) :
    ∃! v : CharVertex θ, v ∈ I ∧ v.cliqueIdx = ⟨i, j⟩ := by
  classical
  have hinj := injOn_cliqueIdx_of_isIndepSet hI
  have himg_card : (I.image CharVertex.cliqueIdx).card =
      Fintype.card ((r : Fin m) × Fin (θ r.castSucc).length) := by
    rw [Finset.card_image_of_injOn hinj, hcard, card_cliqueIdx_eq_targetSize]
  have himg_eq : I.image CharVertex.cliqueIdx = Finset.univ :=
    Finset.eq_univ_of_card _ himg_card
  have hmem : (⟨i, j⟩ : (r : Fin m) × Fin (θ r.castSucc).length) ∈
      I.image CharVertex.cliqueIdx := by
    rw [himg_eq]; exact Finset.mem_univ _
  obtain ⟨v, hvI, hvidx⟩ := Finset.mem_image.1 hmem
  exact ⟨v, ⟨hvI, hvidx⟩, fun w ⟨hwI, hwidx⟩ ↦ hinj hwI hvI (hwidx.trans hvidx.symm)⟩

/-! ### Forward and backward constructions for Theorem 3.1 (`MIS-encoding`) -/

/-- Forward construction (`main.tex:312–315`): given a deterministic rule `h : V → List V` deriving
`θ`, the vertex of `G_θ` selected from clique `(i, j)` has `start = 1 + ∑_{r < j} |h(w_i[r])|`
and `end = start + |h(w_i[j])|`. -/
def vertexOfRule {V : Type u} {m : ℕ} {θ : Fin (m + 1) → List V}
    (h : V → List V) (hh : ∀ i : Fin m, θ i.succ = (θ i.castSucc).flatMap h)
    (i : Fin m) (j : Fin (θ i.castSucc).length) : CharVertex θ :=
  let prefLen := (((θ i.castSucc).map h).take j.val |>.map List.length).sum
  let curLen := (h (θ i.castSucc)[j]).length
  have htot : (((θ i.castSucc).map h).map List.length).sum = (θ i.succ).length := by
    rw [hh i, List.flatMap_def, List.length_flatten]
  have hsplit : ((θ i.castSucc).map h) =
      ((θ i.castSucc).map h).take j.val ++
        h (θ i.castSucc)[j] :: ((θ i.castSucc).map h).drop (j.val + 1) := by
    have hj : j.val < ((θ i.castSucc).map h).length := by simp
    have h1 := List.take_append_drop j.val ((θ i.castSucc).map h)
    have h2 : ((θ i.castSucc).map h).drop j.val =
        ((θ i.castSucc).map h)[j.val]'hj :: ((θ i.castSucc).map h).drop (j.val + 1) :=
      List.drop_eq_getElem_cons hj
    rw [h2, List.getElem_map] at h1
    exact h1.symm
  have hsum_eq : prefLen + curLen +
      (((θ i.castSucc).map h).drop (j.val + 1) |>.map List.length).sum = (θ i.succ).length := by
    have hlen := congrArg (fun l ↦ (l.map List.length).sum) hsplit
    rw [htot] at hlen
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hlen
    dsimp only [prefLen, curLen]
    omega
  { step := i
    pos := j
    startIdx := prefLen + 1
    endIdx := prefLen + 1 + curLen
    hstart_ge := by omega
    hstart_le_end := by omega
    hend_le := by omega
    hfirst := fun h0 ↦ by simp [prefLen, h0]
    hlast := fun hlast ↦ by
      have hdrop : ((θ i.castSucc).map h).drop (j.val + 1) = [] := by
        rw [List.drop_eq_nil_iff]
        simp [hlast]
      rw [hdrop] at hsum_eq
      simp at hsum_eq
      omega }

theorem vertexOfRule_substring {V : Type u} {m : ℕ} {θ : Fin (m + 1) → List V}
    (h : V → List V) (hh : ∀ i : Fin m, θ i.succ = (θ i.castSucc).flatMap h)
    (i : Fin m) (j : Fin (θ i.castSucc).length) :
    (vertexOfRule h hh i j).substring = h (θ i.castSucc)[j] := by
  have hxs := slice_flatten_getElem ((θ i.castSucc).map h) ⟨j.val, by simp⟩
  have hflat : ((θ i.castSucc).map h).flatten = θ i.succ := by
    rw [hh i, List.flatMap_def]
  simp only [Fin.getElem_fin, List.getElem_map] at hxs
  rw [CharVertex.substring_eq_slice]
  dsimp only [vertexOfRule]
  rw [← hflat]
  simpa only [Fin.getElem_fin] using hxs

/-- The independent set `I` of `G_θ` of size `k` induced by a compatible D0L rule `h`
(`main.tex:314`). -/
def indepSetOfRule {V : Type u} {m : ℕ} {θ : Fin (m + 1) → List V}
    (h : V → List V) (hh : ∀ i : Fin m, θ i.succ = (θ i.castSucc).flatMap h) :
    Finset (CharVertex θ) :=
  Finset.univ.image fun p : (i : Fin m) × Fin (θ i.castSucc).length ↦
    vertexOfRule h hh p.1 p.2

theorem indepSetOfRule_card {V : Type u} {m : ℕ} {θ : Fin (m + 1) → List V}
    (h : V → List V) (hh : ∀ i : Fin m, θ i.succ = (θ i.castSucc).flatMap h) :
    (indepSetOfRule h hh).card = targetSize θ := by
  rw [indepSetOfRule, Finset.card_image_of_injective]
  · exact card_cliqueIdx_eq_targetSize θ
  · intro p q hpq
    have hstep : p.1 = q.1 := congrArg CharVertex.step hpq
    have hpos : p.2.val = q.2.val := congrArg (fun v ↦ v.pos.val) hpq
    rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    dsimp at hstep hpos
    subst hstep
    exact congrArg (Sigma.mk i₁) (Fin.ext hpos)

private theorem vertexOfRule_endIdx_eq_next_startIdx {V : Type u} {m : ℕ}
    {θ : Fin (m + 1) → List V}
    (h : V → List V) (hh : ∀ i : Fin m, θ i.succ = (θ i.castSucc).flatMap h)
    (i : Fin m) (j₁ j₂ : Fin (θ i.castSucc).length) (hpos : j₂.val = j₁.val + 1) :
    (vertexOfRule h hh i j₁).endIdx = (vertexOfRule h hh i j₂).startIdx := by
  dsimp [vertexOfRule]
  have htake : ((θ i.castSucc).map h).take (j₁.val + 1) =
      ((θ i.castSucc).map h).take j₁.val ++ [h (θ i.castSucc)[j₁]] := by
    have hj : j₁.val < ((θ i.castSucc).map h).length := by simp
    rw [List.take_succ_eq_append_getElem hj, List.getElem_map]
    simp only [Fin.getElem_fin]
  rw [hpos, htake]
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    Fin.getElem_fin]
  omega

theorem indepSetOfRule_isIndepSet {V : Type u} {m : ℕ} {θ : Fin (m + 1) → List V}
    (h : V → List V) (hh : ∀ i : Fin m, θ i.succ = (θ i.castSucc).flatMap h) :
    (charGraph θ).IsIndepSet (indepSetOfRule h hh : Set (CharVertex θ)) := by
  intro v hv w hw hne hadj
  rw [Finset.mem_coe, indepSetOfRule, Finset.mem_image] at hv hw
  obtain ⟨⟨i₁, j₁⟩, -, rfl⟩ := hv
  obtain ⟨⟨i₂, j₂⟩, -, rfl⟩ := hw
  rcases (charGraph_adj_iff.1 hadj).2 with
    hcl | ⟨hsym, hsub⟩ | ⟨hstep, hpos, hne_idx⟩ | ⟨hstep, hpos, hne_idx⟩
  · have h1 : i₁ = i₂ := congrArg Sigma.fst hcl
    subst h1
    have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj_iff.1 hcl).2
    subst h2
    exact hne rfl
  · rw [vertexOfRule_substring, vertexOfRule_substring] at hsub
    exact hsub (congrArg h hsym)
  · dsimp [vertexOfRule] at hstep
    subst hstep
    exact hne_idx (vertexOfRule_endIdx_eq_next_startIdx h hh i₁ j₁ j₂ hpos)
  · dsimp [vertexOfRule] at hstep
    subst hstep
    exact hne_idx (vertexOfRule_endIdx_eq_next_startIdx h hh i₂ j₂ j₁ hpos)

/-- The active alphabet `V = { w_i[j] | 0 ≤ i < m, 1 ≤ j ≤ |w_i| }` appearing in the first `m`
words of `θ` (`main.tex:376, 558, 580`). -/
def activeAlphabet {V : Type u} [DecidableEq V] {m : ℕ} (θ : Fin (m + 1) → List V) : Finset V :=
  Finset.univ.image fun p : (i : Fin m) × Fin (θ i.castSucc).length ↦ (θ p.1.castSucc)[p.2]

theorem symbol_mem_activeAlphabet {V : Type u} [DecidableEq V] {m : ℕ}
    {θ : Fin (m + 1) → List V} (v : CharVertex θ) :
    v.symbol ∈ activeAlphabet θ :=
  Finset.mem_image.2 ⟨v.cliqueIdx, Finset.mem_univ _, rfl⟩

theorem getElem_mem_activeAlphabet {V : Type u} [DecidableEq V] {m : ℕ}
    (θ : Fin (m + 1) → List V) (p : (i : Fin m) × Fin (θ i.castSucc).length) :
    (θ p.1.castSucc)[p.2] ∈ activeAlphabet θ :=
  Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩

/-- The set of productions `P = { w_i[j] → w_{i+1}[s:e] | (i,j,s,e) ∈ I }` extracted from a
vertex subset `I ⊆ V(G_θ)` (`main.tex:337, 377`). -/
def extractedProductions {V : Type u} [DecidableEq V] {m : ℕ} (θ : Fin (m + 1) → List V)
    (I : Finset (CharVertex θ)) : Finset (V × List V) :=
  I.image fun v ↦ (v.symbol, v.substring)

/-- The partial 0L-system `(w_0, extractedProductions θ I)` constructed from `I`. -/
def extractedPartialLSystem {V : Type u} [DecidableEq V] {m : ℕ} (θ : Fin (m + 1) → List V)
    (I : Finset (CharVertex θ)) : LSystem V where
  axiomWord := θ 0
  productions := extractedProductions θ I

/-- For any independent set `I` of `G_θ`, `extractedPartialLSystem θ I` is a partial D0L-system. -/
theorem extractedPartialD0L_isPartialD0L {V : Type u} [DecidableEq V] {m : ℕ}
    {θ : Fin (m + 1) → List V} {I : Finset (CharVertex θ)}
    (hI : (charGraph θ).IsIndepSet (I : Set (CharVertex θ))) :
    (extractedPartialLSystem θ I).IsPartialD0L := by
  rw [LSystem.isPartialD0L_iff]
  intro a x y hx hy
  rw [extractedPartialLSystem, extractedProductions, Finset.mem_image] at hx hy
  obtain ⟨v, hvI, hv_eq⟩ := hx
  obtain ⟨w, hwI, hw_eq⟩ := hy
  rcases Prod.mk.inj hv_eq with ⟨hvsym, rfl⟩
  rcases Prod.mk.inj hw_eq with ⟨hwsym, rfl⟩
  by_contra hsub
  have hne : v ≠ w := fun h ↦ hsub (congrArg CharVertex.substring h)
  exact hI hvI hwI hne (charGraph_adj_iff.2 ⟨hne, Or.inr (Or.inl ⟨hvsym.trans hwsym.symm, hsub⟩)⟩)

/-- **Corollary 3.2 (`MIS-encoding-cor-1`, partial / ambient-alphabet form, `main.tex:373–379`)**:
given a sequence `θ = (w_0, …, w_m)` satisfying `∀ i < m, w_i = ε → w_{i+1} = ε` and an
independent set `I` of `G_θ` of size `k`, the extracted system `(θ 0, P)` is a partial D0L-system
on `V`, has a unique production for every symbol in `activeAlphabet θ`, and generates `θ`. -/
theorem extractedPartialD0L_compatible {V : Type u} [DecidableEq V] {m : ℕ}
    {θ : Fin (m + 1) → List V}
    (hEmpty : ∀ i : Fin m, θ i.castSucc = [] → θ i.succ = [])
    {I : Finset (CharVertex θ)}
    (hI : (charGraph θ).IsIndepSet (I : Set (CharVertex θ))) (hcard : I.card = targetSize θ) :
    (extractedPartialLSystem θ I).IsPartialD0L ∧
      (∀ a ∈ activeAlphabet θ, ∃! x : List V, (a, x) ∈ extractedProductions θ I) ∧
      (extractedPartialLSystem θ I).IsCompatible θ := by
  have hpart := extractedPartialD0L_isPartialD0L hI
  have hdom : ∀ a ∈ activeAlphabet θ, ∃! x : List V, (a, x) ∈ extractedProductions θ I := by
    intro a ha
    rw [activeAlphabet, Finset.mem_image] at ha
    obtain ⟨⟨i, j⟩, -, rfl⟩ := ha
    obtain ⟨v, ⟨hvI, hvidx⟩, -⟩ := existsUnique_mem_of_isIndepSet_of_card_eq hI hcard i j
    have hsym := CharVertex.symbol_eq_of_cliqueIdx_eq hvidx
    refine ⟨v.substring, Finset.mem_image.2 ⟨v, hvI, Prod.ext hsym rfl⟩, ?_⟩
    intro y hy
    exact hpart.unique hy (Finset.mem_image.2 ⟨v, hvI, Prod.ext hsym rfl⟩)
  refine ⟨hpart, hdom, (LSystem.isCompatible_iff _ _).2 ⟨rfl, fun i ↦ ?_⟩⟩
  by_cases hlen : (θ i.castSucc).length = 0
  · have hnil : θ i.castSucc = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil, hEmpty i hnil]
    exact (LSystem.derives_nil_iff _ _).2 rfl
  · have hpos : 0 < (θ i.castSucc).length := Nat.pos_of_ne_zero hlen
    choose v hv using fun j : Fin (θ i.castSucc).length ↦
      existsUnique_mem_of_isIndepSet_of_card_eq hI hcard i j
    have hv_step : ∀ j, (v j).step = i := fun j ↦ CharVertex.step_eq_of_cliqueIdx_eq (hv j).1.2
    have hv_pos : ∀ j, (v j).pos.val = j.val :=
      fun j ↦ CharVertex.pos_val_eq_of_cliqueIdx_eq (hv j).1.2
    have hv_sym : ∀ j, (v j).symbol = (θ i.castSucc)[j] :=
      fun j ↦ CharVertex.symbol_eq_of_cliqueIdx_eq (hv j).1.2
    have hv_sub : ∀ j, (v j).substring = slice (θ i.succ) (v j).startIdx (v j).endIdx := fun j ↦ by
      rw [CharVertex.substring_eq_slice, hv_step j]
    rw [LSystem.derives_iff]
    refine ⟨List.ofFn fun j : Fin (θ i.castSucc).length ↦ (v j).substring, List.length_ofFn, ?_, ?_⟩
    · intro j hj
      simp only [List.getElem_ofFn, extractedPartialLSystem, extractedProductions, Finset.mem_image]
      exact ⟨v ⟨j, hj⟩, (hv ⟨j, hj⟩).1.1, Prod.ext (hv_sym ⟨j, hj⟩) rfl⟩
    · symm
      have hlist : (List.ofFn fun j : Fin (θ i.castSucc).length ↦ (v j).substring) =
          List.ofFn fun j : Fin (θ i.castSucc).length ↦
            slice (θ i.succ) (v j).startIdx (v j).endIdx := by
        congr 1; funext j; exact hv_sub j
      rw [hlist]
      refine flatten_ofFn_slice (θ i.succ) (fun j ↦ (v j).startIdx) (fun j ↦ (v j).endIdx) hpos
        ((v ⟨0, hpos⟩).hfirst (hv_pos ⟨0, hpos⟩)) ?_ (fun j ↦ (v j).hstart_le_end) ?_
      · have hlast := (v ⟨(θ i.castSucc).length - 1, by omega⟩).hlast
          (by rw [hv_pos, hv_step]; dsimp only; omega)
        rw [hv_step] at hlast
        exact hlast
      · intro j hj
        by_contra hne_idx
        have hv1 := (hv ⟨j, by omega⟩).1.1
        have hv2 := (hv ⟨j + 1, hj⟩).1.1
        have hne_v : v ⟨j, by omega⟩ ≠ v ⟨j + 1, hj⟩ := by
          intro heq
          have hp := congrArg (fun u ↦ u.pos.val) heq
          rw [hv_pos, hv_pos] at hp
          dsimp only at hp
          omega
        exact hI hv1 hv2 hne_v (charGraph_adj_iff.2 ⟨hne_v, Or.inr (Or.inr (Or.inl
          ⟨(hv_step _).trans (hv_step _).symm, by rw [hv_pos, hv_pos], hne_idx⟩))⟩)

/-- Extract a total deterministic rule `h : V → List V` from an independent set `I` of `G_θ` of
size `k`, mapping active symbols to their unique extracted successor and inactive symbols to
`[]`. -/
noncomputable def extractedRule {V : Type u} [DecidableEq V] {m : ℕ}
    (θ : Fin (m + 1) → List V) (I : Finset (CharVertex θ)) (a : V) : List V :=
  if h : ∃ v ∈ I, v.symbol = a then h.choose.substring else []

private theorem extractedRule_eq_substring_of_mem {V : Type u} [DecidableEq V] {m : ℕ}
    {θ : Fin (m + 1) → List V} {I : Finset (CharVertex θ)}
    (hI : (charGraph θ).IsIndepSet (I : Set (CharVertex θ)))
    {v : CharVertex θ} (hv : v ∈ I) :
    extractedRule θ I v.symbol = v.substring := by
  have hpart := extractedPartialD0L_isPartialD0L hI
  unfold extractedRule
  split_ifs with hex
  · exact hpart.unique
      (Finset.mem_image.2 ⟨hex.choose, hex.choose_spec.1, Prod.ext hex.choose_spec.2 rfl⟩)
      (Finset.mem_image.2 ⟨v, hv, Prod.ext rfl rfl⟩)
  · exact (hex ⟨v, hv, rfl⟩).elim

private theorem extractedRule_step {V : Type u} [DecidableEq V] {m : ℕ}
    {θ : Fin (m + 1) → List V}
    (hEmpty : ∀ i : Fin m, θ i.castSucc = [] → θ i.succ = [])
    {I : Finset (CharVertex θ)}
    (hI : (charGraph θ).IsIndepSet (I : Set (CharVertex θ))) (hcard : I.card = targetSize θ)
    (i : Fin m) :
    θ i.succ = (θ i.castSucc).flatMap (extractedRule θ I) := by
  have hcomp := extractedPartialD0L_compatible hEmpty hI hcard
  obtain ⟨xs, hlen, hmem, hflat⟩ := (LSystem.derives_iff _ _ _).1 (hcomp.2.2.step i)
  rw [hflat, List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
  have hj : j < (θ i.castSucc).length := by omega
  rw [List.getElem_map]
  obtain ⟨v, hvI, hv_eq⟩ := Finset.mem_image.1 (hmem j hj)
  rcases Prod.mk.inj hv_eq with ⟨hvsym, hvsub⟩
  rw [← hvsym, extractedRule_eq_substring_of_mem hI hvI, hvsub]

/-- **Theorem 3.1 (`MIS-encoding`, functional/arbitrary-alphabet form, `main.tex:296–301`)**:
for any sequence `θ = (w_0, …, w_m)` over an alphabet `V` satisfying the empty-word propagation
condition `∀ i < m, w_i = ε → w_{i+1} = ε`, there exists a D0L rule `h : V → List V` generating
`θ` if and only if `G_θ` has a maximum independent set of size `k = ∑_{i=0}^{m-1} |w_i|`. -/
theorem exists_d0lRule_compatible_iff_exists_mis {V : Type u} {m : ℕ}
    {θ : Fin (m + 1) → List V}
    (hEmpty : ∀ i : Fin m, θ i.castSucc = [] → θ i.succ = []) :
    (∃ G : D0LRule V, G.IsCompatible θ) ↔
      ∃ I : Finset (CharVertex θ), (charGraph θ).IsMaximumIndepSet I ∧ I.card = targetSize θ := by
  classical
  constructor
  · rintro ⟨G, hG⟩
    have hstep := hG.step
    refine ⟨indepSetOfRule G.rule hstep,
      isMaximumIndepSet_of_card_eq_targetSize
        (indepSetOfRule_isIndepSet G.rule hstep) (indepSetOfRule_card G.rule hstep),
      indepSetOfRule_card G.rule hstep⟩
  · rintro ⟨I, hImis, hcard⟩
    refine ⟨⟨θ 0, extractedRule θ I⟩, (D0LRule.isCompatible_iff _ _).2
      ⟨rfl, extractedRule_step hEmpty hImis.isIndepSet hcard⟩⟩

/-- **Theorem 3.1 (`MIS-encoding`, finite-alphabet `LSystem` form, `main.tex:296–301`)**:
for a finite alphabet `V` and sequence `θ = (w_0, …, w_m)` over `V` satisfying
`∀ i < m, w_i = ε → w_{i+1} = ε`, there exists a D0L-system `G = (V, ω, P)` compatible with `θ`
iff `G_θ` has a maximum independent set of size `k = ∑_{i=0}^{m-1} |w_i|`. -/
theorem exists_d0l_compatible_iff_exists_mis {V : Type u} [Finite V] {m : ℕ}
    {θ : Fin (m + 1) → List V}
    (hEmpty : ∀ i : Fin m, θ i.castSucc = [] → θ i.succ = []) :
    (∃ G : LSystem V, G.IsD0L ∧ G.IsCompatible θ) ↔
      ∃ I : Finset (CharVertex θ), (charGraph θ).IsMaximumIndepSet I ∧ I.card = targetSize θ := by
  rw [LSystem.exists_isD0L_isCompatible_iff_exists_rule,
    ← exists_d0lRule_compatible_iff_exists_mis hEmpty]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨⟨θ 0, h⟩, (D0LRule.isCompatible_iff _ _).2 ⟨rfl, hh⟩⟩,
    fun ⟨G, hG⟩ ↦ ⟨G.rule, hG.step⟩⟩

/-- **Corollary 3.2 (`MIS-encoding-cor-1`, alphabet-closed total D0L form, `main.tex:373–379`)**:
when `∀ i < m, w_i = ε → w_{i+1} = ε` and every symbol appearing in `θ` (including `w_m`) belongs
to `V_act = { w_i[j] | 0 ≤ i < m, 1 ≤ j ≤ |w_i| }`, the extracted pair `(w_0, P)` restricts to a
total D0L-system on `V_act` that generates `θ`. -/
theorem extractedD0L_compatible_of_alphabet_closed {V : Type u} [DecidableEq V] {m : ℕ}
    {θ : Fin (m + 1) → List V}
    (hEmpty : ∀ i : Fin m, θ i.castSucc = [] → θ i.succ = [])
    (hClosed : ∀ (i : Fin (m + 1)) (a : V), a ∈ θ i → a ∈ activeAlphabet θ)
    {I : Finset (CharVertex θ)}
    (hI : (charGraph θ).IsIndepSet (I : Set (CharVertex θ))) (hcard : I.card = targetSize θ) :
    let θAct : Fin (m + 1) → List { a : V // a ∈ activeAlphabet θ } :=
      fun i ↦ (θ i).pmap Subtype.mk (fun a ha ↦ hClosed i a ha)
    let PAct : Finset ({ a : V // a ∈ activeAlphabet θ } ×
        List { a : V // a ∈ activeAlphabet θ }) :=
      I.image fun v ↦
        (⟨v.symbol, symbol_mem_activeAlphabet v⟩,
         v.substring.pmap Subtype.mk fun a ha ↦
           hClosed v.step.succ a (CharVertex.mem_succ_of_mem_substring ha))
    let GAct : LSystem { a : V // a ∈ activeAlphabet θ } := ⟨θAct 0, PAct⟩
    GAct.IsD0L ∧ GAct.IsCompatible θAct := by
  intro θAct PAct GAct
  have hcomp := extractedPartialD0L_compatible hEmpty hI hcard
  have hD0L : GAct.IsD0L := by
    rw [LSystem.isD0L_iff]
    intro ⟨a, ha⟩
    obtain ⟨x, hx, huniq⟩ := hcomp.2.1 a ha
    rw [extractedProductions, Finset.mem_image] at hx
    obtain ⟨v, hvI, hveq⟩ := hx
    rcases Prod.mk.inj hveq with ⟨hvsym, rfl⟩
    have hvsub_mem : ∀ c ∈ v.substring, c ∈ activeAlphabet θ := fun c hc ↦
      hClosed v.step.succ c (CharVertex.mem_succ_of_mem_substring hc)
    refine ⟨v.substring.pmap Subtype.mk hvsub_mem, ?_, ?_⟩
    · refine Finset.mem_image.2 ⟨v, hvI, Prod.ext (Subtype.ext hvsym) rfl⟩
    · intro y hy
      obtain ⟨w, hwI, hweq⟩ := Finset.mem_image.1 hy
      rcases Prod.mk.inj hweq with ⟨hwsym, rfl⟩
      have hwsym' : w.symbol = a := congrArg Subtype.val hwsym
      have hsub_eq : w.substring = v.substring :=
        huniq w.substring (Finset.mem_image.2 ⟨w, hwI, Prod.ext hwsym' rfl⟩)
      refine List.ext_getElem (by simp [hsub_eq]) fun r hr₁ hr₂ ↦ ?_
      apply Subtype.ext
      simp [hsub_eq]
  refine ⟨hD0L, (LSystem.isCompatible_iff _ _).2 ⟨rfl, fun i ↦ ?_⟩⟩
  obtain ⟨xs, hlen, hmem, hflat⟩ := (LSystem.derives_iff _ _ _).1 (hcomp.2.2.step i)
  have hxs_mem : ∀ (j : ℕ) (hj : j < xs.length) (c : V), c ∈ xs[j] → c ∈ activeAlphabet θ := by
    intro j hj c hc
    have hcf : c ∈ θ i.succ := by
      rw [hflat, List.mem_flatten]
      exact ⟨xs[j], List.getElem_mem hj, hc⟩
    exact hClosed i.succ c hcf
  let xsAct : List (List { a : V // a ∈ activeAlphabet θ }) :=
    List.ofFn fun j : Fin xs.length ↦ xs[j].pmap Subtype.mk (hxs_mem j.val j.isLt)
  rw [LSystem.derives_iff]
  refine ⟨xsAct, by simp [xsAct, θAct, hlen], ?_, ?_⟩
  · intro j hj
    have hj₀ : j < (θ i.castSucc).length := by simpa [θAct] using hj
    have hprod := hmem j hj₀
    rw [extractedPartialLSystem, extractedProductions, Finset.mem_image] at hprod
    obtain ⟨v, hvI, hveq⟩ := hprod
    rcases Prod.mk.inj hveq with ⟨hvsym, hvsub⟩
    refine Finset.mem_image.2 ⟨v, hvI, Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      simpa [θAct] using hvsym
    · refine List.ext_getElem (by simp [xsAct, hvsub]) fun r hr₁ hr₂ ↦ ?_
      apply Subtype.ext
      simp [xsAct, hvsub]
  · refine List.ext_getElem ?_ ?_
    · have hlen_flat : xsAct.flatten.length = xs.flatten.length := by
        rw [List.length_flatten, List.length_flatten]
        congr 1
        refine List.ext_getElem (by simp [xsAct]) fun r hr₁ hr₂ ↦ ?_
        simp [xsAct]
      simp [θAct, hlen_flat, hflat]
    · intro r hr₁ hr₂
      apply Subtype.ext
      have hmap_val : xsAct.flatten.map Subtype.val = xs.flatten := by
        rw [List.map_flatten]
        congr 1
        refine List.ext_getElem (by simp [xsAct]) fun q hq₁ hq₂ ↦ ?_
        simp only [xsAct, List.getElem_map, List.getElem_ofFn]
        refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
        simp
      have h1 : (θAct i.succ)[r].val = (θ i.succ)[r]'(by simpa [θAct] using hr₁) := by
        simp [θAct]
      have hrxs : r < xs.flatten.length := by rw [← hflat]; simpa [θAct] using hr₁
      have h2 : (xsAct.flatten)[r].val = (xs.flatten)[r]'hrxs := by
        have hget := congrArg (fun l ↦ l[r]?) hmap_val
        simp only [List.getElem?_map, List.getElem?_eq_getElem hr₂, Option.map_some,
          List.getElem?_eq_getElem hrxs, Option.some.injEq] at hget
        exact hget
      rw [h1, h2]
      simp [hflat]

/-! ### Exact bijection between compatible D0L-systems and size-`k` MISs (`main.tex:708`) -/

/-- Bijection remark (`main.tex:708`): when `∀ i < m, w_i = ε → w_{i+1} = ε` and every symbol of
`V` occurs in `w_0, …, w_{m-1}`, compatible D0L rules on `V` are in exact 1-to-1 correspondence
with maximum independent sets of `G_θ` of size `k`. -/
noncomputable def d0lCompatEquivMis {V : Type u} [DecidableEq V] {m : ℕ}
    {θ : Fin (m + 1) → List V}
    (hEmpty : ∀ i : Fin m, θ i.castSucc = [] → θ i.succ = [])
    (hSurj : ∀ a : V, a ∈ activeAlphabet θ) :
    { G : D0LRule V // G.IsCompatible θ } ≃
      { I : Finset (CharVertex θ) //
          (charGraph θ).IsMaximumIndepSet I ∧ I.card = targetSize θ } where
  toFun G :=
    ⟨indepSetOfRule G.1.rule G.2.step,
     isMaximumIndepSet_of_card_eq_targetSize
       (indepSetOfRule_isIndepSet G.1.rule G.2.step) (indepSetOfRule_card G.1.rule G.2.step),
     indepSetOfRule_card G.1.rule G.2.step⟩
  invFun I :=
    ⟨⟨θ 0, extractedRule θ I.1⟩, (D0LRule.isCompatible_iff _ _).2
      ⟨rfl, extractedRule_step hEmpty I.2.1.isIndepSet I.2.2⟩⟩
  left_inv G := by
    apply Subtype.ext
    apply D0LRule.ext G.2.axiom_eq
    funext a
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 (hSurj a)
    have hvmem : vertexOfRule G.1.rule G.2.step i j ∈ indepSetOfRule G.1.rule G.2.step :=
      Finset.mem_image.2 ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩
    have hEq := extractedRule_eq_substring_of_mem (indepSetOfRule_isIndepSet G.1.rule G.2.step)
      hvmem
    have hsym : (vertexOfRule G.1.rule G.2.step i j).symbol = (θ i.castSucc)[j] := rfl
    rw [hsym, vertexOfRule_substring] at hEq
    exact hEq
  right_inv I := by
    apply Subtype.ext
    ext v
    have hstep := extractedRule_step hEmpty I.2.1.isIndepSet I.2.2
    have hmatch : ∀ (i : Fin m) (j : Fin (θ i.castSucc).length),
        ∀ u ∈ I.1, u.cliqueIdx = ⟨i, j⟩ → vertexOfRule (extractedRule θ I.1) hstep i j = u := by
      intro i j
      suffices hall : ∀ (r : ℕ) (hr : r < (θ i.castSucc).length) (u : CharVertex θ),
          u ∈ I.1 → u.cliqueIdx = ⟨i, ⟨r, hr⟩⟩ →
            vertexOfRule (extractedRule θ I.1) hstep i ⟨r, hr⟩ = u from
        hall j.val j.isLt
      intro r
      induction r with
      | zero =>
        intro hr u huI huidx
        have hu_step := CharVertex.step_eq_of_cliqueIdx_eq huidx
        have hu_pos := CharVertex.pos_val_eq_of_cliqueIdx_eq huidx
        have hu_sym := CharVertex.symbol_eq_of_cliqueIdx_eq huidx
        dsimp only at hu_pos
        have hu_start : u.startIdx = 1 := u.hfirst hu_pos
        have hu_sub : extractedRule θ I.1 (θ i.castSucc)[0] = u.substring := by
          have hsym' : u.symbol = (θ i.castSucc)[0] := by simpa only [Fin.getElem_fin] using hu_sym
          rw [← hsym']
          exact extractedRule_eq_substring_of_mem I.2.1.isIndepSet huI
        have hlen_u : u.substring.length = u.endIdx - u.startIdx :=
          slice_length _ u.hstart_ge u.hstart_le_end u.hend_le
        apply CharVertex.ext hu_step.symm hu_pos.symm
        · simp [vertexOfRule, hu_start]
        · simp only [vertexOfRule, List.take_zero, List.map_nil, List.sum_nil, zero_add,
            Fin.getElem_fin]
          rw [hu_sub, hlen_u, hu_start]
          have := u.hstart_le_end
          omega
      | succ r ih =>
        intro hr u huI huidx
        have hr' : r < (θ i.castSucc).length := by omega
        obtain ⟨uPrev, ⟨huPrevI, huPrevIdx⟩, -⟩ :=
          existsUnique_mem_of_isIndepSet_of_card_eq I.2.1.isIndepSet I.2.2 i ⟨r, hr'⟩
        have hprevEq := ih hr' uPrev huPrevI huPrevIdx
        have hu_step := CharVertex.step_eq_of_cliqueIdx_eq huidx
        have huPrev_step := CharVertex.step_eq_of_cliqueIdx_eq huPrevIdx
        have hu_pos := CharVertex.pos_val_eq_of_cliqueIdx_eq huidx
        have huPrev_pos := CharVertex.pos_val_eq_of_cliqueIdx_eq huPrevIdx
        have hu_sym := CharVertex.symbol_eq_of_cliqueIdx_eq huidx
        dsimp only at hu_pos huPrev_pos
        have hlink : uPrev.endIdx = u.startIdx := by
          by_contra hne_idx
          have hne_v : uPrev ≠ u := fun heq ↦ by
            have := congrArg (fun z ↦ z.pos.val) heq
            omega
          exact I.2.1.isIndepSet huPrevI huI hne_v (charGraph_adj_iff.2
            ⟨hne_v, Or.inr (Or.inr (Or.inl ⟨huPrev_step.trans hu_step.symm, by omega, hne_idx⟩))⟩)
        have hstart_eq : (vertexOfRule (extractedRule θ I.1) hstep i ⟨r + 1, hr⟩).startIdx =
            u.startIdx := by
          rw [← hlink, ← hprevEq]
          exact (vertexOfRule_endIdx_eq_next_startIdx (extractedRule θ I.1) hstep i
            ⟨r, hr'⟩ ⟨r + 1, hr⟩ rfl).symm
        have hu_sub : extractedRule θ I.1 (θ i.castSucc)[r + 1] = u.substring := by
          have hsym' : u.symbol = (θ i.castSucc)[r + 1] := by
            simpa only [Fin.getElem_fin] using hu_sym
          rw [← hsym']
          exact extractedRule_eq_substring_of_mem I.2.1.isIndepSet huI
        have hlen_u : u.substring.length = u.endIdx - u.startIdx :=
          slice_length _ u.hstart_ge u.hstart_le_end u.hend_le
        apply CharVertex.ext hu_step.symm hu_pos.symm hstart_eq
        have hend_def : (vertexOfRule (extractedRule θ I.1) hstep i ⟨r + 1, hr⟩).endIdx =
            (vertexOfRule (extractedRule θ I.1) hstep i ⟨r + 1, hr⟩).startIdx +
              (extractedRule θ I.1 (θ i.castSucc)[r + 1]).length := by
          dsimp only [vertexOfRule, Fin.getElem_fin]
        rw [hend_def, hstart_eq, hu_sub, hlen_u]
        have := u.hstart_le_end
        omega
    constructor
    · intro hv
      obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨u, ⟨huI, huidx⟩, -⟩ :=
        existsUnique_mem_of_isIndepSet_of_card_eq I.2.1.isIndepSet I.2.2 i j
      rw [hmatch i j u huI huidx]
      exact huI
    · intro hv
      refine Finset.mem_image.2 ⟨v.cliqueIdx, Finset.mem_univ _, ?_⟩
      exact hmatch v.step v.pos v hv rfl

/-! ### Algorithm 3 (`ClassicalD0LSolver`, `main.tex:575–597`) -/

/-- **Algorithm 3 (`ClassicalD0LSolver`, `main.tex:575–597`)**: given a sequence `θ = (w_0, …, w_m)`
and any exact MIS solver `misSolver` on `G_θ`, returns `none` when empty-word propagation fails or
`|I| < k`, and otherwise returns the extracted partial D0L-system `(w_0, P)`. -/
def classicalD0LSolver {V : Type u} [DecidableEq V] {m : ℕ}
    (θ : Fin (m + 1) → List V)
    (misSolver : Finset (CharVertex θ)) : Option (LSystem V) :=
  if (∀ i : Fin m, θ i.castSucc = [] → θ i.succ = []) ∧ misSolver.card = targetSize θ then
    some (extractedPartialLSystem θ misSolver)
  else
    none

/-- Soundness of Algorithm 3 (`alg:opt-2`): whenever `misSolver` returns a valid MIS of `G_θ` and
`classicalD0LSolver` returns `some G`, `G` is a partial D0L-system compatible with `θ`. -/
theorem classicalD0LSolver_sound {V : Type u} [DecidableEq V] {m : ℕ}
    {θ : Fin (m + 1) → List V} {I : Finset (CharVertex θ)}
    (hI : (charGraph θ).IsMaximumIndepSet I) {G : LSystem V}
    (hres : classicalD0LSolver θ I = some G) :
    G.IsPartialD0L ∧ G.IsCompatible θ := by
  unfold classicalD0LSolver at hres
  split_ifs at hres with hcond
  · injection hres with hEq
    subst hEq
    have hcomp := extractedPartialD0L_compatible hcond.1 hI.isIndepSet hcond.2
    exact ⟨hcomp.1, hcomp.2.2⟩

/-- Completeness of Algorithm 3 (`alg:opt-2`): given an exact MIS `I` of `G_θ`,
`classicalD0LSolver θ I` succeeds (`isSome`) iff there exists a D0L-system compatible with `θ`. -/
theorem classicalD0LSolver_isSome_iff {V : Type u} [DecidableEq V] {m : ℕ}
    {θ : Fin (m + 1) → List V} {I : Finset (CharVertex θ)}
    (hI : (charGraph θ).IsMaximumIndepSet I) :
    (classicalD0LSolver θ I).isSome ↔ ∃ G : D0LRule V, G.IsCompatible θ := by
  unfold classicalD0LSolver
  split_ifs with hcond
  · simp only [Option.isSome_some, true_iff]
    exact (exists_d0lRule_compatible_iff_exists_mis hcond.1).2 ⟨I, hI, hcond.2⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨G, hG⟩
    have hEmpty : ∀ i : Fin m, θ i.castSucc = [] → θ i.succ = [] := fun i hi ↦ by
      rw [hG.step i, hi]; rfl
    obtain ⟨J, hJmis, hJcard⟩ := (exists_d0lRule_compatible_iff_exists_mis hEmpty).1 ⟨G, hG⟩
    have hle1 : J.card ≤ I.card := hI.maximum J hJmis.isIndepSet
    have hle2 : I.card ≤ targetSize θ := card_le_targetSize_of_isIndepSet hI.isIndepSet
    exact hcond ⟨hEmpty, by omega⟩

/-! ### Source-note counterexamples & intended-domain non-vacuity witness -/

/-- Counterexample to the literal unguarded statement of Theorem 3.1 (`MIS-encoding`,
`main.tex:296–301`): for `V = Unit` and `θ = (ε, [()])`, `G_θ` is empty and has MIS `∅` of size
`k = 0`, yet no 0L-system (hence no D0L-system) can derive `[()]` from `ε`. -/
theorem mis_encoding_counterexample_empty_word :
    let θ : Fin 2 → List Unit := ![ [], [()] ]
    (∃ I : Finset (CharVertex θ), (charGraph θ).IsMaximumIndepSet I ∧ I.card = targetSize θ) ∧
      ¬ ∃ G : LSystem Unit, G.IsCompatible θ := by
  let θ : Fin 2 → List Unit := ![ [], [()] ]
  refine ⟨⟨∅, ?_, by decide⟩, ?_⟩
  · refine ⟨by simp [SimpleGraph.IsIndepSet], fun T _ ↦ ?_⟩
    have hemp : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v _
      cases v with
      | mk sv pv _ _ _ _ _ _ _ =>
        have h0 : sv = 0 := Subsingleton.elim _ _
        subst h0
        exact Nat.not_lt_zero _ pv.isLt
    simp [hemp]
  · rintro ⟨G, hG⟩
    have hnil := LSystem.eq_nil_succ_of_isCompatible hG 0 rfl
    simp at hnil

/-- Counterexample to alphabet closure in the literal statement of Corollary 3.2
(`MIS-encoding-cor-1`, `main.tex:373–379`): for `V = Bool` and `θ = ([false], [true])`, `G_θ` has
a MIS `I` of size `k = 1`, yet `activeAlphabet θ = {false}` does not contain `true`, so the
extracted production `false → [true]` does not lie in `V × V^*`. -/
theorem mis_encoding_cor1_counterexample_new_symbol :
    let θ : Fin 2 → List Bool := ![ [false], [true] ]
    (∃ I : Finset (CharVertex θ), (charGraph θ).IsMaximumIndepSet I ∧ I.card = targetSize θ ∧
      (false, [true]) ∈ extractedProductions θ I) ∧
      true ∉ activeAlphabet θ := by
  let θ : Fin 2 → List Bool := ![ [false], [true] ]
  let v₀ : CharVertex θ :=
    { step := 0
      pos := ⟨0, by simp [θ]⟩
      startIdx := 1
      endIdx := 2
      hstart_ge := le_rfl
      hstart_le_end := by omega
      hend_le := by simp [θ]
      hfirst := fun _ ↦ rfl
      hlast := fun _ ↦ by simp [θ] }
  refine ⟨⟨{v₀}, ?_, by simp [targetSize], ?_⟩, ?_⟩
  · refine isMaximumIndepSet_of_card_eq_targetSize ?_ (by simp [targetSize])
    intro u hu w hw hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hw
    exact (hne (hu.trans hw.symm)).elim
  · refine Finset.mem_image.2 ⟨v₀, Finset.mem_singleton_self v₀, ?_⟩
    exact Prod.ext rfl (slice_full [true])
  · intro hmem
    obtain ⟨⟨i, j⟩, -, hEq⟩ := Finset.mem_image.1 hmem
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hj : j = ⟨0, by simp⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
    subst hj
    simp at hEq

/-- Intended-domain joint non-vacuity witness for Theorem 3.1 (`MIS-encoding`) and Corollary 3.2
(`MIS-encoding-cor-1`): the Fibonacci D0L-system (`false ↦ [false, true]`, `true ↦ [false]`)
generates `θ = (a, ab, aba, abaab)` with `m = 3`, `k = 6`, closed active alphabet `{false, true}`,
and an explicit MIS of size `6` in `G_θ`. -/
theorem fibonacci_d0l_witness :
    let θ : Fin 4 → List Bool :=
      ![ [false], [false, true], [false, true, false], [false, true, false, false, true] ]
    (∀ i : Fin 3, θ i.castSucc = [] → θ i.succ = []) ∧
      (∀ (i : Fin 4) (a : Bool), a ∈ θ i → a ∈ activeAlphabet θ) ∧
      targetSize θ = 6 ∧
      ∃ I : Finset (CharVertex θ), (charGraph θ).IsMaximumIndepSet I ∧ I.card = 6 := by
  let θ : Fin 4 → List Bool :=
    ![ [false], [false, true], [false, true, false], [false, true, false, false, true] ]
  let fibRule : Bool → List Bool := fun b ↦ if b then [false] else [false, true]
  have hstep : ∀ i : Fin 3, θ i.succ = (θ i.castSucc).flatMap fibRule := by
    intro i; fin_cases i <;> rfl
  have hEmpty : ∀ i : Fin 3, θ i.castSucc = [] → θ i.succ = [] := fun i hi ↦ by
    rw [hstep i, hi]; rfl
  have hClosed : ∀ (i : Fin 4) (a : Bool), a ∈ θ i → a ∈ activeAlphabet θ := by
    intro i a _
    cases a
    · exact Finset.mem_image.2 ⟨⟨0, ⟨0, by simp [θ]⟩⟩, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨⟨1, ⟨1, by simp [θ]⟩⟩, Finset.mem_univ _, rfl⟩
  have hk : targetSize θ = 6 := by
    simp [targetSize, Fin.sum_univ_three, θ]
  refine ⟨hEmpty, hClosed, hk, indepSetOfRule fibRule hstep,
    isMaximumIndepSet_of_card_eq_targetSize
      (indepSetOfRule_isIndepSet fibRule hstep) (indepSetOfRule_card fibRule hstep),
    hk ▸ indepSetOfRule_card fibRule hstep⟩

attribute [nolint defsWithUnderscore]
  CharVertex.step CharVertex.pos CharVertex.startIdx CharVertex.endIdx CharVertex.symbol
  CharVertex.substring CharVertex.cliqueIdx CharVertex.instDecidableEq CharVertex.instFintype
  targetSize charGraph instDecidableRelCharGraphAdj vertexOfRule indepSetOfRule activeAlphabet
  extractedProductions extractedPartialLSystem extractedRule d0lCompatEquivMis
  classicalD0LSolver

end Papers.arxiv_2411_19906
