module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.Templates

/-!
# Maximal Unions of Pattern Graphs, Component Replacement, and Edge Edit Distance

Maximal disjoint unions of pattern graphs, small-component pigeonhole replacement inside joins
`K_k + X`, and symmetric-difference edge edit distance supporting Byrne, Desai, and Tait
(`arXiv:2401.07266`, `main2.tex`, Sections 1.1, 2.1, and 2.4).

## Main declarations

- `Papers.«arxiv-2401.07266».maximalUnion`, `Papers.«arxiv-2401.07266».maximalUnionIsoSumSigma`,
  `Papers.«arxiv-2401.07266».card_edgeFinset_maximalUnion`,
  `Papers.«arxiv-2401.07266».degree_maximalUnion_le`,
  `Papers.«arxiv-2401.07266».maxDegree_maximalUnion_le`,
  `Papers.«arxiv-2401.07266».sigmaGraph_isContained_maximalUnion`,
  `Papers.«arxiv-2401.07266».isContained_maximalUnion`
- `Papers.«arxiv-2401.07266».isContained_join_of_replace_subset`,
  `Papers.«arxiv-2401.07266».isContained_join_of_replace_copies`
- `Papers.«arxiv-2401.07266».edgeEditDist`, `Papers.«arxiv-2401.07266».edgeEditDist_symm`,
  `Papers.«arxiv-2401.07266».edgeEditDist_triangle`,
  `Papers.«arxiv-2401.07266».abs_sub_card_edgeFinset_le_edgeEditDist`,
  `Papers.«arxiv-2401.07266».exists_iso_edgeEditDist_le_add`
- `Papers.«arxiv-2401.07266».joinTopEdgeBot_one_four_witness`,
  `Papers.«arxiv-2401.07266».maximalUnion_pathGraph_three_seven_witness`

## Source correspondence

Corresponds to `main2.tex` (Section 1.1 definition of *maximal
union* on line 102 and the component-replacement and bounded-edit machinery used in
`\label{matching argument 1}`, lines 223–235, and Section 2.4, lines 483–492).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph

private lemma card_edgeFinset_congr_dec'' {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableRel G.Adj) :
    (@edgeFinset V G (@fintypeEdgeSet V G _ d₁)).card =
      (@edgeFinset V G (@fintypeEdgeSet V G _ d₂)).card := by
  have h : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _; subst h; rfl

/-- The **maximal union** of a pattern graph `P : SimpleGraph (Fin ν)` on `m` vertices: the
disjoint union of `m / ν` vertex-disjoint copies of `P` on consecutive `ν`-blocks together with
`m % ν` isolated vertices (`⊥` when `ν = 0`). -/
@[expose] def maximalUnion {ν : ℕ} (P : SimpleGraph (Fin ν)) (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := ∃ hν : 1 ≤ ν, i.val / ν = j.val / ν ∧ i.val / ν < m / ν ∧
    P.Adj ⟨i.val % ν, Nat.mod_lt _ hν⟩ ⟨j.val % ν, Nat.mod_lt _ hν⟩
  symm.symm _ _ := fun ⟨hν, hdiv, hlt, hadj⟩ ↦ ⟨hν, hdiv.symm, hdiv ▸ hlt, hadj.symm⟩
  loopless.irrefl _ := fun ⟨_, _, _, hadj⟩ ↦ P.loopless.irrefl _ hadj

/-- Decidability of adjacency in `maximalUnion P m`. -/
instance instDecidableRelMaximalUnionAdj {ν : ℕ} (P : SimpleGraph (Fin ν)) [DecidableRel P.Adj]
    (m : ℕ) : DecidableRel (maximalUnion P m).Adj := fun i j ↦
  if hν : 1 ≤ ν then
    decidable_of_iff (i.val / ν = j.val / ν ∧ i.val / ν < m / ν ∧
      P.Adj ⟨i.val % ν, Nat.mod_lt _ hν⟩ ⟨j.val % ν, Nat.mod_lt _ hν⟩)
      ⟨fun h ↦ ⟨hν, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else isFalse fun ⟨h, _⟩ ↦ hν h

theorem maximalUnion_def {ν : ℕ} (P : SimpleGraph (Fin ν)) (m : ℕ) :
    (maximalUnion P m).Adj = fun i j ↦ ∃ hν : 1 ≤ ν, i.val / ν = j.val / ν ∧ i.val / ν < m / ν ∧
      P.Adj ⟨i.val % ν, Nat.mod_lt _ hν⟩ ⟨j.val % ν, Nat.mod_lt _ hν⟩ := by rfl

@[simp, grind =] theorem maximalUnion_adj {ν : ℕ} {P : SimpleGraph (Fin ν)} {m : ℕ} {i j : Fin m} :
    (maximalUnion P m).Adj i j ↔
      ∃ hν : 1 ≤ ν, i.val / ν = j.val / ν ∧ i.val / ν < m / ν ∧
        P.Adj ⟨i.val % ν, Nat.mod_lt _ hν⟩ ⟨j.val % ν, Nat.mod_lt _ hν⟩ := by rfl

@[simp] theorem maximalUnion_zero_left (P : SimpleGraph (Fin 0)) (m : ℕ) :
    maximalUnion P m = ⊥ := by
  ext i j; simp only [maximalUnion_adj, bot_adj, iff_false]; rintro ⟨h, _⟩; omega

/-- Canonical isomorphism identifying `maximalUnion P m` (`1 ≤ ν`) with
`sigmaGraph (fun _ : Fin (m / ν) ↦ P) ⊕g (⊥ : SimpleGraph (Fin (m % ν)))`. -/
def maximalUnionIsoSumSigma {ν : ℕ} (hν : 1 ≤ ν) (P : SimpleGraph (Fin ν)) (m : ℕ) :
    maximalUnion P m ≃g
      (sigmaGraph fun _ : Fin (m / ν) ↦ P) ⊕g (⊥ : SimpleGraph (Fin (m % ν))) :=
  let fwd : Fin m → (Σ _ : Fin (m / ν), Fin ν) ⊕ Fin (m % ν) := fun i ↦
    if h : i.val / ν < m / ν then .inl ⟨⟨i.val / ν, h⟩, ⟨i.val % ν, Nat.mod_lt _ hν⟩⟩
    else .inr ⟨i.val - ν * (m / ν), by
      have h1 : m / ν ≤ i.val / ν := Nat.le_of_not_lt h
      have h2 : ν * (m / ν) ≤ i.val := by
        rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hν).mp h1
      have h3 : ν * (m / ν) + m % ν = m := Nat.div_add_mod m ν
      omega⟩
  { toFun := fwd
    invFun := fun
      | .inl ⟨b, c⟩ => ⟨ν * b.val + c.val, by
          have h3 : ν * (m / ν) + m % ν = m := Nat.div_add_mod m ν
          have h4 : ν * b.val + ν ≤ ν * (m / ν) := by
            simpa [Nat.mul_add] using Nat.mul_le_mul_left ν (Nat.succ_le_of_lt b.isLt)
          omega⟩
      | .inr s => ⟨ν * (m / ν) + s.val, by
          have h3 : ν * (m / ν) + m % ν = m := Nat.div_add_mod m ν; omega⟩
    left_inv := fun i ↦ by
      dsimp only [fwd]; split_ifs with h
      · simp only [Nat.div_add_mod]
      · have h2 : ν * (m / ν) ≤ i.val := by
          rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hν).mp (Nat.le_of_not_lt h)
        simp only [Fin.ext_iff]; omega
    right_inv := fun x ↦ by
      rcases x with ⟨b, c⟩ | s
      · have hdiv : (ν * b.val + c.val) / ν = b.val := by
          rw [Nat.mul_add_div hν, Nat.div_eq_of_lt c.isLt, add_zero]
        have hmod : (ν * b.val + c.val) % ν = c.val := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
        have hlt : (ν * b.val + c.val) / ν < m / ν := by rw [hdiv]; exact b.isLt
        simp only [fwd, hlt, ↓reduceDIte, Sum.inl.injEq, Sigma.mk.inj_iff]
        exact ⟨Fin.ext hdiv, heq_of_eq (Fin.ext hmod)⟩
      · have hs_lt : s.val < ν := s.isLt.trans (Nat.mod_lt m hν)
        have hdiv : (ν * (m / ν) + s.val) / ν = m / ν := by
          rw [Nat.mul_add_div hν, Nat.div_eq_of_lt hs_lt, add_zero]
        have hnlt : ¬ (ν * (m / ν) + s.val) / ν < m / ν := by rw [hdiv]; exact lt_irrefl _
        simp only [fwd, hnlt, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega
    map_rel_iff' := fun {i j} ↦ by
      change ((sigmaGraph (fun _ : Fin (m / ν) ↦ P) ⊕g ⊥).Adj (fwd i) (fwd j)) ↔
        (maximalUnion P m).Adj i j
      dsimp only [fwd]
      by_cases hi : i.val / ν < m / ν <;> by_cases hj : j.val / ν < m / ν
      · simp only [hi, hj, ↓reduceDIte, sum_adj_inl, sigmaGraph_adj_mk]
        rw [maximalUnion_adj]
        exact ⟨fun ⟨heq, hadj⟩ ↦ ⟨hν, congrArg Fin.val heq, hi, by simpa [Fin.ext_iff] using hadj⟩,
          fun ⟨_, hdiv, _, hadj⟩ ↦ ⟨Fin.ext hdiv, by simpa [Fin.ext_iff] using hadj⟩⟩
      · simp only [hi, hj, ↓reduceDIte]; rw [maximalUnion_adj]
        exact ⟨fun h ↦ by simp at h, fun ⟨_, hdiv, _, _⟩ ↦ (hj (hdiv ▸ hi)).elim⟩
      · simp only [hi, hj, ↓reduceDIte]; rw [maximalUnion_adj]
        exact ⟨fun h ↦ by simp at h, fun ⟨_, hdiv, hlt, _⟩ ↦ (hi (hdiv ▸ hlt)).elim⟩
      · simp only [hi, hj, ↓reduceDIte, sum_adj_inr, bot_adj]; rw [maximalUnion_adj]
        exact ⟨False.elim, fun ⟨_, _, hlt, _⟩ ↦ (hi hlt).elim⟩ }

@[simp] theorem maximalUnionIsoSumSigma_apply_lt {ν : ℕ} (hν : 1 ≤ ν) (P : SimpleGraph (Fin ν))
    {m : ℕ} (i : Fin m) (hi : i.val / ν < m / ν) :
    maximalUnionIsoSumSigma hν P m i =
      .inl ⟨⟨i.val / ν, hi⟩, ⟨i.val % ν, Nat.mod_lt _ hν⟩⟩ := by
  simp [maximalUnionIsoSumSigma, hi]

private lemma card_edgeFinset_sigmaGraph_fin {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (q : ℕ) :
    (by classical exact (sigmaGraph fun _ : Fin q ↦ G).edgeFinset.card) =
      q * G.edgeFinset.card := by
  classical
  induction q with
  | zero =>
    have h0 : (sigmaGraph fun _ : Fin 0 ↦ G).edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    rw [h0, Finset.card_empty, zero_mul]
  | succ q ih =>
    let hiso := (sigmaGraphCongrIso (finSumFinEquiv (m := q) (n := 1)).symm fun _ ↦ Iso.refl).trans
      ((sigmaGraphSumIso (fun _ : Fin q ⊕ Fin 1 ↦ G)).trans
        (Iso.sumCongr Iso.refl (sigmaGraphUniqueIso (fun _ : Fin 1 ↦ G))))
    rw [Iso.card_edgeFinset_eq hiso, card_edgeFinset_sum, ih, Nat.add_one_mul]

/-- Exact edge count of `maximalUnion P m` when `1 ≤ ν`: `(m / ν) * P.edgeFinset.card`. -/
theorem card_edgeFinset_maximalUnion {ν : ℕ} (hν : 1 ≤ ν) (P : SimpleGraph (Fin ν))
    [DecidableRel P.Adj] (m : ℕ) :
    (maximalUnion P m).edgeFinset.card = (m / ν) * P.edgeFinset.card := by
  classical
  have hiso := maximalUnionIsoSumSigma hν P m
  have hbot : ∀ f : Fintype (⊥ : SimpleGraph (Fin (m % ν))).edgeSet, (@edgeFinset _ _ f).card = 0 :=
    fun f ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind; exact mem_edgeFinset.mp he)
  rw [card_edgeFinset_congr_dec'' _ _, hiso.card_edgeFinset_eq, card_edgeFinset_sum, hbot _,
    add_zero, card_edgeFinset_sigmaGraph_fin]

/-- Degree of every vertex in `sigmaGraph G` equals its degree in the fiber `G x.1`. -/
theorem degree_sigmaGraph {ι : Type*} {W : ι → Type*} [Fintype ι] [∀ i, Fintype (W i)]
    (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj]
    [DecidableRel (sigmaGraph G).Adj] (x : Σ i, W i) :
    (sigmaGraph G).degree x = (G x.1).degree x.2 := by
  classical rcases x with ⟨i, u⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y hy ↦
    ((sigmaGraph_adj_mk G u y.2).mp ((mem_neighborFinset _ _ _).mp hy)).1 ▸ y.2)
    (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_) (fun v hv ↦ ?_)
  · dsimp only; have h := (sigmaGraph_adj_mk G u y.2).mp ((mem_neighborFinset _ _ _).mp hy)
    rcases y with ⟨j, v⟩; dsimp only at h ⊢; cases h.1; exact (mem_neighborFinset _ _ _).mpr h.2
  · have h1 := ((sigmaGraph_adj_mk G u y₁.2).mp ((mem_neighborFinset _ _ _).mp hy₁)).1
    have h2 := ((sigmaGraph_adj_mk G u y₂.2).mp ((mem_neighborFinset _ _ _).mp hy₂)).1
    rcases y₁ with ⟨j₁, v₁⟩; rcases y₂ with ⟨j₂, v₂⟩; dsimp only at h1 h2 heq
    cases h1; cases h2; exact congrArg (Sigma.mk i) heq
  · exact ⟨⟨i, v⟩, (mem_neighborFinset _ _ _).mpr ((sigmaGraph_adj_mk_mk G u v).mpr
      ((mem_neighborFinset _ _ _).mp hv)), rfl⟩

/-- Every vertex in `maximalUnion P m` has degree at most `P.maxDegree`. -/
theorem degree_maximalUnion_le {ν : ℕ} (P : SimpleGraph (Fin ν)) [DecidableRel P.Adj] (m : ℕ)
    (i : Fin m) : (maximalUnion P m).degree i ≤ P.maxDegree := by
  classical
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have hbot : (maximalUnion P m).neighborFinset i = ∅ := by
      ext j; simp only [mem_neighborFinset, maximalUnion_adj, Finset.notMem_empty, iff_false]
      rintro ⟨h, _⟩; omega
    rw [← card_neighborFinset_eq_degree, hbot, Finset.card_empty]; exact Nat.zero_le _
  · have hiso := maximalUnionIsoSumSigma hν P m; rw [← hiso.degree_eq i]
    rcases hiso i with ⟨b, c⟩ | s
    · rw [degree_sum_inl, degree_sigmaGraph]; exact P.degree_le_maxDegree c
    · rw [degree_sum_inr, ← card_neighborFinset_eq_degree, neighborFinset_bot, Finset.card_empty]
      exact Nat.zero_le _

/-- `maximalUnion P m` has maximum degree at most `P.maxDegree`. -/
theorem maxDegree_maximalUnion_le {ν : ℕ} (P : SimpleGraph (Fin ν)) [DecidableRel P.Adj]
    (m : ℕ) : (maximalUnion P m).maxDegree ≤ P.maxDegree :=
  maxDegree_le_of_forall_degree_le _ _ (degree_maximalUnion_le P m)

/-- For `1 ≤ ν` and `t ≤ m / ν`, `maximalUnion P m` contains `t` vertex-disjoint copies of `P`. -/
theorem sigmaGraph_isContained_maximalUnion {ν : ℕ} (hν : 1 ≤ ν) (P : SimpleGraph (Fin ν))
    {m t : ℕ} (ht : t ≤ m / ν) : sigmaGraph (fun _ : Fin t ↦ P) ⊑ maximalUnion P m := by
  have hcopy : sigmaGraph (fun _ : Fin t ↦ P) ⊑ sigmaGraph (fun _ : Fin (m / ν) ↦ P) :=
    ⟨⟨⟨fun x ↦ ⟨Fin.castLE ht x.1, x.2⟩, fun {x y} hxy ↦ by
      rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
      obtain ⟨rfl, hadj⟩ := (sigmaGraph_adj_mk (fun _ : Fin t ↦ P) u v).mp hxy
      exact (sigmaGraph_adj_mk_mk (fun _ : Fin (m / ν) ↦ P) u v).mpr hadj⟩,
    fun ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ heq ↦ by
      change (⟨Fin.castLE ht i₁, u₁⟩ : Σ _ : Fin (m / ν), Fin ν) = ⟨Fin.castLE ht i₂, u₂⟩ at heq
      simp only [Sigma.mk.inj_iff] at heq
      obtain rfl : i₁ = i₂ := Fin.castLE_injective ht (Fin.ext (congrArg Fin.val heq.1))
      exact congrArg (Sigma.mk i₁) (eq_of_heq heq.2)⟩⟩
  have hsum : sigmaGraph (fun _ : Fin (m / ν) ↦ P) ⊑
      (sigmaGraph fun _ : Fin (m / ν) ↦ P) ⊕g (⊥ : SimpleGraph (Fin (m % ν))) :=
    ⟨⟨⟨Sum.inl, fun {x y} h ↦ sum_adj_inl.mpr h⟩, Sum.inl_injective⟩⟩
  exact (hcopy.trans hsum).trans ⟨(maximalUnionIsoSumSigma hν P m).symm.toCopy⟩

/-- For `1 ≤ ν` and `ν ≤ m`, `maximalUnion P m` contains `P`. -/
theorem isContained_maximalUnion {ν : ℕ} (hν : 1 ≤ ν) (P : SimpleGraph (Fin ν)) {m : ℕ}
    (hm : ν ≤ m) : P ⊑ maximalUnion P m :=
  IsContained.trans ⟨(sigmaGraphUniqueIso (fun _ : Fin 1 ↦ P)).symm.toCopy⟩
    (sigmaGraph_isContained_maximalUnion hν P
      ((Nat.le_div_iff_mul_le hν).mpr (by rw [Nat.one_mul]; exact hm)))

/-- **Small-component replacement in `K_k + X`**: suppose `X, X' : SimpleGraph U` agree outside a
subset `S : Set U`, `S` has no `X'`-edges crossing to `Sᶜ`, and there exists `T : Set U` disjoint
from `{u | ∃ w, f w = Sum.inr u}` admitting a copy of `X'.induce S` inside `X.induce T`. Then
any copy `f : F.Copy ((⊤ : SimpleGraph (Fin k)).join X')` yields
`F ⊑ (⊤ : SimpleGraph (Fin k)).join X`. -/
theorem isContained_join_of_replace_subset {W U : Type*} {k : ℕ} {F : SimpleGraph W}
    {X X' : SimpleGraph U} (f : F.Copy ((⊤ : SimpleGraph (Fin k)).join X'))
    {S T : Set U} (hcross : ∀ u ∈ S, ∀ v ∉ S, ¬ X'.Adj u v)
    (hagree : ∀ u ∉ S, ∀ v ∉ S, X'.Adj u v → X.Adj u v)
    (hdisj : ∀ w : W, ∀ t ∈ T, f w ≠ .inr t) (ψ : (X'.induce S).Copy (X.induce T)) :
    F ⊑ (⊤ : SimpleGraph (Fin k)).join X := by
  classical
  let mapR : U → U := fun u ↦ if hu : u ∈ S then (ψ ⟨u, hu⟩).1 else u
  have hm_S : ∀ {u} (hu : u ∈ S), mapR u = (ψ ⟨u, hu⟩).1 := fun hu ↦ by simp [mapR, hu]
  have hm_notS : ∀ {u} (hu : u ∉ S), mapR u = u := fun hu ↦ by simp [mapR, hu]
  let gfun : W → Fin k ⊕ U := fun w ↦ match f w with | .inl a => .inl a | .inr u => .inr (mapR u)
  have hg_inl : ∀ {w a}, f w = .inl a → gfun w = .inl a := fun hw ↦ by simp [gfun, hw]
  have hg_inr : ∀ {w u}, f w = .inr u → gfun w = .inr (mapR u) := fun hw ↦ by simp [gfun, hw]
  refine ⟨⟨⟨gfun, fun {w₁ w₂} h12 ↦ ?_⟩, fun w₁ w₂ hgw ↦ ?_⟩⟩
  · have hadj := f.toHom.map_adj h12; simp only [Copy.toHom_apply] at hadj
    cases hf1 : f w₁ <;> cases hf2 : f w₂
    · rw [hg_inl hf1, hg_inl hf2]; rw [hf1, hf2] at hadj; exact hadj
    · rw [hg_inl hf1, hg_inr hf2]; exact join_adj_inl_inr _ _
    · rw [hg_inr hf1, hg_inl hf2]; exact join_adj_inr_inl _ _
    · rename_i u₁ u₂
      rw [hf1, hf2, join_adj_inr] at hadj; rw [hg_inr hf1, hg_inr hf2, join_adj_inr]
      by_cases hu₁ : u₁ ∈ S <;> by_cases hu₂ : u₂ ∈ S
      · rw [hm_S hu₁, hm_S hu₂]; exact ψ.toHom.map_adj hadj
      · exact (hcross u₁ hu₁ u₂ hu₂ hadj).elim
      · exact (hcross u₂ hu₂ u₁ hu₁ hadj.symm).elim
      · rw [hm_notS hu₁, hm_notS hu₂]; exact hagree u₁ hu₁ u₂ hu₂ hadj
  · change gfun w₁ = gfun w₂ at hgw; cases hf1 : f w₁ <;> cases hf2 : f w₂
    · rw [hg_inl hf1, hg_inl hf2, Sum.inl.injEq] at hgw
      exact f.injective (hf1.trans (congrArg Sum.inl hgw) |>.trans hf2.symm)
    · rw [hg_inl hf1, hg_inr hf2] at hgw; simp at hgw
    · rw [hg_inr hf1, hg_inl hf2] at hgw; simp at hgw
    · rename_i u₁ u₂; rw [hg_inr hf1, hg_inr hf2, Sum.inr.injEq] at hgw
      have hu_eq : u₁ = u₂ := by
        by_cases hu₁ : u₁ ∈ S <;> by_cases hu₂ : u₂ ∈ S
        · rw [hm_S hu₁, hm_S hu₂] at hgw; exact congrArg Subtype.val (ψ.injective (Subtype.ext hgw))
        · rw [hm_S hu₁, hm_notS hu₂] at hgw; exact (hdisj w₂ _ (hgw ▸ (ψ ⟨u₁, hu₁⟩).2) hf2).elim
        · rw [hm_notS hu₁, hm_S hu₂] at hgw
          exact (hdisj w₁ _ (hgw.symm ▸ (ψ ⟨u₂, hu₂⟩).2) hf1).elim
        · rw [hm_notS hu₁, hm_notS hu₂] at hgw; exact hgw
      exact f.injective (hf1.trans (congrArg Sum.inr hu_eq) |>.trans hf2.symm)

/-- Pigeonhole wrapper for `isContained_join_of_replace_subset`: if `X` contains
`q > Fintype.card W` pairwise vertex-disjoint copies of `P` and `X'.induce S ⊑ P`, then one copy
is unused by `f` and replaces `S`. -/
theorem isContained_join_of_replace_copies {W U Vp : Type*} [Fintype W] {k q : ℕ}
    {F : SimpleGraph W} {P : SimpleGraph Vp} {X X' : SimpleGraph U}
    (f : F.Copy ((⊤ : SimpleGraph (Fin k)).join X'))
    {S : Set U} (hcross : ∀ u ∈ S, ∀ v ∉ S, ¬ X'.Adj u v)
    (hagree : ∀ u ∉ S, ∀ v ∉ S, X'.Adj u v → X.Adj u v)
    (hq : Fintype.card W < q) (copies : Fin q → P.Copy X)
    (hdisj_copies : Pairwise fun i j ↦ Disjoint (Set.range (copies i)) (Set.range (copies j)))
    (hSP : X'.induce S ⊑ P) : F ⊑ (⊤ : SimpleGraph (Fin k)).join X := by
  classical
  let hit : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦
    ∃ w : W, ∃ u ∈ Set.range (copies i), f w = .inr u
  have hhit_le : hit.card ≤ Fintype.card W := by
    let pick : hit → W := fun ⟨i, hi⟩ ↦ Classical.choose (Finset.mem_filter.mp hi).2
    have hpick_inj : Function.Injective pick := fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq ↦ by
      by_contra hne; have hne_i : i₁ ≠ i₂ := fun h ↦ hne (Subtype.ext h)
      obtain ⟨u₁, hu₁, hfw₁⟩ := Classical.choose_spec (Finset.mem_filter.mp hi₁).2
      obtain ⟨u₂, hu₂, hfw₂⟩ := Classical.choose_spec (Finset.mem_filter.mp hi₂).2
      have heq_u : u₁ = u₂ := Sum.inr.inj ((hfw₁.symm.trans (congrArg f heq)).trans hfw₂)
      exact Set.disjoint_left.mp (hdisj_copies hne_i) hu₁ (heq_u ▸ hu₂)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective pick hpick_inj
  obtain ⟨i₀, _, hi₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show hit.card < (Finset.univ : Finset (Fin q)).card by
      rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨φ⟩ := hSP
  exact isContained_join_of_replace_subset f hcross hagree
    (fun w t ht hfw ↦ hi₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, w, t, ht, hfw⟩))
    ((⟨⟨fun v ↦ ⟨copies i₀ v, v, rfl⟩, fun hadj ↦ (copies i₀).toHom.map_adj hadj⟩,
      fun _ _ h ↦ (copies i₀).injective (congrArg Subtype.val h)⟩ :
      P.Copy (X.induce (Set.range (copies i₀)))).comp φ)

/-- Edge edit distance between two simple graphs on the same finite vertex type `V`, measured as
the cardinality of the symmetric difference of their edge finsets. -/
def edgeEditDist {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : ℕ :=
  (symmDiff G.edgeFinset H.edgeFinset).card

theorem edgeEditDist_def {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    edgeEditDist G H = (symmDiff G.edgeFinset H.edgeFinset).card := by rfl

@[simp] theorem edgeEditDist_self {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : edgeEditDist G G = 0 := by simp [edgeEditDist_def]

theorem edgeEditDist_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] : edgeEditDist G H = 0 ↔ G = H := by
  rw [edgeEditDist_def, Finset.card_eq_zero, ← Finset.bot_eq_empty, symmDiff_eq_bot,
    ← edgeFinset_inj]

theorem edgeEditDist_symm {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : edgeEditDist G H = edgeEditDist H G := by
  rw [edgeEditDist_def, edgeEditDist_def, symmDiff_comm]

/-- Triangle inequality for `edgeEditDist`. -/
theorem edgeEditDist_triangle {V : Type*} [Fintype V] [DecidableEq V] (G H K : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj] :
    edgeEditDist G K ≤ edgeEditDist G H + edgeEditDist H K := by
  rw [edgeEditDist_def, edgeEditDist_def, edgeEditDist_def]
  exact (Finset.card_le_card fun e he ↦ by
    simp only [Finset.mem_symmDiff, Finset.mem_union] at he ⊢; tauto).trans
    (Finset.card_union_le _ _)

/-- `G.edgeFinset.card ≤ H.edgeFinset.card + edgeEditDist G H`. -/
theorem card_edgeFinset_le_add_edgeEditDist {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.edgeFinset.card ≤ H.edgeFinset.card + edgeEditDist G H := by
  rw [edgeEditDist_def]
  exact (Finset.card_le_card fun e he ↦ by
    by_cases heH : e ∈ H.edgeFinset
    · exact Finset.mem_union_left _ heH
    · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨he, heH⟩))).trans
    (Finset.card_union_le _ _)

/-- Difference of edge counts is bounded by edge edit distance:
`|(G.edgeFinset.card : ℤ) - (H.edgeFinset.card : ℤ)| ≤ edgeEditDist G H`. -/
theorem abs_sub_card_edgeFinset_le_edgeEditDist {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    |(G.edgeFinset.card : ℤ) - (H.edgeFinset.card : ℤ)| ≤ (edgeEditDist G H : ℤ) := by
  have h1 := card_edgeFinset_le_add_edgeEditDist G H
  have h2 := card_edgeFinset_le_add_edgeEditDist H G
  rw [edgeEditDist_symm] at h2; rw [abs_le]; omega

private lemma map_equiv_adj {V W : Type*} (e : V ≃ W) (K : SimpleGraph V) (a b : W) :
    (K.map e).Adj a b ↔ K.Adj (e.symm a) (e.symm b) :=
  ⟨fun ⟨_, _, _, huv, h1, h2⟩ ↦ h1 ▸ h2 ▸ by simpa using huv,
    fun h ↦ ⟨fun heq ↦ K.ne_of_adj h (by rw [heq]), e.symm a, e.symm b, h,
      e.apply_symm_apply a, e.apply_symm_apply b⟩⟩

/-- Transporting two graphs along an equivalence preserves `edgeEditDist`. -/
theorem edgeEditDist_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.map e.toEmbedding).Adj] [DecidableRel (H.map e.toEmbedding).Adj] :
    edgeEditDist (G.map e.toEmbedding) (H.map e.toEmbedding) = edgeEditDist G H := by
  rw [edgeEditDist_def, edgeEditDist_def]
  let φ : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  have hmap : ∀ (K : SimpleGraph V) [DecidableRel K.Adj]
      [DecidableRel (K.map e.toEmbedding).Adj],
      (K.map e.toEmbedding).edgeFinset = K.edgeFinset.map φ := fun K _ _ ↦ by
    ext x; induction x using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_map, Function.Embedding.coeFn_mk, φ]
    rw [map_equiv_adj]; constructor
    · intro h; exact ⟨s(e.symm a, e.symm b), h, by simp [Sym2.map_mk]⟩
    · rintro ⟨y, hy, hyx⟩; induction y using Sym2.ind with | _ u v =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hyx
      rcases hyx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; simpa using hy
      · rw [← h1, ← h2]; simpa using hy.symm
  rw [hmap G, hmap H]
  have hsymm : symmDiff (G.edgeFinset.map φ) (H.edgeFinset.map φ) =
      (symmDiff G.edgeFinset H.edgeFinset).map φ := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_map]
    constructor
    · rintro (⟨⟨y, hy, rfl⟩, hnot⟩ | ⟨⟨y, hy, rfl⟩, hnot⟩)
      · exact ⟨y, Or.inl ⟨hy, fun h ↦ hnot ⟨y, h, rfl⟩⟩, rfl⟩
      · exact ⟨y, Or.inr ⟨hy, fun h ↦ hnot ⟨y, h, rfl⟩⟩, rfl⟩
    · rintro ⟨y, (⟨hyG, hyH⟩ | ⟨hyH, hyG⟩), rfl⟩
      · exact Or.inl ⟨⟨y, hyG, rfl⟩, fun ⟨z, hz, hze⟩ ↦ hyH (φ.injective hze ▸ hz)⟩
      · exact Or.inr ⟨⟨y, hyH, rfl⟩, fun ⟨z, hz, hze⟩ ↦ hyG (φ.injective hze ▸ hz)⟩
  rw [hsymm, Finset.card_map]

/-- If `G` is within `b₁` edits of `U` up to isomorphism and `H` is within `b₂` edits of `U` up to
isomorphism, then `G` is isomorphic to a graph `G'` on the vertex type of `H` at edit distance at
most `b₁ + b₂` from `H`. -/
theorem exists_iso_edgeEditDist_le_add {V₁ V₂ W : Type*} [Fintype V₂] [Fintype W]
    [DecidableEq V₂] [DecidableEq W]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} {U : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel U.Adj] {b₁ b₂ : ℕ}
    (hG : ∃ G₁ : SimpleGraph W, ∃ _ : DecidableRel G₁.Adj,
      Nonempty (G ≃g G₁) ∧ edgeEditDist G₁ U ≤ b₁)
    (hH : ∃ H₁ : SimpleGraph W, ∃ _ : DecidableRel H₁.Adj,
      Nonempty (H ≃g H₁) ∧ edgeEditDist H₁ U ≤ b₂) :
    ∃ G' : SimpleGraph V₂, ∃ _ : DecidableRel G'.Adj,
      Nonempty (G ≃g G') ∧ edgeEditDist G' H ≤ b₁ + b₂ := by
  classical
  obtain ⟨G₁, _, ⟨eG⟩, hGU⟩ := hG; obtain ⟨H₁, _, ⟨eH⟩, hHU⟩ := hH
  let G' : SimpleGraph V₂ := G₁.comap eH.toEquiv
  have hG'_map : G'.map eH.toEquiv.toEmbedding = G₁ := by
    ext x y; change (G'.map eH.toEquiv).Adj x y ↔ G₁.Adj x y
    rw [map_equiv_adj]; simp only [G', comap_adj]
    exact ⟨fun h ↦ by simpa using h, fun h ↦ by simpa using h⟩
  have hH_map : H.map eH.toEquiv.toEmbedding = H₁ := by
    ext x y; change (H.map eH.toEquiv).Adj x y ↔ H₁.Adj x y
    rw [map_equiv_adj, ← eH.map_rel_iff]
    change H₁.Adj (eH.toEquiv (eH.toEquiv.symm x)) (eH.toEquiv (eH.toEquiv.symm y)) ↔ H₁.Adj x y
    simp only [Equiv.apply_symm_apply]
  have hEF : ∀ {K₁ K₂ : SimpleGraph W} [DecidableRel K₁.Adj] [DecidableRel K₂.Adj],
      K₁ = K₂ → K₁.edgeFinset = K₂.edgeFinset := fun {K₁ K₂} _ _ h ↦ by subst h; congr!
  refine ⟨G', inferInstance, ⟨eG.trans (Iso.comap eH.toEquiv G₁).symm⟩, ?_⟩
  rw [← edgeEditDist_map eH.toEquiv G' H, edgeEditDist_def, hEF hG'_map, hEF hH_map]
  exact (edgeEditDist_triangle G₁ U H₁).trans (Nat.add_le_add hGU (by rwa [edgeEditDist_symm]))

private lemma card_edgeFinset_le_maxDegree_add_of_copy_join_one' {W U : Type*} [Fintype W]
    [Fintype U] {F : SimpleGraph W} [DecidableRel F.Adj] {X : SimpleGraph U} [DecidableRel X.Adj]
    (f : F.Copy ((⊤ : SimpleGraph (Fin 1)).join X)) :
    F.edgeFinset.card ≤ F.maxDegree + X.edgeFinset.card := by
  classical
  let E₁ : Finset (Sym2 W) := F.edgeFinset.filter fun e ↦ ∃ w ∈ e, f w = .inl 0
  let E₂ : Finset (Sym2 W) := F.edgeFinset \ E₁
  have hsplit : E₂.card + E₁.card = F.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hE₁ : E₁.card ≤ F.maxDegree := by
    by_cases hex : ∃ w₀ : W, f w₀ = .inl 0
    · obtain ⟨w₀, hw₀⟩ := hex
      exact (Finset.card_le_card fun e he ↦ by
        obtain ⟨heF, w, hwe, hfw⟩ := Finset.mem_filter.mp he
        obtain rfl : w = w₀ := f.injective (hfw.trans hw₀.symm)
        exact F.mem_incidenceFinset.mpr ⟨F.mem_edgeFinset.mp heF, hwe⟩).trans
        ((F.card_incidenceFinset_eq_degree w₀).le.trans (F.degree_le_maxDegree w₀))
    · have hemp : E₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        obtain ⟨_, w, _, hfw⟩ := Finset.mem_filter.mp he; exact hex ⟨w, hfw⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  let embW : Sym2 W ↪ Sym2 (Fin 1 ⊕ U) := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
  let embU : Sym2 U ↪ Sym2 (Fin 1 ⊕ U) := ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  have hE₂ : E₂.card ≤ X.edgeFinset.card := by
    calc E₂.card = (E₂.map embW).card := (Finset.card_map embW).symm
      _ ≤ (X.edgeFinset.map embU).card := Finset.card_le_card fun x hx ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨heF, he1⟩ := Finset.mem_sdiff.mp he
        induction e using Sym2.ind with | _ u v =>
        have hadjJ := f.toHom.map_adj (F.mem_edgeFinset.mp heF)
        simp only [Copy.toHom_apply] at hadjJ
        cases hfu : f u with
        | inl i => obtain rfl : i = 0 := Subsingleton.elim i 0
                   exact (he1 (Finset.mem_filter.mpr ⟨heF, u, Sym2.mem_mk_left u v, hfu⟩)).elim
        | inr a => cases hfv : f v with
          | inl i => obtain rfl : i = 0 := Subsingleton.elim i 0
                     exact (he1 (Finset.mem_filter.mpr ⟨heF, v, Sym2.mem_mk_right u v, hfv⟩)).elim
          | inr b =>
            rw [hfu, hfv, join_adj_inr] at hadjJ
            exact Finset.mem_map.mpr ⟨s(a, b), X.mem_edgeFinset.mpr hadjJ, by
              simp [embW, embU, hfu, hfv]⟩
      _ = X.edgeFinset.card := Finset.card_map embU
  omega

/-- Non-vacuity witness on `Fin 1 ⊕ Fin 4` (`5` vertices): `joinTopEdgeBot 1 4` is connected with
`5` edges, avoids `pathGraph 5`, `edgePlusBot 4` is isomorphic to `K₂ ⊕g \overline{K₂}`, and
`edgeEditDist (edgePlusBot 4) ⊥ = 1`. -/
theorem joinTopEdgeBot_one_four_witness :
    (joinTopEdgeBot 1 4).Connected ∧ (joinTopEdgeBot 1 4).edgeFinset.card = 5 ∧
      (pathGraph 5).Free (joinTopEdgeBot 1 4) ∧
      Nonempty (edgePlusBot 4 ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))) ∧
      edgeEditDist (edgePlusBot 4) (⊥ : SimpleGraph (Fin 4)) = 1 := by
  refine ⟨connected_joinTopEdgeBot (by decide) 4,
    by rw [card_edgeFinset_joinTopEdgeBot]; decide, ?_, ⟨edgePlusBotIsoSumBot (by decide)⟩, ?_⟩
  · intro ⟨f⟩
    have h := card_edgeFinset_le_maxDegree_add_of_copy_join_one' (X := edgePlusBot 4) f
    have hP5_e : (pathGraph 5).edgeFinset.card = 4 := by decide
    have hP5_d : (pathGraph 5).maxDegree ≤ 2 :=
      maxDegree_le_of_forall_degree_le _ _ fun v ↦ by fin_cases v <;> decide
    have hepb : (edgePlusBot 4).edgeFinset.card = 1 := card_edgeFinset_edgePlusBot_of_le (by decide)
    omega
  · rw [edgeEditDist_def]
    exact congrArg Finset.card (by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp [Finset.mem_symmDiff, mem_edgeFinset]) |>.trans
      (card_edgeFinset_edgePlusBot_of_le (by decide))

/-- Non-vacuity witness on `Fin 7`: `maximalUnion (pathGraph 3) 7` has `4` edges, maximum
degree at most `2`, and contains `2` disjoint copies of `pathGraph 3`. -/
theorem maximalUnion_pathGraph_three_seven_witness :
    (maximalUnion (pathGraph 3) 7).edgeFinset.card = 4 ∧
      (maximalUnion (pathGraph 3) 7).maxDegree ≤ 2 ∧
      sigmaGraph (fun _ : Fin 2 ↦ pathGraph 3) ⊑ maximalUnion (pathGraph 3) 7 := by
  have hP3 : (pathGraph 3).edgeFinset.card = 2 := by decide
  have hmax : (pathGraph 3).maxDegree ≤ 2 :=
    maxDegree_le_of_forall_degree_le _ _ fun v ↦ by fin_cases v <;> decide
  exact ⟨by rw [card_edgeFinset_maximalUnion (by decide) (pathGraph 3) 7, hP3],
    (maxDegree_maximalUnion_le (pathGraph 3) 7).trans hmax,
    sigmaGraph_isContained_maximalUnion (by decide) (pathGraph 3) (by decide)⟩

end Papers.arxiv_2401_07266
