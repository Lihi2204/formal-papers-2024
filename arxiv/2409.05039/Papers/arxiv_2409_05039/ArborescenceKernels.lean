module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Distant digraph domination", arXiv:2409.05039v1, https://arxiv.org/abs/2409.05039v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Kernel

/-!
# `k`-Kernels in Acyclic and Arborescence-Spanning Digraphs (`arXiv:2409.05039`, Section 4)

Complete, `sorry`-free, formalization (under standard Lean axioms) of Section 4 (`$k$-kernels`) and
the corresponding
introduction results of Tung Nguyen, Alex Scott, and Paul Seymour, *Distant digraph domination*
(`main.tex`), built directly on `PaperLib.Combinatorics.Digraph`:

1. **Unique-source acyclic `k`-covering (`\label{dominator}`)**:
   every finite acyclic digraph `D` with a unique source admits a vertex subset `X` that `k`-covers
   `Set.univ` with `(X.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 1) / ((k : ℝ) + 1)` such that either
   `Nat.card V = 1`, `(X.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 2) / ((k : ℝ) + 1)`, or `X` is not
   stable (`Digraph.IsAcyclic.exists_stepCovers_univ_ncard_le`).
2. **Unique-source acyclic `k`-kernels (`\label{acyclic}`, `\label{acyclic2}`)**:
   for `1 ≤ k`, every finite acyclic digraph `D` with `2 ≤ Nat.card V` and a unique source admits a
   `k`-kernel `K` of size at most `1 + ((Nat.card V : ℝ) - 2) / (k : ℝ)`
   (`Digraph.IsAcyclic.exists_isStepKernel_ncard_le`).
3. **Tightness family (`\ref{fig:3kernels}`)**:
   the explicit family `Digraph.acyclicKernelTightDigraph m k` on `Fin 2 ⊕ (Fin m × Fin k)`
   (`2 + m * k` vertices) is acyclic with unique source `.inl 0`, forces
   `1 + ((Nat.card _ : ℝ) - 2) / (k : ℝ) ≤ (K.ncard : ℝ)` for every `k`-kernel `K` (`1 ≤ k`), and
   attains equality.
4. **Arborescence-spanning and strongly connected `k`-kernels (`\label{arbthm}`,
   `\label{arbthm2}`)**:
   for `2 ≤ k`, every finite loopless digraph `D` with `1 < Nat.card V` and a spanning rooted tree
   `T ≤ D` admits a `k`-kernel `K` with `(K.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 2) / ((k : ℝ) - 1)`
   (`Digraph.exists_isStepKernel_ncard_le_of_isRootedTree_le`), yielding unconditional bounds of
   order `|G| / (k - 1) + 1` toward `Digraph.SpiroStrongKernelConjectureAt` /
   `Digraph.SpiroStrongKernelConjecture` (`\label{openconj}`).

## Main declarations

- `Digraph.IsAcyclic.reflTransGen_of_isSource_unique`
- `Digraph.IsAcyclic.exists_stepCovers_univ_ncard_le`
- `Digraph.IsAcyclic.exists_isStepKernel_ncard_le`
- `Digraph.acyclicKernelTightDigraph`,
  `Digraph.isAcyclic_acyclicKernelTightDigraph`,
  `Digraph.existsUnique_isSource_acyclicKernelTightDigraph`,
  `Digraph.acyclicKernelTightDigraph_hypotheses_and_card`,
  `Digraph.le_ncard_of_isStepKernel_acyclicKernelTightDigraph`,
  `Digraph.exists_isStepKernel_acyclicKernelTightDigraph_ncard_eq`
- `Digraph.exists_isStepKernel_ncard_le_of_isRootedTree_le`,
  `Digraph.IsStronglyConnected.exists_isStepKernel_ncard_le_of_one_lt_card`,
  `Digraph.IsStronglyConnected.exists_isStepKernel_ncard_le_div_add_one`,
  `Digraph.not_isAcyclic_cycleFinThree`,
  `Digraph.cycleFinThree_arborescence_kernel_witness`

## Source correspondence

- `main.tex`:
  - `\label{sec:kkernels}`, `\label{dominator}` (lines 818–839):
    `Digraph.IsAcyclic.reflTransGen_of_isSource_unique`,
    `Digraph.IsAcyclic.exists_stepCovers_univ_ncard_le`.
  - `\label{acyclic}` (lines 163–165) & `\label{acyclic2}` (lines 843–854):
    `Digraph.IsAcyclic.exists_isStepKernel_ncard_le`.
  - Figure `\ref{fig:3kernels}` (lines 166–223, 856):
    `Digraph.acyclicKernelTightDigraph`,
    `Digraph.acyclicKernelTightDigraph_hypotheses_and_card`,
    `Digraph.le_ncard_of_isStepKernel_acyclicKernelTightDigraph`,
    `Digraph.exists_isStepKernel_acyclicKernelTightDigraph_ncard_eq`.
  - `\label{arbthm}` (lines 158–160) & `\label{arbthm2}` (lines 858–868):
    `Digraph.exists_isStepKernel_ncard_le_of_isRootedTree_le`.
  - Abstract (lines 98–99) & Introduction `\label{openconj}` context (lines 145–156):
    `Digraph.IsStronglyConnected.exists_isStepKernel_ncard_le_of_one_lt_card`,
    `Digraph.IsStronglyConnected.exists_isStepKernel_ncard_le_div_add_one`.
-/

@[expose] public section

open Function Relation Digraph

namespace Papers.arxiv_2409_05039

private lemma eq_of_mem_of_ncard_le_one {α : Type*} {s : Set α} (hs : s.Finite)
    (hle : s.ncard ≤ 1) {a b : α} (ha : a ∈ s) (hb : b ∈ s) : a = b := by
  by_contra hne
  have hsub : ({a, b} : Set α) ⊆ s := by rintro x (rfl | rfl) <;> assumption
  have h2 : ({a, b} : Set α).ncard ≤ s.ncard := Set.ncard_le_ncard hsub hs
  rw [Set.ncard_pair hne] at h2
  omega

/-! ### 1. Reachability from a unique source and acyclic `k`-covering -/

section AcyclicCovering
universe u
variable {V : Type u}

/-- In a finite acyclic digraph `D`, if every source of `D` equals `r`, then every vertex of `D`
is reachable from `r` by a directed walk. -/
theorem IsAcyclic.reflTransGen_of_isSource_unique [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    {r : V} (huniq : ∀ s : V, D.IsSource s → s = r) (w : V) :
    ReflTransGen D.Adj r w := by
  have : IsTrans V (TransGen D.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen D.Adj) := ⟨hD⟩
  have hwf : WellFounded (TransGen D.Adj) := Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj)
  induction w using hwf.induction with
  | h x ih =>
    by_cases hx : D.IsSource x
    · rw [huniq x hx]
    · rw [isSource_iff] at hx
      push Not at hx
      obtain ⟨u, hux⟩ := hx
      exact (ih u (.single hux)).tail hux

/-- Decompose a positive-length directed walk at its initial arc. -/
private lemma exists_first_step_arrowWalk {D : Digraph V} {v w : V}
    (p : TauCeti.ArrowWalk D.AdjHom v w) (hp : 0 < p.length) :
    ∃ (u : V) (_ : D.Adj v u) (q : TauCeti.ArrowWalk D.AdjHom u w),
      q.length + 1 = p.length := by
  induction p with
  | nil => exact (Nat.lt_irrefl 0 hp).elim
  | @cons x y r e ih =>
    cases r with
    | nil => exact ⟨y, e.down, .nil y, rfl⟩
    | @cons z _ r' e' =>
      obtain ⟨u, hvu, q, hq⟩ := ih (Nat.succ_pos _)
      exact ⟨u, hvu, q.cons e, congrArg (· + 1) hq⟩

/-- Every vertex appearing along `q : ArrowWalk D.AdjHom u w` is reachable from `u`. -/
private lemma reflTransGen_of_mem_vertices {D : Digraph V} {u w : V}
    (q : TauCeti.ArrowWalk D.AdjHom u w) :
    ∀ {z : V}, z ∈ q.vertices → ReflTransGen D.Adj u z := by
  induction q with
  | nil =>
    intro z hz
    have hzeq : z = u := by simpa [TauCeti.ArrowWalk.vertices] using hz
    exact hzeq ▸ .refl
  | @cons x y r e ih =>
    intro z hz
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    refine hz.elim ih fun hzy ↦ hzy ▸ ?_
    exact (ih (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ u x r)).tail e.down

/-- Forward reachable vertex set `{w : V | ReflTransGen D.Adj v w}` from `v`. -/
private def reachFrom (D : Digraph V) (v : V) : Set V :=
  {w : V | ReflTransGen D.Adj v w}

/-- In a finite acyclic digraph `D`, any walk starting at `u` visits `q.length + 1` distinct
vertices inside `reachFrom D u`. -/
private lemma length_add_one_le_ncard_reachFrom [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    {u w : V} (q : TauCeti.ArrowWalk D.AdjHom u w) :
    q.length + 1 ≤ (reachFrom D u).ncard := by
  classical
  have hnodup : q.vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def q).mp (hD.isPath_arrowWalk q)
  have hvlen : q.vertices.length = q.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u w q
  have hsub : (q.vertices.toFinset : Set V) ⊆ reachFrom D u := by
    intro z hz
    exact reflTransGen_of_mem_vertices q (List.mem_toFinset.mp hz)
  have hncard : (q.vertices.toFinset : Set V).ncard = q.length + 1 := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, hvlen]
  exact hncard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Along any arc `D.Adj v u` of an acyclic digraph `D`, `reachFrom D u` is a proper subset of
`reachFrom D v`. -/
private lemma reachFrom_ssubset_of_adj {D : Digraph V} (hD : D.IsAcyclic) {v u : V}
    (hvu : D.Adj v u) : reachFrom D u ⊂ reachFrom D v := by
  refine ⟨fun z hz ↦ .head hvu hz, fun hsub ↦ ?_⟩
  have hvv : ReflTransGen D.Adj u v := hsub (.refl : v ∈ reachFrom D v)
  rcases reflTransGen_iff_eq_or_transGen.mp hvv with rfl | hv'
  exacts [hD v (.single hvu), hD v (.head hvu hv')]

/-- Minimality of `(reachFrom D v).ncard` among vertices with `k + 1 ≤ (reachFrom D u).ncard`
forces `{v}` to `k`-cover `reachFrom D v`. -/
private lemma stepCovers_singleton_reachFrom_of_minimal [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) {k : ℕ} {v : V}
    (hmin : ∀ u : V, k + 1 ≤ (reachFrom D u).ncard →
      (reachFrom D v).ncard ≤ (reachFrom D u).ncard) :
    D.StepCovers k {v} (reachFrom D v) := by
  intro w hw
  refine ⟨v, Set.mem_singleton v, ?_⟩
  have hne_top : D.edist v w ≠ ⊤ := edist_ne_top_iff_reflTransGen.mpr hw
  obtain ⟨p, hp_len⟩ := exists_arrowWalk_length_eq_edist_of_ne_top hne_top
  rw [← hp_len, Nat.cast_le]
  by_contra hgt
  have hpos : 0 < p.length := by omega
  obtain ⟨u, hvu, q, hq⟩ := exists_first_step_arrowWalk p hpos
  have hu_ge : k + 1 ≤ (reachFrom D u).ncard := by
    have hq_le := length_add_one_le_ncard_reachFrom hD q
    omega
  have hlt : (reachFrom D u).ncard < (reachFrom D v).ncard :=
    Set.ncard_lt_ncard (reachFrom_ssubset_of_adj hD hvu) (Set.toFinite _)
  exact Nat.not_lt.mpr (hmin u hu_ge) hlt

/-- Deleting `reachFrom D v` for `v ≠ r` preserves the unique source `r`. -/
private lemma existsUnique_isSource_induce_compl_reachFrom {D : Digraph V} {r v : V}
    (hr : D.IsSource r) (huniq : ∀ s : V, D.IsSource s → s = r) (hvr : v ≠ r) :
    ∃ hrS : r ∈ (reachFrom D v)ᶜ,
      (D.induce (reachFrom D v)ᶜ).IsSource ⟨r, hrS⟩ ∧
        ∀ s : ↥(reachFrom D v)ᶜ, (D.induce (reachFrom D v)ᶜ).IsSource s → s = ⟨r, hrS⟩ := by
  have hrS : r ∈ (reachFrom D v)ᶜ := fun hvr_path ↦ hvr (hr.eq_of_reflTransGen hvr_path)
  refine ⟨hrS, fun u hur ↦ hr u.1 (induce_adj.mp hur), fun s hs ↦ Subtype.ext ?_⟩
  by_contra hsr
  have hnsrc : ¬ D.IsSource s.1 := fun hsD ↦ hsr (huniq s.1 hsD)
  rw [isSource_iff] at hnsrc
  push Not at hnsrc
  obtain ⟨u, hus⟩ := hnsrc
  have huS : u ∈ (reachFrom D v)ᶜ := fun hvu ↦ s.2 (hvu.tail hus)
  exact hs ⟨u, huS⟩ (induce_adj.mpr hus)

/-- Singleton covering conclusion for `{r}` whenever `D.StepCovers k {r} Set.univ`. -/
private lemma singleton_stepCovers_univ_bounds [Finite V] {D : Digraph V} {k : ℕ} {r : V}
    (hcov : D.StepCovers k {r} Set.univ) :
    ∃ X : Set V, D.StepCovers k X Set.univ ∧
      (X.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 1) / ((k : ℝ) + 1) ∧
      (Nat.card V = 1 ∨ (X.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 2) / ((k : ℝ) + 1) ∨
        ¬ D.IsStableSet X) := by
  have : Nonempty V := ⟨r⟩
  have hpos : 1 ≤ Nat.card V := Nat.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hncard : (({r} : Set V).ncard : ℝ) = 1 := by simp
  have hub₁ : (({r} : Set V).ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 1) / ((k : ℝ) + 1) := by
    rw [hncard]
    have h1' : (1 : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hpos
    have hdiv : (0 : ℝ) ≤ ((Nat.card V : ℝ) - 1) / ((k : ℝ) + 1) :=
      div_nonneg (by linarith) hk_pos.le
    linarith
  refine ⟨{r}, hcov, hub₁, ?_⟩
  rcases eq_or_lt_of_le hpos with h1 | h2
  · exact .inl h1.symm
  · right; left
    rw [hncard]
    have h2' : (2 : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast h2
    have hdiv : (0 : ℝ) ≤ ((Nat.card V : ℝ) - 2) / ((k : ℝ) + 1) :=
      div_nonneg (by linarith) hk_pos.le
    linarith

/-- Every source of a digraph must belong to any vertex set that `k`-covers `Set.univ`. -/
private lemma mem_of_isSource_of_stepCovers_univ {D : Digraph V} {k : ℕ} {X : Set V}
    (hcov : D.StepCovers k X Set.univ) {r : V} (hr : D.IsSource r) : r ∈ X := by
  obtain ⟨x, hx, hle⟩ := hcov (Set.mem_univ r)
  have hne : D.edist x r ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
  exact (hr.eq_of_reflTransGen (edist_ne_top_iff_reflTransGen.mp hne)) ▸ hx

/-- Every finite acyclic digraph `D` with a unique source admits a vertex subset `X` that
`k`-covers `Set.univ` of cardinality at most `1 + (|V| - 1) / (k + 1)` such that either
`|V| = 1`, `|X| ≤ 1 + (|V| - 2) / (k + 1)`, or `X` is not stable in `D`. -/
theorem IsAcyclic.exists_stepCovers_univ_ncard_le [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) (hsrc : ∃! r : V, D.IsSource r) (k : ℕ) :
    ∃ X : Set V, D.StepCovers k X Set.univ ∧
      (X.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 1) / ((k : ℝ) + 1) ∧
      (Nat.card V = 1 ∨ (X.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 2) / ((k : ℝ) + 1) ∨
        ¬ D.IsStableSet X) := by
  suffices hmain : ∀ (n : ℕ) {W : Type u} [Finite W] {E : Digraph W},
      Nat.card W = n → E.IsAcyclic → (∃! r : W, E.IsSource r) →
        ∃ X : Set W, E.StepCovers k X Set.univ ∧
          (X.ncard : ℝ) ≤ 1 + ((Nat.card W : ℝ) - 1) / ((k : ℝ) + 1) ∧
          (Nat.card W = 1 ∨ (X.ncard : ℝ) ≤ 1 + ((Nat.card W : ℝ) - 2) / ((k : ℝ) + 1) ∨
            ¬ E.IsStableSet X) from
    hmain (Nat.card V) rfl hD hsrc
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ E hcard hE hEsrc
    obtain ⟨r, hr, huniq⟩ := hEsrc
    have hreach_r : reachFrom E r = Set.univ :=
      Set.eq_univ_iff_forall.mpr (IsAcyclic.reflTransGen_of_isSource_unique hE huniq)
    by_cases hle_k : Nat.card W ≤ k
    · refine singleton_stepCovers_univ_bounds fun w _ ↦ ⟨r, Set.mem_singleton r, ?_⟩
      obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
        (IsAcyclic.reflTransGen_of_isSource_unique hE huniq w)
      have hplen : p.length + 1 ≤ Nat.card W := by
        have h1 := length_add_one_le_ncard_reachFrom hE p
        rwa [hreach_r, Set.ncard_univ] at h1
      exact (edist_le_length p).trans (Nat.cast_le.mpr (by omega))
    · have hk_card : k + 1 ≤ (reachFrom E r).ncard := by
        rw [hreach_r, Set.ncard_univ]; omega
      let M : Set ℕ :=
        (fun u : W ↦ (reachFrom E u).ncard) '' {u : W | k + 1 ≤ (reachFrom E u).ncard}
      have hM : M.Nonempty := ⟨(reachFrom E r).ncard, r, hk_card, rfl⟩
      obtain ⟨v, hv_ge, hv_min_eq⟩ := Nat.sInf_mem hM
      change k + 1 ≤ (reachFrom E v).ncard at hv_ge
      have hv_min : ∀ u : W, k + 1 ≤ (reachFrom E u).ncard →
          (reachFrom E v).ncard ≤ (reachFrom E u).ncard :=
        fun u hu ↦ hv_min_eq.trans_le (Nat.sInf_le ⟨u, hu, rfl⟩)
      have hcov_v : E.StepCovers k {v} (reachFrom E v) :=
        stepCovers_singleton_reachFrom_of_minimal hE hv_min
      by_cases hvr : v = r
      · subst hvr
        rw [hreach_r] at hcov_v
        exact singleton_stepCovers_univ_bounds hcov_v
      · let S : Set W := (reachFrom E v)ᶜ
        obtain ⟨hrS, hr'_src, hr'_uniq⟩ :=
          existsUnique_isSource_induce_compl_reachFrom hr huniq hvr
        have hpart : (reachFrom E v).ncard + S.ncard = Nat.card W :=
          Set.ncard_add_ncard_compl (reachFrom E v)
        have hcard_S : Nat.card S = S.ncard := Nat.card_coe_set_eq S
        have hlt_S : Nat.card S < n := by omega
        obtain ⟨X', hcov', hub', hor'⟩ :=
          ih (Nat.card S) hlt_S rfl (hE.induce S) ⟨⟨r, hrS⟩, hr'_src, hr'_uniq⟩
        let X₀ : Set W := (↑) '' X'
        let X : Set W := insert v X₀
        have hv_not_X₀ : v ∉ X₀ := by
          rintro ⟨x, -, hxv⟩
          exact x.2 (hxv ▸ (.refl : v ∈ reachFrom E v))
        have hX_ncard : X.ncard = X'.ncard + 1 := by
          rw [Set.ncard_insert_of_notMem hv_not_X₀ (Set.toFinite _),
            Set.ncard_image_of_injective _ Subtype.val_injective]
        have hcov_X : E.StepCovers k X Set.univ := by
          have hcov_S : E.StepCovers k X₀ S := by
            simpa only [Subtype.coe_image_univ] using hcov'.image_val_of_induce
          have hunion := (hcov_S.mono_left (Set.subset_insert v X₀)).union
            (hcov_v.mono_left (Set.singleton_subset_iff.mpr (.inl rfl)))
          rwa [Set.compl_union_self] at hunion
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hcard_ineq : (Nat.card S : ℝ) + ((k : ℝ) + 1) ≤ (Nat.card W : ℝ) := by
          exact_mod_cast (show Nat.card S + (k + 1) ≤ Nat.card W by omega)
        have hstep_bound : ∀ c : ℝ,
            (X'.ncard : ℝ) ≤ 1 + ((Nat.card S : ℝ) - c) / ((k : ℝ) + 1) →
              (X.ncard : ℝ) ≤ 1 + ((Nat.card W : ℝ) - c) / ((k : ℝ) + 1) := by
          intro c hc
          have hcastX : (X.ncard : ℝ) = (X'.ncard : ℝ) + 1 := by exact_mod_cast hX_ncard
          have hsh : ((Nat.card S : ℝ) - c) / ((k : ℝ) + 1) + 1 =
              ((Nat.card S : ℝ) + ((k : ℝ) + 1) - c) / ((k : ℝ) + 1) := by
            rw [div_add_one hk_pos.ne']
            ring
          have hdiv : ((Nat.card S : ℝ) + ((k : ℝ) + 1) - c) / ((k : ℝ) + 1) ≤
              ((Nat.card W : ℝ) - c) / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_right (by linarith) hk_pos.le
          linarith
        refine ⟨X, hcov_X, hstep_bound 1 hub', ?_⟩
        rcases hor' with hS1 | hub2' | hnst'
        · right; right
          have hr'_mem : (⟨r, hrS⟩ : S) ∈ X' :=
            mem_of_isSource_of_stepCovers_univ hcov' hr'_src
          have hr_mem : r ∈ X := .inr ⟨⟨r, hrS⟩, hr'_mem, rfl⟩
          have hv_mem : v ∈ X := .inl rfl
          have hnsrc_v : ¬ E.IsSource v := fun hv_src ↦ hvr (huniq v hv_src)
          rw [isSource_iff] at hnsrc_v
          push Not at hnsrc_v
          obtain ⟨u, huv⟩ := hnsrc_v
          have huS : u ∈ S := fun hvu ↦ hE v (TransGen.tail' hvu huv)
          have hur : u = r := eq_of_mem_of_ncard_le_one (Set.toFinite S) (by omega) huS hrS
          exact fun hstX ↦ hstX hr_mem hv_mem (hur ▸ huv)
        · exact .inr (.inl (hstep_bound 2 hub2'))
        · exact .inr (.inr fun hstX ↦
            hnst' (isStableSet_induce_iff.mpr (hstX.subset (Set.subset_insert v X₀))))

end AcyclicCovering

/-! ### 2. `k`-kernels in unique-source acyclic digraphs -/

section AcyclicKernels
variable {V : Type*}

/-- For every `1 ≤ k`, any finite acyclic digraph `D` on at least two vertices with a unique source
admits a `k`-kernel `K` satisfying `(K.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 2) / (k : ℝ)`. -/
theorem IsAcyclic.exists_isStepKernel_ncard_le [Finite V] {D : Digraph V} {k : ℕ}
    (hk : 1 ≤ k) (hD : D.IsAcyclic) (hcard : 2 ≤ Nat.card V) (hsrc : ∃! r : V, D.IsSource r) :
    ∃ K : Set V, D.IsStepKernel k K ∧
      (K.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 2) / (k : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨X, hcovX, hubX, horX⟩ := IsAcyclic.exists_stepCovers_univ_ncard_le hD hsrc m
  obtain ⟨Y', hY', -⟩ := (hD.induce X).existsUnique_isStepKernel_one
  obtain ⟨hstK, hcovKX⟩ := hY'.image_val_of_induce
  let K : Set V := (↑) '' Y'
  have hKX : K ⊆ X := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hcovK : D.StepCovers (m + 1) K Set.univ := by
    have htr := hcovKX.trans hcovX
    rwa [Nat.add_comm 1 m] at htr
  have hk_cast : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  refine ⟨K, ⟨hstK, hcovK⟩, ?_⟩
  rcases horX with h1 | hub2 | hnst
  · omega
  · have hle_nc : (K.ncard : ℝ) ≤ (X.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hKX (Set.toFinite X)
    rw [← hk_cast]
    exact hle_nc.trans hub2
  · have hne : K ≠ X := fun hEq ↦ hnst (hEq ▸ hstK)
    have hlt_nc : K.ncard + 1 ≤ X.ncard :=
      Set.ncard_lt_ncard (ssubset_of_subset_of_ne hKX hne) (Set.toFinite X)
    have hcast_lt : (K.ncard : ℝ) + 1 ≤ (X.ncard : ℝ) := by exact_mod_cast hlt_nc
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hK_le : (K.ncard : ℝ) ≤ ((Nat.card V : ℝ) - 1) / ((m : ℝ) + 1) := by linarith
    have hdiff : ((Nat.card V : ℝ) - 1) / ((m : ℝ) + 1) ≤
        1 + ((Nat.card V : ℝ) - 2) / ((m : ℝ) + 1) := by
      have h1 : 1 + ((Nat.card V : ℝ) - 2) / ((m : ℝ) + 1) =
          ((Nat.card V : ℝ) - 1 + (m : ℝ)) / ((m : ℝ) + 1) := by
        rw [one_add_div hm_pos.ne']
        ring
      rw [h1]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
    rw [← hk_cast]
    exact hK_le.trans hdiff

end AcyclicKernels

/-! ### 3. Tightness family for unique-source acyclic `k`-kernels -/

section TightnessFamily

/-- The tightness digraph on `Fin 2 ⊕ (Fin m × Fin k)` consisting of an arc `.inl 0 → .inl 1`
together with `m` vertex-disjoint directed paths of `k` vertices rooted out of `.inl 1`. -/
def acyclicKernelTightDigraph (m k : ℕ) : Digraph (Fin 2 ⊕ (Fin m × Fin k)) where
  Adj
    | .inl u, .inl v => u = 0 ∧ v = 1
    | .inl u, .inr (_, j) => u = 1 ∧ j.1 = 0
    | .inr _, .inl _ => False
    | .inr (i₁, j₁), .inr (i₂, j₂) => i₁ = i₂ ∧ j₂.1 = j₁.1 + 1

lemma acyclicKernelTightDigraph_def (m k : ℕ) :
    acyclicKernelTightDigraph m k =
      ⟨fun a b ↦ match a, b with
        | .inl u, .inl v => u = 0 ∧ v = 1
        | .inl u, .inr (_, j) => u = 1 ∧ j.1 = 0
        | .inr _, .inl _ => False
        | .inr (i₁, j₁), .inr (i₂, j₂) => i₁ = i₂ ∧ j₂.1 = j₁.1 + 1⟩ := rfl

@[simp, grind =] theorem acyclicKernelTightDigraph_adj_inl_inl (m k : ℕ) (u v : Fin 2) :
    (acyclicKernelTightDigraph m k).Adj (.inl u) (.inl v) ↔ u = 0 ∧ v = 1 := .rfl

@[simp, grind =] theorem acyclicKernelTightDigraph_adj_inl_inr (m k : ℕ) (u : Fin 2)
    (p : Fin m × Fin k) :
    (acyclicKernelTightDigraph m k).Adj (.inl u) (.inr p) ↔ u = 1 ∧ p.2.1 = 0 := .rfl

@[simp, grind =] theorem acyclicKernelTightDigraph_adj_inr_inl (m k : ℕ)
    (p : Fin m × Fin k) (v : Fin 2) :
    (acyclicKernelTightDigraph m k).Adj (.inr p) (.inl v) ↔ False := .rfl

@[simp, grind =] theorem acyclicKernelTightDigraph_adj_inr_inr (m k : ℕ)
    (p₁ p₂ : Fin m × Fin k) :
    (acyclicKernelTightDigraph m k).Adj (.inr p₁) (.inr p₂) ↔
      p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2.1 + 1 := .rfl

/-- Topological depth grading on `Fin 2 ⊕ (Fin m × Fin k)` increasing by `1` on each arc. -/
private def tightRank {m k : ℕ} : Fin 2 ⊕ (Fin m × Fin k) → ℕ
  | .inl u => u.1
  | .inr (_, j) => j.1 + 2

private lemma tightRank_adj {m k : ℕ} {a b : Fin 2 ⊕ (Fin m × Fin k)}
    (h : (acyclicKernelTightDigraph m k).Adj a b) : tightRank b = tightRank a + 1 := by
  rcases a with u | ⟨i₁, j₁⟩ <;> rcases b with v | ⟨i₂, j₂⟩
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, hj⟩; change j₂.1 + 2 = 1 + 1; omega
  · exact h.elim
  · rcases h with ⟨_, hj⟩; change j₂.1 + 2 = (j₁.1 + 2) + 1; omega

private lemma tightRank_arrowWalk {m k : ℕ} {a b : Fin 2 ⊕ (Fin m × Fin k)}
    (p : TauCeti.ArrowWalk (acyclicKernelTightDigraph m k).AdjHom a b) :
    tightRank b = tightRank a + p.length := by
  induction p with
  | nil => exact (Nat.add_zero _).symm
  | @cons x y q e ih =>
    have hadj := tightRank_adj e.down
    change tightRank y = tightRank a + (TauCeti.ArrowWalk.length q + 1)
    omega

private lemma inr_branch_of_reflTransGen {m k : ℕ} {i : Fin m} {j : Fin k}
    {b : Fin 2 ⊕ (Fin m × Fin k)}
    (h : ReflTransGen (acyclicKernelTightDigraph m k).Adj (.inr (i, j)) b) :
    ∃ j' : Fin k, b = .inr (i, j') := by
  induction h with
  | refl => exact ⟨j, rfl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨jx, rfl⟩ := ih
    rcases y with v | ⟨iy, jy⟩
    · exact hxy.elim
    · exact ⟨jy, by rw [← hxy.1]⟩

private lemma edist_acyclicKernelTightDigraph_inr_zero_le {m k : ℕ} (hk : 1 ≤ k) (i : Fin m) :
    ∀ (n : ℕ) (hn : n < k),
      (acyclicKernelTightDigraph m k).edist (.inr (i, ⟨0, hk⟩)) (.inr (i, ⟨n, hn⟩)) ≤ n
  | 0, _ => by simp
  | n + 1, hn => by
    have ih := edist_acyclicKernelTightDigraph_inr_zero_le hk i n (by omega)
    have hadj : (acyclicKernelTightDigraph m k).Adj
        (.inr (i, ⟨n, by omega⟩)) (.inr (i, ⟨n + 1, hn⟩)) := ⟨rfl, rfl⟩
    have htri := (acyclicKernelTightDigraph m k).edist_triangle
      (.inr (i, ⟨0, hk⟩)) (.inr (i, ⟨n, by omega⟩)) (.inr (i, ⟨n + 1, hn⟩))
    exact htri.trans (by simpa [Nat.cast_add] using add_le_add ih (edist_le_of_adj hadj))

private lemma natCard_acyclicKernelTightVertex (m k : ℕ) :
    Nat.card (Fin 2 ⊕ (Fin m × Fin k)) = 2 + m * k := by
  simp

/-- For every `m, k : ℕ`, `acyclicKernelTightDigraph m k` is acyclic. -/
theorem isAcyclic_acyclicKernelTightDigraph (m k : ℕ) :
    (acyclicKernelTightDigraph m k).IsAcyclic := by
  rw [isAcyclic_iff_forall_arrowWalk_length_eq_zero]
  intro v p
  have hrk := tightRank_arrowWalk p
  omega

/-- A vertex of `acyclicKernelTightDigraph m k` is a source if and only if it is `.inl 0`. -/
theorem isSource_acyclicKernelTightDigraph_iff (m k : ℕ) (v : Fin 2 ⊕ (Fin m × Fin k)) :
    (acyclicKernelTightDigraph m k).IsSource v ↔ v = .inl 0 := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · rcases v with u | ⟨i, j⟩
    · fin_cases u
      · rfl
      · exact (hv (.inl 0) ⟨rfl, rfl⟩).elim
    · rcases eq_or_ne j.1 0 with hj0 | hjpos
      · exact (hv (.inl 1) ⟨rfl, hj0⟩).elim
      · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hjpos
        exact (hv (.inr (i, ⟨n, by omega⟩)) ⟨rfl, hn⟩).elim
  · rintro rfl (u | ⟨i, j⟩) hadj
    · exact absurd hadj.2 (by decide)
    · exact hadj

/-- `.inl 0` is the unique source of `acyclicKernelTightDigraph m k`. -/
theorem existsUnique_isSource_acyclicKernelTightDigraph (m k : ℕ) :
    ∃! r : Fin 2 ⊕ (Fin m × Fin k), (acyclicKernelTightDigraph m k).IsSource r :=
  ⟨.inl 0, (isSource_acyclicKernelTightDigraph_iff m k (.inl 0)).mpr rfl,
    fun _ hs ↦ (isSource_acyclicKernelTightDigraph_iff m k _).mp hs⟩

/-- Joint verification of acyclicity, exact vertex count `2 + m * k ≥ 2`, and source uniqueness for
`acyclicKernelTightDigraph m k`. -/
theorem acyclicKernelTightDigraph_hypotheses_and_card (m k : ℕ) :
    (acyclicKernelTightDigraph m k).IsAcyclic ∧
      Nat.card (Fin 2 ⊕ (Fin m × Fin k)) = 2 + m * k ∧
      2 ≤ Nat.card (Fin 2 ⊕ (Fin m × Fin k)) ∧
      ∃! r : Fin 2 ⊕ (Fin m × Fin k), (acyclicKernelTightDigraph m k).IsSource r := by
  have hcard := natCard_acyclicKernelTightVertex m k
  exact ⟨isAcyclic_acyclicKernelTightDigraph m k, hcard, by omega,
    existsUnique_isSource_acyclicKernelTightDigraph m k⟩

/-- **Tightness lower bound**: for `1 ≤ k`, every `k`-kernel `K` of
`acyclicKernelTightDigraph m k` has size at least `1 + (|V| - 2) / k`. -/
theorem le_ncard_of_isStepKernel_acyclicKernelTightDigraph {m k : ℕ} (hk : 1 ≤ k)
    {K : Set (Fin 2 ⊕ (Fin m × Fin k))}
    (hK : (acyclicKernelTightDigraph m k).IsStepKernel k K) :
    1 + ((Nat.card (Fin 2 ⊕ (Fin m × Fin k)) : ℝ) - 2) / (k : ℝ) ≤ (K.ncard : ℝ) := by
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have h0_src : (acyclicKernelTightDigraph m (k' + 1)).IsSource (.inl 0) :=
    (isSource_acyclicKernelTightDigraph_iff m (k' + 1) (.inl 0)).mpr rfl
  have h0_mem : (.inl 0 : Fin 2 ⊕ (Fin m × Fin (k' + 1))) ∈ K := hK.mem_of_isSource h0_src
  have h1_notMem : (.inl 1 : Fin 2 ⊕ (Fin m × Fin (k' + 1))) ∉ K :=
    fun h1 ↦ hK.isStableSet h0_mem h1 ⟨rfl, rfl⟩
  have hex_branch : ∀ i : Fin m, ∃ j : Fin (k' + 1), (.inr (i, j) : _) ∈ K := by
    intro i
    let top_i : Fin 2 ⊕ (Fin m × Fin (k' + 1)) := .inr (i, ⟨k', Nat.lt_succ_self k'⟩)
    obtain ⟨z, hzK, p, hp_len⟩ :=
      (stepCovers_iff_exists_arrowWalk.mp hK.stepCovers) (Set.mem_univ top_i)
    have hrk := tightRank_arrowWalk p
    change k' + 2 = tightRank z + p.length at hrk
    rcases z with u | ⟨i', j'⟩
    · fin_cases u
      · change k' + 2 = 0 + p.length at hrk; omega
      · exact (h1_notMem hzK).elim
    · obtain ⟨_, heq⟩ := inr_branch_of_reflTransGen (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩)
      have hi : i' = i := (Prod.mk.inj (Sum.inr.inj heq)).1.symm
      exact ⟨j', hi ▸ hzK⟩
  let f : Unit ⊕ Fin m → Fin 2 ⊕ (Fin m × Fin (k' + 1))
    | .inl () => .inl 0
    | .inr i => .inr (i, (hex_branch i).choose)
  have hf_inj : Injective f := by
    rintro (⟨⟩ | i₁) (⟨⟩ | i₂) h
    · rfl
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inl_ne_inr h.symm).elim
    · exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj h)).1
  have hf_sub : Set.range f ⊆ K := by
    rintro _ ⟨⟨⟩ | i, rfl⟩
    · exact h0_mem
    · exact (hex_branch i).choose_spec
  have hncard_ge : 1 + m ≤ K.ncard := by
    have hrng : (Set.range f).ncard = 1 + m := by
      rw [Set.ncard_range_of_injective hf_inj]
      simp
    have hle := Set.ncard_le_ncard hf_sub (Set.toFinite K)
    omega
  have hk_ne : ((k' : ℝ) + 1) ≠ 0 := by positivity
  rw [natCard_acyclicKernelTightVertex m (k' + 1)]
  have hsimp : 1 + (((2 + m * (k' + 1) : ℕ) : ℝ) - 2) / ((k' + 1 : ℕ) : ℝ) = 1 + (m : ℝ) := by
    push_cast
    rw [add_sub_cancel_left, mul_div_cancel_right₀ (m : ℝ) hk_ne]
  rw [hsimp]
  exact_mod_cast hncard_ge

/-- **Exact tightness attainment**: for `1 ≤ k`, `acyclicKernelTightDigraph m k` admits a
`k`-kernel `K` of exact size `1 + (|V| - 2) / k`. -/
theorem exists_isStepKernel_acyclicKernelTightDigraph_ncard_eq {m k : ℕ} (hk : 1 ≤ k) :
    ∃ K : Set (Fin 2 ⊕ (Fin m × Fin k)),
      (acyclicKernelTightDigraph m k).IsStepKernel k K ∧
        (K.ncard : ℝ) = 1 + ((Nat.card (Fin 2 ⊕ (Fin m × Fin k)) : ℝ) - 2) / (k : ℝ) := by
  let g : Unit ⊕ Fin m → Fin 2 ⊕ (Fin m × Fin k)
    | .inl () => .inl 0
    | .inr i => .inr (i, ⟨0, hk⟩)
  let K : Set (Fin 2 ⊕ (Fin m × Fin k)) := Set.range g
  have hg_inj : Injective g := by
    rintro (⟨⟩ | i₁) (⟨⟩ | i₂) h
    · rfl
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inl_ne_inr h.symm).elim
    · exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj h)).1
  have hst : (acyclicKernelTightDigraph m k).IsStableSet K := by
    rintro _ ⟨⟨⟩ | i₁, rfl⟩ _ ⟨⟨⟩ | i₂, rfl⟩ hadj
    · exact absurd hadj.2 (by decide)
    · exact absurd hadj.1 (by decide)
    · exact hadj
    · exact Nat.succ_ne_zero _ hadj.2.symm
  have hcov : (acyclicKernelTightDigraph m k).StepCovers k K Set.univ := by
    have hadj01 : (acyclicKernelTightDigraph m k).Adj (.inl 0) (.inl 1) := ⟨rfl, rfl⟩
    rintro (u | ⟨i, j⟩) _
    · fin_cases u
      · exact ⟨.inl 0, ⟨.inl (), rfl⟩, by simp⟩
      · exact ⟨.inl 0, ⟨.inl (), rfl⟩, (edist_le_of_adj hadj01).trans (Nat.cast_le.mpr hk)⟩
    · exact ⟨.inr (i, ⟨0, hk⟩), ⟨.inr i, rfl⟩,
        (edist_acyclicKernelTightDigraph_inr_zero_le hk i j.1 j.isLt).trans
          (Nat.cast_le.mpr j.isLt.le)⟩
  have hK : (acyclicKernelTightDigraph m k).IsStepKernel k K := ⟨hst, hcov⟩
  have hK_ncard : K.ncard = 1 + m := by
    rw [Set.ncard_range_of_injective hg_inj]
    simp
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨K, hK, ?_⟩
  rw [hK_ncard, natCard_acyclicKernelTightVertex m k]
  push_cast
  rw [add_sub_cancel_left, mul_div_cancel_right₀ (m : ℝ) hk_ne]

end TightnessFamily

/-! ### 4. `k`-kernels in arborescence-spanning and strongly connected digraphs -/

section ArborescenceKernels
variable {V : Type*}

/-- Decompose a finite loopless digraph `D` containing a spanning rooted tree `T ≤ D` along a
topological numbering of `T` into forward and backward acyclic spanning subdigraphs `D₁, D₂ ≤ D`
with `D₁` inheriting a unique source. -/
private lemma exists_acyclic_split_of_isRootedTree_le [Finite V] [Nonempty V] {D T : Digraph V}
    (hD : D.IsLoopless) (hTD : T ≤ D) (hT : T.IsRootedTree) :
    ∃ D₁ D₂ : Digraph V,
      D₁ ≤ D ∧ D₂ ≤ D ∧ D ≤ D₁ ⊔ D₂ ∧
        D₁.IsAcyclic ∧ D₂.IsAcyclic ∧ ∃! r : V, D₁.IsSource r := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨r, ⟨hr_src, hr_reach⟩, -⟩ := hT.existsUnique_root
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hT.isAcyclic
  have hr_min : ∀ v : V, σ r ≤ σ v := by
    intro v
    have hreach := hr_reach v
    induction hreach with
    | refl => exact le_rfl
    | tail _ hxy ih => exact ih.trans (hσ hxy).le
  let D₁ : Digraph V := ⟨fun u v ↦ D.Adj u v ∧ σ u < σ v⟩
  let D₂ : Digraph V := ⟨fun u v ↦ D.Adj u v ∧ σ v < σ u⟩
  have hT_le_D₁ : T ≤ D₁ := fun u v huv ↦ ⟨hTD huv, hσ huv⟩
  have hD_le_sup : D ≤ D₁ ⊔ D₂ := fun u v huv ↦ by
    rcases lt_or_gt_of_ne (σ.injective.ne (hD.ne_of_adj huv)) with hlt | hgt
    exacts [.inl ⟨huv, hlt⟩, .inr ⟨huv, hgt⟩]
  have hD₁_acyc : D₁.IsAcyclic := isAcyclic_iff_exists_equiv_fin.mpr ⟨σ, fun _ _ h ↦ h.2⟩
  have hD₂_acyc : D₂.IsAcyclic :=
    isAcyclic_reverse_iff.mp (isAcyclic_iff_exists_equiv_fin.mpr ⟨σ, fun _ _ h ↦ h.2⟩)
  have hD₁_src_r : D₁.IsSource r := fun u hur ↦ not_lt_of_ge (hr_min u) hur.2
  have hD₁_uniq : ∀ s : V, D₁.IsSource s → s = r :=
    fun s hs ↦ ((hs.anti hT_le_D₁).eq_of_reflTransGen (hr_reach s)).symm
  exact ⟨D₁, D₂, fun _ _ h ↦ h.1, fun _ _ h ↦ h.1, hD_le_sup,
    hD₁_acyc, hD₂_acyc, r, hD₁_src_r, hD₁_uniq⟩

/-- For every `2 ≤ k`, any finite loopless digraph `D` with `1 < Nat.card V` and a spanning rooted
tree `T ≤ D` admits a `k`-kernel `K` with
`(K.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 2) / ((k : ℝ) - 1)`. -/
theorem exists_isStepKernel_ncard_le_of_isRootedTree_le [Finite V] {D : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hD : D.IsLoopless) (hcard : 1 < Nat.card V)
    (hT : ∃ T : Digraph V, T ≤ D ∧ T.IsRootedTree) :
    ∃ K : Set V, D.IsStepKernel k K ∧
      (K.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 2) / ((k : ℝ) - 1) := by
  have : Nonempty V := by
    by_contra hne
    have : IsEmpty V := not_nonempty_iff.mp hne
    have hempty : (Set.univ : Set V) = ∅ := Set.eq_empty_of_isEmpty _
    rw [← Set.ncard_univ, hempty, Set.ncard_empty] at hcard
    omega
  obtain ⟨T, hTD, hT_tree⟩ := hT
  obtain ⟨D₁, D₂, hD₁le, hD₂le, hDsup, hD₁acyc, hD₂acyc, hD₁src⟩ :=
    exists_acyclic_split_of_isRootedTree_le hD hTD hT_tree
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hk' : 1 ≤ k' := by omega
  obtain ⟨X, hX_ker, hX_card⟩ :=
    IsAcyclic.exists_isStepKernel_ncard_le hk' hD₁acyc hcard hD₁src
  obtain ⟨Y', hY', -⟩ := (hD₂acyc.induce X).existsUnique_isStepKernel_one
  obtain ⟨hst₂, hcov₂⟩ := hY'.image_val_of_induce
  let K : Set V := (↑) '' Y'
  have hKX : K ⊆ X := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hst₁ : D₁.IsStableSet K := hX_ker.isStableSet.subset hKX
  have hstD : D.IsStableSet K := fun u hu v hv huv ↦
    (hDsup huv).elim (hst₁ hu hv) (hst₂ hu hv)
  have hcovD : D.StepCovers (k' + 1) K Set.univ := by
    have htr := (hcov₂.mono_digraph hD₂le).trans (hX_ker.stepCovers.mono_digraph hD₁le)
    rwa [Nat.add_comm 1 k'] at htr
  have hle_nc : (K.ncard : ℝ) ≤ (X.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hKX (Set.toFinite X)
  have hk_sub : (((k' + 1 : ℕ) : ℝ) - 1) = (k' : ℝ) := by push_cast; ring
  exact ⟨K, ⟨hstD, hcovD⟩, by rw [hk_sub]; exact hle_nc.trans hX_card⟩

/-- Every finite loopless strongly connected digraph `D` with `1 < Nat.card V` and `2 ≤ k` admits
a `k`-kernel `K` with `(K.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 2) / ((k : ℝ) - 1)`. -/
theorem IsStronglyConnected.exists_isStepKernel_ncard_le_of_one_lt_card [Finite V]
    {D : Digraph V} {k : ℕ} (hk : 2 ≤ k) (hD : D.IsLoopless)
    (hsc : D.IsStronglyConnected) (hcard : 1 < Nat.card V) :
    ∃ K : Set V, D.IsStepKernel k K ∧
      (K.ncard : ℝ) ≤ 1 + ((Nat.card V : ℝ) - 2) / ((k : ℝ) - 1) := by
  have : Nonempty V := by
    by_contra hne
    have : IsEmpty V := not_nonempty_iff.mp hne
    have hempty : (Set.univ : Set V) = ∅ := Set.eq_empty_of_isEmpty _
    rw [← Set.ncard_univ, hempty, Set.ncard_empty] at hcard
    omega
  exact exists_isStepKernel_ncard_le_of_isRootedTree_le hk hD hcard hsc.exists_isRootedTree_le

/-- Every finite loopless strongly connected digraph `D` and every `2 ≤ k` admits a `k`-kernel `K`
satisfying `(K.ncard : ℝ) ≤ (Nat.card V : ℝ) / ((k : ℝ) - 1) + 1`. -/
theorem IsStronglyConnected.exists_isStepKernel_ncard_le_div_add_one [Finite V]
    {D : Digraph V} {k : ℕ} (hk : 2 ≤ k) (hD : D.IsLoopless)
    (hsc : D.IsStronglyConnected) :
    ∃ K : Set V, D.IsStepKernel k K ∧
      (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / ((k : ℝ) - 1) + 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  by_cases hgt : 1 < Nat.card V
  · obtain ⟨K, hK, hle⟩ :=
      IsStronglyConnected.exists_isStepKernel_ncard_le_of_one_lt_card hk hD hsc hgt
    have hdiv : ((Nat.card V : ℝ) - 2) / ((k : ℝ) - 1) ≤ (Nat.card V : ℝ) / ((k : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) hk_pos.le
    exact ⟨K, hK, by linarith⟩
  · by_cases hne : Nonempty V
    · obtain ⟨v⟩ := hne
      have huniv_le : (Set.univ : Set V).ncard ≤ 1 := by rw [Set.ncard_univ]; omega
      have hcov : D.StepCovers k {v} Set.univ := fun w _ ↦
        ⟨v, Set.mem_singleton v, by
          have hwv : w = v := eq_of_mem_of_ncard_le_one (Set.toFinite _) huniv_le
            (Set.mem_univ w) (Set.mem_univ v)
          simp [hwv]⟩
      have hdiv_nonneg : (0 : ℝ) ≤ (Nat.card V : ℝ) / ((k : ℝ) - 1) :=
        div_nonneg (Nat.cast_nonneg _) hk_pos.le
      refine ⟨{v}, ⟨hD.isStableSet_singleton v, hcov⟩, ?_⟩
      rw [Set.ncard_singleton, Nat.cast_one]
      linarith
    · have : IsEmpty V := not_nonempty_iff.mp hne
      have hdiv_nonneg : (0 : ℝ) ≤ (Nat.card V : ℝ) / ((k : ℝ) - 1) :=
        div_nonneg (Nat.cast_nonneg _) hk_pos.le
      refine ⟨∅, ⟨isStableSet_empty D, fun w ↦ isEmptyElim w⟩, ?_⟩
      rw [Set.ncard_empty, Nat.cast_zero]
      linarith

end ArborescenceKernels

/-! ### 5. Non-degenerate intended-domain witnesses -/

section Witnesses

/-- The directed `3`-cycle `cycleFinThree` is not acyclic. -/
theorem not_isAcyclic_cycleFinThree : ¬ cycleFinThree.IsAcyclic :=
  fun h ↦ not_exists_isStepKernel_one_cycleFinThree ⟨_, h.isStepKernel_one_acyclicKernel⟩

/-- Non-degenerate intended-domain witness on `Fin 3`: `cycleFinThree` is loopless, strongly
connected, non-acyclic, satisfies `1 < Nat.card (Fin 3)` and possesses a spanning rooted tree, so
`exists_isStepKernel_ncard_le_of_isRootedTree_le` produces a `k`-kernel of size at most
`1 + 1 / (k - 1)` for every `2 ≤ k`. -/
theorem cycleFinThree_arborescence_kernel_witness :
    cycleFinThree.IsLoopless ∧
      cycleFinThree.IsStronglyConnected ∧
      ¬ cycleFinThree.IsAcyclic ∧
      1 < Nat.card (Fin 3) ∧
      (∃ T : Digraph (Fin 3), T ≤ cycleFinThree ∧ T.IsRootedTree) ∧
      ∀ k : ℕ, 2 ≤ k →
        ∃ K : Set (Fin 3), cycleFinThree.IsStepKernel k K ∧
          (K.ncard : ℝ) ≤ 1 + 1 / ((k : ℝ) - 1) := by
  have hcard : Nat.card (Fin 3) = 3 := Nat.card_fin 3
  have hgt : 1 < Nat.card (Fin 3) := by omega
  refine ⟨isLoopless_cycleFinThree, isStronglyConnected_cycleFinThree,
    not_isAcyclic_cycleFinThree, hgt, isStronglyConnected_cycleFinThree.exists_isRootedTree_le,
    fun k hk ↦ ?_⟩
  obtain ⟨K, hK, hle⟩ := exists_isStepKernel_ncard_le_of_isRootedTree_le hk
    isLoopless_cycleFinThree hgt isStronglyConnected_cycleFinThree.exists_isRootedTree_le
  rw [hcard, show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num] at hle
  exact ⟨K, hK, hle⟩

end Witnesses

end Papers.arxiv_2409_05039
