module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.OperationsAttachIso

/-!
# Attaching a New Hyperedge at Two Vertices (Section 8, Theorem 8.3)

Proves Section 8 Theorem 8.3 of R. Vishnupriya and R. Rajkumar, "New matrices for spectral
hypergraph theory, I" (`arXiv:2411.07214v1`), together with explicit errata disproofs and sharp
repairs for both parts:

1. **Theorem 8.3(i) — erratum and sharp repair**: when `{u, v} ∈ unifiedIndex H` (equivalently
   `∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈ H.inc e ∧ v ∈ H.inc e`), we refute the literal formula of
   `Part1.tex` lines 803--804 / 840--841 / 849--850 (which omitted the `T'' = {{v}, {u, v}}` and
   `T''' = {{u}, {v}, {u, v}}` deletion terms and retained spurious `x P({v}|{v}) - P(T|T)` terms)
   and prove the sharp 8-term identity `unifiedCharpoly_attachEdge_of_pair_mem` and
   `unifiedCharpoly_attachEdge_of_exists_edge`.
2. **Theorem 8.3(ii) — erratum and sharp repair**: when `{u, v} ∉ unifiedIndex H`, we refute the
   literal `α₂ = 0` piecewise branch when `#S = 1` (`Part1.tex` lines 817--820) on `K₂` (where
   `α₂ = 2 ^ (#S + 1) - 3 = 1` and charpoly degree is `6 ≠ 4`), and prove the sharp identity
   `unifiedCharpoly_attachEdge_of_pair_notMem` and `unifiedCharpoly_attachEdge_of_not_exists_edge`.

All results are proved under standard Lean axioms.

## Main declarations

- `unifiedCharpolyDelete_monic`, `natDegree_unifiedCharpolyDelete`.
- `unifiedCharpoly_attachEdge_of_pair_mem`, `unifiedCharpoly_attachEdge_of_exists_edge`.
- `erratumThreeEdge`, `erratum_theorem83i_counterexample`, `erratum_theorem83i_literal_false`.
- `unifiedCharpoly_attachEdge_of_pair_notMem`, `unifiedCharpoly_attachEdge_of_not_exists_edge`.
- `erratumK2`, `erratum_theorem83ii_counterexample`, `erratum_theorem83ii_literal_false`.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 8 (`\label{sec8}`,
  lines 799--864): Theorem 8.3(i) and (ii).

## Formalization Notes

- **Theorem 8.3(i)** (`Part1.tex`, lines 803--804, 840--841, 849--850): the literal expansion of
  $P_{A(G_H^{(3)})}(x)$ drops the $-x$ factor from $P_{A(G_H^{(2)} \backslash \{u, v\})}(x)$,
  omitting $+x P_{\mathbf{U}(H)(T'' \mid T'')}(x) - P_{\mathbf{U}(H)(T''' \mid T''')}(x)$ where
  $T'' = \{\{v\}, \{u, v\}\}$ and $T''' = \{\{u\}, \{v\}, \{u, v\}\}$ while retaining spurious
  $+x P_{\mathbf{U}(H)(\{v\} \mid \{v\})}(x) - P_{\mathbf{U}(H)(T \mid T)}(x)$
  (`erratum_theorem83i_counterexample`, `erratum_theorem83i_literal_false`).
- **Theorem 8.3(ii)** (`Part1.tex`, lines 817--820): the piecewise definition sets $\alpha_2 = 0$
  when $|S| = 1$, whereas $\{u, v\}$ and $S$ still form one isolated $K_2$ component in $G_{H'}$,
  so $\alpha_2 = 2^{|S|+1} - 3 = 1$ even when $|S| = 1$ (`erratum_theorem83ii_counterexample`,
  `erratum_theorem83ii_literal_false`).
-/

public section

open scoped Finset Polynomial BigOperators Matrix

namespace Papers.arxiv_2411_07214

section Section8Attach

/-! ### 1. Principal-Deletion Monicity, Degree, and Induced-Subgraph Bridge -/

section DeleteCharpolyHelpers

/-- `unifiedCharpolyDelete R H D` is always monic over any commutative ring `R`. -/
theorem unifiedCharpolyDelete_monic (R : Type*) [CommRing R] {V E : Type*}
    (H : MultiHypergraph V E) (D : Finset (unifiedIndex H)) :
    (unifiedCharpolyDelete R H D).Monic := by
  rw [unifiedCharpolyDelete_def]
  let _ := Classical.decEq (unifiedIndex H)
  let _ : Fintype {S : unifiedIndex H // S ∉ D} :=
    Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ D)
  exact Matrix.charpoly_monic _

/-- Over any nontrivial commutative ring `R`, `unifiedCharpolyDelete R H D` has natural degree
`eIndex H - #D`. -/
@[simp, grind =]
theorem natDegree_unifiedCharpolyDelete (R : Type*) [CommRing R] [Nontrivial R] {V E : Type*}
    (H : MultiHypergraph V E) (D : Finset (unifiedIndex H)) :
    (unifiedCharpolyDelete R H D).natDegree = eIndex H - #D := by
  rw [unifiedCharpolyDelete_def]
  let _ := Classical.decEq (unifiedIndex H)
  let _ : Fintype {S : unifiedIndex H // S ∉ D} :=
    Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ D)
  rw [Matrix.charpoly_natDegree_eq_dim]
  have hcard :
      @Fintype.card {S : unifiedIndex H // S ∉ D}
          (Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ D)) =
        Fintype.card (unifiedIndex H) - Fintype.card ↥D := by
    let _ : DecidablePred (fun S : unifiedIndex H ↦ S ∈ D) :=
      fun S ↦ @Finset.decidableMem _ (Classical.decEq (unifiedIndex H)) S D
    exact Fintype.card_subtype_compl (fun S : unifiedIndex H ↦ S ∈ D)
  rw [hcard, Fintype.card_coe D, Fintype.card_coe (unifiedIndex H), eIndex_def]

private lemma charpoly_induce_assocGraph_eq_delete (R : Type*) [CommRing R] {V E : Type*}
    {H : MultiHypergraph V E} (hH : IsSimple H) (D : Finset (unifiedIndex H))
    (f : Fintype ↑({S : unifiedIndex H | S ∉ D} : Set (unifiedIndex H)))
    (d : DecidableEq ↑({S : unifiedIndex H | S ∉ D} : Set (unifiedIndex H)))
    (r : DecidableRel ((assocGraph H).induce {S : unifiedIndex H | S ∉ D}).Adj) :
    (@Matrix.charpoly R _ _ d f
      (@SimpleGraph.adjMatrix R _ ((assocGraph H).induce {S : unifiedIndex H | S ∉ D}) r _ _)) =
      unifiedCharpolyDelete R H D := by
  classical
  let _ := Classical.decEq (unifiedIndex H)
  let _ : Fintype ↑({S : unifiedIndex H | S ∉ D} : Set (unifiedIndex H)) :=
    Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ D)
  let _ : DecidableRel ((assocGraph H).induce {S : unifiedIndex H | S ∉ D}).Adj :=
    Classical.decRel _
  exact (charpoly_induce_eq_of_inst (assocGraph H) f _ d _ r _).trans
    (charpoly_induce_assocGraph_eq_unifiedCharpolyDelete R hH D)

private lemma charpoly_adjMatrix_sum_of_inst {V W R : Type*} [CommRing R]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (dVW : DecidableEq (V ⊕ W)) (fVW : Fintype (V ⊕ W)) (rVW : DecidableRel (G ⊕g H).Adj)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj] :
    (@Matrix.charpoly R _ (V ⊕ W) dVW fVW
        (@SimpleGraph.adjMatrix R (V ⊕ W) (G ⊕g H) rVW _ _)) =
      (G.adjMatrix R).charpoly * (H.adjMatrix R).charpoly := by
  rw [Subsingleton.elim dVW (fun a b ↦ instDecidableEqSum a b),
    Subsingleton.elim fVW (instFintypeSum V W),
    Subsingleton.elim rVW (fun a b ↦ SimpleGraph.instDecidableRelSumAdj a b)]
  exact SimpleGraph.charpoly_adjMatrix_sum G H R

end DeleteCharpolyHelpers

/-! ### 2. Sharp Theorem 8.3(i) and (ii) -/

section Theorem83Sharp

/-- **Theorem 8.3(i), sharp form (unified-index formulation)**: when `{u, v} ∈ unifiedIndex H`,
the unified characteristic polynomial of `attachEdge H u v S` is the product of
`(X ^ 2 - 1) ^ (2 ^ (#S + 1) - 4)` with the 8-term `pendantThree` expansion. -/
theorem unifiedCharpoly_attachEdge_of_pair_mem (R : Type*) [CommRing R]
    {V E W : Type*} {H : MultiHypergraph V E} (hH : IsSimple H)
    {u v : V} (huv : u ≠ v) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    {S : Finset W} (hS : S.Nonempty)
    (hp : let _ := Classical.decEq V; ({u, v} : Finset V) ∈ unifiedIndex H) :
    let _ := Classical.decEq V
    let _ := Classical.decEq (unifiedIndex H)
    let su := singletonIndex H u hu
    let sv := singletonIndex H v hv
    let puv : unifiedIndex H := ⟨{u, v}, hp⟩
    unifiedCharpoly R (attachEdge H u v S) =
      (Polynomial.X ^ 2 - 1) ^ (2 ^ (#S + 1) - 4) *
        (Polynomial.X ^ 3 * unifiedCharpoly R H -
          Polynomial.X ^ 2 * unifiedCharpolyDelete R H {su} -
          Polynomial.X ^ 2 * unifiedCharpolyDelete R H {sv} +
          Polynomial.X * unifiedCharpolyDelete R H {su, sv} -
          Polynomial.X ^ 2 * unifiedCharpolyDelete R H {puv} +
          Polynomial.X * unifiedCharpolyDelete R H {su, puv} +
          Polynomial.X * unifiedCharpolyDelete R H {sv, puv} -
          unifiedCharpolyDelete R H {su, sv, puv}) := by
  classical
  intro _ _ su sv puv
  have ⟨w₀, hw₀⟩ := hS
  have hsu_sv : su ≠ sv := fun h ↦ huv (Finset.singleton_injective (congrArg Subtype.val h))
  have hsu_puv : su ≠ puv := fun h ↦ by
    have hcard := congrArg (fun T : unifiedIndex H ↦ #T.1) h
    change #({u} : Finset V) =
      #(let _ := Classical.decEq V; ({u, v} : Finset V)) at hcard
    rw [Subsingleton.elim (Classical.decEq V) inferInstance, Finset.card_singleton,
      Finset.card_pair huv] at hcard
    omega
  have hsv_puv : sv ≠ puv := fun h ↦ by
    have hcard := congrArg (fun T : unifiedIndex H ↦ #T.1) h
    change #({v} : Finset V) =
      #(let _ := Classical.decEq V; ({u, v} : Finset V)) at hcard
    rw [Subsingleton.elim (Classical.decEq V) inferInstance, Finset.card_singleton,
      Finset.card_pair huv] at hcard
    omega
  have hsimp' : IsSimple (attachEdge H u v S) := isSimple_attachEdge hH u v hS
  have hL : ((assocGraph (attachEdge H u v S)).adjMatrix R).charpoly =
      unifiedCharpoly R (attachEdge H u v S) := by
    have h := charpoly_assocGraph_eq_unifiedCharpoly R hsimp'
    rwa [Subsingleton.elim (Classical.decEq (unifiedIndex (attachEdge H u v S))) inferInstance]
      at h
  have hG : ((assocGraph H).adjMatrix R).charpoly = unifiedCharpoly R H := by
    have h := charpoly_assocGraph_eq_unifiedCharpoly R hH
    rwa [Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance] at h
  have hiso := (assocGraph_attachEdge_iso_caseOne H huv hu hv hw₀ hp).charpoly_adjMatrix_eq R
  dsimp only [puv] at hsu_puv hsv_puv hiso ⊢
  rw [hL, charpoly_adjMatrix_sum_of_inst _ _ _ _ _, charpoly_disjointK2Graph, Fintype.card_coe,
    card_attachK1Set huv hw₀,
    charpoly_adjMatrix_pendantThree (assocGraph H) hsu_sv hsu_puv hsv_puv, hG] at hiso
  change unifiedCharpoly R (attachEdge H u v S) = _
  rw [← hiso, mul_comm,
    charpoly_induce_assocGraph_eq_delete R hH {su} _ _ _,
    charpoly_induce_assocGraph_eq_delete R hH {sv} _ _ _,
    charpoly_induce_assocGraph_eq_delete R hH {su, sv} _ _ _,
    charpoly_induce_assocGraph_eq_delete R hH {⟨{u, v}, hp⟩} _ _ _,
    charpoly_induce_assocGraph_eq_delete R hH {su, ⟨{u, v}, hp⟩} _ _ _,
    charpoly_induce_assocGraph_eq_delete R hH {sv, ⟨{u, v}, hp⟩} _ _ _,
    charpoly_induce_assocGraph_eq_delete R hH {su, sv, ⟨{u, v}, hp⟩} _ _ _]

/-- **Theorem 8.3(i), sharp form (edge formulation)**: when `H` has an active edge of cardinality
`> 2` containing both `u` and `v`, the unified characteristic polynomial of `attachEdge H u v S`
satisfies the sharp 8-term identity. -/
theorem unifiedCharpoly_attachEdge_of_exists_edge (R : Type*) [CommRing R]
    {V E W : Type*} {H : MultiHypergraph V E} (hH : IsSimple H)
    {u v : V} (huv : u ≠ v) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    {S : Finset W} (hS : S.Nonempty)
    (hex : ∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈ H.inc e ∧ v ∈ H.inc e) :
    let _ := Classical.decEq V
    let _ := Classical.decEq (unifiedIndex H)
    let su := singletonIndex H u hu
    let sv := singletonIndex H v hv
    let puv : unifiedIndex H :=
      ⟨{u, v}, (pair_mem_unifiedIndex_iff_exists_edge_gt_two huv).mpr hex⟩
    unifiedCharpoly R (attachEdge H u v S) =
      (Polynomial.X ^ 2 - 1) ^ (2 ^ (#S + 1) - 4) *
        (Polynomial.X ^ 3 * unifiedCharpoly R H -
          Polynomial.X ^ 2 * unifiedCharpolyDelete R H {su} -
          Polynomial.X ^ 2 * unifiedCharpolyDelete R H {sv} +
          Polynomial.X * unifiedCharpolyDelete R H {su, sv} -
          Polynomial.X ^ 2 * unifiedCharpolyDelete R H {puv} +
          Polynomial.X * unifiedCharpolyDelete R H {su, puv} +
          Polynomial.X * unifiedCharpolyDelete R H {sv, puv} -
          unifiedCharpolyDelete R H {su, sv, puv}) :=
  unifiedCharpoly_attachEdge_of_pair_mem R hH huv hu hv hS
    ((pair_mem_unifiedIndex_iff_exists_edge_gt_two huv).mpr hex)

/-- **Theorem 8.3(ii), sharp form (unified-index formulation)**: when `{u, v} ∉ unifiedIndex H`,
the unified characteristic polynomial of `attachEdge H u v S` equals
`(X ^ 2 - 1) ^ (2 ^ (#S + 1) - 3)` times the 4-term `pendantTwo` expansion for every nonempty
finite set `S` (including `#S = 1`). -/
theorem unifiedCharpoly_attachEdge_of_pair_notMem (R : Type*) [CommRing R]
    {V E W : Type*} {H : MultiHypergraph V E} (hH : IsSimple H)
    {u v : V} (huv : u ≠ v) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    {S : Finset W} (hS : S.Nonempty)
    (hnp : let _ := Classical.decEq V; ({u, v} : Finset V) ∉ unifiedIndex H) :
    let _ := Classical.decEq (unifiedIndex H)
    let su := singletonIndex H u hu
    let sv := singletonIndex H v hv
    unifiedCharpoly R (attachEdge H u v S) =
      (Polynomial.X ^ 2 - 1) ^ (2 ^ (#S + 1) - 3) *
        (Polynomial.X ^ 2 * unifiedCharpoly R H -
          Polynomial.X * unifiedCharpolyDelete R H {su} -
          Polynomial.X * unifiedCharpolyDelete R H {sv} +
          unifiedCharpolyDelete R H {su, sv}) := by
  classical
  intro _ su sv
  have ⟨w₀, hw₀⟩ := hS
  have hsu_sv : su ≠ sv := fun h ↦ huv (Finset.singleton_injective (congrArg Subtype.val h))
  have hsimp' : IsSimple (attachEdge H u v S) := isSimple_attachEdge hH u v hS
  have hL : ((assocGraph (attachEdge H u v S)).adjMatrix R).charpoly =
      unifiedCharpoly R (attachEdge H u v S) := by
    have h := charpoly_assocGraph_eq_unifiedCharpoly R hsimp'
    rwa [Subsingleton.elim (Classical.decEq (unifiedIndex (attachEdge H u v S))) inferInstance]
      at h
  have hG : ((assocGraph H).adjMatrix R).charpoly = unifiedCharpoly R H := by
    have h := charpoly_assocGraph_eq_unifiedCharpoly R hH
    rwa [Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance] at h
  have hiso := (assocGraph_attachEdge_iso_caseTwo H huv hu hv hw₀ hnp).charpoly_adjMatrix_eq R
  rw [hL, SimpleGraph.charpoly_adjMatrix_sum, charpoly_disjointK2Graph, Fintype.card_coe,
    card_attachK2Set huv hw₀, charpoly_adjMatrix_pendantTwo (assocGraph H) hsu_sv, hG] at hiso
  change unifiedCharpoly R (attachEdge H u v S) = _
  rw [← hiso, mul_comm,
    charpoly_induce_assocGraph_eq_delete R hH {su} _ _ _,
    charpoly_induce_assocGraph_eq_delete R hH {sv} _ _ _,
    charpoly_induce_assocGraph_eq_delete R hH {su, sv} _ _ _]

/-- **Theorem 8.3(ii), sharp form (edge formulation)**: when no active edge of `H` of
cardinality `> 2` contains both `u` and `v`, the unified characteristic polynomial of
`attachEdge H u v S` satisfies the sharp 4-term identity with exponent `2 ^ (#S + 1) - 3` for all
nonempty finite `S`. -/
theorem unifiedCharpoly_attachEdge_of_not_exists_edge (R : Type*) [CommRing R]
    {V E W : Type*} {H : MultiHypergraph V E} (hH : IsSimple H)
    {u v : V} (huv : u ≠ v) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    {S : Finset W} (hS : S.Nonempty)
    (hnex : ¬ ∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈ H.inc e ∧ v ∈ H.inc e) :
    let _ := Classical.decEq (unifiedIndex H)
    let su := singletonIndex H u hu
    let sv := singletonIndex H v hv
    unifiedCharpoly R (attachEdge H u v S) =
      (Polynomial.X ^ 2 - 1) ^ (2 ^ (#S + 1) - 3) *
        (Polynomial.X ^ 2 * unifiedCharpoly R H -
          Polynomial.X * unifiedCharpolyDelete R H {su} -
          Polynomial.X * unifiedCharpolyDelete R H {sv} +
          unifiedCharpolyDelete R H {su, sv}) :=
  unifiedCharpoly_attachEdge_of_pair_notMem R hH huv hu hv hS
    (mt (pair_mem_unifiedIndex_iff_exists_edge_gt_two huv).mp hnex)

end Theorem83Sharp

/-! ### 3. Literal Errata Counterexamples and Refutations -/

section Theorem83Errata

/-- Concrete simple 3-uniform single-edge hypergraph `{0, 1, 2}` on `(Fin 3, Unit)` witnessing the
Theorem 8.3(i) erratum. -/
@[expose] def erratumThreeEdge : MultiHypergraph (Fin 3) Unit where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := Finset.univ
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := (he (Finset.mem_univ e)).elim

/-- Definitional unfolding of `erratumThreeEdge`. -/
lemma erratumThreeEdge_def :
    erratumThreeEdge.verts = Finset.univ ∧ erratumThreeEdge.edges = Finset.univ ∧
      ∀ e : Unit, erratumThreeEdge.inc e = Finset.univ :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma erratumThreeEdge_verts : erratumThreeEdge.verts = Finset.univ := rfl

@[simp, grind =]
lemma erratumThreeEdge_edges : erratumThreeEdge.edges = Finset.univ := rfl

@[simp, grind =]
lemma erratumThreeEdge_inc (e : Unit) : erratumThreeEdge.inc e = Finset.univ := rfl

/-- Concrete simple `2`-uniform single-edge hypergraph `K₂` (`{0, 1}`) on `(Fin 2, Unit)`
witnessing the Theorem 8.3(ii) erratum. -/
@[expose] def erratumK2 : MultiHypergraph (Fin 2) Unit where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := Finset.univ
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := (he (Finset.mem_univ e)).elim

/-- Definitional unfolding of `erratumK2`. -/
lemma erratumK2_def :
    erratumK2.verts = Finset.univ ∧ erratumK2.edges = Finset.univ ∧
      ∀ e : Unit, erratumK2.inc e = Finset.univ :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma erratumK2_verts : erratumK2.verts = Finset.univ := rfl

@[simp, grind =]
lemma erratumK2_edges : erratumK2.edges = Finset.univ := rfl

@[simp, grind =]
lemma erratumK2_inc (e : Unit) : erratumK2.inc e = Finset.univ := rfl

private lemma isSimple_erratumThreeEdge : IsSimple erratumThreeEdge := by
  refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ _ ↦ Subsingleton.elim e₁ e₂⟩
  rw [erratumThreeEdge_inc]
  decide

private lemma isSimple_erratumK2 : IsSimple erratumK2 := by
  refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ _ ↦ Subsingleton.elim e₁ e₂⟩
  rw [erratumK2_inc]
  decide

private lemma ring_sub_eight_six {A : Type*} [CommRing A]
    (p0 pu pv puv pp pup pvp puvp X : A)
    (h : X ^ 3 * p0 - X ^ 2 * pu - X ^ 2 * pv + X * puv - X ^ 2 * pp + X * pup + X * pvp - puvp =
      X ^ 3 * p0 - X ^ 2 * pu - (X ^ 2 - X) * pv + (X - 1) * puv - X ^ 2 * pp + X * pup) :
    -(X * pv) + puv + X * pvp - puvp = 0 := by
  have h0 := sub_eq_zero.mpr h
  calc -(X * pv) + puv + X * pvp - puvp
      = (X ^ 3 * p0 - X ^ 2 * pu - X ^ 2 * pv + X * puv - X ^ 2 * pp + X * pup + X * pvp -
          puvp) -
        (X ^ 3 * p0 - X ^ 2 * pu - (X ^ 2 - X) * pv + (X - 1) * puv - X ^ 2 * pp + X * pup) := by
          ring
    _ = 0 := h0

/-- **Theorem 8.3(i) counterexample (`Part1.tex`, lines 803--804, 840--841, 849--850)**: on the
simple 3-uniform edge `{0, 1, 2}` (`erratumThreeEdge`) with `u = 0`, `v = 1`, and `#S = 2 > 1`, all
standing and local hypotheses of Theorem 8.3(i) hold, yet the literal 6-term formula is strictly
unequal to `unifiedCharpoly R (attachEdge H u v S)` over any nontrivial commutative ring `R`. -/
theorem erratum_theorem83i_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    let H := erratumThreeEdge
    let u : Fin 3 := 0
    let v : Fin 3 := 1
    let S : Finset (Fin 2) := Finset.univ
    let _ := Classical.decEq (Fin 3)
    let _ := Classical.decEq (unifiedIndex H)
    ∃ (_ : IsSimple H) (huv : u ≠ v) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
      (_ : 1 < #S)
      (hex : ∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈ H.inc e ∧ v ∈ H.inc e),
      let su := singletonIndex H u hu
      let sv := singletonIndex H v hv
      let puv : unifiedIndex H :=
        ⟨{u, v}, (pair_mem_unifiedIndex_iff_exists_edge_gt_two huv).mpr hex⟩
      unifiedCharpoly R (attachEdge H u v S) ≠
        (Polynomial.X ^ 2 - 1) ^ (if 1 < #S then 2 ^ (#S + 1) - 4 else 0) *
          (Polynomial.X ^ 3 * unifiedCharpoly R H -
            Polynomial.X ^ 2 * unifiedCharpolyDelete R H {su} -
            (Polynomial.X ^ 2 - Polynomial.X) * unifiedCharpolyDelete R H {sv} +
            (Polynomial.X - 1) * unifiedCharpolyDelete R H {su, sv} -
            Polynomial.X ^ 2 * unifiedCharpolyDelete R H {puv} +
            Polynomial.X * unifiedCharpolyDelete R H {su, puv}) := by
  let H := erratumThreeEdge
  let u : Fin 3 := 0
  let v : Fin 3 := 1
  let S : Finset (Fin 2) := Finset.univ
  have hH : IsSimple H := isSimple_erratumThreeEdge
  have huv : u ≠ v := by decide
  have hu : u ∈ H.verts := Finset.mem_univ u
  have hv : v ∈ H.verts := Finset.mem_univ v
  have hS_gt : 1 < #S := by decide
  have hex : ∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈ H.inc e ∧ v ∈ H.inc e :=
    ⟨(), Finset.mem_univ (), by rw [erratumThreeEdge_inc]; decide,
      by rw [erratumThreeEdge_inc]; exact Finset.mem_univ u,
      by rw [erratumThreeEdge_inc]; exact Finset.mem_univ v⟩
  refine ⟨hH, huv, hu, hv, hS_gt, hex, ?_⟩
  let _ := Classical.decEq (Fin 3)
  let _ := Classical.decEq (unifiedIndex H)
  intro su sv puv hEq
  have hS : S.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hsharp := unifiedCharpoly_attachEdge_of_exists_edge R hH huv hu hv hS hex
  dsimp only at hsharp hEq
  rw [hsharp] at hEq
  have hcardS : #(Finset.univ : Finset (Fin 2)) = 2 := Finset.card_fin 2
  have hexp1 : 2 ^ (#(Finset.univ : Finset (Fin 2)) + 1) - 4 = 4 := by
    rw [hcardS]; norm_num
  have hexp2 :
      (if 1 < #(Finset.univ : Finset (Fin 2))
        then 2 ^ (#(Finset.univ : Finset (Fin 2)) + 1) - 4 else 0) = 4 := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hS_gt h, hexp1]
  rw [hexp2, hexp1] at hEq
  have hmon : ((Polynomial.X ^ 2 - 1 : R[X]) ^ 4).Monic :=
    (Polynomial.monic_X_pow_sub_C 1 (by decide : 2 ≠ 0)).pow 4
  have hcancel := hmon.isRegular.left hEq
  have hdiff :
      -(Polynomial.X * unifiedCharpolyDelete R H {sv}) +
          unifiedCharpolyDelete R H {su, sv} +
          Polynomial.X * unifiedCharpolyDelete R H {sv, puv} -
          unifiedCharpolyDelete R H {su, sv, puv} = 0 :=
    ring_sub_eight_six _ _ _ _ _ _ _ _ _ hcancel
  have hsu_sv : su ≠ sv := fun h ↦ huv (Finset.singleton_injective (congrArg Subtype.val h))
  have hsu_puv : su ≠ puv := fun h ↦ by
    have hc := congrArg (fun T : unifiedIndex H ↦ #T.1) h
    change #({u} : Finset (Fin 3)) = #({u, v} : Finset (Fin 3)) at hc
    rw [Finset.card_singleton, Finset.card_pair huv] at hc
    omega
  have hsv_puv : sv ≠ puv := fun h ↦ by
    have hc := congrArg (fun T : unifiedIndex H ↦ #T.1) h
    change #({v} : Finset (Fin 3)) = #({u, v} : Finset (Fin 3)) at hc
    rw [Finset.card_singleton, Finset.card_pair huv] at hc
    omega
  have hk3 : 3 ≤ eIndex H := by
    have hsub : ({su, sv, puv} : Finset (unifiedIndex H)) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hsu_sv, hsu_puv]), Finset.card_pair hsv_puv,
      Finset.card_univ, Fintype.card_coe, ← eIndex_def] at hc
    omega
  let k := eIndex H
  have hcoeff1 : (Polynomial.X * unifiedCharpolyDelete R H {sv}).coeff k = 1 := by
    have hm : (Polynomial.X * unifiedCharpolyDelete R H {sv}).Monic :=
      Polynomial.monic_X.mul (unifiedCharpolyDelete_monic R H {sv})
    have hdeg : (Polynomial.X * unifiedCharpolyDelete R H {sv}).natDegree = k := by
      rw [Polynomial.natDegree_X_mul (unifiedCharpolyDelete_monic R H {sv}).ne_zero,
        natDegree_unifiedCharpolyDelete, Finset.card_singleton]
      omega
    rw [← hdeg]
    exact hm.coeff_natDegree
  have hcoeff2 : (unifiedCharpolyDelete R H {su, sv}).coeff k = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [natDegree_unifiedCharpolyDelete, Finset.card_pair hsu_sv]
    omega
  have hcoeff3 : (Polynomial.X * unifiedCharpolyDelete R H {sv, puv}).coeff k = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Polynomial.natDegree_X_mul (unifiedCharpolyDelete_monic R H {sv, puv}).ne_zero,
      natDegree_unifiedCharpolyDelete, Finset.card_pair hsv_puv]
    omega
  have hcoeff4 : (unifiedCharpolyDelete R H {su, sv, puv}).coeff k = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [natDegree_unifiedCharpolyDelete,
      Finset.card_insert_of_notMem (by simp [hsu_sv, hsu_puv]), Finset.card_pair hsv_puv]
    omega
  have hc0 := congrArg (fun p : R[X] ↦ p.coeff k) hdiff
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_neg,
    Polynomial.coeff_zero, hcoeff1, hcoeff2, hcoeff3, hcoeff4] at hc0
  simp at hc0

/-- **Theorem 8.3(i) literal disproof (`Part1.tex`, lines 803--804, 840--841, 849--850)**:
universally negates the literal 6-term identity under all standing and local hypotheses (`IsSimple
H`, `u ≠ v`, `u ∈ H.verts`, `v ∈ H.verts`, `1 < #S`, and `∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈
H.inc e ∧ v ∈ H.inc e`) over any nontrivial commutative ring `R`. -/
theorem erratum_theorem83i_literal_false (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∀ {V E W : Type} {H : MultiHypergraph V E} (_ : IsSimple H)
        {u v : V} (huv : u ≠ v) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
        {S : Finset W} (_ : 1 < #S)
        (hex : ∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈ H.inc e ∧ v ∈ H.inc e),
        let _ := Classical.decEq V
        let _ := Classical.decEq (unifiedIndex H)
        let su := singletonIndex H u hu
        let sv := singletonIndex H v hv
        let puv : unifiedIndex H :=
          ⟨{u, v}, (pair_mem_unifiedIndex_iff_exists_edge_gt_two huv).mpr hex⟩
        unifiedCharpoly R (attachEdge H u v S) =
          (Polynomial.X ^ 2 - 1) ^ (if 1 < #S then 2 ^ (#S + 1) - 4 else 0) *
            (Polynomial.X ^ 3 * unifiedCharpoly R H -
              Polynomial.X ^ 2 * unifiedCharpolyDelete R H {su} -
              (Polynomial.X ^ 2 - Polynomial.X) * unifiedCharpolyDelete R H {sv} +
              (Polynomial.X - 1) * unifiedCharpolyDelete R H {su, sv} -
              Polynomial.X ^ 2 * unifiedCharpolyDelete R H {puv} +
              Polynomial.X * unifiedCharpolyDelete R H {su, puv}) := by
  intro hforall
  obtain ⟨hH, huv, hu, hv, hS, hex, hne⟩ := erratum_theorem83i_counterexample R
  exact hne (hforall hH huv hu hv hS hex)

/-- **Theorem 8.3(ii) counterexample (`Part1.tex`, lines 817--820)**: on `K₂` (`erratumK2` on
`Fin 2`) with `u = 0`, `v = 1`, and `S = Finset.univ : Finset Unit` (`#S = 1`), all hypotheses of
Theorem 8.3(ii) hold, yet the true `unifiedCharpoly R (attachEdge H u v S)` has degree `6`
(`α₂ = 1`) whereas the literal piecewise formula (`α₂ = 0` for `#S ≤ 1`) has degree `4`. -/
theorem erratum_theorem83ii_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    let H := erratumK2
    let u : Fin 2 := 0
    let v : Fin 2 := 1
    let S : Finset Unit := Finset.univ
    let _ := Classical.decEq (unifiedIndex H)
    ∃ (_ : IsSimple H) (_ : u ≠ v) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
      (_ : S.Nonempty)
      (_ : ¬ ∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈ H.inc e ∧ v ∈ H.inc e),
      let su := singletonIndex H u hu
      let sv := singletonIndex H v hv
      let lhs := unifiedCharpoly R (attachEdge H u v S)
      let rhs :=
        (Polynomial.X ^ 2 - 1) ^ (if 1 < #S then 2 ^ (#S + 1) - 3 else 0) *
          (Polynomial.X ^ 2 * unifiedCharpoly R H -
            Polynomial.X * unifiedCharpolyDelete R H {su} -
            Polynomial.X * unifiedCharpolyDelete R H {sv} +
            unifiedCharpolyDelete R H {su, sv})
      lhs.natDegree = 6 ∧ rhs.natDegree = 4 ∧ lhs ≠ rhs := by
  classical
  let H := erratumK2
  let u : Fin 2 := 0
  let v : Fin 2 := 1
  let S : Finset Unit := Finset.univ
  have hH : IsSimple H := isSimple_erratumK2
  have huv : u ≠ v := by decide
  have hu : u ∈ H.verts := Finset.mem_univ u
  have hv : v ∈ H.verts := Finset.mem_univ v
  have hS : S.Nonempty := ⟨(), Finset.mem_univ ()⟩
  have hnex : ¬ ∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈ H.inc e ∧ v ∈ H.inc e := by
    rintro ⟨e, _, hgt, _⟩
    have hc : #(H.inc e) = 2 := by rw [erratumK2_inc]; decide
    omega
  refine ⟨hH, huv, hu, hv, hS, hnex, ?_⟩
  let _ := Classical.decEq (unifiedIndex H)
  let su := singletonIndex H u hu
  let sv := singletonIndex H v hv
  have heidx : eIndex H = 2 := by
    have hI : unifiedIndex H = {({0} : Finset (Fin 2)), {1}} := by
      ext A
      rw [mem_unifiedIndex_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨x, _, rfl⟩ | ⟨e, _, hAne, hAsub⟩)
        · fin_cases x
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rw [erratumK2_inc] at hAsub
          have hlt : #A < 2 := by
            have := Finset.card_lt_card hAsub
            simpa using this
          have hpos : 0 < #A := Finset.card_pos.mpr hAne
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : #A = 1)
          fin_cases x
          · exact Or.inl rfl
          · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨0, Finset.mem_univ 0, rfl⟩
        · exact Or.inl ⟨1, Finset.mem_univ 1, rfl⟩
    rw [eIndex_def, hI, Finset.card_pair (by decide)]
  have hnp : let _ := Classical.decEq (Fin 2); ({u, v} : Finset (Fin 2)) ∉ unifiedIndex H :=
    mt (pair_mem_unifiedIndex_iff_exists_edge_gt_two huv).mp hnex
  have hdegL : (unifiedCharpoly R (attachEdge H u v S)).natDegree = 6 := by
    rw [natDegree_unifiedCharpoly, eIndex_def, ← Fintype.card_coe]
    have hcard := Fintype.card_congr
      (assocGraph_attachEdge_iso_caseTwo H huv hu hv (Finset.mem_univ ()) hnp).toEquiv
    rw [← hcard, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_unit, Fintype.card_fin,
      ← eIndex_def, heidx, card_attachK2Set huv (Finset.mem_univ ())]
    have hS1 : #S = 1 := Finset.card_univ
    rw [hS1]
    decide
  have hnot1 : ¬ 1 < #S := by
    have hS1 : #S = 1 := Finset.card_univ
    omega
  set rhs :=
    (Polynomial.X ^ 2 - 1 : R[X]) ^ (if 1 < #S then 2 ^ (#S + 1) - 3 else 0) *
      (Polynomial.X ^ 2 * unifiedCharpoly R H -
        Polynomial.X * unifiedCharpolyDelete R H {su} -
        Polynomial.X * unifiedCharpolyDelete R H {sv} +
        unifiedCharpolyDelete R H {su, sv})
  have hsu_sv : su ≠ sv := fun h ↦ huv (Finset.singleton_injective (congrArg Subtype.val h))
  have hrhs_eq :
      rhs = Polynomial.X ^ 2 * unifiedCharpoly R H -
        Polynomial.X * unifiedCharpolyDelete R H {su} -
        Polynomial.X * unifiedCharpolyDelete R H {sv} +
        unifiedCharpolyDelete R H {su, sv} := by
    dsimp only [rhs]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, pow_zero, one_mul]
  have hrhs_le : rhs.natDegree ≤ 4 := by
    rw [hrhs_eq]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_X_pow, natDegree_unifiedCharpoly, heidx]
        · refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_X, natDegree_unifiedCharpolyDelete, heidx,
            Finset.card_singleton]
          omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_X, natDegree_unifiedCharpolyDelete, heidx,
          Finset.card_singleton]
        omega
    · rw [natDegree_unifiedCharpolyDelete, heidx, Finset.card_pair hsu_sv]
      omega
  have hrhs_coeff : rhs.coeff 4 = 1 := by
    rw [hrhs_eq, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub]
    have hc1 : (Polynomial.X ^ 2 * unifiedCharpoly R H).coeff 4 = 1 := by
      have hm : (Polynomial.X ^ 2 * unifiedCharpoly R H).Monic :=
        (Polynomial.monic_X_pow 2).mul (unifiedCharpoly_monic R H)
      have hd : (Polynomial.X ^ 2 * unifiedCharpoly R H).natDegree = 4 := by
        rw [Polynomial.natDegree_X_pow_mul 2 (unifiedCharpoly_monic R H).ne_zero,
          natDegree_unifiedCharpoly, heidx]
      rw [← hd]
      exact hm.coeff_natDegree
    have hc2 : (Polynomial.X * unifiedCharpolyDelete R H {su}).coeff 4 = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_X_mul (unifiedCharpolyDelete_monic R H {su}).ne_zero,
        natDegree_unifiedCharpolyDelete, heidx, Finset.card_singleton]
      omega
    have hc3 : (Polynomial.X * unifiedCharpolyDelete R H {sv}).coeff 4 = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_X_mul (unifiedCharpolyDelete_monic R H {sv}).ne_zero,
        natDegree_unifiedCharpolyDelete, heidx, Finset.card_singleton]
      omega
    have hc4 : (unifiedCharpolyDelete R H {su, sv}).coeff 4 = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [natDegree_unifiedCharpolyDelete, heidx, Finset.card_pair hsu_sv]
      omega
    rw [hc1, hc2, hc3, hc4]
    ring
  have hdegR : rhs.natDegree = 4 :=
    le_antisymm hrhs_le (Polynomial.le_natDegree_of_ne_zero (by rw [hrhs_coeff]; exact one_ne_zero))
  refine ⟨hdegL, hdegR, fun hEq ↦ ?_⟩
  have hdeg := congrArg Polynomial.natDegree hEq
  rw [hdegL, hdegR] at hdeg
  omega

/-- **Theorem 8.3(ii) literal disproof (`Part1.tex`, lines 817--820)**: universally negates the
literal piecewise Theorem 8.3(ii) identity (`α₂ = 0` when `#S ≤ 1`) under all standing and local
hypotheses (`IsSimple H`, `u ≠ v`, `u ∈ H.verts`, `v ∈ H.verts`, `S.Nonempty`, and
`¬ ∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈ H.inc e ∧ v ∈ H.inc e`) over any nontrivial commutative
ring `R`. -/
theorem erratum_theorem83ii_literal_false (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∀ {V E W : Type} {H : MultiHypergraph V E} (_ : IsSimple H)
        {u v : V} (_ : u ≠ v) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
        {S : Finset W} (_ : S.Nonempty)
        (_ : ¬ ∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈ H.inc e ∧ v ∈ H.inc e),
        let _ := Classical.decEq (unifiedIndex H)
        let su := singletonIndex H u hu
        let sv := singletonIndex H v hv
        unifiedCharpoly R (attachEdge H u v S) =
          (Polynomial.X ^ 2 - 1) ^ (if 1 < #S then 2 ^ (#S + 1) - 3 else 0) *
            (Polynomial.X ^ 2 * unifiedCharpoly R H -
              Polynomial.X * unifiedCharpolyDelete R H {su} -
              Polynomial.X * unifiedCharpolyDelete R H {sv} +
              unifiedCharpolyDelete R H {su, sv}) := by
  intro hforall
  obtain ⟨hH, huv, hu, hv, hS, hnex, _, _, hne⟩ := erratum_theorem83ii_counterexample R
  exact hne (hforall hH huv hu hv hS hnex)

end Theorem83Errata

end Section8Attach

end Papers.arxiv_2411_07214
