module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A lift of chromatic
   symmetric functions to NSym", arXiv:2410.04669 (arXiv:2410.04669v1),
   https://arxiv.org/abs/2410.04669. Original paper copyright (c) 2024 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04669.Projection
public import Papers.arxiv_2410_04669.FiniteFourAlpha
public import Papers.arxiv_2410_04669.CycleFourExample
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Worked Projection Examples (`arXiv:2410.04669v1`)

This module formalizes Examples 6 and 7 from Sections 3.1–3.2 of John M. Campbell,
*"A lift of chromatic symmetric functions to $\textsf{NSym}$"* (`arXiv:2410.04669v1`):

1. **Example 6 (`ex2_chromaticNSym`, `ex2_projection`, `\eqref{firstXDtoPsiex}`,
   `\eqref{XGtopSageC4}`)**:
   Explicit $\Psi$-expansion of $\mathbf{X}_D$ for the digraph of Example 2 (`ex2Digraph`),
   $$\mathbf{X}_D = \Psi_{1111} - 2 \Psi_{211} - \Psi_{121} - \Psi_{112} + 3 \Psi_{31} +
     \Psi_{13} + 2 \Psi_{22} - 3 \Psi_4,$$
   and verification that $\chi(\mathbf{X}_D) = p_{1111} - 4 p_{211} + 2 p_{22} + 4 p_{31} - 3 p_4 =
   X_{C_4}$.
2. **Example 7 (`ex7Digraph`, `ex7_chromaticNSym`, `ex7_projection`)**:
   Explicit $\Psi$-expansion of $\mathbf{X}_D$ for the $4$-vertex directed path $D$ on `Fin 4`
   with arcs $v_1 \to v_2$, $v_3 \to v_2$, $v_3 \to v_4$,
   $$\mathbf{X}_D = \Psi_{1111} - 2 \Psi_{121} - \Psi_{211} + \Psi_{31} + \Psi_{22} + \Psi_{13} -
     \Psi_4,$$
   together with $\chi(\mathbf{X}_D) = p_{1111} - 3 p_{211} + p_{22} + 2 p_{31} - p_4 = X_{P_4}$.

## Main declarations

- `Papers.arxiv_2410_04669.ex2Digraph_isLoopless`,
  `Papers.arxiv_2410_04669.ex2_chromaticNSym`,
  `Papers.arxiv_2410_04669.ex2_projection`
- `Papers.arxiv_2410_04669.ex7Digraph`,
  `Papers.arxiv_2410_04669.ex7Digraph_isLoopless`,
  `Papers.arxiv_2410_04669.ex7Digraph_toSimpleGraphInclusive`,
  `Papers.arxiv_2410_04669.ex7_chromaticNSym`,
  `Papers.arxiv_2410_04669.ex7_projection`

## Source correspondence

- `main.tex` (`arXiv:2410.04669v1`), Sections 3.1–3.2:
  - Example 6 (`main.tex:538-566`, Eq. `\eqref{firstXDtoPsiex}`): `ex2_chromaticNSym`,
    `ex2_projection`.
  - Example 7 (`main.tex:596-628`): `ex7Digraph`, `ex7_chromaticNSym`, `ex7_projection`.

## Formalization Notes

None for the statements in this module.
-/

public section

namespace Papers.arxiv_2410_04669

open Digraph Finset NSym TauCeti

section ProjectionExamples

private lemma sum_ite_nodup_list {M : Type*} [AddCommMonoid M] (f : List ℕ+ → M) :
    ∀ (cs : List (List ℕ+)), cs.Nodup → ∀ x ∈ cs,
      (cs.map fun y ↦ if x = y then f y else 0).sum = f x
  | [], _, _, hx => (List.not_mem_nil hx).elim
  | y :: ys, hnodup, x, hx => by
    rw [List.nodup_cons] at hnodup
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with hxy | hmem
    · subst hxy
      have hzero : (ys.map fun z ↦ if x = z then f z else 0).sum = 0 :=
        List.sum_eq_zero fun m hm ↦ by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
          exact ite_eq_right fun heq : x = z ↦ hnodup.1 (heq ▸ hz)
      rw [ite_eq_left rfl, hzero, add_zero]
    · have hne : x ≠ y := fun heq ↦ hnodup.1 (heq ▸ hmem)
      rw [ite_eq_right hne, zero_add]
      exact sum_ite_nodup_list f ys hnodup.2 x hmem

private lemma chromaticNSym_eq_list_sum4 {R : Type*} [CommRing R]
    (D : Digraph (Fin 4)) [DecidableRel D.Adj] (arcsList : List (Fin 4 × Fin 4))
    (hnodup_arcs : arcsList.Nodup) (harcs : arcFinset D = arcsList.toFinset)
    (cs : List (List ℕ+)) (hnodup : cs.Nodup)
    (hcover : ∀ S ∈ arcsList.sublists, alphaList4 D S ∈ cs) :
    chromaticNSym R D =
      (cs.map fun α ↦
        ((arcsList.sublists.map fun S ↦
            if alphaList4 D S = α then (-1 : ℤ) ^ S.length else 0).sum : R) •
          (PsiBasis α : NSym R)).sum := by
  rw [chromaticNSym_def, harcs]
  have hsub_inj : ∀ S₁ ∈ arcsList.sublists, ∀ S₂ ∈ arcsList.sublists,
      S₁.toFinset = S₂.toFinset → S₁ = S₂ := by
    have haux : ∀ (l : List (Fin 4 × Fin 4)), l.Nodup →
        ∀ {S₁ S₂ : List (Fin 4 × Fin 4)}, S₁.Sublist l → S₂.Sublist l →
          S₁.toFinset = S₂.toFinset → S₁ = S₂ := by
      intro l hnd
      induction l with
      | nil =>
        intro S₁ S₂ h1 h2 _
        cases h1; cases h2; rfl
      | cons a l ih =>
        intro S₁ S₂ h1 h2 heq
        rw [List.nodup_cons] at hnd
        have ha_mem : ∀ {S : List (Fin 4 × Fin 4)}, S.Sublist l → a ∉ S :=
          fun hSl haS ↦ hnd.1 (hSl.subset haS)
        cases h1 with
        | cons _ h1' =>
          cases h2 with
          | cons _ h2' => exact ih hnd.2 h1' h2' heq
          | cons_cons _ h2' =>
            rename_i S₂'
            exfalso
            have hm : a ∈ (a :: S₂').toFinset := List.mem_toFinset.mpr List.mem_cons_self
            rw [← heq] at hm
            exact ha_mem h1' (List.mem_toFinset.mp hm)
        | cons_cons _ h1' =>
          rename_i S₁'
          cases h2 with
          | cons _ h2' =>
            exfalso
            have hm : a ∈ (a :: S₁').toFinset := List.mem_toFinset.mpr List.mem_cons_self
            rw [heq] at hm
            exact ha_mem h2' (List.mem_toFinset.mp hm)
          | cons_cons _ h2' =>
            rename_i S₂'
            congr 1
            refine ih hnd.2 h1' h2' ?_
            ext x
            have hx : x ∈ (a :: S₁').toFinset ↔ x ∈ (a :: S₂').toFinset := by rw [heq]
            simp only [List.toFinset_cons, Finset.mem_insert] at hx
            by_cases hxa : x = a
            · subst hxa
              exact ⟨fun h ↦ absurd (List.mem_toFinset.mp h) (ha_mem h1'),
                fun h ↦ absurd (List.mem_toFinset.mp h) (ha_mem h2')⟩
            · simpa [hxa] using hx
    intro S₁ h1 S₂ h2 heq
    exact haux arcsList hnodup_arcs (List.mem_sublists.mp h1) (List.mem_sublists.mp h2) heq
  have hsum_finset : ∀ f : Finset (Fin 4 × Fin 4) → NSym R,
      ∑ S ∈ arcsList.toFinset.powerset, f S =
        (arcsList.sublists.map fun S ↦ f S.toFinset).sum := by
    intro f
    have hnodup_fin : (arcsList.sublists.map List.toFinset).Nodup :=
      (List.nodup_sublists.mpr hnodup_arcs).map_on hsub_inj
    have hperm : (arcsList.sublists.map List.toFinset).Perm
        arcsList.toFinset.powerset.toList := by
      refine (List.perm_ext_iff_of_nodup hnodup_fin (Finset.nodup_toList _)).mpr fun T ↦ ?_
      rw [Finset.mem_toList, Finset.mem_powerset, List.mem_map]
      constructor
      · rintro ⟨S, hS, rfl⟩ x hx
        rw [List.mem_toFinset] at hx ⊢
        exact (List.mem_sublists.mp hS).subset hx
      · intro hT
        refine ⟨arcsList.filter (· ∈ T), List.mem_sublists.mpr (List.filter_sublist), ?_⟩
        ext x
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨fun h ↦ of_decide_eq_true h.2,
          fun hxT ↦ ⟨List.mem_toFinset.mp (hT hxT), decide_eq_true hxT⟩⟩
    have hsum_toList : ∑ S ∈ arcsList.toFinset.powerset, f S =
        (arcsList.toFinset.powerset.toList.map f).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum_toList, ← (hperm.map f).sum_eq, List.map_map]
    rfl
  rw [hsum_finset (fun S ↦ ((-1 : R) ^ S.card) • (PsiBasis (alpha D S) : NSym R))]
  have hrewrite : ∀ S ∈ arcsList.sublists,
      ((-1 : R) ^ S.toFinset.card) • (PsiBasis (alpha D S.toFinset) : NSym R) =
        (cs.map fun α ↦
          if alphaList4 D S = α then ((-1 : R) ^ S.length) • (PsiBasis α : NSym R) else 0).sum := by
    intro S hS
    have hndS : S.Nodup := (List.mem_sublists.mp hS).nodup hnodup_arcs
    rw [alpha_eq_alphaComp D S.toFinset, alphaComp_eq_alphaList4 D S,
      List.toFinset_card_of_nodup hndS]
    exact (sum_ite_nodup_list (fun α ↦ ((-1 : R) ^ S.length) • (PsiBasis α : NSym R)) cs hnodup
      (alphaList4 D S) (hcover S hS)).symm
  have hlist_map : (arcsList.sublists.map fun S ↦
        ((-1 : R) ^ S.toFinset.card) • (PsiBasis (alpha D S.toFinset) : NSym R)).sum =
      (arcsList.sublists.map fun S ↦
        (cs.map fun α ↦
          if alphaList4 D S = α then ((-1 : R) ^ S.length) • (PsiBasis α : NSym R)
          else 0).sum).sum := by
    congr 1
    exact List.map_congr_left hrewrite
  rw [hlist_map]
  have hswap_list : ∀ (xs : List (List (Fin 4 × Fin 4))) (ys : List (List ℕ+))
      (g : List (Fin 4 × Fin 4) → List ℕ+ → NSym R),
      (xs.map fun S ↦ (ys.map (g S)).sum).sum =
        (ys.map fun α ↦ (xs.map fun S ↦ g S α).sum).sum := by
    intro xs ys g
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      clear ih
      induction xs with
      | nil => simp
      | cons z zs ihz =>
        simp only [List.map_cons, List.sum_cons, ihz]
        abel
  rw [hswap_list]
  congr 1
  refine List.map_congr_left fun α _ ↦ ?_
  have hterm : ∀ (xs : List (List (Fin 4 × Fin 4))),
      (xs.map fun S ↦
          if alphaList4 D S = α then ((-1 : R) ^ S.length) • (PsiBasis α : NSym R) else 0).sum =
        ((xs.map fun S ↦
            if alphaList4 D S = α then (-1 : ℤ) ^ S.length else 0).sum : R) •
          (PsiBasis α : NSym R) := by
    intro xs
    induction xs with
    | nil => simp
    | cons z zs ihz =>
      simp only [List.map_cons, List.sum_cons, ihz, Int.cast_add, add_smul]
      congr 1
      split_ifs <;> simp
  exact hterm arcsList.sublists

/-- `ex2Digraph` is loopless. -/
theorem ex2Digraph_isLoopless : ex2Digraph.IsLoopless := by
  intro v hv
  revert v hv
  decide

private def ex2ArcsList : List (Fin 4 × Fin 4) := [(0, 1), (2, 0), (1, 3), (2, 3)]

private lemma ex2Digraph_arcFinset : arcFinset ex2Digraph = ex2ArcsList.toFinset := by
  rw [arcFinset_eq_filter]
  decide

private lemma ex2_alpha4_coeffs :
    let cs : List (List ℕ+) :=
      [[1, 1, 1, 1], [2, 1, 1], [1, 2, 1], [1, 1, 2], [3, 1], [1, 3], [2, 2], [4]]
    ex2ArcsList.Nodup ∧ cs.Nodup ∧
      (∀ S ∈ ex2ArcsList.sublists, alphaList4 ex2Digraph S ∈ cs) ∧
      (cs.map fun α ↦
          (ex2ArcsList.sublists.map fun S ↦
            if alphaList4 ex2Digraph S = α then (-1 : ℤ) ^ S.length else 0).sum) =
        [1, -2, -1, -1, 3, 1, 2, -3] := by
  decide

/-- **Example 6 (`main.tex:540-543`, Eq. `\eqref{firstXDtoPsiex}`)**:
$$\mathbf{X}_D = \Psi_{1111} - 2 \Psi_{211} - \Psi_{121} - \Psi_{112} + 3 \Psi_{31} +
\Psi_{13} + 2 \Psi_{22} - 3 \Psi_4.$$ -/
theorem ex2_chromaticNSym (R : Type*) [CommRing R] :
    chromaticNSym R ex2Digraph =
      PsiBasis [(1 : ℕ+), 1, 1, 1] - (2 : R) • PsiBasis [(2 : ℕ+), 1, 1] -
        PsiBasis [(1 : ℕ+), 2, 1] - PsiBasis [(1 : ℕ+), 1, 2] +
        (3 : R) • PsiBasis [(3 : ℕ+), 1] + PsiBasis [(1 : ℕ+), 3] +
        (2 : R) • PsiBasis [(2 : ℕ+), 2] - (3 : R) • PsiBasis [(4 : ℕ+)] := by
  obtain ⟨hndA, hnodup, hcover, hcoeffs⟩ := ex2_alpha4_coeffs
  rw [chromaticNSym_eq_list_sum4 ex2Digraph ex2ArcsList hndA ex2Digraph_arcFinset _ hnodup hcover]
  have hc0 := congrArg (fun l ↦ l[0]!) hcoeffs
  have hc1 := congrArg (fun l ↦ l[1]!) hcoeffs
  have hc2 := congrArg (fun l ↦ l[2]!) hcoeffs
  have hc3 := congrArg (fun l ↦ l[3]!) hcoeffs
  have hc4 := congrArg (fun l ↦ l[4]!) hcoeffs
  have hc5 := congrArg (fun l ↦ l[5]!) hcoeffs
  have hc6 := congrArg (fun l ↦ l[6]!) hcoeffs
  have hc7 := congrArg (fun l ↦ l[7]!) hcoeffs
  simp only [List.map_cons, List.map_nil, List.getElem!_cons_zero,
    List.getElem!_cons_succ] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_smul, neg_smul]
  abel

/-- **Example 6 (`main.tex:549-565`) & Example 1 (`\eqref{XGtopSageC4}`, `main.tex:279`)**:
for `ex2Digraph`,
$$\chi(\mathbf{X}_D) = p_{1111} - 4 p_{211} + 2 p_{22} + 4 p_{31} - 3 p_4 = X_{C_4}.$$ -/
theorem ex2_projection (R : Type*) [CommRing R] :
    NSym.forgetToSym R (chromaticNSym R ex2Digraph) =
      DirectSum.of _ 4 (stablePsumPartBases R partitionFour1111) -
        (4 : R) • DirectSum.of _ 4 (stablePsumPartBases R partitionFour211) +
        (2 : R) • DirectSum.of _ 4 (stablePsumPartBases R partitionFour22) +
        (4 : R) • DirectSum.of _ 4 (stablePsumPartBases R partitionFour31) -
        (3 : R) • DirectSum.of _ 4 (stablePsumPartBases R (Nat.Partition.indiscrete 4)) ∧
      NSym.forgetToSym R (chromaticNSym R ex2Digraph) =
        SimpleGraph.chromaticSymm R (SimpleGraph.cycleGraph 4) := by
  have hiso : ex2Digraph.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph 4 :=
    { toEquiv := Equiv.swap (2 : Fin 4) 3
      map_rel_iff' := fun {a b} ↦ by
        rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        revert a b
        decide }
  have hproj : NSym.forgetToSym R (chromaticNSym R ex2Digraph) =
      SimpleGraph.chromaticSymm R (SimpleGraph.cycleGraph 4) := by
    rw [forgetToSym_chromaticNSym R ex2Digraph ex2Digraph_isLoopless]
    exact SimpleGraph.Iso.chromaticSymm_eq R hiso
  exact ⟨hproj.trans (chromaticSymm_cycleGraph_four R), hproj⟩

/-- **Example 7 (`main.tex:596-608`)**: the $4$-vertex directed path on `Fin 4` with arcs
$v_1 \to v_2$, $v_3 \to v_2$, and $v_3 \to v_4$. -/
@[expose] def ex7Digraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3)

/-- Decidable adjacency instance for `ex7Digraph`. -/
instance instDecidableRelEx7DigraphAdj : DecidableRel ex7Digraph.Adj :=
  inferInstanceAs <| DecidableRel fun u v : Fin 4 ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3)

/-- `ex7Digraph` is loopless. -/
theorem ex7Digraph_isLoopless : ex7Digraph.IsLoopless := by
  intro v hv
  revert v hv
  decide

/-- The underlying undirected simple graph of `ex7Digraph` is the $4$-vertex path graph $P_4$. -/
theorem ex7Digraph_toSimpleGraphInclusive :
    ex7Digraph.toSimpleGraphInclusive = SimpleGraph.pathGraph 4 := by
  ext u v
  rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
  revert u v
  decide

private def ex7ArcsList : List (Fin 4 × Fin 4) := [(0, 1), (2, 1), (2, 3)]

private lemma ex7Digraph_arcFinset : arcFinset ex7Digraph = ex7ArcsList.toFinset := by
  rw [arcFinset_eq_filter]
  decide

private lemma ex7_alpha4_coeffs :
    let cs : List (List ℕ+) :=
      [[1, 1, 1, 1], [1, 2, 1], [2, 1, 1], [3, 1], [2, 2], [1, 3], [4]]
    ex7ArcsList.Nodup ∧ cs.Nodup ∧
      (∀ S ∈ ex7ArcsList.sublists, alphaList4 ex7Digraph S ∈ cs) ∧
      (cs.map fun α ↦
          (ex7ArcsList.sublists.map fun S ↦
            if alphaList4 ex7Digraph S = α then (-1 : ℤ) ^ S.length else 0).sum) =
        [1, -2, -1, 1, 1, 1, -1] := by
  decide

/-- **Example 7 (`main.tex:609-610`)**:
$$\mathbf{X}_D = \Psi_{1111} - 2 \Psi_{121} - \Psi_{211} + \Psi_{31} + \Psi_{22} + \Psi_{13} -
\Psi_4.$$ -/
theorem ex7_chromaticNSym (R : Type*) [CommRing R] :
    chromaticNSym R ex7Digraph =
      PsiBasis [(1 : ℕ+), 1, 1, 1] - (2 : R) • PsiBasis [(1 : ℕ+), 2, 1] -
        PsiBasis [(2 : ℕ+), 1, 1] + PsiBasis [(3 : ℕ+), 1] +
        PsiBasis [(2 : ℕ+), 2] + PsiBasis [(1 : ℕ+), 3] - PsiBasis [(4 : ℕ+)] := by
  obtain ⟨hndA, hnodup, hcover, hcoeffs⟩ := ex7_alpha4_coeffs
  rw [chromaticNSym_eq_list_sum4 ex7Digraph ex7ArcsList hndA ex7Digraph_arcFinset _ hnodup hcover]
  have hc0 := congrArg (fun l ↦ l[0]!) hcoeffs
  have hc1 := congrArg (fun l ↦ l[1]!) hcoeffs
  have hc2 := congrArg (fun l ↦ l[2]!) hcoeffs
  have hc3 := congrArg (fun l ↦ l[3]!) hcoeffs
  have hc4 := congrArg (fun l ↦ l[4]!) hcoeffs
  have hc5 := congrArg (fun l ↦ l[5]!) hcoeffs
  have hc6 := congrArg (fun l ↦ l[6]!) hcoeffs
  simp only [List.map_cons, List.map_nil, List.getElem!_cons_zero,
    List.getElem!_cons_succ] at hc0 hc1 hc2 hc3 hc4 hc5 hc6
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_smul, neg_smul]
  abel

private lemma of_stablePsumPart_partitionOfComp_eq {R : Type*} [CommRing R]
    {α : List ℕ+} {μ : (4 : ℕ).Partition} (h : (partitionOfComp α).parts = μ.parts) :
    (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (compWeight α)
        (stablePsumPartBases R (partitionOfComp α)) : SymmetricFunction R) =
      DirectSum.of _ 4 (stablePsumPartBases R μ) := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stablePsumPart_bases, coe_stableSymmetricProj_stablePsumPart_bases,
    MvPolynomial.psumPart, MvPolynomial.psumPart, partitionOfComp_parts]
  rw [partitionOfComp_parts] at h
  rw [h]

/-- **Example 7 (`main.tex:611-627`)**: for `ex7Digraph`,
$$\chi(\mathbf{X}_D) = p_{1111} - 3 p_{211} + p_{22} + 2 p_{31} - p_4 = X_{P_4}.$$ -/
theorem ex7_projection (R : Type*) [CommRing R] :
    NSym.forgetToSym R (chromaticNSym R ex7Digraph) =
      DirectSum.of _ 4 (stablePsumPartBases R partitionFour1111) -
        (3 : R) • DirectSum.of _ 4 (stablePsumPartBases R partitionFour211) +
        DirectSum.of _ 4 (stablePsumPartBases R partitionFour22) +
        (2 : R) • DirectSum.of _ 4 (stablePsumPartBases R partitionFour31) -
        DirectSum.of _ 4 (stablePsumPartBases R (Nat.Partition.indiscrete 4)) ∧
      NSym.forgetToSym R (chromaticNSym R ex7Digraph) =
        SimpleGraph.chromaticSymm R (SimpleGraph.pathGraph 4) := by
  refine ⟨?_, ?_⟩
  · rw [ex7_chromaticNSym, map_sub, map_add, map_add, map_add, map_sub, map_sub,
      map_smul, NSym.forgetToSym_PsiBasis, NSym.forgetToSym_PsiBasis,
      NSym.forgetToSym_PsiBasis, NSym.forgetToSym_PsiBasis, NSym.forgetToSym_PsiBasis,
      NSym.forgetToSym_PsiBasis, NSym.forgetToSym_PsiBasis]
    rw [of_stablePsumPart_partitionOfComp_eq (μ := partitionFour1111) (by
          rw [partitionFour1111_parts, NSym.partitionOfComp_parts]; decide),
      of_stablePsumPart_partitionOfComp_eq (α := [(1 : ℕ+), 2, 1]) (μ := partitionFour211) (by
          rw [partitionFour211_parts, NSym.partitionOfComp_parts]; decide),
      of_stablePsumPart_partitionOfComp_eq (α := [(2 : ℕ+), 1, 1]) (μ := partitionFour211) (by
          rw [partitionFour211_parts, NSym.partitionOfComp_parts]; decide),
      of_stablePsumPart_partitionOfComp_eq (α := [(3 : ℕ+), 1]) (μ := partitionFour31) (by
          rw [partitionFour31_parts, NSym.partitionOfComp_parts]; decide),
      of_stablePsumPart_partitionOfComp_eq (α := [(2 : ℕ+), 2]) (μ := partitionFour22) (by
          rw [partitionFour22_parts, NSym.partitionOfComp_parts]; decide),
      of_stablePsumPart_partitionOfComp_eq (α := [(1 : ℕ+), 3]) (μ := partitionFour31) (by
          rw [partitionFour31_parts, NSym.partitionOfComp_parts]; decide),
      of_stablePsumPart_partitionOfComp_eq (α := [(4 : ℕ+)])
          (μ := Nat.Partition.indiscrete 4) (by
            rw [Nat.Partition.indiscrete_parts (by decide), NSym.partitionOfComp_parts]; decide)]
    module
  · rw [forgetToSym_chromaticNSym R ex7Digraph ex7Digraph_isLoopless,
      ex7Digraph_toSimpleGraphInclusive]

end ProjectionExamples

end Papers.arxiv_2410_04669
