module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCVDKernelCase2
public import Papers.arxiv_2404_10023.UCEEKernel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Executable `O(k^3)` Vertex Kernelizer for `UCVD` (`arXiv:2404.10023`, §2.1)

This module defines the single-step reduction `ucvdStep`, the iterated kernelizer `ucvdKernelRaw`,
and proves its exact correctness, parameter non-increase, and `≤ 154 k^3` vertex bound.
Polynomial-time certificates and Theorem `\ref{UCVD}` are in `UCVDKernelMain.lean`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity

/-! ### Executable Helper Predicates for `ucvdStep` -/

/-- Delete a list of vertices `D` from `G` and normalize the resulting graph. -/
@[expose] def delVertsNorm (G : Graph) (D : List ℕ) : Graph :=
  normalizeGraph (inducedSubgraphList G (G.vertices.filter fun v => !D.contains v))

/-- Whether `r` represents an isolated clique in `G - S` (belongs to `C₀`). -/
@[expose] def isIsoCliqueRep (G : Graph) (S : List ℕ) (r : ℕ) : Bool :=
  (cliqueOf G S r).all fun u => (neighborsList G u).all fun w => !S.contains w

/-- Whether `s ∈ S` is heavy into the clique of `r` (`|N(s) ∩ C_r| ≥ max (|C_r| - 4k) (k + 1)`). -/
@[expose] def isHeavyRep (G : Graph) (S : List ℕ) (k s r : ℕ) : Bool :=
  let C := cliqueOf G S r
  let deg := (C.filter fun u => G.adjBool s u).length
  decide (C.length - 4 * k ≤ deg) && decide (k + 1 ≤ deg)

/-- Clean vertices `C_r \ N(C_r)` of the clique represented by `r`. -/
@[expose] def cleanOf (G : Graph) (S : List ℕ) (k r : ℕ) : List ℕ :=
  let C := cliqueOf G S r
  C.filter fun u =>
    S.all fun s =>
      if isHeavyRep G S k s r then G.adjBool s u else !G.adjBool s u

/-- Whether `s ∈ S` triggers Reduction Rule `Red1`. -/
@[expose] def isRed1Vert (G : Graph) (S reps : List ℕ) (k s : ℕ) : Bool :=
  let hitCount := (reps.filter fun r => (cliqueOf G S r).any fun u => G.adjBool s u).length
  decide (k + 2 ≤ hitCount) ||
    reps.any fun r =>
      let C := cliqueOf G S r
      decide (k + 1 ≤ (C.filter fun u => G.adjBool s u).length) &&
        decide (k + 1 ≤ (G.vertices.filter fun u =>
          !S.contains u && !C.contains u && G.adjBool s u).length)

/-- Single reduction step for `UCVD` on a normalized graph `G` with budget `k`. -/
@[expose] def ucvdStep (x : Graph × ℕ) : Graph × ℕ :=
  let G := x.1
  let k := x.2
  let n := G.vertices.length
  if k == 0 then
    if isUniformClusterBool G then (graphK0, 0) else (graphP3, 0)
  else if decide (n ≤ 154 * k ^ 3) then
    (G, k)
  else
    let P := greedyMaximalP3 G
    if decide (k < P.length) then (graphP3, 0)
    else
      let S := p3Vertices P
      let reps := G.vertices.filter fun r => isCliqueRep G S r
      match S.find? fun s => isRed1Vert G S reps k s with
      | some s => (delVertsNorm G [s], k - 1)
      | none =>
        let c0Reps := reps.filter fun r => isIsoCliqueRep G S r
        match c0Reps.find? fun r =>
            decide (k + 1 < (c0Reps.filter fun r' =>
              decide ((cliqueOf G S r').length = (cliqueOf G S r).length)).length) with
        | some r0 =>
          let sz := (cliqueOf G S r0).length
          let szReps := c0Reps.filter fun r' => decide ((cliqueOf G S r').length = sz)
          let dropVerts := (szReps.drop (k + 1)).flatMap fun r' => cliqueOf G S r'
          (delVertsNorm G dropVerts, k)
        | none =>
          let c0SizeCount := (c0Reps.filter fun r =>
            c0Reps.all fun r' =>
              decide ((cliqueOf G S r').length ≠ (cliqueOf G S r).length) || decide (r ≤ r')).length
          if decide (k + 1 < c0SizeCount) then (graphP3, 0)
          else if !reps.any fun r => decide (8 * k ≤ (cliqueOf G S r).length) then
            (G, k)
          else
            match reps.find? fun r2 =>
                reps.any fun r1 =>
                  decide ((cliqueOf G S r2).length + 4 * k < (cliqueOf G S r1).length) with
            | some r2 =>
              let C2 := cliqueOf G S r2
              if decide (k < C2.length) then (graphP3, 0)
              else (delVertsNorm G C2, k - C2.length)
            | none =>
              match S.find? fun s => !reps.any fun r => isHeavyRep G S k s r with
              | some s => (delVertsNorm G [s], k - 1)
              | none =>
                if reps.all fun r => decide (k + 2 ≤ (cleanOf G S k r).length) then
                  let dropW := reps.map fun r => (cleanOf G S k r).headD r
                  (delVertsNorm G dropW, k)
                else
                  let lPrime := reps.filter fun r =>
                    !S.any (fun s => isHeavyRep G S k s r) &&
                      decide (k + 1 ≤ (cleanOf G S k r).length)
                  if decide (lPrime.length < 2 * k + 1) then (G, k)
                  else
                    match lPrime.find? fun r =>
                        decide (k + 1 ≤ (lPrime.filter fun r' =>
                          decide ((cliqueOf G S r').length = (cliqueOf G S r).length)).length) with
                    | none => (graphP3, 0)
                    | some rMaj =>
                      let c := (cliqueOf G S rMaj).length
                      match G.vertices.find? fun v => decide (degreeNat G v + 1 < c) with
                      | some v => (delVertsNorm G [v], k - 1)
                      | none =>
                        match lPrime.find? fun r =>
                            decide ((cliqueOf G S r).length = c) &&
                              S.any fun s => (cliqueOf G S r).any fun w => G.adjBool s w with
                        | some r8 =>
                          let NC := S.filter fun s => (cliqueOf G S r8).any fun w => G.adjBool s w
                          if decide (k < NC.length) then (graphP3, 0)
                          else (delVertsNorm G NC, k - NC.length)
                        | none =>
                          if decide (k < (lPrime.filter fun r =>
                              decide (c < (cliqueOf G S r).length)).length) then
                            (graphP3, 0)
                          else (G, k)

/-- Raw cubic vertex kernelizer for `UCVD`: normalize `G`, then iterate `ucvdStep` `n + 1` times. -/
@[expose] def ucvdKernelRaw (x : Graph × ℕ) : Graph × ℕ :=
  let G₀ := normalizeGraph x.1
  Nat.iterate ucvdStep (G₀.vertices.length + 1) (G₀, x.2)

/-- Certified cubic vertex kernelization for `UCVD` (Theorem `\ref{UCVD}`). -/
@[expose] def ucvdKernel (x : Graph × ℕ) : Graph × ℕ :=
  let r := ucvdKernelRaw x
  (normalizeGraph r.1, r.2)

/-! ### Bridging Canonical `Graph` Operations to `ClusterDecomp` -/

/-- `delVertsNorm G D` is isomorphic to `G.induced.induce {v | v.1 ∉ D}` on canonical `G`. -/
noncomputable def delVertsNorm_iso {G : Graph} (_hcan : IsCanonicalGraph G) (D : List ℕ) :
    (delVertsNorm G D).induced ≃g
      G.induced.induce {v : {u // u ∈ G.vertices} | v.1 ∉ D} := by
  unfold delVertsNorm
  let K := G.vertices.filter fun v => !D.contains v
  have hKsub : ∀ v ∈ K, v ∈ G.vertices := fun v hv => (List.mem_filter.mp hv).1
  refine (normalizeGraphIso (inducedSubgraphList G K)).trans ?_
  refine
    { toFun := fun v =>
        ⟨⟨v.1, hKsub v.1 (by simpa [inducedSubgraphList_def] using v.2)⟩, by
          have hvK : v.1 ∈ K := by simpa [inducedSubgraphList_def] using v.2
          have hv2 := (List.mem_filter.mp hvK).2
          simpa [List.contains_eq_mem] using hv2⟩
      invFun := fun w =>
        ⟨w.1.1, by
          simp only [inducedSubgraphList_def, K, List.mem_filter, List.contains_eq_mem,
            Bool.not_eq_true', decide_eq_false_iff_not]
          exact ⟨w.1.2, w.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {a b} => by
        simp only [SimpleGraph.induce_adj, Graph.induced_adj]
        have ha : a.1 ∈ K := by simpa [inducedSubgraphList_def] using a.2
        have hb : b.1 ∈ K := by simpa [inducedSubgraphList_def] using b.2
        exact (inducedSubgraphList_adj_iff G K ha hb).symm }

theorem delVertsNorm_canonical (G : Graph) (D : List ℕ) :
    IsCanonicalGraph (delVertsNorm G D) :=
  isCanonicalGraph_normalizeGraph _

private theorem isCanonicalGraph_nodup {G : Graph} (hcan : IsCanonicalGraph G) :
    G.vertices.Nodup := by
  rw [hcan.1]; exact List.nodup_range

private theorem delVertsNorm_vertices_length_eq {G : Graph} (hcan : IsCanonicalGraph G)
    (D : List ℕ) :
    (delVertsNorm G D).vertices.length = (G.vertices.filter fun v => !D.contains v).length := by
  unfold delVertsNorm
  rw [normalizeGraph_vertices, List.length_range]
  have hnd : (G.vertices.filter fun v => !D.contains v).Nodup :=
    (isCanonicalGraph_nodup hcan).filter _
  rw [← List.toFinset_card_of_nodup (Graph.nodup_distinctVertices _),
    ← List.toFinset_card_of_nodup hnd]
  congr 1; ext x; simp [Graph.mem_distinctVertices, inducedSubgraphList_def]

theorem delVertsNorm_vertices_length_le {G : Graph} (hcan : IsCanonicalGraph G) (D : List ℕ) :
    (delVertsNorm G D).vertices.length ≤ G.vertices.length := by
  rw [delVertsNorm_vertices_length_eq hcan D]
  exact List.length_filter_le _ _

theorem delVertsNorm_vertices_length_lt {G : Graph} (hcan : IsCanonicalGraph G) (D : List ℕ)
    {v : ℕ} (hvG : v ∈ G.vertices) (hvD : v ∈ D) :
    (delVertsNorm G D).vertices.length < G.vertices.length := by
  rw [delVertsNorm_vertices_length_eq hcan D]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨v, hvG, by simp [List.contains_eq_mem, hvD]⟩

/-- Convert a canonical graph `G` with cluster modulator `S` (`G - S` cluster) into a
`ClusterDecomp G.induced`. -/
noncomputable def buildClusterDecomp {G : Graph} (_hcan : IsCanonicalGraph G)
    (S : List ℕ) (hcl : IsClusterGraph (G.induced.induce {v : {u // u ∈ G.vertices} | v.1 ∉ S})) :
    ClusterDecomp G.induced := by
  classical
  let reps := G.vertices.filter fun r => isCliqueRep G S r
  let clFin : ℕ → Finset {u // u ∈ G.vertices} := fun r =>
    Finset.univ.filter fun v => v.1 ∈ cliqueOf G S r
  let Sfin : Finset {u // u ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∈ S
  let cliquesFin : Finset (Finset {u // u ∈ G.vertices}) := reps.toFinset.image clFin
  have hrep_props : ∀ r ∈ reps, r ∈ G.vertices ∧ r ∉ S ∧ isCliqueRep G S r = true := by
    intro r hr
    obtain ⟨hrV, hrRep⟩ := List.mem_filter.mp hr
    have hrS : r ∉ S := by
      simp only [isCliqueRep_def, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hrRep
      exact hrRep.1
    exact ⟨hrV, hrS, hrRep⟩
  refine
    { S := Sfin
      cliques := cliquesFin
      nonempty := by
        intro C hC
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨hrV, _, _⟩ := hrep_props r (List.mem_toFinset.mp hr)
        exact ⟨⟨r, hrV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (cliqueOf_mem_iff G S r r).mpr (Or.inl rfl)⟩⟩
      disj_S := by
        intro C hC
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨_, hrS, _⟩ := hrep_props r (List.mem_toFinset.mp hr)
        rw [Finset.disjoint_left]
        intro v hvC hvS
        have hv1 := (cliqueOf_mem_iff G S r v.1).mp (Finset.mem_filter.mp hvC).2
        have hv2 : v.1 ∈ S := (Finset.mem_filter.mp hvS).2
        rcases hv1 with rfl | ⟨_, _, hvNS⟩
        · exact hrS hv2
        · exact hvNS hv2
      pairwise_disj := by
        intro C₁ h1 C₂ h2 hne
        obtain ⟨r₁, hr1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, hr2, rfl⟩ := Finset.mem_image.mp h2
        have hr12 : r₁ ≠ r₂ := fun h => hne (by rw [h])
        obtain ⟨hr1V, _, hr1Rep⟩ := hrep_props r₁ (List.mem_toFinset.mp hr1)
        obtain ⟨hr2V, _, hr2Rep⟩ := hrep_props r₂ (List.mem_toFinset.mp hr2)
        change Disjoint (clFin r₁) (clFin r₂)
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hr12 (cliqueRep_unique hcl hr1V hr2V hr1Rep hr2Rep
          ⟨v.1, (Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2⟩)
      cover := by
        intro v hvS
        have hvNS : v.1 ∉ S := fun h => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        obtain ⟨r, hrV, hrRep, hvr⟩ := exists_cliqueRep hcl v.2 hvNS
        have hrMem : r ∈ reps := List.mem_filter.mpr ⟨hrV, hrRep⟩
        refine ⟨clFin r, Finset.mem_image.mpr ⟨r, List.mem_toFinset.mpr hrMem, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvr⟩⟩
      is_clique := by
        intro C hC u hu w hw huw
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨hrV, hrS, _⟩ := hrep_props r (List.mem_toFinset.mp hr)
        exact cliqueOf_isClique hcl hrV hrS u.1 (Finset.mem_filter.mp hu).2
          w.1 (Finset.mem_filter.mp hw).2 (fun h => huw (Subtype.ext h))
      no_cross := by
        intro C₁ h1 C₂ h2 hne u hu w hw hadj
        obtain ⟨r₁, hr1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, hr2, rfl⟩ := Finset.mem_image.mp h2
        have hr12 : r₁ ≠ r₂ := fun h => hne (by rw [h])
        obtain ⟨hr1V, hr1S, hr1Rep⟩ := hrep_props r₁ (List.mem_toFinset.mp hr1)
        obtain ⟨hr2V, hr2S, hr2Rep⟩ := hrep_props r₂ (List.mem_toFinset.mp hr2)
        have hu1 := (Finset.mem_filter.mp hu).2
        have hw2 := (Finset.mem_filter.mp hw).2
        have hu' := cliqueOf_eq_finset_of_adj hcl hr1V hr1S hu1
        have hw' := cliqueOf_eq_finset_of_adj hcl hr2V hr2S hw2
        have hw_in_u : w.1 ∈ cliqueOf G S u.1 :=
          (cliqueOf_mem_iff G S u.1 w.1).mpr (Or.inr ⟨w.2, hadj, hw'.2.1⟩)
        have hw_in_1 : w.1 ∈ cliqueOf G S r₁ := by
          rw [← List.mem_toFinset, ← hu'.2.2, List.mem_toFinset]; exact hw_in_u
        exact hr12 (cliqueRep_unique hcl hr1V hr2V hr1Rep hr2Rep ⟨w.1, hw_in_1, hw2⟩) }

/-- Each application of `ucvdStep` on a canonical graph `G` preserves canonicality, `UCVD`
membership, `k' ≤ k`, `|V'| ≤ max |V| 3`, and strictly decreases `|V|` whenever not already at a
terminal state (`k = 0 ∧ |V| ≤ 3` or `1 ≤ k ∧ |V| ≤ 154 k^3`). -/
theorem ucvdStep_spec {G : Graph} {k : ℕ} (hcan : IsCanonicalGraph G) :
    let r := ucvdStep (G, k)
    IsCanonicalGraph r.1 ∧
    ((G, k) ∈ UCVD ↔ r ∈ UCVD) ∧
    r.2 ≤ k ∧
    r.1.vertices.length ≤ max G.vertices.length 3 ∧
    ((r.2 = 0 ∧ r.1.vertices.length ≤ 3) ∨
      (1 ≤ r.2 ∧ r.1.vertices.length ≤ 154 * r.2 ^ 3) ∨
      r.1.vertices.length < G.vertices.length) := by
  classical
  dsimp only [ucvdStep]
  have hcanK0 : IsCanonicalGraph graphK0 := ⟨by decide, by decide, by decide⟩
  have hcanP3 : IsCanonicalGraph graphP3 := ⟨by decide, by decide, by decide⟩
  have hnotP3 : (graphP3, 0) ∉ UCVD := graphP3_notMem_zero_all_problems.1
  have hGnd : G.vertices.Nodup := isCanonicalGraph_nodup hcan
  have hcardV : Fintype.card {u // u ∈ G.vertices} = G.vertices.length := by
    rw [Fintype.card_congr G.vertexEquiv.symm, Fintype.card_fin,
      isCanonicalGraph_distinctVertices hcan]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases huc : isUniformClusterBool G = true
    · simp only [huc, ↓reduceIte]
      have hGuc : IsUniformClusterGraph G.induced := (isUniformClusterBool_eq_true_iff G).mp huc
      refine ⟨hcanK0, ?_, le_rfl, by simp [graphK0_def], Or.inl ⟨trivial, by simp [graphK0_def]⟩⟩
      constructor
      · intro _
        have he : graphK0.induced.induce {v : {u // u ∈ graphK0.vertices} |
            v ∉ (∅ : Finset _)} ≃g graphK0.induced :=
          { toFun := fun v => v.1, invFun := fun v => ⟨v, by simp⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        exact ⟨∅, by simp, isUniformClusterGraph_of_iso he.symm graphK0_isUniformClusterGraph⟩
      · intro _
        have he : G.induced.induce {v : {u // u ∈ G.vertices} | v ∉ (∅ : Finset _)} ≃g G.induced :=
          { toFun := fun v => v.1, invFun := fun v => ⟨v, by simp⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        exact ⟨∅, by simp, by convert isUniformClusterGraph_of_iso he.symm hGuc⟩
    · have hucf : isUniformClusterBool G = false := Bool.eq_false_iff.mpr huc
      simp only [hucf, Bool.false_eq_true, ↓reduceIte]
      have hGnu : ¬ IsUniformClusterGraph G.induced :=
        fun h => huc ((isUniformClusterBool_eq_true_iff G).mpr h)
      have hnotG : (G, 0) ∉ UCVD := by
        rintro ⟨X, hX0, hXuc⟩
        have hXe : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hX0)
        subst hXe
        have he : G.induced.induce {v : {u // u ∈ G.vertices} | v ∉ (∅ : Finset _)} ≃g G.induced :=
          { toFun := fun v => v.1, invFun := fun v => ⟨v, by simp⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        exact hGnu (isUniformClusterGraph_of_iso he (by convert hXuc))
      refine ⟨hcanP3, ⟨fun h => absurd h hnotG, fun h => absurd h hnotP3⟩,
        le_rfl, by simp [graphP3_def], Or.inl ⟨trivial, by simp [graphP3_def]⟩⟩
  · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hbeq0 : (k == 0) = false := beq_false_of_ne hk0
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
    by_cases hnle : G.vertices.length ≤ 154 * k ^ 3
    · simp only [decide_eq_true hnle, ↓reduceIte]
      exact ⟨hcan, trivial, le_rfl, le_max_left _ _, Or.inr (Or.inl ⟨hkpos, hnle⟩)⟩
    · simp only [decide_eq_false hnle, Bool.false_eq_true, ↓reduceIte]
      have hngt : 154 * k ^ 3 < G.vertices.length := Nat.lt_of_not_ge hnle
      have hret_no : (G, k) ∉ UCVD →
          IsCanonicalGraph graphP3 ∧
          ((G, k) ∈ UCVD ↔ (graphP3, 0) ∈ UCVD) ∧
          0 ≤ k ∧ graphP3.vertices.length ≤ max G.vertices.length 3 ∧
          ((True ∧ graphP3.vertices.length ≤ 3) ∨
            (1 ≤ 0 ∧ graphP3.vertices.length ≤ 154 * 0 ^ 3) ∨
            graphP3.vertices.length < G.vertices.length) := fun hno =>
        ⟨hcanP3, ⟨fun h => absurd h hno, fun h => absurd h hnotP3⟩,
          Nat.zero_le k, by simp [graphP3_def], Or.inl ⟨trivial, by simp [graphP3_def]⟩⟩
      set P := greedyMaximalP3 G with hP_eq
      by_cases hkP : k < P.length
      · simp only [decide_eq_true hkP, ↓reduceIte]
        apply hret_no
        intro hsol
        have hle := greedyMaximalP3_le_of_ucvd hsol
        rw [← hP_eq] at hle; omega
      · simp only [decide_eq_false hkP, Bool.false_eq_true, ↓reduceIte]
        have hPle : P.length ≤ k := Nat.le_of_not_lt hkP
        set S := p3Vertices P with hS_eq
        have hval := greedyMaximalP3_valid G
        rw [← hP_eq] at hval
        have hSnd : S.Nodup := hS_eq ▸ hval.1
        have hS_sub_V : ∀ s ∈ S, s ∈ G.vertices := hS_eq ▸ hval.2.1
        have hcl : IsClusterGraph (G.induced.induce {v : {u // u ∈ G.vertices} | v.1 ∉ S}) := by
          simpa [hP_eq, hS_eq] using greedyMaximalP3_compl_isCluster G
        let D : ClusterDecomp G.induced := buildClusterDecomp hcan S hcl
        set reps := G.vertices.filter fun r => isCliqueRep G S r
        -- Basic bridge lemmas between `D` and `reps`/`cliqueOf`/`S`
        let clFin : ℕ → Finset {u // u ∈ G.vertices} := fun r =>
          Finset.univ.filter fun v => v.1 ∈ cliqueOf G S r
        have hDS_card : D.S.card ≤ 3 * k := by
          have h1 : D.S.card ≤ S.length := by
            have hsub : D.S.map (Function.Embedding.subtype _) ⊆ S.toFinset := by
              intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
              exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
            calc D.S.card = (D.S.map (Function.Embedding.subtype _)).card :=
              (Finset.card_map _).symm
              _ ≤ S.toFinset.card := Finset.card_le_card hsub
              _ ≤ S.length := List.toFinset_card_le S
          have h2 : S.length = 3 * P.length := p3Vertices_length P
          omega
        have hclFin_card : ∀ r ∈ reps, (clFin r).card = (cliqueOf G S r).length := by
          intro r hr
          have hrV : r ∈ G.vertices := (List.mem_filter.mp hr).1
          have hnd : (cliqueOf G S r).Nodup := cliqueOf_nodup G S r
          have hsub : ∀ u ∈ cliqueOf G S r, u ∈ G.vertices := by
            intro u hu
            rcases (cliqueOf_mem_iff G S r u).mp hu with rfl | ⟨huV, _, _⟩
            · exact hrV
            · exact huV
          rw [← List.toFinset_card_of_nodup hnd]
          refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
          · intro a _ b _ hab; exact Subtype.ext hab
          · intro u hu
            have hu' := List.mem_toFinset.mp hu
            exact ⟨⟨u, hsub u hu'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩, rfl⟩
        have hclFin_inj : Set.InjOn clFin (reps.toFinset : Set ℕ) := by
          intro r₁ h1 r₂ h2 heq
          have hr1 := List.mem_filter.mp (List.mem_toFinset.mp h1)
          have hr2 := List.mem_filter.mp (List.mem_toFinset.mp h2)
          have hr1_in : ⟨r₁, hr1.1⟩ ∈ clFin r₂ := by
            rw [← heq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (cliqueOf_mem_iff G S r₁ r₁).mpr (Or.inl rfl)⟩
          exact cliqueRep_unique hcl hr1.1 hr2.1 hr1.2 hr2.2
            ⟨r₁, (cliqueOf_mem_iff G S r₁ r₁).mpr (Or.inl rfl), (Finset.mem_filter.mp hr1_in).2⟩
        have hclFin_mem : ∀ r ∈ reps, clFin r ∈ D.cliques := fun r hr =>
          Finset.mem_image.mpr ⟨r, List.mem_toFinset.mpr hr, rfl⟩
        have hclFin_adj_count : ∀ r ∈ reps, ∀ s (hs : s ∈ S),
            ((clFin r).filter fun u => G.induced.Adj ⟨s, hS_sub_V s hs⟩ u).card =
              ((cliqueOf G S r).filter fun u => G.adjBool s u).length := by
          intro r hr s hs
          have hrV : r ∈ G.vertices := (List.mem_filter.mp hr).1
          have hnd : ((cliqueOf G S r).filter fun u => G.adjBool s u).Nodup :=
            (cliqueOf_nodup G S r).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv
            obtain ⟨hvC, hadj⟩ := Finset.mem_filter.mp hv
            exact List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hvC).2, (Graph.adjBool_eq_true_iff G s v.1).mpr hadj⟩)
          · intro a _ b _ hab; exact Subtype.ext hab
          · intro u hu
            obtain ⟨huC, hadj⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
            have huV : u ∈ G.vertices := by
              rcases (cliqueOf_mem_iff G S r u).mp huC with rfl | ⟨h, _, _⟩
              · exact hrV
              · exact h
            exact ⟨⟨u, huV⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩,
              (Graph.adjBool_eq_true_iff G s u).mp hadj⟩, rfl⟩
        have hisHeavy_iff : ∀ r ∈ reps, ∀ s (hs : s ∈ S),
            isHeavyRep G S k s r = true ↔ D.IsHeavy k ⟨s, hS_sub_V s hs⟩ (clFin r) := by
          intro r hr s hs
          simp only [isHeavyRep, Bool.and_eq_true, decide_eq_true_eq, ClusterDecomp.IsHeavy_def,
            max_le_iff, hclFin_card r hr, hclFin_adj_count r hr s hs]
        have hisIso_iff : ∀ r ∈ reps,
            isIsoCliqueRep G S r = true ↔ clFin r ∈ D.C0 := by
          intro r hr
          have hrV : r ∈ G.vertices := (List.mem_filter.mp hr).1
          simp only [isIsoCliqueRep, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not, ClusterDecomp.C0_def, Finset.mem_filter]
          constructor
          · intro hall
            refine ⟨hclFin_mem r hr, fun u hu s hs hadj => ?_⟩
            have huC := (Finset.mem_filter.mp hu).2
            have hsS : s.1 ∈ S := (Finset.mem_filter.mp hs).2
            have hsNbr : s.1 ∈ neighborsList G u.1 :=
              (mem_neighborsList G u.1 s.1).mpr ⟨s.2, hadj⟩
            exact hall u.1 huC s.1 hsNbr hsS
          · rintro ⟨_, hno⟩ u hu w hw hwS
            have huV : u ∈ G.vertices := by
              rcases (cliqueOf_mem_iff G S r u).mp hu with rfl | ⟨h, _, _⟩
              · exact hrV
              · exact h
            obtain ⟨hwV, hadj⟩ := (mem_neighborsList G u w).mp hw
            exact hno ⟨u, huV⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
              ⟨w, hwV⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩) hadj
        have hcleanOf_iff : ∀ r ∈ reps, ∀ u : {v // v ∈ G.vertices},
            u.1 ∈ cleanOf G S k r ↔ u ∈ D.cleanIn k (clFin r) := by
          intro r hr u
          simp only [cleanOf, List.mem_filter, List.all_eq_true, ClusterDecomp.cleanIn_def,
            ClusterDecomp.badIn_def, ClusterDecomp.heavyS_def, Finset.mem_sdiff, Finset.mem_filter]
          constructor
          · rintro ⟨huC, hall⟩
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩, ?_⟩
            rintro ⟨_, ⟨s, hsH, hnadj⟩ | ⟨s, hsNH, hadj⟩⟩
            · obtain ⟨hsS, hH⟩ := hsH
              have hsS' : s.1 ∈ S := (Finset.mem_filter.mp hsS).2
              have hHb : isHeavyRep G S k s.1 r = true := (hisHeavy_iff r hr s.1 hsS').mpr hH
              have h1 := hall s.1 hsS'
              simp only [hHb, ↓reduceIte] at h1
              exact hnadj ((Graph.adjBool_eq_true_iff G s.1 u.1).mp h1)
            · obtain ⟨hsS, hnotH⟩ := hsNH
              have hsS' : s.1 ∈ S := (Finset.mem_filter.mp hsS).2
              have hnH : ¬ D.IsHeavy k s (clFin r) := fun h => hnotH ⟨hsS, h⟩
              have hHb : isHeavyRep G S k s.1 r = false := Bool.eq_false_iff.mpr fun h =>
                hnH ((hisHeavy_iff r hr s.1 hsS').mp h)
              have h1 := hall s.1 hsS'
              simp only [hHb, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h1
              exact absurd ((Graph.adjBool_eq_true_iff G s.1 u.1).mpr hadj) (by rw [h1]; decide)
          · rintro ⟨huC, hnb⟩
            refine ⟨(Finset.mem_filter.mp huC).2, fun s hsS => ?_⟩
            by_cases hH : isHeavyRep G S k s r = true
            · simp only [hH, ↓reduceIte]
              have hH' := (hisHeavy_iff r hr s hsS).mp hH
              by_contra hn
              apply hnb
              refine ⟨huC, Or.inl ⟨⟨s, hS_sub_V s hsS⟩,
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS⟩, hH'⟩,
                fun hadj => hn ((Graph.adjBool_eq_true_iff G s u.1).mpr hadj)⟩⟩
            · have hHf : isHeavyRep G S k s r = false := Bool.eq_false_iff.mpr hH
              simp only [hHf, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
              have hnH : ¬ D.IsHeavy k ⟨s, hS_sub_V s hsS⟩ (clFin r) :=
                fun h => hH ((hisHeavy_iff r hr s hsS).mpr h)
              cases hb : G.adjBool s u.1
              · rfl
              · exfalso; apply hnb
                refine ⟨huC, Or.inr ⟨⟨s, hS_sub_V s hsS⟩,
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS⟩, fun h => hnH h.2⟩,
                  (Graph.adjBool_eq_true_iff G s u.1).mp hb⟩⟩
        have hcleanOf_card : ∀ r ∈ reps, (D.cleanIn k (clFin r)).card =
          (cleanOf G S k r).length := by
          intro r hr
          have hrV : r ∈ G.vertices := (List.mem_filter.mp hr).1
          have hnd : (cleanOf G S k r).Nodup := by
            unfold cleanOf; exact (cliqueOf_nodup G S r).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv; exact List.mem_toFinset.mpr ((hcleanOf_iff r hr v).mpr hv)
          · intro a _ b _ hab; exact Subtype.ext hab
          · intro u hu
            have hu' := List.mem_toFinset.mp hu
            have huC := (List.mem_filter.mp hu').1
            have huV : u ∈ G.vertices := by
              rcases (cliqueOf_mem_iff G S r u).mp huC with rfl | ⟨h, _, _⟩
              · exact hrV
              · exact h
            exact ⟨⟨u, huV⟩, (hcleanOf_iff r hr ⟨u, huV⟩).mp hu', rfl⟩
        -- Helper: deleting a forced list `F` (`F ⊆ G.vertices`, `F.Nodup`, `F` nonempty, `|F| ≤ k`)
        have hdel_forced : ∀ (F : List ℕ), F.Nodup → (∀ v ∈ F, v ∈ G.vertices) →
            F ≠ [] → F.length ≤ k →
            (∀ X : Finset {u // u ∈ G.vertices}, X.card ≤ k →
              IsUniformClusterGraph (G.induced.induce {v | v ∉ X}) →
              (Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ F) ⊆ X) →
            IsCanonicalGraph (delVertsNorm G F) ∧
            ((G, k) ∈ UCVD ↔ (delVertsNorm G F, k - F.length) ∈ UCVD) ∧
            k - F.length ≤ k ∧
            (delVertsNorm G F).vertices.length ≤ max G.vertices.length 3 ∧
            ((k - F.length = 0 ∧ (delVertsNorm G F).vertices.length ≤ 3) ∨
              (1 ≤ k - F.length ∧ (delVertsNorm G F).vertices.length ≤ 154 * (k - F.length) ^ 3) ∨
              (delVertsNorm G F).vertices.length < G.vertices.length) := by
          intro F hFnd hFV hFne hFle hforced
          let Dfin : Finset {u // u ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∈ F
          have hDcard : Dfin.card = F.length := by
            rw [← List.toFinset_card_of_nodup hFnd]
            refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
            · intro v hv; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro u hu
              have hu' := List.mem_toFinset.mp hu
              exact ⟨⟨u, hFV u hu'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩, rfl⟩
          obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil F hFne
          have hlt := delVertsNorm_vertices_length_lt hcan F (hFV v0 hv0) hv0
          refine ⟨delVertsNorm_canonical G F, ?_, Nat.sub_le k F.length,
            le_trans (le_of_lt hlt) (le_max_left _ _), Or.inr (Or.inr hlt)⟩
          have heq1 := ucvd_delete_forced_set Dfin hforced
          rw [hDcard] at heq1
          have hiso : (delVertsNorm G F).induced ≃g
              G.induced.induce {v : {u // u ∈ G.vertices} | v ∉ Dfin} := by
            refine (delVertsNorm_iso hcan F).trans ?_
            refine
              { toFun := fun v => ⟨v.1, by simp [Dfin, v.2]⟩
                invFun := fun v => ⟨v.1, by simpa [Dfin] using v.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := Iff.rfl }
          change HasUCVDSolution G.induced k ↔
            HasUCVDSolution (delVertsNorm G F).induced (k - F.length)
          rw [heq1]
          exact ⟨fun h => hasUCVDSolution_of_iso hiso.symm h.2,
            fun h => ⟨hFle, hasUCVDSolution_of_iso hiso h⟩⟩
        -- Helper: `isRed1Vert` bridges to `D.red1_forced`
        have hRed1_bridge : ∀ s (hs : s ∈ S),
            isRed1Vert G S reps k s = true ↔
            (k + 2 ≤ (D.cliques.filter fun C =>
                ∃ u ∈ C, G.induced.Adj ⟨s, hS_sub_V s hs⟩ u).card ∨
             ∃ C ∈ D.cliques,
               k + 1 ≤ (C.filter fun u => G.induced.Adj ⟨s, hS_sub_V s hs⟩ u).card ∧
               k + 1 ≤ (Finset.univ.filter fun u : {v // v ∈ G.vertices} =>
                 u ∉ D.S ∧ u ∉ C ∧ G.induced.Adj ⟨s, hS_sub_V s hs⟩ u).card) := by
          intro s hs
          have hhit_eq : (D.cliques.filter fun C => ∃ u ∈ C, G.induced.Adj ⟨s,
            hS_sub_V s hs⟩ u).card =
              (reps.filter fun r => (cliqueOf G S r).any fun u => G.adjBool s u).length := by
            have hnd : (reps.filter fun r =>
                (cliqueOf G S r).any fun u => G.adjBool s u).Nodup :=
              (hGnd.filter _).filter _
            rw [← List.toFinset_card_of_nodup hnd]
            refine Finset.card_bij (fun C _ =>
              Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1)) ?_ ?_ ?_
            · intro C hC
              have hCim := (Finset.mem_filter.mp hC).1
              have hex := (Finset.mem_filter.mp hC).2
              set r := Classical.choose (Finset.mem_image.mp hCim)
              have hr := Classical.choose_spec (Finset.mem_image.mp hCim)
              have hrRep : r ∈ reps := List.mem_toFinset.mp hr.1
              refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hrRep, List.any_eq_true.mpr ?_⟩)
              obtain ⟨u, huC, hadj⟩ := hex
              have hreq : clFin r = C := hr.2
              rw [← hreq] at huC
              exact ⟨u.1, (Finset.mem_filter.mp huC).2,
                (Graph.adjBool_eq_true_iff G s u.1).mpr hadj⟩
            · intro C₁ h1 C₂ h2 heq
              have h1sp := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h1).1)
              have h2sp := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h2).1)
              rw [← h1sp.2, ← h2sp.2, heq]
            · intro r hr
              obtain ⟨hrRep, hany⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
              obtain ⟨u, huC, hadj⟩ := List.any_eq_true.mp hany
              have hrV : r ∈ G.vertices := (List.mem_filter.mp hrRep).1
              have huV : u ∈ G.vertices := by
                rcases (cliqueOf_mem_iff G S r u).mp huC with rfl | ⟨h, _, _⟩
                · exact hrV
                · exact h
              have hCmem : clFin r ∈ D.cliques.filter fun C =>
                  ∃ u ∈ C, G.induced.Adj ⟨s, hS_sub_V s hs⟩ u :=
                Finset.mem_filter.mpr ⟨hclFin_mem r hrRep, ⟨u, huV⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩,
                  (Graph.adjBool_eq_true_iff G s u).mp hadj⟩
              refine ⟨clFin r, hCmem, ?_⟩
              have hsp := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hCmem).1)
              exact hclFin_inj hsp.1 (List.mem_toFinset.mpr hrRep) hsp.2
          have hout_eq : ∀ r ∈ reps,
              (Finset.univ.filter fun u : {v // v ∈ G.vertices} =>
                u ∉ D.S ∧ u ∉ clFin r ∧ G.induced.Adj ⟨s, hS_sub_V s hs⟩ u).card =
              (G.vertices.filter fun u =>
                !S.contains u && !(cliqueOf G S r).contains u && G.adjBool s u).length := by
            intro r hr
            have hnd : (G.vertices.filter fun u =>
                !S.contains u && !(cliqueOf G S r).contains u && G.adjBool s u).Nodup :=
              hGnd.filter _
            rw [← List.toFinset_card_of_nodup hnd]
            refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
            · intro v hv
              obtain ⟨_, hvS, hvC, hadj⟩ := Finset.mem_filter.mp hv
              refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨v.2, ?_⟩)
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                decide_eq_false_iff_not]
              exact ⟨⟨fun h => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
                fun h => hvC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩,
                (Graph.adjBool_eq_true_iff G s v.1).mpr hadj⟩
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro u hu
              obtain ⟨huV, hpred⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                decide_eq_false_iff_not] at hpred
              refine ⟨⟨u, huV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => hpred.1.1 (Finset.mem_filter.mp h).2,
                fun h => hpred.1.2 (Finset.mem_filter.mp h).2,
                (Graph.adjBool_eq_true_iff G s u).mp hpred.2⟩, rfl⟩
          simp only [isRed1Vert, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
            Bool.and_eq_true, hhit_eq]
          constructor
          · rintro (h1 | ⟨r, hr, h2, h3⟩)
            · exact Or.inl h1
            · right; refine ⟨clFin r, hclFin_mem r hr, ?_, ?_⟩
              · rw [hclFin_adj_count r hr s hs]; exact h2
              · rw [hout_eq r hr]; exact h3
          · rintro (h1 | ⟨C, hC, h2, h3⟩)
            · exact Or.inl h1
            · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
              have hrRep := List.mem_toFinset.mp hr
              right; refine ⟨r, hrRep, ?_, ?_⟩
              · rw [← hclFin_adj_count r hrRep s hs]; exact h2
              · rw [← hout_eq r hrRep]; exact h3
        cases hfind1 : S.find? fun s => isRed1Vert G S reps k s with
        | some s =>
          simp only
          have hsS : s ∈ S := List.mem_of_find?_eq_some hfind1
          have hsP : isRed1Vert G S reps k s = true := List.find?_some hfind1
          have hcond := (hRed1_bridge s hsS).mp hsP
          refine hdel_forced [s] (by simp)
            (fun v hv => by rw [List.mem_singleton.mp hv]; exact hS_sub_V s hsS)
            (by simp) (by simpa using hkpos) ?_
          intro X hXcard hXuc
          have hsIn : ⟨s, hS_sub_V s hsS⟩ ∈ X :=
            D.red1_forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS⟩) hcond X hXcard hXuc
          intro v hv
          have hv1 : v.1 = s := by simpa using (Finset.mem_filter.mp hv).2
          have hveq : v = ⟨s, hS_sub_V s hsS⟩ := Subtype.ext hv1
          exact hveq ▸ hsIn
        | none =>
          simp only
          have hnoRed1 : ∀ s ∈ S, isRed1Vert G S reps k s = false :=
            fun s hs => Bool.eq_false_iff.mpr fun h =>
              absurd (List.find?_eq_none.mp hfind1 s hs) (by simp [h])
          have hRed1_bound1 : ∀ s ∈ D.S,
              (D.cliques.filter fun C => ∃ u ∈ C, G.induced.Adj s u).card ≤ k + 1 := by
            intro s hs
            have hsS : s.1 ∈ S := (Finset.mem_filter.mp hs).2
            by_contra hgt
            have hge : k + 2 ≤ (D.cliques.filter fun C => ∃ u ∈ C, G.induced.Adj s u).card := by
              omega
            have htrue := (hRed1_bridge s.1 hsS).mpr (Or.inl hge)
            rw [hnoRed1 s.1 hsS] at htrue; exact Bool.false_ne_true htrue
          have hRed1_bound2 : ∀ s ∈ D.S, ∀ C ∈ D.cliques,
              k + 1 ≤ (C.filter fun u => G.induced.Adj s u).card →
              (Finset.univ.filter fun u : {v // v ∈ G.vertices} =>
                u ∉ D.S ∧ u ∉ C ∧ G.induced.Adj s u).card ≤ k := by
            intro s hs C hC hge
            have hsS : s.1 ∈ S := (Finset.mem_filter.mp hs).2
            by_contra hgt
            have hgt' : k + 1 ≤ (Finset.univ.filter fun u : {v // v ∈ G.vertices} =>
                u ∉ D.S ∧ u ∉ C ∧ G.induced.Adj s u).card := by omega
            have htrue := (hRed1_bridge s.1 hsS).mpr (Or.inr ⟨C, hC, hge, hgt'⟩)
            rw [hnoRed1 s.1 hsS] at htrue; exact Bool.false_ne_true htrue
          set c0Reps := reps.filter fun r => isIsoCliqueRep G S r
          have hc0Reps_nd : c0Reps.Nodup := (hGnd.filter _).filter _
          have hC0_sz_eq : ∀ sz : ℕ,
              (D.C0.filter fun C => C.card = sz).card =
                (c0Reps.filter fun r => decide ((cliqueOf G S r).length = sz)).length := by
            intro sz
            have hnd := hc0Reps_nd.filter (fun r => decide ((cliqueOf G S r).length = sz))
            rw [← List.toFinset_card_of_nodup hnd]
            refine Finset.card_bij (fun C _ => Classical.choose
              (Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ‹_›).1).1)) ?_ ?_ ?_
            · intro C hC
              obtain ⟨hCC0, hCsz⟩ := Finset.mem_filter.mp hC
              have hCcl := (Finset.mem_filter.mp hCC0).1
              set r := Classical.choose (Finset.mem_image.mp hCcl)
              have hr := Classical.choose_spec (Finset.mem_image.mp hCcl)
              have hrRep : r ∈ reps := List.mem_toFinset.mp hr.1
              have hreq : clFin r = C := hr.2
              have hrIso : isIsoCliqueRep G S r = true :=
                (hisIso_iff r hrRep).mpr (hreq.symm ▸ hCC0)
              have hlen : (cliqueOf G S r).length = sz := by rw [← hclFin_card r hrRep, hreq, hCsz]
              exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hrRep, hrIso⟩,
                by simp [hlen]⟩)
            · intro C₁ h1 C₂ h2 heq
              have h1sp := Classical.choose_spec (Finset.mem_image.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1)
              have h2sp := Classical.choose_spec (Finset.mem_image.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1)
              rw [← h1sp.2, ← h2sp.2, heq]
            · intro r hr
              obtain ⟨hrc0, hsz⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
              obtain ⟨hrRep, hrIso⟩ := List.mem_filter.mp hrc0
              have hCmem : clFin r ∈ D.C0.filter fun C => C.card = sz :=
                Finset.mem_filter.mpr ⟨(hisIso_iff r hrRep).mp hrIso,
                  by rw [hclFin_card r hrRep]; simpa using hsz⟩
              refine ⟨clFin r, hCmem, ?_⟩
              have hsp := Classical.choose_spec (Finset.mem_image.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp hCmem).1).1)
              exact hclFin_inj hsp.1 (List.mem_toFinset.mpr hrRep) hsp.2
          cases hfind2 : c0Reps.find? fun r =>
              decide (k + 1 < (c0Reps.filter fun r' =>
                decide ((cliqueOf G S r').length = (cliqueOf G S r).length)).length) with
          | some r0 =>
            simp only
            set sz := (cliqueOf G S r0).length
            set szReps := c0Reps.filter fun r' => decide ((cliqueOf G S r').length = sz)
            set dropVerts := (szReps.drop (k + 1)).flatMap fun r' => cliqueOf G S r'
            have hsz_gt : k + 1 < szReps.length := by
              simpa [sz, szReps] using List.find?_some hfind2
            have hsz_nd : szReps.Nodup := hc0Reps_nd.filter _
            let keep : Finset (Finset {u // u ∈ G.vertices}) :=
              (szReps.take (k + 1)).toFinset.image clFin
            have hkeep_sub : keep ⊆ D.C0.filter fun C => C.card = sz := by
              intro C hC
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
              have hrSz : r ∈ szReps := List.mem_of_mem_take (List.mem_toFinset.mp hr)
              obtain ⟨hrc0, hlen⟩ := List.mem_filter.mp hrSz
              obtain ⟨hrRep, hrIso⟩ := List.mem_filter.mp hrc0
              exact Finset.mem_filter.mpr ⟨(hisIso_iff r hrRep).mp hrIso,
                by rw [hclFin_card r hrRep]; simpa using hlen⟩
            have hkeep_card : keep.card = k + 1 := by
              have hinj : Set.InjOn clFin ((szReps.take (k + 1)).toFinset : Set ℕ) := by
                intro r₁ h1 r₂ h2 heq
                have hr1 := (List.mem_filter.mp (List.mem_filter.mp
                  (List.mem_of_mem_take (List.mem_toFinset.mp h1))).1).1
                have hr2 := (List.mem_filter.mp (List.mem_filter.mp
                  (List.mem_of_mem_take (List.mem_toFinset.mp h2))).1).1
                exact hclFin_inj (List.mem_toFinset.mpr hr1) (List.mem_toFinset.mpr hr2) heq
              rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hsz_nd.take,
                List.length_take, Nat.min_eq_left (by omega)]
            have hred2 := D.red2_safe keep hkeep_sub hkeep_card
            let dropCliques := (D.C0.filter fun C => C.card = sz) \ keep
            let dropFin : Finset {u // u ∈ G.vertices} := dropCliques.biUnion id
            have hdrop_iff : ∀ v : {u // u ∈ G.vertices}, v.1 ∈ dropVerts ↔ v ∈ dropFin := by
              intro v
              simp only [dropVerts, List.mem_flatMap, dropFin, Finset.mem_biUnion, id_eq,
                dropCliques, Finset.mem_sdiff, Finset.mem_filter, keep, Finset.mem_image]
              constructor
              · rintro ⟨r, hrDrop, hvCl⟩
                have hrSz : r ∈ szReps := List.mem_of_mem_drop hrDrop
                obtain ⟨hrc0, hlen⟩ := List.mem_filter.mp hrSz
                obtain ⟨hrRep, hrIso⟩ := List.mem_filter.mp hrc0
                refine ⟨clFin r, ⟨⟨(hisIso_iff r hrRep).mp hrIso,
                  by rw [hclFin_card r hrRep]; simpa using hlen⟩, ?_⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvCl⟩⟩
                rintro ⟨r', hr'Tk, hclEq⟩
                have hr'Sz : r' ∈ szReps := List.mem_of_mem_take (List.mem_toFinset.mp hr'Tk)
                have hr'Rep := (List.mem_filter.mp (List.mem_filter.mp hr'Sz).1).1
                have hreq : r' = r :=
                  hclFin_inj (List.mem_toFinset.mpr hr'Rep) (List.mem_toFinset.mpr hrRep) hclEq
                subst hreq
                have hndApp : (szReps.take (k + 1) ++ szReps.drop (k + 1)).Nodup := by
                  rwa [List.take_append_drop]
                exact (List.nodup_append.mp hndApp).2.2 r'
                  (List.mem_toFinset.mp hr'Tk) r' hrDrop rfl
              · rintro ⟨C, ⟨⟨hCC0, hCsz⟩, hnotK⟩, hvC⟩
                obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hCC0).1
                have hrRep := List.mem_toFinset.mp hr
                have hlenr : (cliqueOf G S r).length = sz := by
                  rw [← hclFin_card r hrRep]; exact hCsz
                have hrSz : r ∈ szReps := List.mem_filter.mpr
                  ⟨List.mem_filter.mpr ⟨hrRep, (hisIso_iff r hrRep).mpr hCC0⟩,
                   by simp [hlenr]⟩
                have hrNotTk : r ∉ szReps.take (k + 1) := fun h =>
                  hnotK ⟨r, List.mem_toFinset.mpr h, rfl⟩
                have hrDrop : r ∈ szReps.drop (k + 1) := by
                  have hmem : r ∈ szReps.take (k + 1) ++ szReps.drop (k + 1) := by
                    rwa [List.take_append_drop]
                  exact (List.mem_append.mp hmem).resolve_left hrNotTk
                exact ⟨r, hrDrop, (Finset.mem_filter.mp hvC).2⟩
            have hdrop_ne : (szReps.drop (k + 1)) ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            obtain ⟨rd, hrd⟩ := List.exists_mem_of_ne_nil _ hdrop_ne
            have hrdV : rd ∈ G.vertices :=
              (List.mem_filter.mp (List.mem_filter.mp
                (List.mem_filter.mp (List.mem_of_mem_drop hrd)).1).1).1
            have hrdDrop : rd ∈ dropVerts :=
              List.mem_flatMap.mpr ⟨rd, hrd, (cliqueOf_mem_iff G S rd rd).mpr (Or.inl rfl)⟩
            have hlt := delVertsNorm_vertices_length_lt hcan dropVerts hrdV hrdDrop
            refine ⟨delVertsNorm_canonical G dropVerts, ?_, le_rfl,
              le_trans (le_of_lt hlt) (le_max_left _ _), Or.inr (Or.inr hlt)⟩
            have hiso : (delVertsNorm G dropVerts).induced ≃g
                G.induced.induce {v : {u // u ∈ G.vertices} | v ∉ dropFin} := by
              refine (delVertsNorm_iso hcan dropVerts).trans ?_
              refine
                { toFun := fun v => ⟨v.1, fun h => v.2 ((hdrop_iff v.1).mpr h)⟩
                  invFun := fun v => ⟨v.1, fun h => v.2 ((hdrop_iff v.1).mp h)⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_rel_iff' := Iff.rfl }
            change HasUCVDSolution G.induced k ↔
              HasUCVDSolution (delVertsNorm G dropVerts).induced k
            dsimp only at hred2
            rw [hred2]
            exact ⟨hasUCVDSolution_of_iso hiso.symm, hasUCVDSolution_of_iso hiso⟩
          | none =>
            simp only
            have hRed2_bound : ∀ sz : ℕ, (D.C0.filter fun C => C.card = sz).card ≤ k + 1 := by
              intro sz
              rw [hC0_sz_eq sz]
              by_cases hex : ∃ r ∈ c0Reps, (cliqueOf G S r).length = sz
              · obtain ⟨r, hr, hlen⟩ := hex
                have hno := List.find?_eq_none.mp hfind2 r hr
                simp only [hlen, decide_eq_true_eq] at hno
                omega
              · push Not at hex
                have hempty : c0Reps.filter (fun r => decide ((cliqueOf G S r).length = sz)) = [] :=
                  List.filter_eq_nil_iff.mpr fun r hr => by simp [hex r hr]
                rw [hempty]; simp
            set c0SizeCount := (c0Reps.filter fun r =>
              c0Reps.all fun r' =>
                decide ((cliqueOf G S r').length ≠ (cliqueOf G S r).length) || decide (r ≤
                  r')).length
            have hC0_sizes_eq' : c0SizeCount = (D.C0.image Finset.card).card := by
              have hnd := hc0Reps_nd.filter (fun r =>
                c0Reps.all fun r' =>
                  decide ((cliqueOf G S r').length ≠ (cliqueOf G S r).length) || decide (r ≤ r'))
              change (c0Reps.filter _).length = _
              rw [← List.toFinset_card_of_nodup hnd]
              refine Finset.card_bij (fun r _ => (cliqueOf G S r).length) ?_ ?_ ?_
              · intro r hr
                obtain ⟨hrc0, _⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
                obtain ⟨hrRep, hrIso⟩ := List.mem_filter.mp hrc0
                exact Finset.mem_image.mpr ⟨clFin r, (hisIso_iff r hrRep).mp hrIso,
                  hclFin_card r hrRep⟩
              · intro r₁ h1 r₂ h2 heq
                obtain ⟨h1c0, h1all⟩ := List.mem_filter.mp (List.mem_toFinset.mp h1)
                obtain ⟨h2c0, h2all⟩ := List.mem_filter.mp (List.mem_toFinset.mp h2)
                have h12 := List.all_eq_true.mp h1all r₂ h2c0
                have h21 := List.all_eq_true.mp h2all r₁ h1c0
                simp only [Bool.or_eq_true, decide_eq_true_eq] at h12 h21
                have hle1 : r₁ ≤ r₂ := h12.resolve_left (fun h => h heq.symm)
                have hle2 : r₂ ≤ r₁ := h21.resolve_left (fun h => h heq)
                omega
              · intro sz hsz
                obtain ⟨C, hCC0, rfl⟩ := Finset.mem_image.mp hsz
                obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hCC0).1
                have hrRep := List.mem_toFinset.mp hr
                let Ssz := (c0Reps.filter fun r' => decide ((cliqueOf G S r').length =
                  (clFin r).card)).toFinset
                have hne : Ssz.Nonempty := ⟨r, List.mem_toFinset.mpr (List.mem_filter.mpr
                  ⟨List.mem_filter.mpr ⟨hrRep, (hisIso_iff r hrRep).mpr hCC0⟩,
                   by simp [hclFin_card r hrRep]⟩)⟩
                let rmin := Ssz.min' hne
                have hrmin_mem : rmin ∈ Ssz := Finset.min'_mem Ssz hne
                obtain ⟨hrmin_c0, hrmin_len⟩ := List.mem_filter.mp (List.mem_toFinset.mp hrmin_mem)
                refine ⟨rmin, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hrmin_c0,
                  List.all_eq_true.mpr ?_⟩),
                  by simpa using hrmin_len⟩
                intro r' hr'c0
                by_cases hlen : (cliqueOf G S r').length = (cliqueOf G S rmin).length
                · simp only [Bool.or_eq_true, decide_eq_true_eq]
                  right
                  have hr'S : r' ∈ Ssz := List.mem_toFinset.mpr (List.mem_filter.mpr
                    ⟨hr'c0, by simp [hlen, by simpa using hrmin_len]⟩)
                  exact Finset.min'_le Ssz r' hr'S
                · simp [hlen]
            by_cases hRed3 : k + 1 < c0SizeCount
            · simp only [decide_eq_true hRed3, ↓reduceIte]
              exact hret_no (D.red3_no (hC0_sizes_eq' ▸ hRed3))
            · simp only [decide_eq_false hRed3, Bool.false_eq_true, ↓reduceIte]
              have hC_card : D.cliques.card ≤ 4 * k ^ 2 + 5 * k + 1 :=
                D.cliques_card_le hDS_card hRed1_bound1 hRed2_bound (by omega)
              by_cases hCase2 : reps.any (fun r => decide (8 * k ≤ (cliqueOf G S r).length)) = true
              · simp only [hCase2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨rBig, hrBig_rep, hrBig_len⟩ := List.any_eq_true.mp hCase2
                have hC0_mem : clFin rBig ∈ D.cliques := hclFin_mem rBig hrBig_rep
                have hC0_ge : 8 * k ≤ (clFin rBig).card := by
                  rw [hclFin_card rBig hrBig_rep]; simpa using hrBig_len
                cases hfind3a : reps.find? fun r2 =>
                    reps.any fun r1 =>
                      decide ((cliqueOf G S r2).length + 4 * k < (cliqueOf G S r1).length) with
                | some r2 =>
                  simp only
                  have hr2_rep : r2 ∈ reps := List.mem_of_find?_eq_some hfind3a
                  have h3a := List.find?_some hfind3a
                  obtain ⟨r1, hr1_rep, hgap⟩ := List.any_eq_true.mp h3a
                  have hgap' : (clFin r2).card + 4 * k < (clFin r1).card := by
                    rw [hclFin_card r2 hr2_rep, hclFin_card r1 hr1_rep]; simpa using hgap
                  have hforced :=
                    D.red3a_forced hDS_card (hclFin_mem r1 hr1_rep) (hclFin_mem r2 hr2_rep) hgap'
                  set C2 := cliqueOf G S r2
                  have hr2V : r2 ∈ G.vertices := (List.mem_filter.mp hr2_rep).1
                  have hC2nd : C2.Nodup := cliqueOf_nodup G S r2
                  have hC2V : ∀ v ∈ C2, v ∈ G.vertices := fun v hv => by
                    rcases (cliqueOf_mem_iff G S r2 v).mp hv with rfl | ⟨h, _, _⟩
                    · exact hr2V
                    · exact h
                  by_cases hklt : k < C2.length
                  · simp only [decide_eq_true hklt, ↓reduceIte]
                    apply hret_no
                    rintro ⟨X, hXcard, hXuc⟩
                    have hsub := hforced X hXcard (by convert hXuc)
                    have hle : (clFin r2).card ≤ X.card := Finset.card_le_card hsub
                    rw [hclFin_card r2 hr2_rep] at hle
                    dsimp only [C2] at hklt; omega
                  · simp only [decide_eq_false hklt, Bool.false_eq_true, ↓reduceIte]
                    refine hdel_forced C2 hC2nd hC2V
                      (fun h => by
                        have hmem : r2 ∈ C2 := (cliqueOf_mem_iff G S r2 r2).mpr (Or.inl rfl)
                        rw [h] at hmem; simp at hmem)
                      (Nat.le_of_not_lt hklt) hforced
                | none =>
                  simp only
                  have hRed3a_ok : ∀ C₁ ∈ D.cliques, ∀ C₂ ∈ D.cliques, C₁.card ≤
                    C₂.card + 4 * k := by
                    intro C₁ h1 C₂ h2
                    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp h1
                    obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp h2
                    have hr1' := List.mem_toFinset.mp hr1
                    have hr2' := List.mem_toFinset.mp hr2
                    have hno := List.find?_eq_none.mp hfind3a r2 hr2'
                    rw [hclFin_card r1 hr1', hclFin_card r2 hr2']
                    by_contra hgt
                    have : (reps.any fun r => decide ((cliqueOf G S r2).length +
                      4 * k < (cliqueOf G S r).length)) = true :=
                      List.any_eq_true.mpr ⟨r1, hr1', by simp; omega⟩
                    exact hno this
                  cases hfind4 : S.find? fun s => !reps.any fun r => isHeavyRep G S k s r with
                  | some s =>
                    simp only
                    have hsS : s ∈ S := List.mem_of_find?_eq_some hfind4
                    have hnoH : ∀ C ∈ D.cliques, ¬ D.IsHeavy k ⟨s, hS_sub_V s hsS⟩ C := by
                      intro C hC hH
                      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
                      have hrRep := List.mem_toFinset.mp hr
                      have hHb := (hisHeavy_iff r hrRep s hsS).mpr hH
                      have hany : (reps.any fun r => isHeavyRep G S k s r) = true :=
                        List.any_eq_true.mpr ⟨r, hrRep, hHb⟩
                      have hsp := List.find?_some hfind4
                      simp [hany] at hsp
                    have hforced := D.red4_forced hDS_card hC0_mem hC0_ge
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS⟩) hnoH
                    refine hdel_forced [s] (by simp)
                      (fun v hv => by rw [List.mem_singleton.mp hv]; exact hS_sub_V s hsS)
                      (by simp) (by simpa using hkpos) ?_
                    intro X hXcard hXuc v hv
                    have hv1 : v.1 = s := by simpa using (Finset.mem_filter.mp hv).2
                    exact (Subtype.ext hv1 : v = ⟨s, hS_sub_V s hsS⟩) ▸ hforced X hXcard hXuc
                  | none =>
                    simp only
                    have hRed4_ok : ∀ s ∈ D.S, ∃ C ∈ D.cliques, D.IsHeavy k s C := by
                      intro s hs
                      have hsS : s.1 ∈ S := (Finset.mem_filter.mp hs).2
                      have hno := List.find?_eq_none.mp hfind4 s.1 hsS
                      have hany : (reps.any fun r => isHeavyRep G S k s.1 r) = true := by
                        cases hb : reps.any fun r => isHeavyRep G S k s.1 r
                        · exact absurd (by simp [hb]) hno
                        · rfl
                      obtain ⟨r, hrRep, hHb⟩ := List.any_eq_true.mp hany
                      exact ⟨clFin r, hclFin_mem r hrRep, (hisHeavy_iff r hrRep s.1 hsS).mp hHb⟩
                    by_cases hRed6 : (reps.all fun r => decide (k + 2 ≤ (cleanOf G S k r).length)) =
                      true
                    · simp only [hRed6, ↓reduceIte]
                      set dropW := reps.map fun r => (cleanOf G S k r).headD r
                      have hclean_ge : ∀ r ∈ reps, k + 2 ≤ (cleanOf G S k r).length :=
                        fun r hr => by simpa using List.all_eq_true.mp hRed6 r hr
                      have hhead_mem : ∀ r ∈ reps, (cleanOf G S k r).headD r ∈ cleanOf G S k r := by
                        intro r hr
                        have hpos : 0 < (cleanOf G S k r).length := by have := hclean_ge r hr; omega
                        cases hcl : cleanOf G S k r with
                        | nil => simp [hcl] at hpos
                        | cons a t => simp
                      have hhead_V : ∀ r ∈ reps, (cleanOf G S k r).headD r ∈ G.vertices := by
                        intro r hr
                        have hm := (List.mem_filter.mp (hhead_mem r hr)).1
                        rcases (cliqueOf_mem_iff G S r _).mp hm with h | ⟨h, _, _⟩
                        · rw [h]; exact (List.mem_filter.mp hr).1
                        · exact h
                      let Wof : Finset {u // u ∈ G.vertices} → Finset {u // u ∈ G.vertices} :=
                        fun C =>
                        if h : C ∈ D.cliques then
                          let r := Classical.choose (Finset.mem_image.mp h)
                          have hrRep : r ∈ reps :=
                            List.mem_toFinset.mp (Classical.choose_spec (Finset.mem_image.mp h)).1
                          {⟨(cleanOf G S k r).headD r, hhead_V r hrRep⟩}
                        else ∅
                      have hWof_eq : ∀ r (hr : r ∈ reps),
                          Wof (clFin r) = {⟨(cleanOf G S k r).headD r, hhead_V r hr⟩} := by
                        intro r hr
                        have hC := hclFin_mem r hr
                        simp only [Wof, hC, ↓reduceDIte]
                        have hsp := Classical.choose_spec (Finset.mem_image.mp hC)
                        have heq : Classical.choose (Finset.mem_image.mp hC) = r :=
                          hclFin_inj hsp.1 (List.mem_toFinset.mpr hr) hsp.2
                        congr 1; apply Subtype.ext; dsimp only; rw [heq]
                      have hW_sub : ∀ C ∈ D.cliques, Wof C ⊆ D.cleanIn k C := by
                        intro C hC
                        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
                        have hrRep := List.mem_toFinset.mp hr
                        rw [hWof_eq r hrRep, Finset.singleton_subset_iff]
                        exact (hcleanOf_iff r hrRep _).mp (hhead_mem r hrRep)
                      have hW_card : ∀ C ∈ D.cliques, (Wof C).card = 1 := by
                        intro C hC
                        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
                        rw [hWof_eq r (List.mem_toFinset.mp hr), Finset.card_singleton]
                      have hRem_ge : ∀ C ∈ D.cliques, k + 1 ≤ (D.cleanIn k C \ Wof C).card := by
                        intro C hC
                        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
                        have hrRep := List.mem_toFinset.mp hr
                        rw [Finset.card_sdiff_of_subset (hW_sub _ hC), hW_card _ hC,
                          hcleanOf_card r hrRep]
                        have := hclean_ge r hrRep; omega
                      have hred6 := D.red6_batch_safe hkpos hDS_card hC0_mem hC0_ge Wof
                        hW_sub hW_card hRem_ge (by omega)
                      let Wfin := D.cliques.biUnion Wof
                      have hW_iff : ∀ v : {u // u ∈ G.vertices}, v.1 ∈ dropW ↔ v ∈ Wfin := by
                        intro v
                        simp only [dropW, List.mem_map, Wfin, Finset.mem_biUnion]
                        constructor
                        · rintro ⟨r, hrRep, hv⟩
                          refine ⟨clFin r, hclFin_mem r hrRep, ?_⟩
                          rw [hWof_eq r hrRep, Finset.mem_singleton]
                          exact Subtype.ext hv.symm
                        · rintro ⟨C, hC, hvW⟩
                          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
                          have hrRep := List.mem_toFinset.mp hr
                          rw [hWof_eq r hrRep, Finset.mem_singleton] at hvW
                          exact ⟨r, hrRep, congrArg Subtype.val hvW.symm⟩
                      have hlt := delVertsNorm_vertices_length_lt hcan dropW
                        (hhead_V rBig hrBig_rep)
                        (List.mem_map.mpr ⟨rBig, hrBig_rep, rfl⟩)
                      refine ⟨delVertsNorm_canonical G dropW, ?_, le_rfl,
                        le_trans (le_of_lt hlt) (le_max_left _ _), Or.inr (Or.inr hlt)⟩
                      have hiso : (delVertsNorm G dropW).induced ≃g
                          G.induced.induce {v : {u // u ∈ G.vertices} | v ∉ Wfin} := by
                        refine (delVertsNorm_iso hcan dropW).trans ?_
                        refine
                          { toFun := fun v => ⟨v.1, fun h => v.2 ((hW_iff v.1).mpr h)⟩
                            invFun := fun v => ⟨v.1, fun h => v.2 ((hW_iff v.1).mp h)⟩
                            left_inv := fun _ => rfl
                            right_inv := fun _ => rfl
                            map_rel_iff' := Iff.rfl }
                      change HasUCVDSolution G.induced k ↔
                        HasUCVDSolution (delVertsNorm G dropW).induced k
                      dsimp only at hred6
                      rw [hred6]
                      exact ⟨hasUCVDSolution_of_iso hiso.symm, hasUCVDSolution_of_iso hiso⟩
                    · have hRed6f : (reps.all fun r =>
                          decide (k + 2 ≤ (cleanOf G S k r).length)) = false :=
                        Bool.eq_false_iff.mpr hRed6
                      simp only [hRed6f, Bool.false_eq_true, ↓reduceIte]
                      have hRed6_ok : ∃ Cq ∈ D.cliques, (D.cleanIn k Cq).card ≤ k + 1 := by
                        have hex : ∃ r ∈ reps, ¬ (k + 2 ≤ (cleanOf G S k r).length) := by
                          by_contra hall; push Not at hall
                          exact hRed6 (List.all_eq_true.mpr fun r hr => by simp [hall r hr])
                        obtain ⟨rq, hrq, hltq⟩ := hex
                        refine ⟨clFin rq, hclFin_mem rq hrq, ?_⟩
                        rw [hcleanOf_card rq hrq]; omega
                      set lPrime := reps.filter fun r =>
                        !S.any (fun s => isHeavyRep G S k s r) &&
                          decide (k + 1 ≤ (cleanOf G S k r).length)
                      have hlPrime_nd : lPrime.Nodup := (hGnd.filter _).filter _
                      have hlPrime_iff : ∀ r ∈ reps, r ∈ lPrime ↔ clFin r ∈ D.Lprime k := by
                        intro r hr
                        simp only [lPrime, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                          decide_eq_true_eq, ClusterDecomp.Lprime_def, Finset.mem_filter,
                          Finset.eq_empty_iff_forall_notMem, ClusterDecomp.heavyS_def,
                          hcleanOf_card r hr]
                        constructor
                        · rintro ⟨_, hnoH, hge⟩
                          refine ⟨hclFin_mem r hr, fun s hs => ?_, hge⟩
                          have hsS : s.1 ∈ S := (Finset.mem_filter.mp hs.1).2
                          have hany : (S.any fun s' => isHeavyRep G S k s' r) = true :=
                            List.any_eq_true.mpr ⟨s.1, hsS, (hisHeavy_iff r hr s.1 hsS).mpr hs.2⟩
                          rw [hnoH] at hany; exact Bool.false_ne_true hany
                        · rintro ⟨_, hnoH, hge⟩
                          refine ⟨hr, Bool.eq_false_iff.mpr fun h => ?_, hge⟩
                          obtain ⟨s, hsS, hHb⟩ := List.any_eq_true.mp h
                          exact hnoH ⟨s, hS_sub_V s hsS⟩
                            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS⟩,
                             (hisHeavy_iff r hr s hsS).mp hHb⟩
                      have hlPrime_card : (D.Lprime k).card = lPrime.length := by
                        rw [← List.toFinset_card_of_nodup hlPrime_nd]
                        refine Finset.card_bij (fun C _ =>
                          Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1))
                          ?_ ?_ ?_
                        · intro C hC
                          have hCcl := (Finset.mem_filter.mp hC).1
                          set r := Classical.choose (Finset.mem_image.mp hCcl)
                          have hr := Classical.choose_spec (Finset.mem_image.mp hCcl)
                          have hreq : clFin r = C := hr.2
                          exact List.mem_toFinset.mpr
                            ((hlPrime_iff r (List.mem_toFinset.mp hr.1)).mpr (hreq.symm ▸ hC))
                        · intro C₁ h1 C₂ h2 heq
                          have h1sp :=
                            Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h1).1)
                          have h2sp :=
                            Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h2).1)
                          rw [← h1sp.2, ← h2sp.2, heq]
                        · intro r hr
                          have hrl := List.mem_toFinset.mp hr
                          have hrRep := (List.mem_filter.mp hrl).1
                          have hCmem := (hlPrime_iff r hrRep).mp hrl
                          refine ⟨clFin r, hCmem, ?_⟩
                          have hsp := Classical.choose_spec
                            (Finset.mem_image.mp (Finset.mem_filter.mp hCmem).1)
                          exact hclFin_inj hsp.1 (List.mem_toFinset.mpr hrRep) hsp.2
                      have hLp_sz_eq : ∀ sz : ℕ,
                          ((D.Lprime k).filter fun C => C.card = sz).card =
                            (lPrime.filter fun r => decide ((cliqueOf G S r).length =
                              sz)).length := by
                        intro sz
                        rw [← List.toFinset_card_of_nodup (hlPrime_nd.filter _)]
                        refine Finset.card_bij (fun C _ => Classical.choose
                          (Finset.mem_image.mp
                            (Finset.mem_filter.mp (Finset.mem_filter.mp ‹_›).1).1)) ?_ ?_ ?_
                        · intro C hC
                          obtain ⟨hCL, hCsz⟩ := Finset.mem_filter.mp hC
                          set r :=
                            Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hCL).1)
                          have hr :=
                            Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hCL).1)
                          have hrRep := List.mem_toFinset.mp hr.1
                          have hreq : clFin r = C := hr.2
                          exact List.mem_toFinset.mpr (List.mem_filter.mpr
                            ⟨(hlPrime_iff r hrRep).mpr (hreq.symm ▸ hCL),
                             by rw [← hclFin_card r hrRep, hreq]; simp [hCsz]⟩)
                        · intro C₁ h1 C₂ h2 heq
                          have h1sp := Classical.choose_spec (Finset.mem_image.mp
                            (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1)
                          have h2sp := Classical.choose_spec (Finset.mem_image.mp
                            (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1)
                          rw [← h1sp.2, ← h2sp.2, heq]
                        · intro r hr
                          obtain ⟨hrl, hlen⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
                          have hrRep := (List.mem_filter.mp hrl).1
                          have hCmem : clFin r ∈ (D.Lprime k).filter fun C => C.card = sz :=
                            Finset.mem_filter.mpr ⟨(hlPrime_iff r hrRep).mp hrl,
                              by rw [hclFin_card r hrRep]; simpa using hlen⟩
                          refine ⟨clFin r, hCmem, ?_⟩
                          have hsp := Classical.choose_spec (Finset.mem_image.mp
                            (Finset.mem_filter.mp (Finset.mem_filter.mp hCmem).1).1)
                          exact hclFin_inj hsp.1 (List.mem_toFinset.mpr hrRep) hsp.2
                      by_cases hLlt : lPrime.length < 2 * k + 1
                      · exfalso
                        have hV := D.card_univ_le_case2 hkpos hDS_card hC_card hRed1_bound2
                          hRed3a_ok hRed4_ok hRed6_ok (by omega)
                        omega
                      · simp only [decide_eq_false hLlt, Bool.false_eq_true, ↓reduceIte]
                        have hLge : 2 * k + 1 ≤ (D.Lprime k).card := by omega
                        cases hfindMaj : lPrime.find? fun r =>
                            decide (k + 1 ≤ (lPrime.filter fun r' =>
                              decide ((cliqueOf G S r').length =
                                (cliqueOf G S r).length)).length) with
                        | none =>
                          simp only
                          apply hret_no
                          rintro ⟨X, hXcard, c, huc⟩
                          have hmaj := D.Lprime_majority_size hLge hXcard (by convert huc)
                          rw [hLp_sz_eq c] at hmaj
                          have hpos : 0 < (lPrime.filter fun r' =>
                              decide ((cliqueOf G S r').length = c)).length := by omega
                          obtain ⟨r, hr⟩ :=
                            List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
                          obtain ⟨hrl, hlen⟩ := List.mem_filter.mp hr
                          have hno := List.find?_eq_none.mp hfindMaj r hrl
                          have hlen' : (cliqueOf G S r).length = c := by simpa using hlen
                          simp only [hlen', decide_eq_true_eq] at hno
                          exact hno hmaj
                        | some rMaj =>
                          simp only
                          set c := (cliqueOf G S rMaj).length
                          have hmaj : k + 1 ≤ ((D.Lprime k).filter fun C => C.card = c).card := by
                            rw [hLp_sz_eq c]
                            simpa [c] using List.find?_some hfindMaj
                          cases hfind7 : G.vertices.find? fun v => decide (degreeNat G v +
                            1 < c) with
                          | some v =>
                            simp only
                            have hvG : v ∈ G.vertices := List.mem_of_find?_eq_some hfind7
                            have hdeg_lt : G.induced.degree ⟨v, hvG⟩ + 1 < c := by
                              rw [← degreeNat_eq_degree G ⟨v, hvG⟩]
                              simpa using List.find?_some hfind7
                            have hforced := D.red7_forced hLge hmaj hdeg_lt
                            refine hdel_forced [v] (by simp)
                              (fun u hu => by rw [List.mem_singleton.mp hu]; exact hvG)
                              (by simp) (by simpa using hkpos) ?_
                            intro X hXcard hXuc u hu
                            have hu1 : u.1 = v := by simpa using (Finset.mem_filter.mp hu).2
                            exact (Subtype.ext hu1 : u = ⟨v, hvG⟩) ▸ hforced X hXcard hXuc
                          | none =>
                            simp only
                            have hdeg_ge : ∀ v : {u // u ∈ G.vertices}, c ≤
                              G.induced.degree v + 1 := by
                              intro v
                              rw [← degreeNat_eq_degree G v]
                              have hno := List.find?_eq_none.mp hfind7 v.1 v.2
                              simp only [decide_eq_true_eq] at hno; omega
                            cases hfind8 : lPrime.find? fun r =>
                                decide ((cliqueOf G S r).length = c) &&
                                  S.any fun s => (cliqueOf G S r).any fun w => G.adjBool s w with
                            | some r8 =>
                              simp only
                              have hr8l : r8 ∈ lPrime := List.mem_of_find?_eq_some hfind8
                              have hr8Rep : r8 ∈ reps := (List.mem_filter.mp hr8l).1
                              have hr8P := List.find?_some hfind8
                              simp only [Bool.and_eq_true, decide_eq_true_eq,
                                List.any_eq_true] at hr8P
                              have hC8card : (clFin r8).card = c := by
                                rw [hclFin_card r8 hr8Rep]; exact hr8P.1
                              have hforced :=
                                D.red8_forced hLge hmaj ((hlPrime_iff r8 hr8Rep).mp hr8l) hC8card
                              set NC := S.filter fun s =>
                                (cliqueOf G S r8).any fun w => G.adjBool s w
                              have hNCnd : NC.Nodup := hSnd.filter _
                              have hNCV : ∀ s ∈ NC, s ∈ G.vertices := fun s hs =>
                                hS_sub_V s (List.mem_filter.mp hs).1
                              have hNCne : NC ≠ [] := by
                                obtain ⟨s, hsS, w, hwC, hadj⟩ := hr8P.2
                                intro hnil
                                have hm : s ∈ NC :=
                                  List.mem_filter.mpr ⟨hsS, List.any_eq_true.mpr ⟨w, hwC, hadj⟩⟩
                                rw [hnil] at hm; simp at hm
                              have hNC_eq : (Finset.univ.filter fun v : {u // u ∈ G.vertices} =>
                                    v.1 ∈ NC) =
                                  (Finset.univ.filter fun s : {u // u ∈ G.vertices} =>
                                    s ∉ clFin r8 ∧ ∃ w ∈ clFin r8, G.induced.Adj s w) := by
                                ext s
                                simp only [Finset.mem_filter, Finset.mem_univ, true_and, NC,
                                  List.mem_filter, List.any_eq_true]
                                constructor
                                · rintro ⟨hsS, w, hwC, hadj⟩
                                  have hwV : w ∈ G.vertices := by
                                    rcases (cliqueOf_mem_iff G S r8 w).mp hwC with rfl | ⟨h, _, _⟩
                                    · exact (List.mem_filter.mp hr8Rep).1
                                    · exact h
                                  refine ⟨fun h => D.not_mem_S (hclFin_mem r8 hr8Rep) h
                                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS⟩),
                                    ⟨w, hwV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwC⟩,
                                    (Graph.adjBool_eq_true_iff G s.1 w).mp hadj⟩
                                · rintro ⟨hsC8, w, hwC8, hadj⟩
                                  have hsS : s.1 ∈ S := by
                                    by_contra hsNS
                                    obtain ⟨C', hC', hsC'⟩ :=
                                      D.cover s (fun h => hsNS (Finset.mem_filter.mp h).2)
                                    have hne : C' ≠ clFin r8 := fun h => hsC8 (h ▸ hsC')
                                    exact D.no_cross C' hC' (clFin r8)
                                      (hclFin_mem r8 hr8Rep) hne s hsC' w hwC8 hadj
                                  exact ⟨hsS, w.1, (Finset.mem_filter.mp hwC8).2,
                                    (Graph.adjBool_eq_true_iff G s.1 w.1).mpr hadj⟩
                              by_cases hkNC : k < NC.length
                              · simp only [decide_eq_true hkNC, ↓reduceIte]
                                apply hret_no
                                rintro ⟨X, hXcard, hXuc⟩
                                have hsub := hNC_eq ▸ hforced X hXcard (by convert hXuc)
                                have hcard : (Finset.univ.filter fun v : {u // u ∈ G.vertices} =>
                                    v.1 ∈ NC).card = NC.length := by
                                  rw [← List.toFinset_card_of_nodup hNCnd]
                                  refine Finset.card_bij (fun v _ => v.1)
                                    (fun v hv => List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
                                    (fun _ _ _ _ h => Subtype.ext h)
                                    (fun u hu => ⟨⟨u, hNCV u (List.mem_toFinset.mp hu)⟩,
                                      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                                        List.mem_toFinset.mp hu⟩, rfl⟩)
                                have hle := Finset.card_le_card hsub
                                omega
                              · simp only [decide_eq_false hkNC, Bool.false_eq_true, ↓reduceIte]
                                exact hdel_forced NC hNCnd hNCV hNCne (Nat.le_of_not_lt hkNC)
                                  (fun X hXc hXuc => hNC_eq ▸ hforced X hXc hXuc)
                            | none =>
                              simp only
                              have hbig_eq : ((D.Lprime k).filter fun C => c < C.card).card =
                                  (lPrime.filter fun r =>
                                    decide (c < (cliqueOf G S r).length)).length := by
                                rw [← List.toFinset_card_of_nodup (hlPrime_nd.filter _)]
                                refine Finset.card_bij (fun C _ => Classical.choose
                                  (Finset.mem_image.mp (Finset.mem_filter.mp
                                    (Finset.mem_filter.mp ‹_›).1).1)) ?_ ?_ ?_
                                · intro C hC
                                  obtain ⟨hCL, hCgt⟩ := Finset.mem_filter.mp hC
                                  set r := Classical.choose
                                    (Finset.mem_image.mp (Finset.mem_filter.mp hCL).1)
                                  have hr := Classical.choose_spec
                                    (Finset.mem_image.mp (Finset.mem_filter.mp hCL).1)
                                  have hrRep := List.mem_toFinset.mp hr.1
                                  have hreq : clFin r = C := hr.2
                                  exact List.mem_toFinset.mpr (List.mem_filter.mpr
                                    ⟨(hlPrime_iff r hrRep).mpr (hreq.symm ▸ hCL),
                                     by rw [← hclFin_card r hrRep, hreq]; simp [hCgt]⟩)
                                · intro C₁ h1 C₂ h2 heq
                                  have h1sp := Classical.choose_spec (Finset.mem_image.mp
                                    (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1)
                                  have h2sp := Classical.choose_spec (Finset.mem_image.mp
                                    (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1)
                                  rw [← h1sp.2, ← h2sp.2, heq]
                                · intro r hr
                                  obtain ⟨hrl, hgt⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
                                  have hrRep := (List.mem_filter.mp hrl).1
                                  have hCmem : clFin r ∈ (D.Lprime k).filter fun C => c < C.card :=
                                    Finset.mem_filter.mpr ⟨(hlPrime_iff r hrRep).mp hrl,
                                      by rw [hclFin_card r hrRep]; simpa using hgt⟩
                                  refine ⟨clFin r, hCmem, ?_⟩
                                  have hsp := Classical.choose_spec (Finset.mem_image.mp
                                    (Finset.mem_filter.mp (Finset.mem_filter.mp hCmem).1).1)
                                  exact hclFin_inj hsp.1 (List.mem_toFinset.mpr hrRep) hsp.2
                              by_cases hRed10 : k < (lPrime.filter fun r =>
                                  decide (c < (cliqueOf G S r).length)).length
                              · simp only [decide_eq_true hRed10, ↓reduceIte]
                                exact hret_no (D.red10_no hLge hmaj (hbig_eq ▸ hRed10))
                              · exfalso
                                have hL_sub : D.Lprime k ⊆
                                    (D.C0.filter fun C => C.card = c) ∪
                                      ((D.Lprime k).filter fun C => c < C.card) := by
                                  intro C hCL
                                  obtain ⟨hC, _, hclean_ge⟩ := Finset.mem_filter.mp hCL
                                  obtain ⟨u, huClean⟩ :=
                                    Finset.card_pos.mp (by omega : 0 < (D.cleanIn k C).card)
                                  have huC : u ∈ C := (Finset.mem_sdiff.mp huClean).1
                                  have hdegu_ge := hdeg_ge u
                                  have hdegu_eq : G.induced.degree u = (C.erase u).card := by
                                    rw [SimpleGraph.degree]
                                    congr 1; ext w
                                    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase,
                                      D.cleanIn_Lprime_neighbors hCL huClean]
                                    tauto
                                  rw [hdegu_eq, Finset.card_erase_of_mem huC] at hdegu_ge
                                  have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨u, huC⟩
                                  by_cases hgt : c < C.card
                                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hCL,
                                    hgt⟩)
                                  · have hCeq : C.card = c := by omega
                                    refine Finset.mem_union_left _
                                      (Finset.mem_filter.mpr ⟨?_, hCeq⟩)
                                    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
                                    have hrRep := List.mem_toFinset.mp hr
                                    have hrl := (hlPrime_iff r hrRep).mpr hCL
                                    have hno8 := List.find?_eq_none.mp hfind8 r hrl
                                    have hlenr : (cliqueOf G S r).length = c := by
                                      rw [← hclFin_card r hrRep]; exact hCeq
                                    refine Finset.mem_filter.mpr ⟨hclFin_mem r hrRep,
                                      fun w hw s hs hadj => ?_⟩
                                    have hsS : s.1 ∈ S := (Finset.mem_filter.mp hs).2
                                    have hwC : w.1 ∈ cliqueOf G S r := (Finset.mem_filter.mp hw).2
                                    have hany : (S.any fun s' => (cliqueOf G S r).any fun w' =>
                                        G.adjBool s' w') = true :=
                                      List.any_eq_true.mpr ⟨s.1, hsS, List.any_eq_true.mpr ⟨w.1,
                                        hwC,
                                        (Graph.adjBool_eq_true_iff G s.1 w.1).mpr hadj.symm⟩⟩
                                    exact hno8 (by simp [hlenr, hany])
                                have hL_le : (D.Lprime k).card ≤ 2 * k + 1 := by
                                  calc (D.Lprime k).card
                                      ≤ ((D.C0.filter fun C => C.card = c) ∪
                                          ((D.Lprime k).filter fun C => c < C.card)).card :=
                                        Finset.card_le_card hL_sub
                                    _ ≤ (D.C0.filter fun C => C.card = c).card +
                                          ((D.Lprime k).filter fun C => c < C.card).card :=
                                        Finset.card_union_le _ _
                                    _ ≤ (k + 1) + k := by
                                        have := hRed2_bound c; rw [hbig_eq]; omega
                                    _ = 2 * k + 1 := by ring
                                have hV := D.card_univ_le_case2 hkpos hDS_card hC_card hRed1_bound2
                                  hRed3a_ok hRed4_ok hRed6_ok hL_le
                                omega
              · exfalso
                have hω : ∀ C ∈ D.cliques, C.card < 8 * k := by
                  intro C hC
                  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hC
                  have hrRep := List.mem_toFinset.mp hr
                  rw [hclFin_card r hrRep]
                  by_contra hge
                  exact hCase2 (List.any_eq_true.mpr ⟨r, hrRep, by simp; omega⟩)
                have hV := D.card_univ_le_case1 hkpos hDS_card hC_card hω
                omega

/-- Correctness, parameter bound, and `≤ 154 k^3` vertex bound of `ucvdKernelRaw`. -/
theorem ucvdKernelRaw_spec (x : Graph × ℕ) :
    (x ∈ UCVD ↔ ucvdKernelRaw x ∈ UCVD) ∧
    (ucvdKernelRaw x).2 ≤ x.2 ∧
    (1 ≤ x.2 → (ucvdKernelRaw x).1.distinctVertices.length ≤ 154 * x.2 ^ 3) ∧
    (ucvdKernelRaw x).1.distinctVertices.length ≤ 154 * x.2 ^ 3 + 3 := by
  set G₀ := normalizeGraph x.1
  have hcan0 : IsCanonicalGraph G₀ := isCanonicalGraph_normalizeGraph x.1
  have hiso0 : x ∈ UCVD ↔ (G₀, x.2) ∈ UCVD :=
    (UCVD_iso_invariant G₀ x.1 x.2 (normalizeGraphIso x.1)).symm
  have hiter : ∀ t : ℕ,
      let y := Nat.iterate ucvdStep t (G₀, x.2)
      IsCanonicalGraph y.1 ∧
      ((G₀, x.2) ∈ UCVD ↔ y ∈ UCVD) ∧
      y.2 ≤ x.2 ∧
      ((y.2 = 0 ∧ y.1.vertices.length ≤ 3) ∨
        (1 ≤ y.2 ∧ y.1.vertices.length ≤ 154 * y.2 ^ 3) ∨
        y.1.vertices.length + t ≤ G₀.vertices.length) := by
    intro t
    induction t with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact ⟨hcan0, trivial, le_rfl, Or.inr (Or.inr (by omega))⟩
    | succ t ih =>
      simp only [Function.iterate_succ_apply']
      set y := Nat.iterate ucvdStep t (G₀, x.2)
      obtain ⟨hcan_y, hiff_y, hle_y, hprog_y⟩ := ih
      have hstep := ucvdStep_spec (k := y.2) hcan_y
      refine ⟨hstep.1, hiff_y.trans hstep.2.1, hstep.2.2.1.trans hle_y, ?_⟩
      rcases hstep.2.2.2.2 with hterm0 | hterm1 | hdec
      · exact Or.inl hterm0
      · exact Or.inr (Or.inl hterm1)
      · rcases hprog_y with ⟨hy0, _⟩ | ⟨hy1, hyle⟩ | hrem
        · have h0 : (ucvdStep y).2 = 0 := Nat.eq_zero_of_le_zero (hy0 ▸ hstep.2.2.1)
          left; refine ⟨h0, ?_⟩
          simp only [ucvdStep, hy0, beq_self_eq_true, ↓reduceIte]
          split_ifs <;> simp [graphK0_def, graphP3_def]
        · have hfix : ucvdStep y = y := by
            simp only [ucvdStep, show (y.2 == 0) = false by simp; omega, Bool.false_eq_true,
              ↓reduceIte, show decide (y.1.vertices.length ≤ 154 * y.2 ^ 3) = true by simp [hyle]]
          rw [hfix] at hdec; omega
        · change (ucvdStep y).1.vertices.length < y.1.vertices.length at hdec
          exact Or.inr (Or.inr (by omega))
  have hfin := hiter (G₀.vertices.length + 1)
  have hraw : ucvdKernelRaw x = Nat.iterate ucvdStep (G₀.vertices.length + 1) (G₀, x.2) := rfl
  dsimp only at hfin
  rw [← hraw] at hfin
  obtain ⟨hcan_f, hiff_f, hle_f, hprog_f⟩ := hfin
  have hdv_eq : (ucvdKernelRaw x).1.distinctVertices.length =
    (ucvdKernelRaw x).1.vertices.length := by
    rw [isCanonicalGraph_distinctVertices hcan_f]
  refine ⟨hiso0.trans hiff_f, hle_f, ?_, ?_⟩
  · intro hx1
    rw [hdv_eq]
    rcases hprog_f with ⟨_, hle3⟩ | ⟨_, hleC⟩ | himp
    · have : 1 ≤ x.2 ^ 3 := Nat.one_le_pow 3 x.2 (by omega)
      omega
    · have : (ucvdKernelRaw x).2 ^ 3 ≤ x.2 ^ 3 := Nat.pow_le_pow_left hle_f 3
      nlinarith
    · omega
  · rw [hdv_eq]
    rcases hprog_f with ⟨_, hle3⟩ | ⟨_, hleC⟩ | himp
    · omega
    · have : (ucvdKernelRaw x).2 ^ 3 ≤ x.2 ^ 3 := Nat.pow_le_pow_left hle_f 3
      nlinarith
    · omega

end Papers.arxiv_2404_10023
