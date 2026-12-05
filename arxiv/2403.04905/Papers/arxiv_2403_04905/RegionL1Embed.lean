module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.RegionKPR

import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Weighted Region Padded Decomposition and $L^1$ Non-Expansive Embedding

Lifts the three-round fattened KPR padded partition on `(activeHostGraph G₀ R, coverDist)`
(`RegionKPR.lean`) via heavy-vertex peeling and uniform discretization to arbitrary nonnegative
vertex-weighted shortest-path metrics `G.vertexWeightDist s` on finite connected region
intersection graphs `G` over $K_{3,3}$-minor-free (in particular, topologically planar) host
graphs `G₀`, and proves the $p = 1$ Biswal–Lee–Rao non-expansive map theorem.

## Main results

- `exists_padded_partition_vertexWeightDist`: constant-modulus (`α = 10200`) `1/2`-padded random
  partition for `(V, G.vertexWeightDist s)` at every scale `κ > 0`.
- `kprEmbedConst`, `kprEmbedConst_pos`: universal constant `1 / 400000`.
- `exists_nonExpansive_sum_abs_ge_of_regionIntersectionGraph`,
  `exists_nonExpansive_sum_abs_ge_of_planar_regionIntersectionGraph`: non-expansive $L^1$
  embedding theorem for region intersection graphs.

## References

- J. R. Lee, *Separators in region intersection graphs*, ITCS 2017, arXiv:1602.07642.
- P. Klein, S. Plotkin, S. Rao, *Excluded minors, network decomposition, and multicommodity flow*,
  STOC 1993.
-/

public section

namespace Papers.arxiv_2403_04905

open SimpleGraph Finset
open scoped BigOperators

/-! ### 3. Heavy-Vertex Peeling, Discretization, and $L^1$ Non-Expansive Embedding -/

section WeightedRegionPadded

variable {V V₀ : Type*} [Fintype V] [DecidableEq V] [DecidableEq V₀]

/-- **Constant-modulus padded decomposition for vertex-weighted region intersection graphs**:
for every finite connected region intersection graph `G` over a $K_{3,3}$-minor-free host graph
`G₀`, every nonnegative vertex weight `s : V → ℝ`, and every scale `κ > 0`, there exist `M ≥ 1`
and a family of partitions `P : Fin M → V → Finset V` with cluster `vertexWeightDist`-diameter
`≤ κ` padding every closed `(κ / 10200)`-ball in at least half of `Fin M`. -/
theorem exists_padded_partition_vertexWeightDist {G : SimpleGraph V} {G₀ : SimpleGraph V₀}
    {R : V → Finset V₀} (hR : IsRegionIntersectionGraph G G₀ R) (hConn : G.Connected)
    (hNoK33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G₀)
    {s : V → ℝ} (hs : ∀ u, 0 ≤ s u) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (M : ℕ) (P : Fin M → V → Finset V),
      1 ≤ M ∧
      (∀ i x, x ∈ P i x) ∧
      (∀ i x y, y ∈ P i x → P i y = P i x) ∧
      (∀ i x p q, p ∈ P i x → q ∈ P i x → G.vertexWeightDist s p q ≤ κ) ∧
      (∀ x, M ≤ 2 * #(@Finset.filter (Fin M)
        (fun i ↦ ∀ y : V, G.vertexWeightDist s x y ≤ κ / 10200 → y ∈ P i x)
        (Classical.decPred _) Finset.univ)) := by
  let ε : ℝ := κ / 5100
  have hε : 0 < ε := by positivity
  let Emax : ℕ := 2 * (Fintype.card V + 1)
  have hEmax : 1 ≤ Emax := by omega
  let Δ : ℕ := 100 * Emax
  have hΔ1 : 1 ≤ Δ := by omega
  let η : ℝ := ε / (Emax : ℝ)
  have hη : 0 < η := by positivity
  -- Heavy vertices (`s u > ε`) form singleton clusters; remaining light vertices are split into
  -- connected components of `G.induce Light`, each run independently with the SAME `kprOmega Δ`!
  let Light : Finset V := @Finset.filter V (fun u ↦ s u ≤ ε) (Classical.decPred _) Finset.univ
  let compLight : V → Finset V := fun u ↦ compIn G Light u
  let repHost : V → V₀ := fun u ↦ (hR.1 u).choose
  have hrep_mem : ∀ u, repHost u ∈ R u := fun u ↦ (hR.1 u).choose_spec
  let k : V → ℕ := fun u ↦ Nat.floor (s u / η)
  have hk_le_s : ∀ u, (k u : ℝ) * η ≤ s u := fun u ↦ by
    have hfl := Nat.floor_le (div_nonneg (hs u) hη.le)
    calc (k u : ℝ) * η ≤ (s u / η) * η := mul_le_mul_of_nonneg_right hfl hη.le
      _ = s u := div_mul_cancel₀ _ hη.ne'
  have hs_le_k : ∀ u, s u ≤ ((k u : ℝ) + 1) * η := fun u ↦ by
    have hlt := (Nat.lt_floor_add_one (s u / η)).le
    calc s u = (s u / η) * η := (div_mul_cancel₀ _ hη.ne').symm
      _ ≤ ((k u : ℝ) + 1) * η := mul_le_mul_of_nonneg_right hlt hη.le
  have hk_bound : ∀ u ∈ Light, k u ≤ Emax := fun u hu ↦ by
    have hsu : s u ≤ ε := (Finset.mem_filter.mp hu).2
    have hdiv : s u / η ≤ (Emax : ℝ) := by
      rw [div_le_iff₀ hη]
      have : (Emax : ℝ) * η = ε := by
        dsimp only [η]; exact mul_div_cancel₀ ε (by positivity)
      linarith
    exact Nat.floor_le_of_le (by exact_mod_cast hdiv)
  -- For any nonempty light component `U = compLight u`, define its KPR cluster on `V`!
  let M : ℕ := Fintype.card (kprOmega Δ)
  have hM_pos : 1 ≤ M := by
    have : M = 12000000 * Emax ^ 3 := by
      dsimp only [M]
      rw [card_kprOmega]
      dsimp only [Δ]
      ring
    have : 1 ≤ Emax ^ 3 := Nat.one_le_pow 3 Emax hEmax
    omega
  let eqv : Fin M ≃ kprOmega Δ := (Fintype.equivFin (kprOmega Δ)).symm
  -- Cluster function on `V` for offset `ω : kprOmega Δ`:
  let clusterV : kprOmega Δ → V → Finset V := fun ω u ↦
    if hu : u ∈ Light then
      let U := compLight u
      let R_U : U → Finset V₀ := fun a ↦ R a.1
      let k_U : U → ℕ := fun a ↦ k a.1
      let Z_U : Finset V₀ := Finset.univ.biUnion R_U
      have hZ_U : Z_U.Nonempty := ⟨repHost u, Finset.mem_biUnion.mpr
        ⟨⟨u, self_mem_compIn hu⟩, Finset.mem_univ _, hrep_mem u⟩⟩
      let C_host := kprCluster₃ G₀ R_U k_U Z_U hZ_U Δ ω.1 ω.2.1 ω.2.2 (repHost u)
      U.filter fun v ↦ repHost v ∈ C_host
    else {u}
  let P : Fin M → V → Finset V := fun i u ↦ clusterV (eqv i) u
  refine ⟨M, P, hM_pos, ?_, ?_, ?_, ?_⟩
  · -- `u ∈ P i u`
    intro i u
    dsimp only [P, clusterV]
    split_ifs with hu
    · rw [Finset.mem_filter]
      refine ⟨self_mem_compIn hu, self_mem_kprCluster₃ _ Δ _ _ _ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨⟨u, self_mem_compIn hu⟩, Finset.mem_univ _, hrep_mem u⟩
    · exact Finset.mem_singleton_self u
  · -- `v ∈ P i u → P i v = P i u`
    intro i u v hv
    dsimp only [P, clusterV] at hv ⊢
    split_ifs at hv with hu
    · obtain ⟨hvU, hvC⟩ := Finset.mem_filter.mp hv
      have hvL : v ∈ Light := compIn_subset G Light u hvU
      simp only [hvL, hu, ↓reduceDIte]
      have hU_eq : compLight v = compLight u := compIn_eq_of_mem hvU
      -- Transport `kprCluster₃` across `compLight v = compLight u`!
      dsimp only [compLight] at hU_eq ⊢
      ext w
      simp only [Finset.mem_filter]
      have hC_eq :
          kprCluster₃ G₀ (fun a : compIn G Light v ↦ R a.1) (fun a : compIn G Light v ↦ k a.1)
            (Finset.univ.biUnion fun a : compIn G Light v ↦ R a.1)
            ⟨repHost v, Finset.mem_biUnion.mpr ⟨⟨v, self_mem_compIn hvL⟩, Finset.mem_univ _,
              hrep_mem v⟩⟩
            Δ (eqv i).1 (eqv i).2.1 (eqv i).2.2 (repHost v) =
          kprCluster₃ G₀ (fun a : compIn G Light u ↦ R a.1) (fun a : compIn G Light u ↦ k a.1)
            (Finset.univ.biUnion fun a : compIn G Light u ↦ R a.1)
            ⟨repHost u, Finset.mem_biUnion.mpr ⟨⟨u, self_mem_compIn hu⟩, Finset.mem_univ _,
              hrep_mem u⟩⟩
            Δ (eqv i).1 (eqv i).2.1 (eqv i).2.2 (repHost u) := by
        have hstep : ∀ (U₁ U₂ : Finset V) (hU : U₁ = U₂)
            (hZ₁ : (Finset.univ.biUnion fun a : U₁ ↦ R a.1).Nonempty)
            (hZ₂ : (Finset.univ.biUnion fun a : U₂ ↦ R a.1).Nonempty),
            kprCluster₃ G₀ (fun a : U₁ ↦ R a.1) (fun a : U₁ ↦ k a.1)
              (Finset.univ.biUnion fun a : U₁ ↦ R a.1) hZ₁
              Δ (eqv i).1 (eqv i).2.1 (eqv i).2.2 (repHost v) =
            kprCluster₃ G₀ (fun a : U₂ ↦ R a.1) (fun a : U₂ ↦ k a.1)
              (Finset.univ.biUnion fun a : U₂ ↦ R a.1) hZ₂
              Δ (eqv i).1 (eqv i).2.1 (eqv i).2.2 (repHost v) := by
          rintro U₁ _ rfl hZ₁ hZ₂; rfl
        exact (hstep (compIn G Light v) (compIn G Light u) hU_eq _ _).trans
          (kprCluster₃_eq_of_mem _ hΔ1 _ _ _ hvC)
      rw [hC_eq, hU_eq]
    · rw [Finset.mem_singleton.mp hv]
  · -- Diameter bound: `p, q ∈ P i x → G.vertexWeightDist s p q ≤ κ`
    intro i x p q hp hq
    dsimp only [P, clusterV] at hp hq
    split_ifs at hp hq with hx
    · obtain ⟨hpU, hpC⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqU, hqC⟩ := Finset.mem_filter.mp hq
      let U := compLight x
      let G_U := G.induce (U : Set V)
      let R_U : U → Finset V₀ := fun a ↦ R a.1
      let k_U : U → ℕ := fun a ↦ k a.1
      let s_U : U → ℝ := fun a ↦ s a.1
      let Z_U : Finset V₀ := Finset.univ.biUnion R_U
      have hG_U_conn : G_U.Connected := connected_induce_compIn hx
      have hR_U : IsRegionIntersectionGraph G_U G₀ R_U := hR.induce (U : Set V)
      have hZ_U_conn := connected_biUnion_univ_activeHostGraph hR_U hG_U_conn
      have hk_U_bd : ∀ a : U, k_U a ≤ Emax := fun a ↦ hk_bound a.1 (compIn_subset G Light x a.2)
      have hdiam := kprCluster₃_diam_lt _ hZ_U_conn hNoK33 hk_U_bd hEmax (by omega)
        (eqv i).1 (eqv i).2.1 (eqv i).2.2 hpC hqC
      have hlow := vertexWeightDist_le_of_coverDist hR_U hG_U_conn
        (fun a ↦ hs a.1) hη (fun a ↦ hs_le_k a.1) (hrep_mem p) (hrep_mem q)
        (u := ⟨p, hpU⟩) (v := ⟨q, hqU⟩)
      -- Induced `G_U.vertexWeightDist` dominates ambient `G.vertexWeightDist`!
      have hamb_le : G.vertexWeightDist s p q ≤ G_U.vertexWeightDist s_U ⟨p, hpU⟩ ⟨q, hqU⟩ := by
        by_cases hpq : p = q
        · subst hpq; rw [vertexWeightDist_self]
          exact G_U.vertexWeightDist_nonneg (fun a ↦ hs a.1) _ _
        · have hpq' : (⟨p, hpU⟩ : U) ≠ ⟨q, hqU⟩ := fun h ↦ hpq (congrArg Subtype.val h)
          obtain ⟨path_U, hpath_U⟩ :=
            G_U.exists_path_pathWeight_eq_vertexWeightDist s_U hpq' (hG_U_conn.preconnected _ _)
          let fU : G_U →g G := ⟨Subtype.val, fun h ↦ h⟩
          let path_G : G.Path p q :=
            ⟨path_U.1.map fU, path_U.2.map Subtype.val_injective⟩
          have hpw : pathWeight s path_G = pathWeight s_U path_U := by
            rw [pathWeight_def, pathWeight_def]
            have hsup : path_G.1.support.toFinset =
              path_U.1.support.toFinset.image Subtype.val := by
              ext z
              simp only [List.mem_toFinset, Finset.mem_image, path_G, SimpleGraph.Walk.support_map,
                List.mem_map]
              rfl
            rw [hsup, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
            rfl
          rw [← hpath_U, ← hpw]
          exact G.vertexWeightDist_le_pathWeight hs path_G
      have hsp : s p ≤ ε := (Finset.mem_filter.mp (compIn_subset G Light x hpU)).2
      have hsq : s q ≤ ε := (Finset.mem_filter.mp (compIn_subset G Light x hqU)).2
      have hcard_U : (Fintype.card U : ℝ) * η ≤ ε / 2 := by
        have h1 : Fintype.card U ≤ Fintype.card V := by
          rw [Fintype.card_coe]; exact (Finset.card_le_univ U).trans_eq Finset.card_univ
        have h2 : (Fintype.card U : ℝ) ≤ (Emax : ℝ) / 2 := by
          have : (2 * Fintype.card U : ℝ) ≤ (Emax : ℝ) := by
            exact_mod_cast (show 2 * Fintype.card U ≤ 2 * (Fintype.card V + 1) by omega)
          linarith
        have h3 : (Emax : ℝ) * η = ε := mul_div_cancel₀ ε (by positivity)
        nlinarith
      have hcov_real : (coverDist G₀ R_U k_U Z_U (repHost p) (repHost q) : ℝ) * η ≤ 5000 * ε := by
        have hlt : (coverDist G₀ R_U k_U Z_U (repHost p) (repHost q) : ℝ) ≤ 50 * (Δ : ℝ) := by
          exact_mod_cast hdiam.le
        have hΔη : (Δ : ℝ) * η = 100 * ε := by
          dsimp only [Δ, η]; push_cast; field_simp
        nlinarith
      have hκ_eq : 5100 * ε = κ := by dsimp only [ε]; ring
      have hlow' : G_U.vertexWeightDist s_U ⟨p, hpU⟩ ⟨q, hqU⟩ ≤
          (coverDist G₀ R_U k_U Z_U (repHost p) (repHost q) : ℝ) * η +
            (Fintype.card U : ℝ) * η + s p + s q := by
        dsimp only [s_U, k_U, Z_U]
        convert hlow using 1
      linarith
    · rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq, vertexWeightDist_self]
      exact hκ.le
  · -- Padding probability `≥ 1/2` for closed `(κ / 10200)`-balls!
    intro x
    by_cases hx : x ∈ Light
    · let U := compLight x
      let G_U := G.induce (U : Set V)
      let R_U : U → Finset V₀ := fun a ↦ R a.1
      let k_U : U → ℕ := fun a ↦ k a.1
      let s_U : U → ℝ := fun a ↦ s a.1
      let Z_U : Finset V₀ := Finset.univ.biUnion R_U
      have hG_U_conn : G_U.Connected := connected_induce_compIn hx
      have hR_U : IsRegionIntersectionGraph G_U G₀ R_U := hR.induce (U : Set V)
      have hZ_U_conn := connected_biUnion_univ_activeHostGraph hR_U hG_U_conn
      have hxZ : repHost x ∈ Z_U := Finset.mem_biUnion.mpr
        ⟨⟨x, self_mem_compIn hx⟩, Finset.mem_univ _, hrep_mem x⟩
      have hcnt := kprCluster₃_padded_count (k := k_U) ⟨repHost x, hxZ⟩ hZ_U_conn hEmax hxZ
      let GoodOmega := @Finset.filter (kprOmega Δ)
        (fun ω ↦ coverBall G₀ R_U k_U Z_U (repHost x) (10 * Emax) ⊆
          kprCluster₃ G₀ R_U k_U Z_U ⟨repHost x, hxZ⟩ Δ ω.1 ω.2.1 ω.2.2 (repHost x))
        (Classical.decPred _) Finset.univ
      let GoodFin := @Finset.filter (Fin M)
        (fun i ↦ ∀ y : V, G.vertexWeightDist s x y ≤ κ / 10200 → y ∈ P i x)
        (Classical.decPred _) Finset.univ
      suffices hle : #GoodOmega ≤ #GoodFin by
        change Fintype.card (kprOmega Δ) ≤ 2 * #GoodFin
        dsimp only [GoodOmega, Δ] at hle hcnt ⊢
        omega
      refine Finset.card_le_card_of_injOn (fun ω ↦ eqv.symm ω) (fun ω hω ↦ ?_)
        (fun _ _ _ _ h ↦ eqv.symm.injective h)
      have hω_pad := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hω).2
      rw [Finset.mem_coe]
      dsimp only [GoodFin]
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨Finset.mem_univ _, fun y hy_dist ↦ ?_⟩
      dsimp only [P, clusterV]; rw [eqv.apply_symm_apply]; simp only [hx, ↓reduceDIte]
      rw [Finset.mem_filter]
      by_cases hxy : x = y
      · subst hxy
        exact ⟨self_mem_compIn hx, self_mem_kprCluster₃ _ Δ _ _ _ hxZ⟩
      · -- Every vertex on a shortest `x`-to-`y` path has `s z ≤ κ / 10200 < ε`, hence in `Light`.
        obtain ⟨path, hpath⟩ :=
          G.exists_path_pathWeight_eq_vertexWeightDist s hxy (hConn.preconnected x y)
        have hall_light : ∀ z ∈ path.1.support, z ∈ Light := fun z hz ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hsz : s z ≤ pathWeight s path := by
            rw [pathWeight_def]
            exact Finset.single_le_sum (fun w _ ↦ hs w) (List.mem_toFinset.mpr hz)
          have hhalf : κ / 10200 ≤ ε := by dsimp only [ε]; linarith
          linarith
        have hpath_U : (G.induce (Light : Set V)).Reachable ⟨x, hx⟩ ⟨y,
          hall_light y path.1.end_mem_support⟩ :=
          ⟨path.1.induce (Light : Set V) hall_light⟩
        have hyU : y ∈ U := mem_compIn_iff.mpr ⟨hx, hall_light y path.1.end_mem_support, hpath_U⟩
        -- Moreover, `path` stays in `U`, so `G_U.vertexWeightDist s_U x y ≤ κ / 10200`!
        have hall_U : ∀ z ∈ path.1.support, z ∈ U := fun z hz ↦
          mem_compIn_iff.mpr ⟨hx, hall_light z hz,
            ⟨(path.1.takeUntil z hz).induce (Light : Set V)
              (fun w hw ↦ hall_light w (path.1.support_takeUntil_subset_support hz hw))⟩⟩
        have hsup_map : ∀ {a b : V} (w : G.Walk a b) (hw : ∀ z ∈ w.support, z ∈ U),
            (w.induce (U : Set V) hw).support.map Subtype.val = w.support := by
          intro a b w
          induction w with
          | nil => intro _; rfl
          | @cons a b c hadj w ih =>
            intro hw
            simp only [SimpleGraph.Walk.induce_cons, SimpleGraph.Walk.support_cons, List.map_cons]
            exact congrArg (a :: ·) (ih _)
        let path_U : G_U.Path ⟨x, self_mem_compIn hx⟩ ⟨y, hyU⟩ :=
          ⟨path.1.induce (U : Set V) hall_U, SimpleGraph.Walk.IsPath.mk'
            (List.Nodup.of_map Subtype.val
              (by rw [hsup_map path.1 hall_U]; exact path.2.support_nodup))⟩
        have hpw_U : pathWeight s_U path_U = pathWeight s path := by
          rw [pathWeight_def, pathWeight_def]
          have hsup : path.1.support.toFinset = path_U.1.support.toFinset.image Subtype.val := by
            ext z
            simp only [List.mem_toFinset, Finset.mem_image, path_U]
            rw [← hsup_map path.1 hall_U, List.mem_map]
          rw [hsup, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
          rfl
        have hdist_U : G_U.vertexWeightDist s_U ⟨x, self_mem_compIn hx⟩ ⟨y, hyU⟩ ≤ κ / 10200 := by
          calc G_U.vertexWeightDist s_U _ _ ≤ pathWeight s_U path_U :=
                G_U.vertexWeightDist_le_pathWeight (fun a ↦ hs a.1) path_U
            _ = G.vertexWeightDist s x y := hpw_U.trans hpath
            _ ≤ κ / 10200 := hy_dist
        have hcov_le := coverDist_le_of_vertexWeightDist hR_U hG_U_conn hη
          (fun a ↦ hk_le_s a.1) (hrep_mem x) (hrep_mem y)
          (u := ⟨x, self_mem_compIn hx⟩) (v := ⟨y, hyU⟩) (fun h ↦ hxy (congrArg Subtype.val h))
        have hcov_nat : coverDist G₀ R_U k_U Z_U (repHost x) (repHost y) ≤ 10 * Emax := by
          have hreal : (coverDist G₀ R_U k_U Z_U (repHost x) (repHost y) : ℝ) * η ≤
              (10 * Emax : ℝ) * η := by
            have h1 : (10 * Emax : ℝ) * η = 10 * ε := by
              dsimp only [η]; field_simp
            have h2 : κ / 10200 ≤ 10 * ε := by dsimp only [ε]; linarith
            exact (hcov_le.trans hdist_U).trans (h2.trans_eq h1.symm)
          have hreal' : (coverDist G₀ R_U k_U Z_U (repHost x) (repHost y) : ℝ) ≤ (10 * Emax : ℝ) :=
            le_of_mul_le_mul_right hreal hη
          exact_mod_cast hreal'
        refine ⟨hyU, hω_pad (mem_coverBall_iff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨⟨y, hyU⟩, Finset.mem_univ _, hrep_mem y⟩, hcov_nat⟩)⟩
    · -- Heavy vertex `s x > ε`: its closed `(κ / 10200)`-ball is `{x}`, padded in ALL `i : Fin M`!
      have hsx : ε < s x := by
        by_contra hle; push Not at hle
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle⟩)
      have hall_good : @Finset.filter (Fin M)
          (fun i ↦ ∀ y : V, G.vertexWeightDist s x y ≤ κ / 10200 → y ∈ P i x)
          (Classical.decPred _) Finset.univ = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro y hy
        have hxy : y = x := by
          by_contra hne
          obtain ⟨p, hp⟩ :=
            G.exists_path_pathWeight_eq_vertexWeightDist s (Ne.symm hne) (hConn.preconnected x y)
          have hsx_le : s x ≤ pathWeight s p := by
            rw [pathWeight_def]
            exact Finset.single_le_sum (fun w _ ↦ hs w)
              (List.mem_toFinset.mpr p.1.start_mem_support)
          have hhalf : κ / 10200 < ε := by dsimp only [ε]; linarith
          linarith
        subst hxy
        dsimp only [P, clusterV]; simp only [hx, ↓reduceDIte]; exact Finset.mem_singleton_self _
      rw [hall_good, Finset.card_univ, Fintype.card_fin]
      omega

/-- Universal positive constant `1 / 400000` for the $L^1$ non-expansive embedding of
vertex-weighted region intersection graphs over $K_{3,3}$-minor-free host graphs. -/
noncomputable def kprEmbedConst : ℝ := 1 / 400000

/-- Value of `kprEmbedConst`. -/
theorem kprEmbedConst_eq : kprEmbedConst = 1 / 400000 := by
  unfold kprEmbedConst; rfl

/-- Positivity of `kprEmbedConst`. -/
theorem kprEmbedConst_pos : 0 < kprEmbedConst := by
  unfold kprEmbedConst; positivity

/-- **Biswal–Lee–Rao $p = 1$ non-expansive map theorem for weighted region intersection graphs**:
for every finite connected region intersection graph `G` over a $K_{3,3}$-minor-free host graph
`G₀` and every nonnegative vertex weight `s : V → ℝ`, there exists a `G.vertexWeightDist s`-
non-expansive map `f : V → ℝ` such that
`kprEmbedConst * ∑ u, ∑ v, d u v ≤ ∑ u, ∑ v, |f u - f v|`. -/
theorem exists_nonExpansive_sum_abs_ge_of_regionIntersectionGraph
    {G : SimpleGraph V} {G₀ : SimpleGraph V₀} {R : V → Finset V₀}
    (hR : IsRegionIntersectionGraph G G₀ R) (hConn : G.Connected)
    (hNoK33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G₀)
    {s : V → ℝ} (hs : ∀ u, 0 ≤ s u) :
    ∃ f : V → ℝ, (∀ u v, |f u - f v| ≤ G.vertexWeightDist s u v) ∧
      kprEmbedConst * (∑ u : V, ∑ v : V, G.vertexWeightDist s u v) ≤
        ∑ u : V, ∑ v : V, |f u - f v| := by
  let d : V → V → ℝ := G.vertexWeightDist s
  have hd_nn : ∀ u v, 0 ≤ d u v := G.vertexWeightDist_nonneg hs
  have hd_symm : ∀ u v, d u v = d v u := G.vertexWeightDist_symm s
  have hd_tri : ∀ u v w, d u w ≤ d u v + d v w := fun u v w ↦
    G.vertexWeightDist_triangle hs (hConn.preconnected u v) (hConn.preconnected v w)
  have hd_self : ∀ u, d u u = 0 := G.vertexWeightDist_self s
  let Dsum : ℝ := ∑ u : V, ∑ v : V, d u v
  have hDsum_nn : 0 ≤ Dsum := Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hd_nn u v
  rcases eq_or_lt_of_le hDsum_nn with hDzero | hDpos
  · refine ⟨fun _ ↦ 0, fun u v ↦ by simpa using hd_nn u v, ?_⟩
    rw [show ∑ u : V, ∑ v : V, d u v = Dsum from rfl, ← hDzero, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcard_pos : (0 : ℝ) < Fintype.card V := by
    have : Nonempty V := hConn.nonempty
    exact Nat.cast_pos.mpr Fintype.card_pos
  let n : ℝ := Fintype.card V
  have hn_ne : n ≠ 0 := hcard_pos.ne'
  let κ : ℝ := Dsum / (4 * n ^ 2)
  have hκ : 0 < κ := by positivity
  let mBall : V → Finset V :=
    fun x ↦ @Finset.filter V (fun y ↦ d x y ≤ κ) (Classical.decPred _) Finset.univ
  -- Case 1 (clustered): some `κ`-ball has at least `n / 10` vertices → `f v := d x₀ v` works!
  by_cases hclust : ∃ x₀ : V, n / 10 ≤ (#(mBall x₀) : ℝ)
  · obtain ⟨x₀, hx₀⟩ := hclust
    let f : V → ℝ := fun v ↦ d x₀ v
    refine ⟨f, fun u v ↦ ?_, ?_⟩
    · rw [abs_le]
      have h1 := hd_tri x₀ v u; have h2 := hd_tri x₀ u v
      rw [hd_symm v u] at h1
      exact ⟨by linarith, by linarith⟩
    · -- For any `u ∈ mBall x₀` and any `v`, `d u v ≤ d x₀ v + κ = f v + κ` and `f u ≤ κ`,
      -- so `d u v - 2 * κ ≤ |f u - f v|`. Even simpler: average over `u ∈ mBall x₀` and `v : V`!
      have htri_sum : Dsum ≤ 2 * n * ∑ v : V, f v := by
        have h1 : ∀ u v : V, d u v ≤ f u + f v := fun u v ↦ by
          have := hd_tri u x₀ v; rw [hd_symm u x₀] at this; exact this
        calc Dsum = ∑ u : V, ∑ v : V, d u v := rfl
          _ ≤ ∑ u : V, ∑ v : V, (f u + f v) :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ h1 u v
          _ = 2 * n * ∑ v : V, f v := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Finset.mul_sum]
              dsimp only [n]
              ring
      have hdiff_sum : ∀ u ∈ mBall x₀, ∑ v : V, (f v - κ) ≤ ∑ v : V, |f u - f v| := fun u hu ↦ by
        have hfu : f u ≤ κ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu).2
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have := neg_le_abs (f u - f v); linarith
      have hlb : (#(mBall x₀) : ℝ) * ((∑ v : V, f v) - n * κ) ≤
          ∑ u : V, ∑ v : V, |f u - f v| := by
        calc (#(mBall x₀) : ℝ) * ((∑ v : V, f v) - n * κ)
            = ∑ _u ∈ mBall x₀, ∑ v : V, (f v - κ) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              dsimp only [n]
              ring
          _ ≤ ∑ u ∈ mBall x₀, ∑ v : V, |f u - f v| := Finset.sum_le_sum hdiff_sum
          _ ≤ ∑ u : V, ∑ v : V, |f u - f v| := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hpos_inner : Dsum / (4 * n) ≤ (∑ v : V, f v) - n * κ := by
        have hnκ : n * κ = Dsum / (4 * n) := by
          dsimp only [κ]; field_simp [hn_ne]
        have hsum_ge : Dsum / (2 * n) ≤ ∑ v : V, f v := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)]; linarith
        have hhalf : Dsum / (2 * n) - Dsum / (4 * n) = Dsum / (4 * n) := by
          field_simp [hn_ne]; ring
        linarith
      have hprod : Dsum / 40 ≤ (#(mBall x₀) : ℝ) * ((∑ v : V, f v) - n * κ) := by
        have h1 : (n / 10) * (Dsum / (4 * n)) = Dsum / 40 := by
          field_simp [hn_ne]; ring
        rw [← h1]
        exact mul_le_mul hx₀ hpos_inner (by positivity) (by positivity)
      have hconst : kprEmbedConst * Dsum ≤ Dsum / 40 := by
        unfold kprEmbedConst; linarith
      exact hconst.trans (hprod.trans hlb)
  -- Case 2 (unclustered): every `κ`-ball has `< n / 10` vertices → apply padded partition!
  · push Not at hclust
    obtain ⟨M, P, hM_pos, hP_self, hP_eq, hP_diam, hP_pad⟩ :=
      exists_padded_partition_vertexWeightDist hR hConn hNoK33 hs hκ
    let r : ℝ := κ / 10200
    have hr_pos : 0 < r := by positivity
    -- Pick a canonical representative for each cluster `C : Finset V` (using `Classical.choose`).
    let repC : Fin M → V → V := fun i u ↦ (⟨u, hP_self i u⟩ : (P i u).Nonempty).choose
    have hrepC_eq : ∀ i u v, v ∈ P i u → repC i v = repC i u := fun i u v hv ↦ by
      dsimp only [repC]
      have heq := hP_eq i u v hv
      simp only [heq]
    have hrepC_ne : ∀ i u v, v ∉ P i u → repC i v ≠ repC i u := fun i u v hv heq ↦ by
      have hmem : repC i v ∈ P i v := (⟨v, hP_self i v⟩ : (P i v).Nonempty).choose_spec
      have hmem' : repC i u ∈ P i u := (⟨u, hP_self i u⟩ : (P i u).Nonempty).choose_spec
      rw [heq] at hmem
      have heqP : P i (repC i u) = P i v := hP_eq i v (repC i u) hmem
      have heqP' : P i (repC i u) = P i u := hP_eq i u (repC i u) hmem'
      exact hv (heqP' ▸ heqP ▸ hP_self i v)
    -- For each `(i, σ) : Fin M × (V → Bool)`, define `g i σ u := min_{z : σ (repC i z) = false} d u
    -- z`
    -- (or `0` if no vertex has `σ (repC i z) = false`).
    let zeroSet : Fin M → (V → Bool) → Finset V := fun i σ ↦
      Finset.univ.filter fun z ↦ σ (repC i z) = false
    let g : Fin M → (V → Bool) → V → ℝ := fun i σ u ↦
      if h : (zeroSet i σ).Nonempty then (zeroSet i σ).inf' h (fun z ↦ d u z) else 0
    have hg_nonexp : ∀ i σ u v, |g i σ u - g i σ v| ≤ d u v := by
      intro i σ u v
      dsimp only [g]
      split_ifs with hne
      · have hle : ∀ a b : V, (zeroSet i σ).inf' hne (fun z ↦ d a z) -
            (zeroSet i σ).inf' hne (fun z ↦ d b z) ≤ d a b := fun a b ↦ by
          obtain ⟨z₀, hz₀, hz₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun z ↦ d b z)
          have h1 : (zeroSet i σ).inf' hne (fun z ↦ d a z) ≤ d a z₀ := Finset.inf'_le _ hz₀
          linarith [hd_tri a b z₀, h1, hz₀_eq]
        rw [abs_le]
        exact ⟨by have := hle v u; rw [hd_symm v u] at this; linarith, hle u v⟩
      · simpa using hd_nn u v
    -- Compute lower bound on the sum over all `(i, σ)`!
    let Nσ : ℕ := Fintype.card (V → Bool)
    have hNσ_pos : (0 : ℝ) < Nσ := Nat.cast_pos.mpr Fintype.card_pos
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    -- For any two distinct vertices `a ≠ b : V`, exactly `Nσ / 4` colorings `σ : V → Bool` have
    -- `σ a = true ∧ σ b = false`!
    have hpair_bool : ∀ a b : V, a ≠ b →
        4 * #(Finset.univ.filter fun σ : V → Bool ↦ σ a = true ∧ σ b = false) = Nσ := by
      intro a b hab
      let T : Finset (V → Bool) := Finset.univ.filter fun σ ↦ σ a = true ∧ σ b = false
      let f00 : (V → Bool) → (V → Bool) :=
        fun σ ↦ Function.update (Function.update σ a false) b false
      let f01 : (V → Bool) → (V → Bool) :=
        fun σ ↦ Function.update (Function.update σ a false) b true
      let f11 : (V → Bool) → (V → Bool) := fun σ ↦ Function.update (Function.update σ a true) b true
      let S00 := Finset.univ.filter fun σ : V → Bool ↦ σ a = false ∧ σ b = false
      let S01 := Finset.univ.filter fun σ : V → Bool ↦ σ a = false ∧ σ b = true
      let S11 := Finset.univ.filter fun σ : V → Bool ↦ σ a = true ∧ σ b = true
      have hbij : ∀ (ba bb : Bool),
          #(Finset.univ.filter fun σ : V → Bool ↦ σ a = ba ∧ σ b = bb) = #T := by
        intro ba bb
        refine Finset.card_bij (fun σ _ ↦ Function.update (Function.update σ a true) b false)
          (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hab], by simp⟩)
          (fun σ₁ h₁ σ₂ h₂ heq ↦ ?_) (fun τ hτ ↦ ?_)
        · ext x
          have h1 := (Finset.mem_filter.mp h₁).2
          have h2 := (Finset.mem_filter.mp h₂).2
          by_cases hxb : x = b
          · subst hxb; exact h1.2.trans h2.2.symm
          · by_cases hxa : x = a
            · subst hxa; exact h1.1.trans h2.1.symm
            · have hx := congrFun heq x
              simpa [Function.update, hxb, hxa] using hx
        · refine ⟨Function.update (Function.update τ a ba) b bb,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hab], by simp⟩, ?_⟩
          have hτ' := (Finset.mem_filter.mp hτ).2
          ext x
          by_cases hxb : x = b
          · subst hxb; simp [hτ'.2]
          · by_cases hxa : x = a
            · subst hxa; simp [hxb, hτ'.1]
            · simp [Function.update, hxb, hxa]
      have hpart : Finset.univ = T ∪ S00 ∪ S01 ∪ S11 := by
        ext σ
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, T, S00, S01, S11,
          true_iff]
        cases σ a <;> cases σ b <;> simp
      have hd1 : Disjoint T S00 := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'.1] at h2'; exact Bool.noConfusion h2'.1
      have hd2 : Disjoint (T ∪ S00) S01 := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
        have h2' := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h1 | h1
        · have h1' := (Finset.mem_filter.mp h1).2
          rw [h1'.2] at h2'; exact Bool.noConfusion h2'.2
        · have h1' := (Finset.mem_filter.mp h1).2
          rw [h1'.2] at h2'; exact Bool.noConfusion h2'.2
      have hd3 : Disjoint (T ∪ S00 ∪ S01) S11 := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
        have h2' := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h1 | h1
          · have h1' := (Finset.mem_filter.mp h1).2
            rw [h1'.2] at h2'; exact Bool.noConfusion h2'.2
          · have h1' := (Finset.mem_filter.mp h1).2
            rw [h1'.1] at h2'; exact Bool.noConfusion h2'.1
        · have h1' := (Finset.mem_filter.mp h1).2
          rw [h1'.1] at h2'; exact Bool.noConfusion h2'.1
      have hcard : Nσ = #T + #S00 + #S01 + #S11 := by
        rw [show Nσ = #(Finset.univ : Finset (V → Bool)) from rfl, hpart,
          Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1]
      dsimp only [S00, S01, S11] at hcard
      rw [hbij false false, hbij false true, hbij true true] at hcard
      change 4 * #T = Nσ
      omega
    -- For each `i : Fin M`, `u : V` padded in `P i`, and `v ∉ P i u`:
    -- whenever `σ (repC i u) = true ∧ σ (repC i v) = false`, we have `|g i σ u - g i σ v| ≥ r`!
    have hpair_ge : ∀ (i : Fin M) (u v : V),
        (∀ y : V, d u y ≤ r → y ∈ P i u) → v ∉ P i u →
        (Nσ : ℝ) * r / 4 ≤ ∑ σ : V → Bool, |g i σ u - g i σ v| := by
      intro i u v hpad hv_not
      let Good : Finset (V → Bool) :=
        Finset.univ.filter fun σ ↦ σ (repC i u) = true ∧ σ (repC i v) = false
      have hcard_good : 4 * (#Good : ℝ) = (Nσ : ℝ) := by
        exact_mod_cast hpair_bool (repC i u) (repC i v) (hrepC_ne i u v hv_not).symm
      have hterm : ∀ σ ∈ Good, r ≤ |g i σ u - g i σ v| := fun σ hσ ↦ by
        obtain ⟨hσu, hσv⟩ := (Finset.mem_filter.mp hσ).2
        have hv_zero : v ∈ zeroSet i σ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hσv⟩
        have hne : (zeroSet i σ).Nonempty := ⟨v, hv_zero⟩
        have hgv : g i σ v = 0 := by
          dsimp only [g]; simp only [hne, ↓reduceDIte]
          apply le_antisymm
          · exact (Finset.inf'_le (fun z ↦ d v z) hv_zero).trans_eq (hd_self v)
          · exact Finset.le_inf' hne _ fun z _ ↦ hd_nn v z
        have hgu : r ≤ g i σ u := by
          dsimp only [g]; simp only [hne, ↓reduceDIte]
          refine Finset.le_inf' hne _ fun z hz ↦ ?_
          have hσz : σ (repC i z) = false := (Finset.mem_filter.mp hz).2
          have hz_not : z ∉ P i u := fun hzP ↦ by
            rw [hrepC_eq i u z hzP, hσu] at hσz; exact Bool.noConfusion hσz
          by_contra hlt; push Not at hlt
          exact hz_not (hpad z hlt.le)
        rw [hgv, sub_zero, abs_of_nonneg (hr_pos.le.trans hgu)]
        exact hgu
      calc (Nσ : ℝ) * r / 4 = (#Good : ℝ) * r := by rw [← hcard_good]; ring
        _ = ∑ _σ ∈ Good, r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ σ ∈ Good, |g i σ u - g i σ v| := Finset.sum_le_sum hterm
        _ ≤ ∑ σ : V → Bool, |g i σ u - g i σ v| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    -- Sum over all `i, σ, u, v`:
    have htotal : (M : ℝ) * (Nσ : ℝ) * (kprEmbedConst * Dsum) ≤
        ∑ i : Fin M, ∑ σ : V → Bool, ∑ u : V, ∑ v : V, |g i σ u - g i σ v| := by
      have hswap :
          ∑ i : Fin M, ∑ σ : V → Bool, ∑ u : V, ∑ v : V, |g i σ u - g i σ v| =
          ∑ u : V, ∑ i : Fin M, ∑ v : V, ∑ σ : V → Bool, |g i σ u - g i σ v| := by
        calc _ = ∑ i : Fin M, ∑ u : V, ∑ σ : V → Bool, ∑ v : V, |g i σ u - g i σ v| :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ u : V, ∑ i : Fin M, ∑ σ : V → Bool, ∑ v : V, |g i σ u - g i σ v| := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap]
      have hper_u : ∀ u : V,
          (M : ℝ) * (Nσ : ℝ) * (9 / 80 * n * r) ≤
            ∑ i : Fin M, ∑ v : V, ∑ σ : V → Bool, |g i σ u - g i σ v| := fun u ↦ by
        let GoodI := @Finset.filter (Fin M)
          (fun i ↦ ∀ y : V, d u y ≤ r → y ∈ P i u) (Classical.decPred _) Finset.univ
        have hGoodI : (M : ℝ) / 2 ≤ (#GoodI : ℝ) := by
          have hpad_u := hP_pad u
          have : (M : ℝ) ≤ 2 * (#GoodI : ℝ) := by
            dsimp only [GoodI, r]
            exact_mod_cast hpad_u
          linarith
        have hper_i : ∀ i ∈ GoodI,
            (9 / 10 * n) * ((Nσ : ℝ) * r / 4) ≤
              ∑ v : V, ∑ σ : V → Bool, |g i σ u - g i σ v| := fun i hi ↦ by
          have hpad := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi).2
          have hP_sub_ball : P i u ⊆ mBall u := fun y hy ↦ by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hP_diam i u u y (hP_self i u) hy⟩
          have hP_small : (#(P i u) : ℝ) < n / 10 :=
            lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hP_sub_ball)) (hclust u)
          let Out := Finset.univ \ P i u
          have hOut_card : 9 / 10 * n ≤ (#Out : ℝ) := by
            have h1 : #Out + #(P i u) = Fintype.card V := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
              have hle := Finset.card_le_univ (P i u)
              omega
            have h2 : (#Out : ℝ) + (#(P i u) : ℝ) = n := by dsimp only [n]; exact_mod_cast h1
            linarith
          calc (9 / 10 * n) * ((Nσ : ℝ) * r / 4)
              ≤ (#Out : ℝ) * ((Nσ : ℝ) * r / 4) :=
                mul_le_mul_of_nonneg_right hOut_card (by positivity)
            _ = ∑ _v ∈ Out, ((Nσ : ℝ) * r / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ v ∈ Out, ∑ σ : V → Bool, |g i σ u - g i σ v| :=
                Finset.sum_le_sum fun v hv ↦ hpair_ge i u v hpad (Finset.mem_sdiff.mp hv).2
            _ ≤ ∑ v : V, ∑ σ : V → Bool, |g i σ u - g i σ v| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        calc (M : ℝ) * (Nσ : ℝ) * (9 / 80 * n * r)
            = ((M : ℝ) / 2) * ((9 / 10 * n) * ((Nσ : ℝ) * r / 4)) := by ring
          _ ≤ (#GoodI : ℝ) * ((9 / 10 * n) * ((Nσ : ℝ) * r / 4)) :=
              mul_le_mul_of_nonneg_right hGoodI (by positivity)
          _ = ∑ _i ∈ GoodI, ((9 / 10 * n) * ((Nσ : ℝ) * r / 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ GoodI, ∑ v : V, ∑ σ : V → Bool, |g i σ u - g i σ v| :=
              Finset.sum_le_sum hper_i
          _ ≤ ∑ i : Fin M, ∑ v : V, ∑ σ : V → Bool, |g i σ u - g i σ v| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsum_all := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hper_u u
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_all
      have hconst_le : (M : ℝ) * (Nσ : ℝ) * (kprEmbedConst * Dsum) ≤
          n * ((M : ℝ) * (Nσ : ℝ) * (9 / 80 * n * r)) := by
        have hnr : n * (9 / 80 * n * r) = 9 / 3264000 * Dsum := by
          dsimp only [r, κ]; field_simp [hn_ne]; ring
        have h9 : kprEmbedConst * Dsum ≤ 9 / 3264000 * Dsum := by
          unfold kprEmbedConst; linarith
        have hMN : 0 ≤ (M : ℝ) * (Nσ : ℝ) := by positivity
        calc (M : ℝ) * (Nσ : ℝ) * (kprEmbedConst * Dsum)
            ≤ (M : ℝ) * (Nσ : ℝ) * (9 / 3264000 * Dsum) :=
              mul_le_mul_of_nonneg_left h9 hMN
          _ = n * ((M : ℝ) * (Nσ : ℝ) * (9 / 80 * n * r)) := by rw [← hnr]; ring
      exact hconst_le.trans hsum_all
    -- By averaging, some `(i₀, σ₀)` attains the bound!
    by_contra hall; push Not at hall
    have hlt_inner : ∀ i : Fin M,
        ∑ σ : V → Bool, ∑ u : V, ∑ v : V, |g i σ u - g i σ v| <
          ∑ _σ : V → Bool, (kprEmbedConst * Dsum) := fun i ↦
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ ↦ hall (g i σ) (hg_nonexp i σ)
    have hne_M : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt_all :
        ∑ i : Fin M, ∑ σ : V → Bool, ∑ u : V, ∑ v : V, |g i σ u - g i σ v| <
          ∑ _i : Fin M, ∑ _σ : V → Bool, (kprEmbedConst * Dsum) :=
      Finset.sum_lt_sum_of_nonempty hne_M fun i _ ↦ hlt_inner i
    have hrhs : ∑ _i : Fin M, ∑ _σ : V → Bool, (kprEmbedConst * Dsum) =
        (M : ℝ) * (Nσ : ℝ) * (kprEmbedConst * Dsum) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
      dsimp only [Nσ]
      ring
    linarith

/-- Specialization of `exists_nonExpansive_sum_abs_ge_of_regionIntersectionGraph` to
topologically planar host graphs `G₀`. -/
theorem exists_nonExpansive_sum_abs_ge_of_planar_regionIntersectionGraph
    {G : SimpleGraph V} {G₀ : SimpleGraph V₀} {R : V → Finset V₀}
    (hR : IsRegionIntersectionGraph G G₀ R) (hConn : G.Connected)
    (hPlan : G₀.IsTopologicallyPlanar) {s : V → ℝ} (hs : ∀ u, 0 ≤ s u) :
    ∃ f : V → ℝ, (∀ u v, |f u - f v| ≤ G.vertexWeightDist s u v) ∧
      kprEmbedConst * (∑ u : V, ∑ v : V, G.vertexWeightDist s u v) ≤
        ∑ u : V, ∑ v : V, |f u - f v| :=
  exists_nonExpansive_sum_abs_ge_of_regionIntersectionGraph hR hConn
    hPlan.not_isMinor_completeBipartiteGraph_fin3 hs

end WeightedRegionPadded

end Papers.arxiv_2403_04905

end
