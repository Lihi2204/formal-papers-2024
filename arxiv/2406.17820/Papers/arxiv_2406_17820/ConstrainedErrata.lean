module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedCase12
public import Papers.arxiv_2406_17820.ConstrainedGadgets
public import Papers.arxiv_2406_17820.ConstrainedMaxReduce

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Counterexample Witnesses (Lemma 4.5, Claim 4.10, Case 3.1 `K₂` Rotation)

Constructs explicit, compiling counterexamples under all standing assumptions for three proof steps
in Section 4 of Xu and Zhou (`arXiv:2406.17820`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Lemma 4.5 (`\label{cal2}`, `main.tex:599`)**: for `G = windmillPlusStarGraph 2 1` (`t = 2,
   r = 1, n = 7`), `(ρ + 2) / (ρ ^ 2 - 2) < 1 / (ρ - 2)` and `x_v < x_1` (the reverse of
   `1 / (ρ - 2) < (ρ + t) / (ρ ^ 2 - t)` and `x_1 < x_v`).
2. **Claim 4.10 (`\label{xempty}`, `main.tex:854`)**: for the 12-vertex connected `DCC₁`-free
   graph `coalesce (windmillGraph 2) graphH2c (Sum.inl ()) 0` (no cut vertex outside `u`, `u`
   maximizing the Perron vector, `X₀* = {x₀}`, `X₀' = ∅`, `Y₀ = ∅`, `Y₁ = {w₁, w₂}`), adding
   `x₀ w` yields `HasDCC1` for every `w ∈ Y₁`.
3. **Case 3.1 `K₂` rotation (`\label{double2}`, `main.tex:951–955`)**: for the 11-vertex
   connected `DCC₁`-free graph `coalesce (windmillGraph 2) (graphK11 5) (Sum.inl ()) ⟨2, 0⟩`
   (no cut vertex outside `u`, `u` maximizing the Perron vector, `X₀ = ∅`, `X₁ = {v₁, v₂}`,
   `x_{v₂} ≤ x_{v₁}`, `Y_H = U₀ = {z₁, z₂}`), the unamended graph `G'` preserving `v₂ z` on
   `U₀ = N_Y(v₁) ∩ N_Y(v₂)` contains a `DCC₁`.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-! ### 1. Erratum 5: Lemma 4.5 (`\label{cal2}`, `main.tex:599`) at `t = 2, r = 1` -/

section Lemma45Counterexample

private lemma adj_windmillPlusStarGraph_two_one :
    ∀ x y : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)),
      (windmillPlusStarGraph 2 1).Adj x y ↔
        match x, y with
        | .inl (), .inl () => False
        | .inl (), .inr _ => True
        | .inr _, .inl () => True
        | .inr (.inl (.inl _)), .inr (.inl (.inr _)) => True
        | .inr (.inl (.inr _)), .inr (.inl (.inl _)) => True
        | .inr (.inr (k₁, c₁)), .inr (.inr (k₂, c₂)) => k₁ = k₂ ∧ c₁ ≠ c₂
        | _, _ => False := by
  rintro (⟨⟩ | ((a | i) | ⟨k₁, c₁⟩)) (⟨⟩ | ((b | j) | ⟨k₂, c₂⟩)) <;>
    simp [windmillPlusStarGraph_def, SimpleGraph.join_adj_inr, disjointCopies_adj]

private lemma sum_wps21 (f : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) → ℝ) :
    (∑ z, f z) = f (.inl ()) + f (.inr (.inl (.inl 0))) + f (.inr (.inl (.inr 0))) +
      f (.inr (.inl (.inr 1))) + f (.inr (.inr (0, 0))) + f (.inr (.inr (0, 1))) +
      f (.inr (.inr (0, 2))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique,
    Fin.sum_univ_one, Fin.sum_univ_two, Fintype.sum_prod_type, Fin.sum_univ_one,
    Fin.sum_univ_three]
  simp only [PUnit.default_eq_unit]
  ring

private lemma sum_adj_wps21 (x : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) → ℝ)
    (z : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3))) :
    (∑ a, if (windmillPlusStarGraph 2 1).Adj z a then x a else 0) =
      match z with
      | .inl () =>
          x (.inr (.inl (.inl 0))) + x (.inr (.inl (.inr 0))) + x (.inr (.inl (.inr 1))) +
            x (.inr (.inr (0, 0))) + x (.inr (.inr (0, 1))) + x (.inr (.inr (0, 2)))
      | .inr (.inl (.inl _)) =>
          x (.inl ()) + x (.inr (.inl (.inr 0))) + x (.inr (.inl (.inr 1)))
      | .inr (.inl (.inr _)) => x (.inl ()) + x (.inr (.inl (.inl 0)))
      | .inr (.inr (0, 0)) => x (.inl ()) + x (.inr (.inr (0, 1))) + x (.inr (.inr (0, 2)))
      | .inr (.inr (0, 1)) => x (.inl ()) + x (.inr (.inr (0, 0))) + x (.inr (.inr (0, 2)))
      | .inr (.inr (0, 2)) => x (.inl ()) + x (.inr (.inr (0, 0))) + x (.inr (.inr (0, 1))) := by
  rw [sum_wps21]
  rcases z with ⟨⟩ | ((a | i) | ⟨k, c⟩)
  · simp [adj_windmillPlusStarGraph_two_one]
  · fin_cases a; simp [adj_windmillPlusStarGraph_two_one]
  · fin_cases i <;> simp [adj_windmillPlusStarGraph_two_one]
  · fin_cases k; fin_cases c <;> simp [adj_windmillPlusStarGraph_two_one]

/-- **Erratum witness (Lemma 4.5, `main.tex:599`)**: at `t = 2, r = 1` (`n = 7`), the graph
`G = K₁ ∨ (K_{1,2} ∪ K₃)` (`windmillPlusStarGraph 2 1`) satisfies `3 < ρ`,
`(ρ + 2) / (ρ ^ 2 - 2) < 1 / (ρ - 2)`, and for its Perron vector `x`, `x v < x w₁` (`x_v < x₁`),
the reverse of `1 / (ρ - 2) < (ρ + t) / (ρ ^ 2 - t)` and `x₁ < x_v`. -/
theorem exists_counterexample_lemma_4_5_eigenvector_step :
    let G := windmillPlusStarGraph 2 1
    let u : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) := .inl ()
    let v : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) := .inr (.inl (.inl 0))
    let w₁ : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) := .inr (.inr (0, 0))
    Fintype.card (Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3))) = 7 ∧
      G.Connected ∧ ¬ HasDCC1 G ∧ 3 < G.adjSpectralRadius ∧
      (G.adjSpectralRadius + 2) / (G.adjSpectralRadius ^ 2 - 2) <
        1 / (G.adjSpectralRadius - 2) ∧
      ∃ x : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) → ℝ,
        (∀ z, 0 < x z) ∧ G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
          x w₁ = (1 / (G.adjSpectralRadius - 2)) * x u ∧
          x v = ((G.adjSpectralRadius + 2) / (G.adjSpectralRadius ^ 2 - 2)) * x u ∧
          x v < x w₁ := by
  classical
  dsimp only
  set G := windmillPlusStarGraph 2 1
  let u : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) := .inl ()
  let v : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) := .inr (.inl (.inl 0))
  let y₀ : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) := .inr (.inl (.inr 0))
  let y₁ : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) := .inr (.inl (.inr 1))
  let w₁ : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) := .inr (.inr (0, 0))
  let w₂ : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) := .inr (.inr (0, 1))
  let w₃ : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)) := .inr (.inr (0, 2))
  have hcard : Fintype.card (Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3))) = 7 :=
    card_windmillPlusStarGraph_vertex 2 1
  have hconn : G.Connected := connected_windmillPlusStarGraph 2 1
  have hDCC1 : ¬ HasDCC1 G := not_hasDCC1_windmillPlusStarGraph 2 1
  have hρ3 : 3 < G.adjSpectralRadius := by
    let S : Finset (Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3))) := {u, w₁, w₂, w₃}
    have hS_card : S.card = 4 := by decide
    have hcl : G.IsClique (S : Set _) := by
      intro a ha b hb hab
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hab | exact (adj_windmillPlusStarGraph_two_one _ _).mpr (by decide)
    have h := hconn.card_sub_one_lt_adjSpectralRadius_of_isClique
      ⟨u, Finset.mem_insert_self u _⟩ (by rw [hS_card, hcard]; omega) hcl
    rw [hS_card] at h; norm_num at h; exact h
  have hineq : (G.adjSpectralRadius + 2) / (G.adjSpectralRadius ^ 2 - 2) <
      1 / (G.adjSpectralRadius - 2) := by
    have h1 : 0 < G.adjSpectralRadius - 2 := by linarith
    have h2 : 0 < G.adjSpectralRadius ^ 2 - 2 := by nlinarith
    rw [div_lt_div_iff₀ h2 h1]; nlinarith
  obtain ⟨x, hx_pos, _, hx_eig, hx_sum⟩ := exists_perron_vector hconn
  have hsum_eval : ∀ z, G.adjSpectralRadius * x z =
      ∑ a : Unit ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 × Fin 3)), if G.Adj z a then x a else 0 :=
    fun z ↦ by rw [hx_sum z, ← Finset.sum_filter]; congr 1; ext a; simp [mem_neighborFinset]
  have hw1 : G.adjSpectralRadius * x w₁ = x u + x w₂ + x w₃ :=
    (hsum_eval w₁).trans (sum_adj_wps21 x w₁)
  have hw2 : G.adjSpectralRadius * x w₂ = x u + x w₁ + x w₃ :=
    (hsum_eval w₂).trans (sum_adj_wps21 x w₂)
  have hw3 : G.adjSpectralRadius * x w₃ = x u + x w₁ + x w₂ :=
    (hsum_eval w₃).trans (sum_adj_wps21 x w₃)
  have h12 : x w₁ = x w₂ := by
    have hsub : (G.adjSpectralRadius + 1) * (x w₁ - x w₂) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (by linarith))
  have h13 : x w₁ = x w₃ := by
    have hsub : (G.adjSpectralRadius + 1) * (x w₁ - x w₃) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (by linarith))
  have hxw1 : x w₁ = (1 / (G.adjSpectralRadius - 2)) * x u := by
    have h2 : G.adjSpectralRadius - 2 ≠ 0 := by linarith
    rw [← h12, ← h13] at hw1
    field_simp [h2]; linarith
  have hy0 : G.adjSpectralRadius * x y₀ = x u + x v :=
    (hsum_eval y₀).trans (sum_adj_wps21 x y₀)
  have hy1 : G.adjSpectralRadius * x y₁ = x u + x v :=
    (hsum_eval y₁).trans (sum_adj_wps21 x y₁)
  have hv : G.adjSpectralRadius * x v = x u + x y₀ + x y₁ :=
    (hsum_eval v).trans (sum_adj_wps21 x v)
  have hxv : x v = ((G.adjSpectralRadius + 2) / (G.adjSpectralRadius ^ 2 - 2)) * x u := by
    have h2 : G.adjSpectralRadius ^ 2 - 2 ≠ 0 := by nlinarith
    have heq : (G.adjSpectralRadius ^ 2 - 2) * x v = (G.adjSpectralRadius + 2) * x u := by
      nlinarith
    field_simp [h2]; linarith
  have hlt_x : x v < x w₁ := by
    rw [hxv, hxw1]
    exact mul_lt_mul_of_pos_right hineq (hx_pos u)
  exact ⟨hcard, hconn, hDCC1, hρ3, hineq, x, hx_pos, hx_eig, hxw1, hxv, hlt_x⟩

end Lemma45Counterexample

/-! ### 2. Index Equivalence & Erratum 7 (Claim 4.10, `main.tex:854`, 12-Vertex Graph) -/

section Claim410Counterexample

private lemma not_hasDCC1_graphH2c : ¬ HasDCC1 graphH2c := by
  intro h
  obtain ⟨_, c, hc⟩ := hasDCC1_iff.mp h
  obtain ⟨v, hv⟩ := isDCC1_iff.mp hc
  have hcyc := (isDCC1At_iff.mp hv).1
  obtain ⟨s, hs4, hs⟩ := (isDCC1At_iff_exists_finset_four_neighbors hcyc hv.mem_support).mp hv
  have hv_deg : 4 ≤ graphH2c.degree v := by
    have hsub : s ⊆ graphH2c.neighborFinset v := fun w hw ↦
      (mem_neighborFinset _ _ _).mpr (hs w hw).2
    exact hs4.trans ((Finset.card_le_card hsub).trans (card_neighborFinset_eq_degree _ _).le)
  have hv23 : v = 2 ∨ v = 3 := by
    fin_cases v
    · exact absurd hv_deg (by decide)
    · exact absurd hv_deg (by decide)
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd hv_deg (by decide)
    · exact absurd hv_deg (by decide)
  have hs_eq : s = graphH2c.neighborFinset v := Finset.eq_of_subset_of_card_le
    (fun w hw ↦ (mem_neighborFinset _ _ _).mpr (hs w hw).2) <| by
      rcases hv23 with rfl | rfl
      · have hc2 : (graphH2c.neighborFinset 2).card = 4 := by decide
        omega
      · have hc3 : (graphH2c.neighborFinset 3).card = 4 := by decide
        omega
  have h4_sup : (4 : Fin 6) ∈ c.support :=
    (hs 4 (hs_eq ▸ by rcases hv23 with rfl | rfl <;> decide)).1
  have h5_sup : (5 : Fin 6) ∈ c.support :=
    (hs 5 (hs_eq ▸ by rcases hv23 with rfl | rfl <;> decide)).1
  have h1_not : (1 : Fin 6) ∉ c.support := fun h1 ↦ by
    obtain ⟨p₁, p₂, hp12, _, _, ha1, ha2, _⟩ := exists_two_cycle_neighbors hcyc h1
    have hp_sub : ({p₁, p₂} : Finset (Fin 6)) ⊆ graphH2c.neighborFinset 1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact (mem_neighborFinset _ _ _).mpr (by assumption)
    have h2le := (Finset.card_pair hp12).symm.trans_le
      ((Finset.card_le_card hp_sub).trans (card_neighborFinset_eq_degree _ 1).le)
    exact absurd h2le (by decide)
  let c' := c.rotate 4 h4_sup
  have hc' : c'.IsCycle := hcyc.rotate h4_sup
  have hlen5 : c'.length = 5 := by
    have h5 := hv.five_le_length
    rw [← c.length_rotate 4 h4_sup] at h5
    change 5 ≤ c'.length at h5
    have hsub : c'.support.tail.toFinset ⊆ Finset.univ.erase (1 : Fin 6) := fun z hz ↦
      Finset.mem_erase.mpr ⟨fun h1 ↦ h1_not (h1 ▸ (c.mem_support_rotate_iff 4 h4_sup).mp
        (List.mem_of_mem_tail (List.mem_toFinset.mp hz))), Finset.mem_univ _⟩
    have hcard : c'.support.tail.toFinset.card = c'.length := by
      rw [List.toFinset_card_of_nodup hc'.support_nodup,
        ← c'.support_tail_of_not_nil hc'.not_nil, Walk.length_support, Walk.length_tail]
      have := hc'.three_le_length; omega
    have he5 : (Finset.univ.erase (1 : Fin 6)).card = 5 := by decide
    have hle := Finset.card_le_card hsub
    omega
  have hadj4 : ∀ z : Fin 6, graphH2c.Adj 4 z → z = 2 ∨ z = 3 := by
    intro z hz; fin_cases z <;> simp_all
  have hadj5 : ∀ z : Fin 6, graphH2c.Adj 5 z → z = 2 ∨ z = 3 := by
    intro z hz; fin_cases z <;> simp_all
  have h1_4 : c'.getVert 1 = 2 ∨ c'.getVert 1 = 3 :=
    hadj4 _ (by simpa only [Walk.getVert_zero] using c'.adj_getVert_succ (i := 0) (by omega))
  have h4_4 : c'.getVert 4 = 2 ∨ c'.getVert 4 = 3 := hadj4 _ <| by
    have h := (c'.adj_getVert_succ (i := 4) (by omega)).symm
    rwa [show 4 + 1 = c'.length by omega, Walk.getVert_length] at h
  have h5_sup' : (5 : Fin 6) ∈ c'.support := (c.mem_support_rotate_iff 4 h4_sup).mpr h5_sup
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp h5_sup'
  have hi0 : i ≠ 0 := fun h0 ↦ by
    have h : (4 : Fin 6) = 5 := by rw [← Walk.getVert_zero c', ← h0, hi_eq]
    exact absurd h (by decide)
  have hi5 : i ≠ 5 := fun h5 ↦ by
    have h : (4 : Fin 6) = 5 := by
      calc (4 : Fin 6) = c'.getVert c'.length := (Walk.getVert_length c').symm
        _ = c'.getVert i := by rw [hlen5, h5]
        _ = 5 := hi_eq
    exact absurd h (by decide)
  have hi1 : i ≠ 1 := fun h1 ↦ by
    have h := h1 ▸ hi_eq; rcases h1_4 with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  have hi4 : i ≠ 4 := fun h4 ↦ by
    have h := h4 ▸ hi_eq; rcases h4_4 with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  have hi23 : i = 2 ∨ i = 3 := by omega
  have hi_prev : c'.getVert (i - 1) = 2 ∨ c'.getVert (i - 1) = 3 := hadj5 _ <| by
    have h := (c'.adj_getVert_succ (i := i - 1) (by omega)).symm
    rwa [show i - 1 + 1 = i by omega, hi_eq] at h
  have hi_next : c'.getVert (i + 1) = 2 ∨ c'.getVert (i + 1) = 3 := hadj5 _ <| by
    have h := c'.adj_getVert_succ (i := i) (by omega); rwa [hi_eq] at h
  have hneq14 : c'.getVert 1 ≠ c'.getVert 4 := fun h ↦ by
    have := hc'.getVert_injOn (x₁ := 1) (x₂ := 4) (by simp [hlen5]) (by simp [hlen5]) h; omega
  rcases hi23 with rfl | rfl
  · rcases hi_next with hn | hn
    · rcases h1_4 with h1 | h1 <;> rcases h4_4 with h4 | h4
      · exact hneq14 (h1.trans h4.symm)
      · have := hc'.getVert_injOn (x₁ := 3) (x₂ := 1) (by simp [hlen5]) (by simp [hlen5])
          (hn.trans h1.symm); omega
      · have := hc'.getVert_injOn (x₁ := 3) (x₂ := 4) (by simp [hlen5]) (by simp [hlen5])
          (hn.trans h4.symm); omega
      · exact hneq14 (h1.trans h4.symm)
    · rcases h1_4 with h1 | h1 <;> rcases h4_4 with h4 | h4
      · exact hneq14 (h1.trans h4.symm)
      · have := hc'.getVert_injOn (x₁ := 3) (x₂ := 4) (by simp [hlen5]) (by simp [hlen5])
          (hn.trans h4.symm); omega
      · have := hc'.getVert_injOn (x₁ := 3) (x₂ := 1) (by simp [hlen5]) (by simp [hlen5])
          (hn.trans h1.symm); omega
      · exact hneq14 (h1.trans h4.symm)
  · rcases hi_prev with hp | hp
    · rcases h1_4 with h1 | h1 <;> rcases h4_4 with h4 | h4
      · exact hneq14 (h1.trans h4.symm)
      · have := hc'.getVert_injOn (x₁ := 2) (x₂ := 1) (by simp [hlen5]) (by simp [hlen5])
          (hp.trans h1.symm); omega
      · have := hc'.getVert_injOn (x₁ := 2) (x₂ := 4) (by simp [hlen5]) (by simp [hlen5])
          (hp.trans h4.symm); omega
      · exact hneq14 (h1.trans h4.symm)
    · rcases h1_4 with h1 | h1 <;> rcases h4_4 with h4 | h4
      · exact hneq14 (h1.trans h4.symm)
      · have := hc'.getVert_injOn (x₁ := 2) (x₂ := 4) (by simp [hlen5]) (by simp [hlen5])
          (hp.trans h4.symm); omega
      · have := hc'.getVert_injOn (x₁ := 2) (x₂ := 1) (by simp [hlen5]) (by simp [hlen5])
          (hp.trans h1.symm); omega
      · exact hneq14 (h1.trans h4.symm)

private def equivFinSixNeZero : {y : Fin 6 // y ≠ 0} ≃ Fin 5 where
  toFun | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 4
        | ⟨0, h⟩ => False.elim (h rfl)
  invFun | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩
         | 3 => ⟨4, by decide⟩ | 4 => ⟨5, by decide⟩
  left_inv := by rintro ⟨y, hy⟩; fin_cases y <;> first | exact False.elim (hy rfl) | rfl
  right_inv := by intro j; fin_cases j <;> rfl

private lemma sum_fin_six_ne_zero {f : {y : Fin 6 // y ≠ 0} → ℝ} :
    (∑ y : {y : Fin 6 // y ≠ 0}, f y) =
      f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ +
        f ⟨5, by decide⟩ := by
  rw [Fintype.sum_equiv equivFinSixNeZero f (fun j ↦ f (equivFinSixNeZero.symm j))
    (fun _ ↦ by simp)]
  rw [Fin.sum_univ_five]; simp [equivFinSixNeZero]

private lemma sum_claim410_type
    (f : (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0} → ℝ) :
    (∑ z, f z) = f (.inl (.inl ())) +
      (f (.inl (.inr (0, 0))) + f (.inl (.inr (0, 1))) + f (.inl (.inr (0, 2))) +
       f (.inl (.inr (1, 0))) + f (.inl (.inr (1, 1))) + f (.inl (.inr (1, 2)))) +
      (f (.inr ⟨1, by decide⟩) + f (.inr ⟨2, by decide⟩) + f (.inr ⟨3, by decide⟩) +
       f (.inr ⟨4, by decide⟩) + f (.inr ⟨5, by decide⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three, sum_fin_six_ne_zero]
  simp only [PUnit.default_eq_unit]
  ring

private lemma rho_gt_13_div_4_of_block {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℝ} (hc_ne : c ≠ 0)
    (hray : (33 : ℝ) / 10 * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c)) :
    (13 : ℝ) / 4 < G.adjSpectralRadius := by
  have h := G.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne hray
  linarith

private lemma sum_adj_claim410_inr
    (x : (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0} → ℝ) (y : {y : Fin 6 // y ≠ 0}) :
    (∑ a, if (coalesce (windmillGraph 2) graphH2c (.inl ()) 0).Adj (.inr y) a then x a else 0) =
      (if graphH2c.Adj y.1 0 then x (.inl (.inl ())) else 0) +
      (if graphH2c.Adj y.1 1 then x (.inr ⟨1, by decide⟩) else 0) +
      (if graphH2c.Adj y.1 2 then x (.inr ⟨2, by decide⟩) else 0) +
      (if graphH2c.Adj y.1 3 then x (.inr ⟨3, by decide⟩) else 0) +
      (if graphH2c.Adj y.1 4 then x (.inr ⟨4, by decide⟩) else 0) +
      (if graphH2c.Adj y.1 5 then x (.inr ⟨5, by decide⟩) else 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [PUnit.default_eq_unit, coalesce_adj_inr_inl, coalesce_adj_inr_inr, true_and,
    reduceCtorEq, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero, sum_fin_six_ne_zero]
  ring

private lemma sum_adj_claim410_tri
    (x : (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0} → ℝ) (k : Fin 2) (j' : Fin 3) :
    (∑ a, if (coalesce (windmillGraph 2) graphH2c (.inl ()) 0).Adj (.inl (.inr (k, j'))) a
        then x a else 0) =
      x (.inl (.inl ())) + ∑ c' : Fin 3, if c' = j' then 0 else x (.inl (.inr (k, c'))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  have hu : (coalesce (windmillGraph 2) graphH2c (.inl ()) 0).Adj
      (.inl (.inr (k, j'))) (.inl (.inl ())) := by simp [windmillGraph_def]
  have hleft : ∀ k' : Fin 2, ∀ c' : Fin 3,
      (coalesce (windmillGraph 2) graphH2c (.inl ()) 0).Adj
        (.inl (.inr (k, j'))) (.inl (.inr (k', c'))) ↔ k = k' ∧ j' ≠ c' := by
    intro k' c'; simp [windmillGraph_def, disjointCopies_adj]
  have hright : ∀ y : {y : Fin 6 // y ≠ 0},
      ¬ (coalesce (windmillGraph 2) graphH2c (.inl ()) 0).Adj (.inl (.inr (k, j'))) (.inr y) :=
    fun _ h ↦ Sum.inr_ne_inl ((coalesce_adj_inl_inr _ _ _ _).mp h).1
  simp only [PUnit.default_eq_unit, hu, ↓reduceIte, hleft, hright, Finset.sum_const_zero, add_zero]
  congr 1
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun c' _ ↦ ?_
    by_cases hcj : c' = j'
    · subst hcj; simp
    · simp [hcj, Ne.symm hcj]
  · intro k' _ hk'; simp [hk'.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma claim410_perron_max
    {x : (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0} → ℝ}
    (hρ_gt : (13 : ℝ) / 4 < (coalesce (windmillGraph 2) graphH2c (.inl ()) 0).adjSpectralRadius)
    (hx_pos : ∀ z, 0 < x z)
    (hx_sum : ∀ z, (coalesce (windmillGraph 2) graphH2c (.inl ()) 0).adjSpectralRadius * x z =
      ∑ v ∈ (coalesce (windmillGraph 2) graphH2c (.inl ()) 0).neighborFinset z, x v) :
    ∀ z, x z ≤ x (.inl (.inl ())) := by
  classical
  set G := coalesce (windmillGraph 2) graphH2c (.inl ()) 0
  let u : (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0} := .inl (.inl ())
  let x₀ : (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0} := .inr ⟨1, by decide⟩
  let v₁ : (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0} := .inr ⟨2, by decide⟩
  let v₂ : (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0} := .inr ⟨3, by decide⟩
  let w₁ : (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0} := .inr ⟨4, by decide⟩
  let w₂ : (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0} := .inr ⟨5, by decide⟩
  have hsum_eval : ∀ z, G.adjSpectralRadius * x z = ∑ a, if G.Adj z a then x a else 0 :=
    fun z ↦ by
      have hnb : G.neighborFinset z = Finset.univ.filter (fun a ↦ G.Adj z a) := by
        ext a; simp [mem_neighborFinset]
      convert (hx_sum z).trans (by rw [hnb, Finset.sum_filter]) using 2
  have hx_x0 : G.adjSpectralRadius * x x₀ = x u := by
    have h := (hsum_eval x₀).trans (sum_adj_claim410_inr x ⟨1, by decide⟩)
    simp only [graphH2c_adj, Fin.isValue] at h
    norm_num at h; exact h
  have hx_v1 : G.adjSpectralRadius * x v₁ = x u + x v₂ + x w₁ + x w₂ := by
    have h := (hsum_eval v₁).trans (sum_adj_claim410_inr x ⟨2, by decide⟩)
    simp only [graphH2c_adj, Fin.isValue] at h
    norm_num at h; exact h
  have hx_v2 : G.adjSpectralRadius * x v₂ = x u + x v₁ + x w₁ + x w₂ := by
    have h := (hsum_eval v₂).trans (sum_adj_claim410_inr x ⟨3, by decide⟩)
    simp only [graphH2c_adj, Fin.isValue] at h
    norm_num at h; exact h
  have hx_w1 : G.adjSpectralRadius * x w₁ = x v₁ + x v₂ := by
    have h := (hsum_eval w₁).trans (sum_adj_claim410_inr x ⟨4, by decide⟩)
    simp only [graphH2c_adj, Fin.isValue] at h
    norm_num at h; exact h
  have hx_w2 : G.adjSpectralRadius * x w₂ = x v₁ + x v₂ := by
    have h := (hsum_eval w₂).trans (sum_adj_claim410_inr x ⟨5, by decide⟩)
    simp only [graphH2c_adj, Fin.isValue] at h
    norm_num at h; exact h
  have hv12 : x v₁ = x v₂ := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (G.adjSpectralRadius + 1) * (x v₁ - x v₂) = 0 by linarith)).resolve_left (by linarith))
  have hw12 : x w₁ = x w₂ := by nlinarith
  have hv1_lt : x v₁ < x u := by
    have heq : (G.adjSpectralRadius ^ 2 - G.adjSpectralRadius - 4) * x v₁ =
        G.adjSpectralRadius * x u := by
      rw [hv12, hw12] at hx_v2; rw [hv12] at hx_w2; nlinarith
    have hpos : G.adjSpectralRadius < G.adjSpectralRadius ^ 2 - G.adjSpectralRadius - 4 := by
      nlinarith [sq_nonneg (G.adjSpectralRadius - 13 / 4)]
    nlinarith [hx_pos v₁]
  have hw1_lt : x w₁ < x u := by nlinarith [hx_pos u, hx_pos w₁]
  intro z
  rcases z with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
  · exact le_rfl
  · have htri : ∀ j' : Fin 3, G.adjSpectralRadius * x (.inl (.inr (k, j'))) =
        x u + ∑ c' : Fin 3, if c' = j' then 0 else x (.inl (.inr (k, c'))) :=
      fun j' ↦ (hsum_eval (.inl (.inr (k, j')))).trans (sum_adj_claim410_tri x k j')
    have ht0 := htri 0; have ht1 := htri 1; have ht2 := htri 2
    simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 1 by decide,
      show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide] at ht0 ht1 ht2
    have h01 : x (.inl (.inr (k, 0))) = x (.inl (.inr (k, 1))) := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (G.adjSpectralRadius + 1) * (x (.inl (.inr (k, 0))) - x (.inl (.inr (k, 1)))) = 0 by
        linarith)).resolve_left (by linarith))
    have h02 : x (.inl (.inr (k, 0))) = x (.inl (.inr (k, 2))) := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (G.adjSpectralRadius + 1) * (x (.inl (.inr (k, 0))) - x (.inl (.inr (k, 2)))) = 0 by
        linarith)).resolve_left (by linarith))
    have hlt0 : x (.inl (.inr (k, 0))) < x u := by
      have : (G.adjSpectralRadius - 2) * x (.inl (.inr (k, 0))) = x u := by linarith
      nlinarith [hx_pos (.inl (.inr (k, 0)))]
    fin_cases j
    · exact hlt0.le
    · exact (h01 ▸ hlt0).le
    · exact (h02 ▸ hlt0).le
  · fin_cases y
    · exact False.elim (hy rfl)
    · exact (by nlinarith [hx_pos x₀] : x x₀ < x u).le
    · exact hv1_lt.le
    · exact (hv12 ▸ hv1_lt).le
    · exact hw1_lt.le
    · exact (hw12 ▸ hw1_lt).le

/-- **Erratum witness (Claim 4.10, `main.tex:854`)**: on the 12-vertex connected `DCC₁`-free graph
`G = coalesce (windmillGraph 2) graphH2c (Sum.inl ()) 0`, no vertex other than `u` is a cut
vertex, `u` maximizes the Perron vector, `partX0Star G X Y = {x₀}`, `partX0Prime G X Y = ∅`,
`partY0 G X Y = ∅`, `partY1 G X Y = {w₁, w₂}`, yet `HasDCC1 (G ⊔ SimpleGraph.edge x₀ w)` holds
for every `w ∈ partY1 G X Y`. -/
theorem exists_counterexample_claim_4_10_line_854 :
    let V := (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0}
    let G := coalesce (windmillGraph 2) graphH2c (Sum.inl ()) 0
    let u : V := .inl (.inl ())
    let x₀ : V := .inr ⟨1, by decide⟩
    Fintype.card V = 12 ∧ ¬ HasDCC1 G ∧ G.Connected ∧ (∀ a ≠ u, ¬ IsCutVertex G a) ∧
      (∃ x : V → ℝ, (∀ z, 0 < x z) ∧ G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
        ∀ z, x z ≤ x u) ∧
      partX0Star G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = {x₀} ∧
      partX0Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅ ∧
      partY0 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅ ∧
      (partY1 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u))).Nonempty ∧
      ∀ w ∈ partY1 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)),
        HasDCC1 (G ⊔ SimpleGraph.edge x₀ w) := by
  classical
  dsimp only
  set V := (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0}
  set G := coalesce (windmillGraph 2) graphH2c (Sum.inl ()) 0
  let u : V := .inl (.inl ())
  let x₀ : V := .inr ⟨1, by decide⟩
  let v₁ : V := .inr ⟨2, by decide⟩
  let v₂ : V := .inr ⟨3, by decide⟩
  let w₁ : V := .inr ⟨4, by decide⟩
  let w₂ : V := .inr ⟨5, by decide⟩
  have hcard : Fintype.card V = 12 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unique, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_congr equivFinSixNeZero, Fintype.card_fin]
  have hDCC1 : ¬ HasDCC1 G := by
    rw [show G = coalesce (windmillGraph 2) graphH2c (Sum.inl ()) 0 from rfl, hasDCC1_coalesce_iff]
    exact not_or.mpr ⟨not_hasDCC1_windmillGraph 2, not_hasDCC1_graphH2c⟩
  have hconn : G.Connected :=
    (connected_coalesce_iff (windmillGraph 2) graphH2c (Sum.inl ()) 0).mpr
      ⟨connected_windmillGraph 2, connected_graphH2c⟩
  have hcut : ∀ a ≠ u, ¬ IsCutVertex G a := fun a ha hcut ↦ by
    obtain ⟨_, s, t, hst⟩ := isCutVertex_iff.mp hcut
    have hreach : ∀ z : {z : V | z ≠ a},
        (G.induce {z : V | z ≠ a}).Reachable ⟨u, ha.symm⟩ z := fun ⟨z, hz⟩ ↦ by
      have step : ∀ {p q : V} (hp : p ≠ a) (hq : q ≠ a), G.Adj p q →
          (G.induce {z : V | z ≠ a}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ :=
        fun _ _ h ↦ Adj.reachable (induce_adj.mpr h)
      rcases z with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
      · exact Reachable.refl _
      · exact step ha.symm hz (by simp [G, u, windmillGraph_def])
      · fin_cases y
        · exact False.elim (hy rfl)
        · exact step ha.symm hz (by simp [G, u])
        · exact step ha.symm hz (by simp [G, u])
        · exact step ha.symm hz (by simp [G, u])
        · by_cases hv1 : a = v₁
          · have hv2a : v₂ ≠ a := fun h ↦ absurd (hv1.symm.trans h.symm) (by decide)
            exact (step ha.symm hv2a (by simp [G, u, v₂])).trans
              (step hv2a hz (by simp [G, v₂]))
          · have hv1a : v₁ ≠ a := fun h ↦ hv1 h.symm
            exact (step ha.symm hv1a (by simp [G, u, v₁])).trans
              (step hv1a hz (by simp [G, v₁]))
        · by_cases hv1 : a = v₁
          · have hv2a : v₂ ≠ a := fun h ↦ absurd (hv1.symm.trans h.symm) (by decide)
            exact (step ha.symm hv2a (by simp [G, u, v₂])).trans
              (step hv2a hz (by simp [G, v₂]))
          · have hv1a : v₁ ≠ a := fun h ↦ hv1 h.symm
            exact (step ha.symm hv1a (by simp [G, u, v₁])).trans
              (step hv1a hz (by simp [G, v₁]))
    exact hst ((hreach s).symm.trans (hreach t))
  have hρ_gt : (13 : ℝ) / 4 < G.adjSpectralRadius := by
    let c : V → ℝ | .inl _ => 1 | .inr _ => 0
    have hc_ne : c ≠ 0 := fun h ↦ by have := congrFun h u; norm_num [c, u] at this
    have hdot : c ⬝ᵥ c = 7 := by
      dsimp only [V]; rw [dotProduct, sum_claim410_type]; norm_num [c]
    have hadj_sum : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = 24 := by
      have heq_row : ∀ z : (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Fin 6 // y ≠ 0},
          (G.adjMatrix ℝ *ᵥ c) z = ∑ w, if G.Adj z w then c w else 0 := fun z ↦ by
        simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul,
          zero_mul]
      rw [dotProduct]; dsimp only [V]; rw [sum_claim410_type]
      simp only [c, one_mul, heq_row]
      simp_rw [sum_claim410_type]
      simp [G, windmillGraph_def, disjointCopies_adj]; norm_num
    refine rho_gt_13_div_4_of_block hc_ne (by rw [hdot, hadj_sum]; norm_num)
  obtain ⟨x, hx_pos, _, hx_eig, hx_sum⟩ := exists_perron_vector hconn
  have hmax_x : ∀ z : V, x z ≤ x u := claim410_perron_max hρ_gt hx_pos hx_sum
  set X := G.neighborFinset u
  set Y := Finset.univ \ insert u X
  have hY_eq : Y = {w₁, w₂} := by
    ext z; simp only [Y, X, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mem_neighborFinset]
    rcases z with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
    · simp [u, w₁, w₂]
    · simp [G, u, w₁, w₂, windmillGraph_def]
    · fin_cases y
      · exact False.elim (hy rfl)
      all_goals simp [G, u, w₁, w₂]
  have hx₀X : x₀ ∈ X := by simp [X, G, u, x₀]
  have hv₁X : v₁ ∈ X := by simp [X, G, u, v₁]
  have hv₂X : v₂ ∈ X := by simp [X, G, u, v₂]
  have hX0_eq : partX0 G X = {x₀} := by
    ext z; rw [mem_partX0_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hzX, hd0⟩ ↦ ?_, fun h ↦ h ▸ ⟨hx₀X, degIn_eq_zero_iff.mpr fun a ha hadj ↦ by
      rcases a with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
      · exact G.notMem_neighborFinset_self u ha
      · simp [G, x₀] at hadj
      · fin_cases y
        · exact False.elim (hy rfl)
        all_goals simp [G, x₀] at ha hadj⟩⟩
    rcases z with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
    · exact absurd hzX (G.notMem_neighborFinset_self u)
    · exfalso
      let j' : Fin 3 := if j = 0 then 1 else 0
      have hj' : j' ≠ j := by fin_cases j <;> decide
      have hj'X : (.inl (.inr (k, j')) : V) ∈ X := by simp [X, G, u, windmillGraph_def]
      exact degIn_eq_zero_iff.mp hd0 _ hj'X (by simp [G, windmillGraph_def, disjointCopies_adj,
        hj'.symm])
    · fin_cases y
      · exact False.elim (hy rfl)
      · rfl
      · exact absurd (by simp [G, v₂] : G.Adj (.inr ⟨2, by decide⟩) v₂)
          (degIn_eq_zero_iff.mp hd0 v₂ hv₂X)
      · exact absurd (by simp [G, v₁] : G.Adj (.inr ⟨3, by decide⟩) v₁)
          (degIn_eq_zero_iff.mp hd0 v₁ hv₁X)
      · exact absurd hzX (by simp [X, G, u])
      · exact absurd hzX (by simp [X, G, u])
  have hX1_eq : partX1 G X = {v₁, v₂} := by
    ext z; rw [mem_partX1_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hzX, hd1, _⟩ ↦ ?_, ?_⟩
    · rcases z with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
      · exact absurd hzX (G.notMem_neighborFinset_self u)
      · exfalso
        have htri_deg : degIn G X (.inl (.inr (k, j))) = 2 := by
          rw [degIn_apply]
          have hset : X.filter (G.Adj (.inl (.inr (k, j)))) =
              (Finset.univ.erase j).image fun j' : Fin 3 ↦ (.inl (.inr (k, j')) : V) := by
            ext a; rcases a with (⟨⟩ | ⟨k', j'⟩) | ⟨y, hy⟩
            · simp [X, G, u]
            · simp [X, G, u, windmillGraph_def, disjointCopies_adj, eq_comm]; tauto
            · simp [X, G, u, windmillGraph_def]
          rw [hset, Finset.card_image_of_injective _
            (fun _ _ h ↦ by injection h with h'; cases h'; rfl),
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        omega
      · fin_cases y
        · exact False.elim (hy rfl)
        · have hx0d : degIn G X x₀ = 0 :=
            (mem_partX0_iff.mp (hX0_eq ▸ Finset.mem_singleton_self x₀)).2
          change degIn G X x₀ = 1 at hd1; omega
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd hzX (by simp [X, G, u])
        · exact absurd hzX (by simp [X, G, u])
    · rintro (rfl | rfl)
      · refine ⟨hv₁X, ?_, fun a ha hadj ↦ ?_⟩
        · rw [degIn_apply]
          have : X.filter (G.Adj v₁) = {v₂} := by
            ext a; rcases a with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
            · simp [X, G, u, v₁]
            · simp [X, G, u, v₁, v₂]
            · fin_cases y
              · exact False.elim (hy rfl)
              all_goals simp [X, G, u, v₁, v₂]
          rw [this, Finset.card_singleton]
        · have ha2 : a = v₂ := by
            rcases a with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
            · exact absurd ha (G.notMem_neighborFinset_self u)
            · simp [G, v₁] at hadj
            · fin_cases y
              · exact False.elim (hy rfl)
              all_goals simp [X, G, u, v₁] at ha hadj
              rfl
          subst ha2; rw [degIn_apply]
          have : X.filter (G.Adj v₂) = {v₁} := by
            ext b; rcases b with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
            · simp [X, G, u, v₂]
            · simp [X, G, u, v₁, v₂]
            · fin_cases y
              · exact False.elim (hy rfl)
              all_goals simp [X, G, u, v₁, v₂]
          rw [this, Finset.card_singleton]
      · refine ⟨hv₂X, ?_, fun a ha hadj ↦ ?_⟩
        · rw [degIn_apply]
          have : X.filter (G.Adj v₂) = {v₁} := by
            ext a; rcases a with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
            · simp [X, G, u, v₂]
            · simp [X, G, u, v₁, v₂]
            · fin_cases y
              · exact False.elim (hy rfl)
              all_goals simp [X, G, u, v₁, v₂]
          rw [this, Finset.card_singleton]
        · have ha1 : a = v₁ := by
            rcases a with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
            · exact absurd ha (G.notMem_neighborFinset_self u)
            · simp [G, v₂] at hadj
            · fin_cases y
              · exact False.elim (hy rfl)
              all_goals simp [X, G, u, v₂] at ha hadj
              rfl
          subst ha1; rw [degIn_apply]
          have : X.filter (G.Adj v₁) = {v₂} := by
            ext b; rcases b with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
            · simp [X, G, u, v₁]
            · simp [X, G, u, v₁, v₂]
            · fin_cases y
              · exact False.elim (hy rfl)
              all_goals simp [X, G, u, v₁, v₂]
          rw [this, Finset.card_singleton]
  have hX2_eq : partX2 G X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    obtain ⟨hzX, hz0, hz1, hz3⟩ := mem_partX2_iff.mp hz
    rcases z with (⟨⟩ | ⟨k, j⟩) | ⟨y, hy⟩
    · exact G.notMem_neighborFinset_self u hzX
    · have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
      fin_cases j
      · exact hz3 (mem_partX3_of_triangle hP4 hzX (a := .inl (.inr (k, 1)))
          (b := .inl (.inr (k, 2))) (by simp [G, u, windmillGraph_def])
          (by simp [G, u, windmillGraph_def])
          (by simp [G, windmillGraph_def, disjointCopies_adj])
          (by simp [G, windmillGraph_def, disjointCopies_adj])
          (by simp [G, windmillGraph_def, disjointCopies_adj])).2
      · exact hz3 (mem_partX3_of_triangle hP4 hzX (a := .inl (.inr (k, 0)))
          (b := .inl (.inr (k, 2))) (by simp [G, u, windmillGraph_def])
          (by simp [G, u, windmillGraph_def])
          (by simp [G, windmillGraph_def, disjointCopies_adj])
          (by simp [G, windmillGraph_def, disjointCopies_adj])
          (by simp [G, windmillGraph_def, disjointCopies_adj])).2
      · exact hz3 (mem_partX3_of_triangle hP4 hzX (a := .inl (.inr (k, 0)))
          (b := .inl (.inr (k, 1))) (by simp [G, u, windmillGraph_def])
          (by simp [G, u, windmillGraph_def])
          (by simp [G, windmillGraph_def, disjointCopies_adj])
          (by simp [G, windmillGraph_def, disjointCopies_adj])
          (by simp [G, windmillGraph_def, disjointCopies_adj])).2
    · fin_cases y
      · exact False.elim (hy rfl)
      · exact hz0 (hX0_eq ▸ Finset.mem_singleton_self _)
      · exact hz1 (hX1_eq ▸ Finset.mem_insert_self _ _)
      · exact hz1 (hX1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact absurd hzX (by simp [X, G, u])
      · exact absurd hzX (by simp [X, G, u])
  have hX2C_eq : partX2Center G X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
    Finset.notMem_empty c (hX2_eq ▸ (mem_partX2Center_iff.mp hc).1)
  have hY1_eq : partY1 G X Y = {w₁, w₂} := by
    ext w; rw [mem_partY1_iff, hY_eq, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hw, _⟩ ↦ hw, fun hw ↦ ⟨hw, v₁, hX1_eq ▸ Finset.mem_insert_self _ _, ?_⟩⟩
    rcases hw with rfl | rfl <;> simp [G, v₁, w₁, w₂]
  have hX0p_eq : partX0Prime G X Y = ∅ := by
    rw [partX0Prime_def, hX1_eq, hX2C_eq, Finset.union_empty]
    refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
    obtain ⟨v, _, hzOf⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hz0, w, hwY, hzw⟩ := mem_partXOf_iff.mp hzOf
    rw [hX0_eq, Finset.mem_singleton] at hz0; subst hz0
    rw [hY_eq, Finset.mem_insert, Finset.mem_singleton] at hwY
    rcases hwY with rfl | rfl <;> simp [G, x₀, w₁, w₂] at hzw
  have hX0s_eq : partX0Star G X Y = {x₀} := by
    rw [partX0Star_def, hX0_eq, hX0p_eq, Finset.sdiff_empty]
  have hY0_eq : partY0 G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
    obtain ⟨hwY, hw1, _⟩ := mem_partY0_iff.mp hw
    exact hw1 (hY1_eq ▸ hY_eq ▸ hwY)
  refine ⟨hcard, hDCC1, hconn, hcut, ⟨x, hx_pos, hx_eig, hmax_x⟩, hX0s_eq, hX0p_eq, hY0_eq,
    ⟨w₁, hY1_eq ▸ Finset.mem_insert_self _ _⟩, fun w hw ↦ ?_⟩
  rw [hY1_eq, Finset.mem_insert, Finset.mem_singleton] at hw
  have hnd : [v₁, u, x₀, w₁, v₂, w₂].Nodup := by dsimp [v₁, u, x₀, w₁, v₂, w₂]; decide
  have hnd2 : [v₁, u, x₀, w₂, v₂, w₁].Nodup := by dsimp [v₁, u, x₀, w₁, v₂, w₂]; decide
  rcases hw with rfl | rfl
  · refine hasDCC1_cycle6_case2 hnd (Or.inl (by simp [v₁, u])) (Or.inl (by simp [u, x₀]))
      (Or.inr (by simp [SimpleGraph.edge_adj, x₀, w₁])) (Or.inl (by simp [w₁, v₂]))
      (Or.inl (by simp [v₂, w₂])) (Or.inl (by simp [w₂, v₁])) (by decide : v₂ ≠ w₁)
      (.inr (.inr rfl)) (.inr (.inl rfl)) (Or.inl (by simp [v₁, v₂]))
      (Or.inl (by simp [v₁, w₁]))
  · refine hasDCC1_cycle6_case2 hnd2 (Or.inl (by simp [v₁, u])) (Or.inl (by simp [u, x₀]))
      (Or.inr (by simp [SimpleGraph.edge_adj, x₀, w₂])) (Or.inl (by simp [w₂, v₂]))
      (Or.inl (by simp [v₂, w₁])) (Or.inl (by simp [w₁, v₁])) (by decide : v₂ ≠ w₂)
      (.inr (.inr rfl)) (.inr (.inl rfl)) (Or.inl (by simp [v₁, v₂]))
      (Or.inl (by simp [v₁, w₂]))

end Claim410Counterexample

/-! ### 3. Erratum 8: Case 3.1 `K₂` Rotation (`main.tex:951–955`) -/

section Case31K2Counterexample

private def equivFinThreeOneThree :
    {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩} ≃ Fin 4 where
  toFun
    | ⟨⟨0, _⟩, _⟩ => 0 | ⟨⟨1, _⟩, _⟩ => 1
    | ⟨⟨2, ⟨1, _⟩⟩, _⟩ => 2 | ⟨⟨2, ⟨2, _⟩⟩, _⟩ => 3
    | ⟨⟨2, ⟨0, _⟩⟩, h⟩ => False.elim (h rfl)
  invFun
    | 0 => ⟨⟨0, ⟨0, by simp⟩⟩, by decide⟩
    | 1 => ⟨⟨1, ⟨0, by simp⟩⟩, by decide⟩
    | 2 => ⟨⟨2, ⟨1, by simp⟩⟩, by decide⟩
    | 3 => ⟨⟨2, ⟨2, by simp⟩⟩, by decide⟩
  left_inv := by
    rintro ⟨⟨i, j⟩, hy⟩
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have : j = ⟨0, by simp⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
      subst this; rfl
    · have : j = ⟨0, by simp⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
      subst this; rfl
    · rcases (by fin_cases j <;> simp :
        j = ⟨0, by simp⟩ ∨ j = ⟨1, by simp⟩ ∨ j = ⟨2, by simp⟩) with rfl | rfl | rfl
      · exact False.elim (hy rfl)
      · rfl
      · rfl
  right_inv := by intro j; fin_cases j <;> rfl

private lemma sum_fin_three_one_three {f :
    {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩} → ℝ} :
    (∑ y, f y) =
      f ⟨⟨0, ⟨0, by simp⟩⟩, by decide⟩ + f ⟨⟨1, ⟨0, by simp⟩⟩, by decide⟩ +
        f ⟨⟨2, ⟨1, by simp⟩⟩, by decide⟩ + f ⟨⟨2, ⟨2, by simp⟩⟩, by decide⟩ := by
  rw [Fintype.sum_equiv equivFinThreeOneThree f (fun j ↦ f (equivFinThreeOneThree.symm j))
    (fun _ ↦ by rw [Equiv.symm_apply_apply]), Fin.sum_univ_four]
  rfl

private lemma sum_case31_type
    (f : (Unit ⊕ (Fin 2 × Fin 3)) ⊕
      {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩} → ℝ) :
    (∑ z, f z) = f (.inl (.inl ())) +
      (f (.inl (.inr (0, 0))) + f (.inl (.inr (0, 1))) + f (.inl (.inr (0, 2))) +
       f (.inl (.inr (1, 0))) + f (.inl (.inr (1, 1))) + f (.inl (.inr (1, 2)))) +
      (f (.inr ⟨⟨0, ⟨0, by simp⟩⟩, by decide⟩) + f (.inr ⟨⟨1, ⟨0, by simp⟩⟩, by decide⟩) +
       f (.inr ⟨⟨2, ⟨1, by simp⟩⟩, by decide⟩) + f (.inr ⟨⟨2, ⟨2, by simp⟩⟩, by decide⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three, sum_fin_three_one_three]
  simp only [PUnit.default_eq_unit]
  ring

private lemma connected_graphK11_five : (graphK11 5).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨0, ⟨0, by simp⟩⟩, fun ⟨i, xi⟩ ↦ ?_⟩
  by_cases h0 : i = 0
  · subst h0
    have : xi = ⟨0, by simp⟩ := Fin.ext (by have := xi.isLt; simp at this; omega)
    subst this; exact Reachable.refl _
  · exact Adj.reachable (graphK11_adj.mpr (Ne.symm h0))

private lemma sum_adj_case31_inr
    (x : (Unit ⊕ (Fin 2 × Fin 3)) ⊕
      {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩} → ℝ)
    (y : {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩}) :
    (∑ a, if (coalesce (windmillGraph 2) (graphK11 5) (.inl ()) ⟨2, ⟨0, by simp⟩⟩).Adj
        (.inr y) a then x a else 0) =
      (if (graphK11 5).Adj y.1 ⟨2, ⟨0, by simp⟩⟩ then x (.inl (.inl ())) else 0) +
      (if (graphK11 5).Adj y.1 ⟨0, ⟨0, by simp⟩⟩ then x (.inr ⟨⟨0, ⟨0, by simp⟩⟩, by decide⟩)
        else 0) +
      (if (graphK11 5).Adj y.1 ⟨1, ⟨0, by simp⟩⟩ then x (.inr ⟨⟨1, ⟨0, by simp⟩⟩, by decide⟩)
        else 0) +
      (if (graphK11 5).Adj y.1 ⟨2, ⟨1, by simp⟩⟩ then x (.inr ⟨⟨2, ⟨1, by simp⟩⟩, by decide⟩)
        else 0) +
      (if (graphK11 5).Adj y.1 ⟨2, ⟨2, by simp⟩⟩ then x (.inr ⟨⟨2, ⟨2, by simp⟩⟩, by decide⟩)
        else 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [PUnit.default_eq_unit, coalesce_adj_inr_inl, coalesce_adj_inr_inr, true_and,
    reduceCtorEq, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero,
    sum_fin_three_one_three]
  ring

private lemma sum_adj_case31_tri
    (x : (Unit ⊕ (Fin 2 × Fin 3)) ⊕
      {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩} → ℝ)
    (k : Fin 2) (j' : Fin 3) :
    (∑ a, if (coalesce (windmillGraph 2) (graphK11 5) (.inl ()) ⟨2, ⟨0, by simp⟩⟩).Adj
        (.inl (.inr (k, j'))) a then x a else 0) =
      x (.inl (.inl ())) + ∑ c' : Fin 3, if c' = j' then 0 else x (.inl (.inr (k, c'))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  have hu : (coalesce (windmillGraph 2) (graphK11 5) (.inl ()) ⟨2, ⟨0, by simp⟩⟩).Adj
      (.inl (.inr (k, j'))) (.inl (.inl ())) := by simp [windmillGraph_def]
  have hleft : ∀ k' : Fin 2, ∀ c' : Fin 3,
      (coalesce (windmillGraph 2) (graphK11 5) (.inl ()) ⟨2, ⟨0, by simp⟩⟩).Adj
        (.inl (.inr (k, j'))) (.inl (.inr (k', c'))) ↔ k = k' ∧ j' ≠ c' := by
    intro k' c'; simp [windmillGraph_def, disjointCopies_adj]
  have hright : ∀ y : {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩},
      ¬ (coalesce (windmillGraph 2) (graphK11 5) (.inl ()) ⟨2, ⟨0, by simp⟩⟩).Adj
        (.inl (.inr (k, j'))) (.inr y) :=
    fun _ h ↦ Sum.inr_ne_inl ((coalesce_adj_inl_inr _ _ _ _).mp h).1
  simp only [PUnit.default_eq_unit, hu, ↓reduceIte, hleft, hright, Finset.sum_const_zero, add_zero]
  congr 1
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun c' _ ↦ ?_
    by_cases hcj : c' = j'
    · subst hcj; simp
    · simp [hcj, Ne.symm hcj]
  · intro k' _ hk'; simp [hk'.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma case31_perron_max
    {x : (Unit ⊕ (Fin 2 × Fin 3)) ⊕
      {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩} → ℝ}
    (hρ_gt : (13 : ℝ) / 4 <
      (coalesce (windmillGraph 2) (graphK11 5) (.inl ()) ⟨2, ⟨0, by simp⟩⟩).adjSpectralRadius)
    (hx_pos : ∀ z, 0 < x z)
    (hx_sum : ∀ z,
      (coalesce (windmillGraph 2) (graphK11 5) (.inl ()) ⟨2, ⟨0, by simp⟩⟩).adjSpectralRadius *
          x z =
        ∑ v ∈ (coalesce (windmillGraph 2) (graphK11 5) (.inl ())
          ⟨2, ⟨0, by simp⟩⟩).neighborFinset z, x v) :
    (∀ z, x z ≤ x (.inl (.inl ()))) ∧
      x (.inr ⟨⟨1, ⟨0, by simp⟩⟩, by decide⟩) ≤ x (.inr ⟨⟨0, ⟨0, by simp⟩⟩, by decide⟩) := by
  classical
  set G := coalesce (windmillGraph 2) (graphK11 5) (.inl ()) ⟨2, ⟨0, by simp⟩⟩
  let u : (Unit ⊕ (Fin 2 × Fin 3)) ⊕
      {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩} := .inl (.inl ())
  let v₁ : (Unit ⊕ (Fin 2 × Fin 3)) ⊕
      {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩} :=
    .inr ⟨⟨0, ⟨0, by simp⟩⟩, by decide⟩
  let v₂ : (Unit ⊕ (Fin 2 × Fin 3)) ⊕
      {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩} :=
    .inr ⟨⟨1, ⟨0, by simp⟩⟩, by decide⟩
  let z₁ : (Unit ⊕ (Fin 2 × Fin 3)) ⊕
      {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩} :=
    .inr ⟨⟨2, ⟨1, by simp⟩⟩, by decide⟩
  let z₂ : (Unit ⊕ (Fin 2 × Fin 3)) ⊕
      {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩} :=
    .inr ⟨⟨2, ⟨2, by simp⟩⟩, by decide⟩
  have hsum_eval : ∀ z, G.adjSpectralRadius * x z = ∑ a, if G.Adj z a then x a else 0 :=
    fun z ↦ by
      have hnb : G.neighborFinset z = Finset.univ.filter (fun a ↦ G.Adj z a) := by
        ext a; rw [mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨Finset.mem_univ _, h⟩, And.right⟩
      convert (hx_sum z).trans (by rw [hnb, Finset.sum_filter]) using 2
  have hx_v1 : G.adjSpectralRadius * x v₁ = x u + x v₂ + x z₁ + x z₂ := by
    have h := (hsum_eval v₁).trans (sum_adj_case31_inr x ⟨⟨0, ⟨0, by simp⟩⟩, by decide⟩)
    simp only [graphK11_adj, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, not_true_eq_false,
      ↓reduceIte, add_zero] at h
    exact h
  have hx_v2 : G.adjSpectralRadius * x v₂ = x u + x v₁ + x z₁ + x z₂ := by
    have h := (hsum_eval v₂).trans (sum_adj_case31_inr x ⟨⟨1, ⟨0, by simp⟩⟩, by decide⟩)
    simp only [graphK11_adj, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, not_true_eq_false,
      ↓reduceIte, add_zero] at h
    linarith
  have hx_z1 : G.adjSpectralRadius * x z₁ = x v₁ + x v₂ := by
    have h := (hsum_eval z₁).trans (sum_adj_case31_inr x ⟨⟨2, ⟨1, by simp⟩⟩, by decide⟩)
    simp only [graphK11_adj, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, not_true_eq_false,
      ↓reduceIte, zero_add, add_zero] at h
    exact h
  have hx_z2 : G.adjSpectralRadius * x z₂ = x v₁ + x v₂ := by
    have h := (hsum_eval z₂).trans (sum_adj_case31_inr x ⟨⟨2, ⟨2, by simp⟩⟩, by decide⟩)
    simp only [graphK11_adj, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, not_true_eq_false,
      ↓reduceIte, zero_add, add_zero] at h
    exact h
  have hv12 : x v₁ = x v₂ := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (G.adjSpectralRadius + 1) * (x v₁ - x v₂) = 0 by linarith)).resolve_left (by linarith))
  have hz12 : x z₁ = x z₂ := by nlinarith
  have hv1_lt : x v₁ < x u := by
    have heq : (G.adjSpectralRadius ^ 2 - G.adjSpectralRadius - 4) * x v₁ =
        G.adjSpectralRadius * x u := by
      rw [hv12, hz12] at hx_v2; rw [hv12] at hx_z2; nlinarith
    have hpos : G.adjSpectralRadius < G.adjSpectralRadius ^ 2 - G.adjSpectralRadius - 4 := by
      nlinarith [sq_nonneg (G.adjSpectralRadius - 13 / 4)]
    nlinarith [hx_pos v₁]
  have hz1_lt : x z₁ < x u := by nlinarith [hx_pos u, hx_pos z₁]
  refine ⟨fun z ↦ ?_, hv12.symm.le⟩
  rcases z with (⟨⟩ | ⟨k, j⟩) | ⟨⟨i, m⟩, hy⟩
  · exact le_rfl
  · have htri : ∀ j' : Fin 3, G.adjSpectralRadius * x (.inl (.inr (k, j'))) =
        x u + ∑ c' : Fin 3, if c' = j' then 0 else x (.inl (.inr (k, c'))) :=
      fun j' ↦ (hsum_eval (.inl (.inr (k, j')))).trans (sum_adj_case31_tri x k j')
    have ht0 := htri 0; have ht1 := htri 1; have ht2 := htri 2
    simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 1 by decide,
      show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide] at ht0 ht1 ht2
    have h01 : x (.inl (.inr (k, 0))) = x (.inl (.inr (k, 1))) := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (G.adjSpectralRadius + 1) * (x (.inl (.inr (k, 0))) - x (.inl (.inr (k, 1)))) = 0 by
        linarith)).resolve_left (by linarith))
    have h02 : x (.inl (.inr (k, 0))) = x (.inl (.inr (k, 2))) := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (G.adjSpectralRadius + 1) * (x (.inl (.inr (k, 0))) - x (.inl (.inr (k, 2)))) = 0 by
        linarith)).resolve_left (by linarith))
    have hlt0 : x (.inl (.inr (k, 0))) < x u := by
      have : (G.adjSpectralRadius - 2) * x (.inl (.inr (k, 0))) = x u := by linarith
      nlinarith [hx_pos (.inl (.inr (k, 0)))]
    fin_cases j
    · exact hlt0.le
    · exact (h01 ▸ hlt0).le
    · exact (h02 ▸ hlt0).le
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
      subst hm; exact hv1_lt.le
    · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
      subst hm; exact (hv12 ▸ hv1_lt).le
    · rcases (by fin_cases m <;> simp :
        m = ⟨0, by simp⟩ ∨ m = ⟨1, by simp⟩ ∨ m = ⟨2, by simp⟩) with rfl | rfl | rfl
      · exact False.elim (hy rfl)
      · exact hz1_lt.le
      · exact (hz12 ▸ hz1_lt).le

/-- **Erratum witness (Case 3.1 `K₂` rotation, `main.tex:951–955`)**: on the 11-vertex connected
`DCC₁`-free graph `G = coalesce (windmillGraph 2) (graphK11 5) (Sum.inl ()) ⟨2, 0⟩`, no vertex
other than `u` is a cut vertex, `u` maximizes the Perron vector, `partX0 G X = ∅`,
`partX1 G X = {v₁, v₂}` is a `K₂` component with `x v₂ ≤ x v₁` (`x v₁ = x v₂`),
`N_Y(v₁) = N_Y(v₂) = {z₁, z₂} = Y_H`, and the paper's unamended `G'` deleting only
`N_Y(v₂) \ N_Y(v₁)` and `E(G[Y_H])` while adding `{u z | z ∈ Y_H}` satisfies `HasDCC1 G'`. -/
theorem exists_counterexample_case_3_1_line_955 :
    let b : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) := ⟨2, ⟨0, by simp⟩⟩
    let V := (Unit ⊕ (Fin 2 × Fin 3)) ⊕ {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ b}
    let G := coalesce (windmillGraph 2) (graphK11 5) (Sum.inl ()) b
    let u : V := .inl (.inl ())
    let v₁ : V := .inr ⟨⟨0, ⟨0, by simp⟩⟩, by decide⟩
    let v₂ : V := .inr ⟨⟨1, ⟨0, by simp⟩⟩, by decide⟩
    let X := G.neighborFinset u
    let Y := Finset.univ \ insert u X
    let YH := Y.filter (G.Adj v₁) ∪ Y.filter (G.Adj v₂)
    let Edel : Set (Sym2 V) :=
      {s(v₂, z) | z ∈ Y.filter (G.Adj v₂) \ Y.filter (G.Adj v₁)} ∪
        {e ∈ G.edgeSet | ∀ a ∈ e, a ∈ YH}
    let Eadd : Set (Sym2 V) :=
      {s(v₁, z) | z ∈ Y.filter (G.Adj v₂) \ Y.filter (G.Adj v₁)} ∪ {s(u, z) | z ∈ YH}
    let G' : SimpleGraph V := (G \ SimpleGraph.fromEdgeSet Edel) ⊔ SimpleGraph.fromEdgeSet Eadd
    Fintype.card V = 11 ∧ ¬ HasDCC1 G ∧ G.Connected ∧ (∀ a ≠ u, ¬ IsCutVertex G a) ∧
      (∃ x : V → ℝ, (∀ z, 0 < x z) ∧ G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
        (∀ z, x z ≤ x u) ∧ x v₂ ≤ x v₁) ∧
      partX0 G X = ∅ ∧ partX1 G X = {v₁, v₂} ∧ G.Adj v₁ v₂ ∧ HasDCC1 G' := by
  classical
  dsimp only
  set V := (Unit ⊕ (Fin 2 × Fin 3)) ⊕
    {y : Σ i : Fin 3, Fin (![1, 1, 5 - 2] i) // y ≠ ⟨2, ⟨0, by simp⟩⟩}
  set G := coalesce (windmillGraph 2) (graphK11 5) (Sum.inl ()) ⟨2, ⟨0, by simp⟩⟩
  let u : V := .inl (.inl ())
  let v₁ : V := .inr ⟨⟨0, ⟨0, by simp⟩⟩, by decide⟩
  let v₂ : V := .inr ⟨⟨1, ⟨0, by simp⟩⟩, by decide⟩
  let z₁ : V := .inr ⟨⟨2, ⟨1, by simp⟩⟩, by decide⟩
  let z₂ : V := .inr ⟨⟨2, ⟨2, by simp⟩⟩, by decide⟩
  have hcard : Fintype.card V = 11 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unique, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_congr equivFinThreeOneThree,
      Fintype.card_fin]
  have hDCC1 : ¬ HasDCC1 G := by
    rw [show G = coalesce (windmillGraph 2) (graphK11 5) (Sum.inl ()) ⟨2, ⟨0, by simp⟩⟩ from rfl,
      hasDCC1_coalesce_iff]
    exact not_or.mpr ⟨not_hasDCC1_windmillGraph 2, not_hasDCC1_graphK11 5⟩
  have hconn : G.Connected :=
    (connected_coalesce_iff _ _ _ _).mpr ⟨connected_windmillGraph 2, connected_graphK11_five⟩
  have hcut : ∀ a ≠ u, ¬ IsCutVertex G a := fun a ha hcut ↦ by
    obtain ⟨_, s, t, hst⟩ := isCutVertex_iff.mp hcut
    have hreach : ∀ z : {z : V | z ≠ a},
        (G.induce {z : V | z ≠ a}).Reachable ⟨u, ha.symm⟩ z := fun ⟨z, hz⟩ ↦ by
      have step : ∀ {p q : V} (hp : p ≠ a) (hq : q ≠ a), G.Adj p q →
          (G.induce {z : V | z ≠ a}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ :=
        fun _ _ h ↦ Adj.reachable (induce_adj.mpr h)
      rcases z with (⟨⟩ | ⟨k, j⟩) | ⟨⟨i, m⟩, hy⟩
      · exact Reachable.refl _
      · exact step ha.symm hz (by simp [G, u, windmillGraph_def])
      · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact step ha.symm hz (by simp [G, u])
        · exact step ha.symm hz (by simp [G, u])
        · rcases (by fin_cases m <;> simp :
            m = ⟨0, by simp⟩ ∨ m = ⟨1, by simp⟩ ∨ m = ⟨2, by simp⟩) with rfl | rfl | rfl
          · exact False.elim (hy rfl)
          · by_cases hv1 : a = v₁
            · have hv2a : v₂ ≠ a := fun h ↦ absurd (hv1.symm.trans h.symm) (by decide)
              exact (step ha.symm hv2a (by simp [G, u, v₂])).trans
                (step hv2a hz (by simp [G, v₂]))
            · have hv1a : v₁ ≠ a := fun h ↦ hv1 h.symm
              exact (step ha.symm hv1a (by simp [G, u, v₁])).trans
                (step hv1a hz (by simp [G, v₁]))
          · by_cases hv1 : a = v₁
            · have hv2a : v₂ ≠ a := fun h ↦ absurd (hv1.symm.trans h.symm) (by decide)
              exact (step ha.symm hv2a (by simp [G, u, v₂])).trans
                (step hv2a hz (by simp [G, v₂]))
            · have hv1a : v₁ ≠ a := fun h ↦ hv1 h.symm
              exact (step ha.symm hv1a (by simp [G, u, v₁])).trans
                (step hv1a hz (by simp [G, v₁]))
    exact hst ((hreach s).symm.trans (hreach t))
  have hρ_gt : (13 : ℝ) / 4 < G.adjSpectralRadius := by
    let c : V → ℝ | .inl _ => 1 | .inr _ => 0
    have hc_ne : c ≠ 0 := fun h ↦ by have := congrFun h u; norm_num [c, u] at this
    have hdot : c ⬝ᵥ c = 7 := by
      dsimp only [V]; rw [dotProduct, sum_case31_type]; norm_num [c]
    have hadj_sum : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = 24 := by
      have heq_row : ∀ z : V, (G.adjMatrix ℝ *ᵥ c) z = ∑ w, if G.Adj z w then c w else 0 :=
        fun z ↦ by
          simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul,
            zero_mul]
      rw [dotProduct]; dsimp only [V]; rw [sum_case31_type]
      simp only [c, one_mul, heq_row]
      simp_rw [sum_case31_type]
      simp [G, windmillGraph_def, disjointCopies_adj]; norm_num
    refine rho_gt_13_div_4_of_block hc_ne (by rw [hdot, hadj_sum]; norm_num)
  obtain ⟨x, hx_pos, _, hx_eig, hx_sum⟩ := exists_perron_vector hconn
  obtain ⟨hmax_x, hv21⟩ := case31_perron_max hρ_gt hx_pos hx_sum
  set X := G.neighborFinset u
  set Y := Finset.univ \ insert u X
  set YH := Y.filter (G.Adj v₁) ∪ Y.filter (G.Adj v₂)
  set Edel : Set (Sym2 V) :=
    {s(v₂, z) | z ∈ Y.filter (G.Adj v₂) \ Y.filter (G.Adj v₁)} ∪ {e ∈ G.edgeSet | ∀ a ∈ e, a ∈ YH}
  set Eadd : Set (Sym2 V) :=
    {s(v₁, z) | z ∈ Y.filter (G.Adj v₂) \ Y.filter (G.Adj v₁)} ∪ {s(u, z) | z ∈ YH}
  set G' : SimpleGraph V := (G \ SimpleGraph.fromEdgeSet Edel) ⊔ SimpleGraph.fromEdgeSet Eadd
  have hv₁X : v₁ ∈ X := (mem_neighborFinset G u v₁).mpr (by simp [G, u, v₁])
  have hv₂X : v₂ ∈ X := (mem_neighborFinset G u v₂).mpr (by simp [G, u, v₂])
  have hY_eq : Y = {z₁, z₂} := by
    ext a; simp only [Y, X, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mem_neighborFinset]
    rcases a with (⟨⟩ | ⟨k, j⟩) | ⟨⟨i, m⟩, hy⟩
    · simp [u, z₁, z₂]
    · simp [G, u, z₁, z₂, windmillGraph_def]
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
        subst hm
        refine ⟨fun h ↦ absurd (by simp [G, u]) h, fun h ↦ ?_⟩
        exfalso; rcases h with h | h <;> dsimp only [z₁, z₂] at h <;>
          exact absurd (congrArg Sigma.fst (Subtype.ext_iff.mp (Sum.inr.inj h))) (by simp)
      · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
        subst hm
        refine ⟨fun h ↦ absurd (by simp [G, u]) h, fun h ↦ ?_⟩
        exfalso; rcases h with h | h <;> dsimp only [z₁, z₂] at h <;>
          exact absurd (congrArg Sigma.fst (Subtype.ext_iff.mp (Sum.inr.inj h))) (by simp)
      · rcases (by fin_cases m <;> simp :
          m = ⟨0, by simp⟩ ∨ m = ⟨1, by simp⟩ ∨ m = ⟨2, by simp⟩) with rfl | rfl | rfl
        · exact False.elim (hy rfl)
        · exact iff_of_true (fun h ↦ by simp [G, u] at h) (.inl rfl)
        · exact iff_of_true (fun h ↦ by simp [G, u] at h) (.inr rfl)
  have hX0_eq : partX0 G X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
    obtain ⟨haX, hd0⟩ := mem_partX0_iff.mp ha
    rcases a with (⟨⟩ | ⟨k, j⟩) | ⟨⟨i, m⟩, hy⟩
    · exact G.notMem_neighborFinset_self u haX
    · let j' : Fin 3 := if j = 0 then 1 else 0
      have hj' : j' ≠ j := by fin_cases j <;> decide
      exact degIn_eq_zero_iff.mp hd0 (.inl (.inr (k, j')))
        ((mem_neighborFinset G u _).mpr (by simp [G, u, windmillGraph_def]))
        (by simp [G, windmillGraph_def, disjointCopies_adj, hj'.symm])
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
        subst hm; exact degIn_eq_zero_iff.mp hd0 v₂ hv₂X (by simp [G, v₂])
      · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
        subst hm; exact degIn_eq_zero_iff.mp hd0 v₁ hv₁X (by simp [G, v₁])
      · dsimp only [X] at haX; rw [mem_neighborFinset] at haX; simp [G, u] at haX
  have hXv1 : X.filter (G.Adj v₁) = {v₂} := by
    ext b; dsimp only [X]; rw [Finset.mem_filter, Finset.mem_singleton, mem_neighborFinset]
    rcases b with (b₁ | ⟨k, j⟩) | ⟨⟨i, m⟩, hy⟩
    · rw [Subsingleton.elim b₁ ()]
      exact iff_of_false (fun h ↦ G.loopless.irrefl u h.1) (by simp [v₂])
    · simp [G, v₁, v₂]
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
        subst hm
        refine iff_of_false (fun h ↦ G.loopless.irrefl _ h.2) (fun h ↦ ?_)
        dsimp only [v₂] at h
        have h' := congrArg Sigma.fst (Subtype.ext_iff.mp (Sum.inr.inj h)); simp at h'
      · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
        subst hm; simp [G, u, v₁, v₂]
      · refine ⟨fun h ↦ ?_, fun h ↦ by dsimp only [v₂] at h; cases h⟩
        have h1 := h.1; simp [G, u] at h1
  have hXv2 : X.filter (G.Adj v₂) = {v₁} := by
    ext b; dsimp only [X]; rw [Finset.mem_filter, Finset.mem_singleton, mem_neighborFinset]
    rcases b with (b₁ | ⟨k, j⟩) | ⟨⟨i, m⟩, hy⟩
    · rw [Subsingleton.elim b₁ ()]
      exact iff_of_false (fun h ↦ G.loopless.irrefl u h.1) (by simp [v₁])
    · simp [G, v₁, v₂]
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
        subst hm; simp [G, u, v₁, v₂]
      · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
        subst hm
        refine iff_of_false (fun h ↦ G.loopless.irrefl _ h.2) (fun h ↦ ?_)
        dsimp only [v₁] at h
        have h' := congrArg Sigma.fst (Subtype.ext_iff.mp (Sum.inr.inj h)); simp at h'
      · refine ⟨fun h ↦ ?_, fun h ↦ by dsimp only [v₁] at h; cases h⟩
        have h1 := h.1; simp [G, u] at h1
  have hX1_eq : partX1 G X = {v₁, v₂} := by
    ext a; rw [mem_partX1_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨haX, hd1, _⟩ ↦ ?_, ?_⟩
    · rcases a with (⟨⟩ | ⟨k, j⟩) | ⟨⟨i, m⟩, hy⟩
      · exact absurd haX (G.notMem_neighborFinset_self u)
      · exfalso
        have htri_deg : degIn G X (.inl (.inr (k, j))) = 2 := by
          rw [degIn_apply]
          have hset : X.filter (G.Adj (.inl (.inr (k, j)))) =
              (Finset.univ.erase j).image fun j' : Fin 3 ↦ (.inl (.inr (k, j')) : V) := by
            ext b; dsimp only [X]
            simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_image,
              Finset.mem_erase, Finset.mem_univ, and_true]
            rcases b with (b₁ | ⟨k', j'⟩) | ⟨y, hy⟩
            · rw [Subsingleton.elim b₁ ()]
              exact iff_of_false (fun h ↦ G.loopless.irrefl u h.1) (by simp)
            · simp only [G, u, coalesce_adj_inl_inl, windmillGraph_def,
                SimpleGraph.join_adj_inl_inr, SimpleGraph.join_adj_inr, disjointCopies_adj,
                true_and]
              refine ⟨fun ⟨hk, hj⟩ ↦ ⟨j', Ne.symm hj,
                congrArg Sum.inl (congrArg Sum.inr (Prod.ext hk rfl))⟩, ?_⟩
              rintro ⟨a, ha, heq⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj heq))
              exact ⟨rfl, Ne.symm ha⟩
            · simp only [reduceCtorEq, and_false, exists_false, iff_false, not_and]
              intro _ h; exact Sum.inr_ne_inl ((coalesce_adj_inl_inr _ _ _ _).mp h).1
          rw [hset, Finset.card_image_of_injective _
            (fun _ _ h ↦ by injection h with h'; cases h'; rfl),
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        omega
      · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
          subst hm; exact .inl rfl
        · have hm : m = ⟨0, by simp⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
          subst hm; exact .inr rfl
        · dsimp only [X] at haX; rw [mem_neighborFinset] at haX; simp [G, u] at haX
    · rintro (rfl | rfl)
      · refine ⟨hv₁X, by rw [degIn_apply, hXv1, Finset.card_singleton], fun b hb hadj ↦ ?_⟩
        have hb2 : b = v₂ := Finset.mem_singleton.mp (hXv1 ▸ Finset.mem_filter.mpr ⟨hb, hadj⟩)
        subst hb2; rw [degIn_apply, hXv2, Finset.card_singleton]
      · refine ⟨hv₂X, by rw [degIn_apply, hXv2, Finset.card_singleton], fun b hb hadj ↦ ?_⟩
        have hb1 : b = v₁ := Finset.mem_singleton.mp (hXv2 ▸ Finset.mem_filter.mpr ⟨hb, hadj⟩)
        subst hb1; rw [degIn_apply, hXv1, Finset.card_singleton]
  have hYH_eq : YH = {z₁, z₂} := by
    rw [show YH = Y.filter (G.Adj v₁) ∪ Y.filter (G.Adj v₂) from rfl, hY_eq]
    ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ Or.inl ⟨h, ?_⟩⟩
    rcases h with rfl | rfl <;> simp [G, v₁, z₁, z₂]
  have hEdel_eq : Edel = ∅ := by
    rw [show Edel = {s(v₂, z) | z ∈ Y.filter (G.Adj v₂) \ Y.filter (G.Adj v₁)} ∪
      {e ∈ G.edgeSet | ∀ a ∈ e, a ∈ YH} from rfl]
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, _⟩
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, hY_eq, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rcases hz.1.1 with rfl | rfl
      · exact hz.2 ⟨.inl rfl, by simp [G, v₁, z₁]⟩
      · exact hz.2 ⟨.inr rfl, by simp [G, v₁, z₂]⟩
    · rintro ⟨heG, heYH⟩
      induction e using Sym2.ind with | _ a b
      rw [mem_edgeSet] at heG
      have ha : a ∈ ({z₁, z₂} : Finset V) := hYH_eq ▸ heYH a (Sym2.mem_mk_left a b)
      have hb : b ∈ ({z₁, z₂} : Finset V) := hYH_eq ▸ heYH b (Sym2.mem_mk_right a b)
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact G.loopless.irrefl _ heG
      · rw [Finset.mem_singleton.mp hb'] at heG; exact absurd heG (by simp [G, z₁, z₂])
      · rw [Finset.mem_singleton.mp ha'] at heG; exact absurd heG (by simp [G, z₁, z₂])
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at heG
        exact G.loopless.irrefl _ heG
  have hG'_adj : ∀ a b : V, G'.Adj a b ↔ G.Adj a b ∨ s(a, b) ∈ Eadd := fun a b ↦ by
    simp only [G', hEdel_eq, SimpleGraph.fromEdgeSet_empty, sdiff_bot, sup_adj,
      SimpleGraph.fromEdgeSet_adj]
    refine or_congr_right ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
    intro hab
    rw [show Eadd = {s(v₁, z) | z ∈ Y.filter (G.Adj v₂) \ Y.filter (G.Adj v₁)} ∪
      {s(u, z) | z ∈ YH} from rfl] at h
    rcases h with ⟨z, hz, heq⟩ | ⟨z, hz, heq⟩
    · have hzY : z ∈ Y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1
      have hv₁z : v₁ ≠ z := fun eq ↦ (Finset.mem_sdiff.mp hzY).2
        (Finset.mem_insert_of_mem (eq ▸ hv₁X))
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hab (by simp [hv₁z, hv₁z.symm])
    · have hzY : z ∈ Y := (hY_eq ▸ hYH_eq) ▸ hz
      have huz : u ≠ z := fun eq ↦ (Finset.mem_sdiff.mp hzY).2 (eq ▸ Finset.mem_insert_self _ _)
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hab (by simp [huz, huz.symm])
  have hu_z1 : G'.Adj u z₁ := (hG'_adj u z₁).mpr (Or.inr (Or.inr
    ⟨z₁, hYH_eq ▸ Finset.mem_insert_self _ _, rfl⟩))
  have hu_z2 : G'.Adj u z₂ := (hG'_adj u z₂).mpr (Or.inr (Or.inr
    ⟨z₂, hYH_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩))
  have hnd : [u, z₁, v₁, z₂, v₂].Nodup := by dsimp [u, z₁, v₁, z₂, v₂]; decide
  refine ⟨hcard, hDCC1, hconn, hcut, ⟨x, hx_pos, hx_eig, hmax_x, hv21⟩,
    hX0_eq, hX1_eq, (by simp), ?_⟩
  exact hasDCC1_cycle5 hnd hu_z1
    ((hG'_adj z₁ v₁).mpr (Or.inl (by simp [G, v₁, z₁])))
    ((hG'_adj v₁ z₂).mpr (Or.inl (by simp [G, v₁, z₂])))
    ((hG'_adj z₂ v₂).mpr (Or.inl (by simp [G, v₂, z₂])))
    ((hG'_adj v₂ u).mpr (Or.inl (by simp [G, u, v₂])))
    ((hG'_adj u v₁).mpr (Or.inl (by simp [G, u, v₁])))
    hu_z2

end Case31K2Counterexample

end Papers.arxiv_2406_17820

end
