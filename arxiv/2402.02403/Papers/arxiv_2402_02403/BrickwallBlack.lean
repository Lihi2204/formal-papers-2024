module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02403.BrickwallGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brick Wall Black-Vertex Routing (Eq. `eq:brackwall-black`)

This module proves Eq. (`eq:brackwall-black`) of arXiv:2402.02403:

* `liftBlackPerm`: lifts a 2D grid permutation to a black-only brick-wall permutation.
* `routingDist_brickwall_black`: `rt(Brickwall, σ) ≤ 30 * (b₁ + b₂) * (n₁ + b₂ * n₂)` for every
  black-only permutation `σ`.
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset

/-! ### Eq. (`eq:brackwall-black`): Routing Black-Only Permutations via 2D Grid Simulation -/

/-- Lift a permutation `ρ` on the 2D grid `Fin (n₁ + 1) × Fin (n₂ * (b₂ - 1) + 1)` to a black-only
permutation on `BrickwallVertex n₁ n₂ b₁ b₂` (fixing all red vertices). -/
def liftBlackPerm {n₁ n₂ b₁ b₂ : ℕ}
    (ρ : Equiv.Perm (Fin (n₁ + 1) × Fin (n₂ * (b₂ - 1) + 1))) :
    Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂) where
  toFun
    | .black r c => .black (ρ (r, c)).1 (ρ (r, c)).2
    | .redEven ℓ j t => .redEven ℓ j t
    | .redOdd ℓ j t => .redOdd ℓ j t
  invFun
    | .black r c => .black (ρ⁻¹ (r, c)).1 (ρ⁻¹ (r, c)).2
    | .redEven ℓ j t => .redEven ℓ j t
    | .redOdd ℓ j t => .redOdd ℓ j t
  left_inv v := by cases v <;> simp
  right_inv v := by cases v <;> simp

/-- A vertical partner `(r', c)` of a black vertex `(r, c)` on a C-path lies on the same C-path. -/
private theorem cPathFun_vert_mem {n₁ n₂ b₁ b₂ : ℕ}
    {rTop rBot : Fin (n₁ + 1)} {cWall : ℕ} {goRight : Bool}
    {redOf : Fin (b₁ - 2) → BrickwallVertex n₁ n₂ b₁ b₂}
    (hred : ∀ t, (redOf t).isBlack = false)
    {hcBound : ∀ d ≤ (b₂ - 1) / 2,
      (if goRight then cWall + d else cWall - d) < n₂ * (b₂ - 1) + 1}
    {r r' : Fin (n₁ + 1)} {c : Fin (n₂ * (b₂ - 1) + 1)}
    (hmem : ∃ i, cPathFun rTop rBot cWall goRight redOf hcBound i = BrickwallVertex.black r c)
    (hrr' : r = rTop ∧ r' = rBot ∨ r = rBot ∧ r' = rTop) :
    ∃ i, cPathFun rTop rBot cWall goRight redOf hcBound i = BrickwallVertex.black r' c := by
  rcases hmem with ⟨i, hi⟩
  by_cases h1 : i.1 ≤ (b₂ - 1) / 2
  · rw [cPathFun_of_le h1] at hi
    rcases BrickwallVertex.black.inj hi with ⟨hrEq, hcEq⟩
    rcases hrr' with ⟨h1', rfl⟩ | ⟨h1', rfl⟩
    · refine ⟨⟨(b₂ - 1) / 2 + 1 + (b₁ - 2) + ((b₂ - 1) / 2 - i.1), by omega⟩, ?_⟩
      have hn1 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) + ((b₂ - 1) / 2 - i.1) ≤ (b₂ - 1) / 2) :=
        by omega
      have hn2 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) + ((b₂ - 1) / 2 - i.1) <
          (b₂ - 1) / 2 + 1 + (b₁ - 2)) := by omega
      rw [cPathFun_of_ge hn1 hn2]
      dsimp only
      congr 1; ext; dsimp; rw [← hcEq]; cases goRight <;> (dsimp; omega)
    · refine ⟨i, ?_⟩
      rw [cPathFun_of_le h1]
      congr 1
  · by_cases h2 : i.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2)
    · rw [cPathFun_of_mid h1 h2] at hi
      exfalso
      have hbl := congrArg BrickwallVertex.isBlack hi
      rw [hred, BrickwallVertex.isBlack_black] at hbl
      cases hbl
    · rw [cPathFun_of_ge h1 h2] at hi
      dsimp only at hi
      rcases BrickwallVertex.black.inj hi with ⟨hrEq, hcEq⟩
      rcases hrr' with ⟨h1', rfl⟩ | ⟨h1', rfl⟩
      · refine ⟨i, ?_⟩
        rw [cPathFun_of_ge h1 h2]
        dsimp only
        congr 1
      · let d := i.1 - ((b₂ - 1) / 2 + 1 + (b₁ - 2))
        refine ⟨⟨(b₂ - 1) / 2 - d, by omega⟩, ?_⟩
        have hy1 : (b₂ - 1) / 2 - d ≤ (b₂ - 1) / 2 := by omega
        rw [cPathFun_of_le hy1]
        congr 1; ext; dsimp; rw [← hcEq]
        have hd : (b₂ - 1) / 2 - ((b₂ - 1) / 2 - d) = d := by omega
        cases goRight <;> (dsimp; rw [hd])

/-- Simulate a single 2D-grid `MatchingStep` on `brickwallGraph` in at most `1 + 4 * (b₁ + b₂)`
rounds by one horizontal matching step plus four pairwise-disjoint C-path vertical phases. -/
private theorem sim_grid_matchingStep {n₁ n₂ b₁ b₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂)
    (m : MatchingStep (pathGraph (n₁ + 1) □ pathGraph (n₂ * (b₂ - 1) + 1))) :
    routingDist (brickwallGraph n₁ n₂ b₁ b₂) (liftBlackPerm m.perm) ≤ 1 + 4 * (b₁ + b₂) := by
  classical
  let h := (b₂ - 1) / 2
  have h2h : 2 * h = b₂ - 1 := by rcases hodd with ⟨k, rfl⟩; dsimp [h]; omega
  have hpos : 1 ≤ h := by omega
  have hW : n₂ * (b₂ - 1) = 2 * n₂ * h := by
    calc n₂ * (b₂ - 1) = n₂ * (2 * h) := by rw [← h2h]
      _ = 2 * n₂ * h := by ring
  -- Assign each vertical grid edge `(r, c) ↔ (r+1, c)` in `m` a class `vclass r c : Fin 4`
  let vclass (rMin c : ℕ) : Fin 4 :=
    if rMin % 2 = 0 then
      if c < 2 * n₂ * h ∧ (c / h) % 2 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    else
      if c < 2 * n₂ * h ∧ (c / h) % 2 = 0 then ⟨2, by omega⟩ else ⟨3, by omega⟩
  -- Horizontal part `mH` (1 round)
  let fH : BrickwallVertex n₁ n₂ b₁ b₂ → BrickwallVertex n₁ n₂ b₁ b₂
    | .black r c =>
      if (m.perm (r, c)).1 = r then .black r (m.perm (r, c)).2 else .black r c
    | v => v
  have hfH_inv : Function.Involutive fH := by
    intro v
    cases v with
    | black r c =>
      by_cases hr : (m.perm (r, c)).1 = r
      · have heq : (r, (m.perm (r, c)).2) = m.perm (r, c) := Prod.ext hr.symm rfl
        have hr' : (m.perm (r, (m.perm (r, c)).2)).1 = r := by rw [heq, m.perm_perm]
        simp only [fH, hr, ite_true, hr']
        rw [heq, m.perm_perm]
      · simp [fH, hr]
    | redEven _ _ _ => rfl
    | redOdd _ _ _ => rfl
  let stepH : MatchingStep (brickwallGraph n₁ n₂ b₁ b₂) :=
    { perm := hfH_inv.toPerm fH
      mul_self := by ext v; exact hfH_inv v
      adj_of_ne := by
        intro v hne
        change (brickwallGraph n₁ n₂ b₁ b₂).Adj v (fH v)
        change fH v ≠ v at hne
        cases v with
        | black r c =>
          simp only [fH] at hne ⊢
          split_ifs at hne ⊢ with hr
          · have hmne : m.perm (r, c) ≠ (r, c) := fun h ↦ hne (by simp [h])
            have hadj := m.adj_of_ne (r, c) hmne
            rcases hadj with ⟨hrow, _⟩ | ⟨hcol, _⟩
            · exfalso; rw [hr] at hrow
              exact (pathGraph (n₁ + 1)).loopless.irrefl r hrow
            · rw [SimpleGraph.pathGraph_adj] at hcol
              exact brickwall_adj_horiz r c (m.perm (r, c)).2 hcol
          · exact absurd rfl hne
        | redEven _ _ _ => exact absurd rfl hne
        | redOdd _ _ _ => exact absurd rfl hne }
  -- Vertical part for each class `idx : Fin 4`
  let isVertClass (idx : Fin 4) (r : Fin (n₁ + 1)) (c : Fin (n₂ * (b₂ - 1) + 1)) : Prop :=
    (m.perm (r, c)).2 = c ∧ (m.perm (r, c)).1 ≠ r ∧
      vclass (min r.1 (m.perm (r, c)).1.1) c.1 = idx
  have hisVert_symm : ∀ idx r c,
      isVertClass idx r c →
        isVertClass idx (m.perm (r, c)).1 c := by
    intro idx r c ⟨hc, hr, hcl⟩
    have heq : ((m.perm (r, c)).1, c) = m.perm (r, c) := Prod.ext rfl hc.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [heq, m.perm_perm]
    · rw [heq, m.perm_perm]; exact hr.symm
    · rw [heq, m.perm_perm, min_comm]; exact hcl
  let σV (idx : Fin 4) : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂) :=
    let g : BrickwallVertex n₁ n₂ b₁ b₂ → BrickwallVertex n₁ n₂ b₁ b₂
      | .black r c => if isVertClass idx r c then .black (m.perm (r, c)).1 c else .black r c
      | v => v
    have hg_inv : Function.Involutive g := by
      intro v
      cases v with
      | black r c =>
        by_cases hv : isVertClass idx r c
        · have hv' := hisVert_symm idx r c hv
          have heq : ((m.perm (r, c)).1, c) = m.perm (r, c) := Prod.ext rfl hv.1.symm
          simp only [g, hv, hv', ite_true]
          rw [heq, m.perm_perm]
        · simp [g, hv]
      | redEven _ _ _ => rfl
      | redOdd _ _ _ => rfl
    hg_inv.toPerm g
  have hσV_black : ∀ idx r c, σV idx (.black r c) =
      if isVertClass idx r c then .black (m.perm (r, c)).1 c else .black r c := by
    intro idx r c; rfl
  have hσV_redEven : ∀ idx ℓ j t, σV idx (.redEven ℓ j t) = .redEven ℓ j t := by
    intro idx ℓ j t; rfl
  have hσV_redOdd : ∀ idx ℓ j t, σV idx (.redOdd ℓ j t) = .redOdd ℓ j t := by
    intro idx ℓ j t; rfl
  have hM_eq : 2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2) - 1 + 1 =
      2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2) := by omega
  -- Every `σV idx` is preserved by `brickwallCPaths idx` and fixed outside it!
  have hσV_dist : ∀ idx : Fin 4,
      routingDist (brickwallGraph n₁ n₂ b₁ b₂) (σV idx) ≤ b₁ + b₂ := by
    intro idx
    refine routingDist_le_of_disjoint_paths (brickwallCPaths hb₁ hb₂ hodd idx)
      (brickwallCPaths_len hb₁ hb₂ hodd idx)
      (brickwallCPaths_pairwise_disjoint hb₁ hb₂ hodd idx)
      (σV idx) ?_ ?_
    · -- Preserves each C-path in `brickwallCPaths idx`
      intro s hs w
      -- Check whether `σV idx (s.2.1 w) = s.2.1 w` (trivial) or it's a vertical swap in `idx`!
      by_cases hfix_w : σV idx (s.2.1 w) = s.2.1 w
      · rw [hfix_w]; exact ⟨w, rfl⟩
      · -- `s.2.1 w` must be `.black r c` with `isVertClass idx r c`, and `(m.perm (r, c)).1` is
        -- the adjacent row (`r ± 1`), so `((m.perm (r, c)).1, c)` is the vertical partner on the
        -- EXACT SAME C-path `s`!
        have hrange_eq : ∀ {M₁ M₂ : ℕ} (hEq : M₁ = M₂)
            (φ : pathGraph M₂ →g brickwallGraph n₁ n₂ b₁ b₂),
            Set.range (hEq ▸ φ : pathGraph M₁ →g brickwallGraph n₁ n₂ b₁ b₂) = Set.range φ := by
          intro M₁ M₂ hEq φ; subst hEq; rfl
        -- Apply `cPathFun_vert_mem` in all 4 classes
        cases hv : s.2.1 w with
        | redEven ℓ j t => exfalso; exact hfix_w (by rw [hv, hσV_redEven])
        | redOdd ℓ j t => exfalso; exact hfix_w (by rw [hv, hσV_redOdd])
        | black r c =>
          have hisV : isVertClass idx r c := by
            by_contra hnot
            exact hfix_w (by rw [hv, hσV_black, ite_eq_right hnot])
          have hσval : σV idx (.black r c) = .black (m.perm (r, c)).1 c := by
            rw [hσV_black, ite_eq_left hisV]
          rw [hσval]
          have hmne : m.perm (r, c) ≠ (r, c) := fun h ↦ hisV.2.1 (congrArg Prod.fst h)
          have hadj := m.adj_of_ne (r, c) hmne
          have hrow_adj : (pathGraph (n₁ + 1)).Adj r (m.perm (r, c)).1 := by
            rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact h1
            · exfalso
              have hc_eq : (m.perm (r, c)).2 = c := hisV.1
              rw [hc_eq] at h2
              exact (pathGraph (n₂ * (b₂ - 1) + 1)).loopless.irrefl c h2
          rw [SimpleGraph.pathGraph_adj] at hrow_adj
          -- In each of the 4 classes, `(r, (m.perm (r, c)).1)` matches `{rTop, rBot}` of `s`!
          have hmem_s : BrickwallVertex.black r c ∈ Set.range s.2.1 := ⟨w, hv⟩
          fin_cases idx
          · dsimp only at hs
            rw [brickwallCPaths_zero] at hs
            rcases List.mem_map.mp hs with ⟨⟨ℓ, j⟩, _, rfl⟩
            rw [hrange_eq hM_eq] at hmem_s ⊢
            rcases hmem_s with ⟨i, hi⟩
            rw [(evenRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2] at hi
            rcases mem_range_cPathFun ⟨i, hi⟩ with ⟨_, _, hEq, hr_in, _⟩ | ⟨t, ht⟩
            · rcases BrickwallVertex.black.inj hEq with ⟨rfl, rfl⟩
              have hmin_ev : min r.1 (m.perm (r, c)).1.1 % 2 = 0 := by
                have hcl := hisV.2.2
                simp only [vclass] at hcl
                split_ifs at hcl with hev <;> first | exact hev | (simp [Fin.ext_iff] at hcl)
              obtain ⟨i', hi'⟩ :=
                cPathFun_vert_mem (r' := (m.perm (r, c)).1)
                  (fun t ↦ BrickwallVertex.isBlack_redEven _ _ t) ⟨i, hi⟩ (by
                  rcases hr_in with rfl | rfl <;> rcases hrow_adj with h1 | h2
                  · left; exact ⟨rfl, Fin.ext (by dsimp at h1 ⊢; omega)⟩
                  · exfalso; dsimp at h2 hmin_ev; omega
                  · exfalso; dsimp at h1 hmin_ev; omega
                  · right; exact ⟨rfl, Fin.ext (by dsimp at h2 ⊢; omega)⟩)
              exact ⟨i', ((evenRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2 i').trans hi'⟩
            · cases ht
          · dsimp only at hs
            rw [brickwallCPaths_one] at hs
            rcases List.mem_map.mp hs with ⟨⟨ℓ, j⟩, _, rfl⟩
            rw [hrange_eq hM_eq] at hmem_s ⊢
            rcases hmem_s with ⟨i, hi⟩
            rw [(evenLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2] at hi
            rcases mem_range_cPathFun ⟨i, hi⟩ with ⟨_, _, hEq, hr_in, _⟩ | ⟨t, ht⟩
            · rcases BrickwallVertex.black.inj hEq with ⟨rfl, rfl⟩
              have hmin_ev : min r.1 (m.perm (r, c)).1.1 % 2 = 0 := by
                have hcl := hisV.2.2
                simp only [vclass] at hcl
                split_ifs at hcl with hev <;> first | exact hev | (simp [Fin.ext_iff] at hcl)
              obtain ⟨i', hi'⟩ :=
                cPathFun_vert_mem (r' := (m.perm (r, c)).1)
                  (fun t ↦ BrickwallVertex.isBlack_redEven _ _ t) ⟨i, hi⟩ (by
                  rcases hr_in with rfl | rfl <;> rcases hrow_adj with h1 | h2
                  · left; exact ⟨rfl, Fin.ext (by dsimp at h1 ⊢; omega)⟩
                  · exfalso; dsimp at h2 hmin_ev; omega
                  · exfalso; dsimp at h1 hmin_ev; omega
                  · right; exact ⟨rfl, Fin.ext (by dsimp at h2 ⊢; omega)⟩)
              exact ⟨i', ((evenLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2 i').trans hi'⟩
            · cases ht
          · dsimp only at hs
            rw [brickwallCPaths_two] at hs
            rcases List.mem_map.mp hs with ⟨⟨ℓ, j⟩, _, rfl⟩
            rw [hrange_eq hM_eq] at hmem_s ⊢
            rcases hmem_s with ⟨i, hi⟩
            rw [(oddLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2] at hi
            rcases mem_range_cPathFun ⟨i, hi⟩ with ⟨_, _, hEq, hr_in, _⟩ | ⟨t, ht⟩
            · rcases BrickwallVertex.black.inj hEq with ⟨rfl, rfl⟩
              have hmin_od : min r.1 (m.perm (r, c)).1.1 % 2 = 1 := by
                have hcl := hisV.2.2
                simp only [vclass] at hcl
                split_ifs at hcl with hev <;> first | omega | (simp [Fin.ext_iff] at hcl)
              obtain ⟨i', hi'⟩ :=
                cPathFun_vert_mem (r' := (m.perm (r, c)).1)
                  (fun t ↦ BrickwallVertex.isBlack_redOdd _ _ t) ⟨i, hi⟩ (by
                  rcases hr_in with rfl | rfl <;> rcases hrow_adj with h1 | h2
                  · left; exact ⟨rfl, Fin.ext (by dsimp at h1 ⊢; omega)⟩
                  · exfalso; dsimp at h2 hmin_od; omega
                  · exfalso; dsimp at h1 hmin_od; omega
                  · right; exact ⟨rfl, Fin.ext (by dsimp at h2 ⊢; omega)⟩)
              exact ⟨i', ((oddLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2 i').trans hi'⟩
            · cases ht
          · dsimp only at hs
            rw [brickwallCPaths_three] at hs
            rcases List.mem_map.mp hs with ⟨⟨ℓ, j⟩, _, rfl⟩
            rw [hrange_eq hM_eq] at hmem_s ⊢
            rcases hmem_s with ⟨i, hi⟩
            rw [(oddRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2] at hi
            rcases mem_range_cPathFun ⟨i, hi⟩ with ⟨_, _, hEq, hr_in, _⟩ | ⟨t, ht⟩
            · rcases BrickwallVertex.black.inj hEq with ⟨rfl, rfl⟩
              have hmin_od : min r.1 (m.perm (r, c)).1.1 % 2 = 1 := by
                have hcl := hisV.2.2
                simp only [vclass] at hcl
                split_ifs at hcl with hev <;> first | omega | (simp [Fin.ext_iff] at hcl)
              obtain ⟨i', hi'⟩ :=
                cPathFun_vert_mem (r' := (m.perm (r, c)).1)
                  (fun t ↦ BrickwallVertex.isBlack_redOdd _ _ t) ⟨i, hi⟩ (by
                  rcases hr_in with rfl | rfl <;> rcases hrow_adj with h1 | h2
                  · left; exact ⟨rfl, Fin.ext (by dsimp at h1 ⊢; omega)⟩
                  · exfalso; dsimp at h2 hmin_od; omega
                  · exfalso; dsimp at h1 hmin_od; omega
                  · right; exact ⟨rfl, Fin.ext (by dsimp at h2 ⊢; omega)⟩)
              exact ⟨i', ((oddRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2 i').trans hi'⟩
            · cases ht
    · -- Outside `⋃ s ∈ brickwallCPaths idx, Set.range s.2.1`, `σV idx` fixes `v`!
      intro v hv
      cases v with
      | redEven _ _ _ => rfl
      | redOdd _ _ _ => rfl
      | black r c =>
        by_contra hne
        have hisV : isVertClass idx r c := by
          by_contra hnot; exact hne (by rw [hσV_black, ite_eq_right hnot])
        have hmne : m.perm (r, c) ≠ (r, c) := fun h ↦ hisV.2.1 (congrArg Prod.fst h)
        have hadj := m.adj_of_ne (r, c) hmne
        have hrow_adj : (pathGraph (n₁ + 1)).Adj r (m.perm (r, c)).1 := by
          rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact h1
          · exfalso
            have hc_eq : (m.perm (r, c)).2 = c := hisV.1
            rw [hc_eq] at h2
            exact (pathGraph (n₂ * (b₂ - 1) + 1)).loopless.irrefl c h2
        rw [SimpleGraph.pathGraph_adj] at hrow_adj
        set rMin := min r.1 (m.perm (r, c)).1.1
        have hrMin_lt : rMin < n₁ := by
          have := (m.perm (r, c)).1.2
          have := r.2
          rcases hrow_adj with h1 | h2 <;> omega
        have hr_pair : r.1 = rMin ∨ r.1 = rMin + 1 := by
          rcases hrow_adj with h1 | h2 <;> omega
        have hrange_eq : ∀ {M₁ M₂ : ℕ} (hEq : M₁ = M₂)
            (φ : pathGraph M₂ →g brickwallGraph n₁ n₂ b₁ b₂),
            Set.range (hEq ▸ φ : pathGraph M₁ →g brickwallGraph n₁ n₂ b₁ b₂) = Set.range φ := by
          intro M₁ M₂ hEq φ; subst hEq; rfl
        have hmem_finProd : ∀ {a b : ℕ} (x : Fin a) (y : Fin b),
            (x, y) ∈ (List.finRange a).flatMap fun x' ↦ (List.finRange b).map fun y' ↦ (x', y') :=
          fun x y ↦ List.mem_flatMap.mpr ⟨x, List.mem_finRange x,
            List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩⟩
        -- Show `.black r c` IS in one of the C-paths of `brickwallCPaths idx`!
        have hcl := hisV.2.2
        have hcv_le : c.1 ≤ 2 * n₂ * h := by have := c.2; omega
        fin_cases idx
        · -- Class 0: `rMin % 2 = 0`, `c < 2 * n₂ * h`, `(c / h) % 2 = 0`
          have hcond : rMin % 2 = 0 ∧ c.1 < 2 * n₂ * h ∧ (c.1 / h) % 2 = 0 := by
            simp only [vclass] at hcl
            split_ifs at hcl with h1 h2
            · exact ⟨h1, h2⟩
            · simp at hcl
            · simp [Fin.ext_iff] at hcl
            · simp [Fin.ext_iff] at hcl
          let ℓ : Fin ((n₁ + 1) / 2) := ⟨rMin / 2, by omega⟩
          let j : Fin n₂ := ⟨c.1 / (2 * h), by
            have : c.1 / (2 * h) < n₂ := Nat.div_lt_of_lt_mul (by linarith)
            exact this⟩
          have hrem : 2 * j.1 * h ≤ c.1 ∧ c.1 ≤ 2 * j.1 * h + h := by
            have hdiv := Nat.div_add_mod c.1 h
            have hlt := Nat.mod_lt c.1 (by omega : 0 < h)
            have hj_eq : j.1 = (c.1 / h) / 2 := by
              change c.1 / (2 * h) = (c.1 / h) / 2
              rw [Nat.mul_comm 2 h, ← Nat.div_div_eq_div_mul]
            have hq : 2 * ((c.1 / h) / 2) = c.1 / h := by omega
            have hmul : 2 * j.1 * h = h * (c.1 / h) := by
              rw [hj_eq, show 2 * (c.1 / h / 2) * h = (2 * (c.1 / h / 2)) * h from rfl, hq,
                Nat.mul_comm]
            omega
          refine hv _ (List.mem_map.mpr ⟨(ℓ, j), hmem_finProd ℓ j, rfl⟩) ?_
          rw [hrange_eq hM_eq]
          set d := c.1 - 2 * j.1 * h
          rcases hr_pair with hr0 | hr1
          · refine ⟨⟨(b₂ - 1) / 2 - d, by omega⟩, ?_⟩
            rw [(evenRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2]
            have hy1 : (b₂ - 1) / 2 - d ≤ (b₂ - 1) / 2 := by omega
            rw [cPathFun_of_le hy1]
            congr 1 <;> (ext; dsimp [ℓ, d, h] at hrem ⊢; omega)
          · refine ⟨⟨(b₂ - 1) / 2 + 1 + (b₁ - 2) + d, by omega⟩, ?_⟩
            rw [(evenRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2]
            have hn1 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) + d ≤ (b₂ - 1) / 2) := by omega
            have hn2 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) + d < (b₂ - 1) / 2 + 1 + (b₁ - 2)) :=
              by omega
            rw [cPathFun_of_ge hn1 hn2]
            dsimp only
            congr 1 <;> (ext; dsimp [ℓ, d, h] at hrem ⊢; omega)
        · -- Class 1: `rMin % 2 = 0`, `¬ (c < 2 * n₂ * h ∧ (c / h) % 2 = 0)`
          have hcond : rMin % 2 = 0 ∧ ¬ (c.1 < 2 * n₂ * h ∧ (c.1 / h) % 2 = 0) := by
            simp only [vclass] at hcl
            split_ifs at hcl with h1 h2
            · simp at hcl
            · exact ⟨h1, h2⟩
            · simp [Fin.ext_iff] at hcl
            · simp [Fin.ext_iff] at hcl
          have hc_pos : 0 < c.1 := by
            by_contra h0
            have hc0 : c.1 = 0 := by omega
            exact hcond.2 ⟨by nlinarith, by simp [hc0]⟩
          let ℓ : Fin ((n₁ + 1) / 2) := ⟨rMin / 2, by omega⟩
          let j : Fin n₂ := ⟨(c.1 - 1) / (2 * h), by
            exact Nat.div_lt_of_lt_mul (by
              have : 2 * h * n₂ = 2 * n₂ * h := by ring
              omega)⟩
          have hrem : 2 * (j.1 + 1) * h - h ≤ c.1 ∧ c.1 ≤ 2 * (j.1 + 1) * h := by
            by_cases htop : c.1 = 2 * n₂ * h
            · have hj_eq : j.1 = n₂ - 1 := by
                change (c.1 - 1) / (2 * h) = n₂ - 1
                have hmul : 2 * n₂ * h = 2 * h * (n₂ - 1) + 2 * h := by
                  cases n₂ with | zero => omega | succ m => simp; ring
                have hsub : c.1 - 1 = 2 * h * (n₂ - 1) + (2 * h - 1) := by omega
                rw [hsub, Nat.mul_add_div (by omega : 0 < 2 * h),
                  Nat.div_eq_of_lt (by omega : 2 * h - 1 < 2 * h)]
                omega
              have : j.1 + 1 = n₂ := by omega
              rw [this]; omega
            · have hclt : c.1 < 2 * n₂ * h := by omega
              have hq_odd : (c.1 / h) % 2 = 1 := by
                have := hcond.2; omega
              have hdiv := Nat.div_add_mod c.1 h
              have hlt := Nat.mod_lt c.1 (by omega : 0 < h)
              have hj_eq : j.1 = (c.1 / h) / 2 := by
                change (c.1 - 1) / (2 * h) = (c.1 / h) / 2
                have h1 : (c.1 / h) = 2 * ((c.1 / h) / 2) + 1 := by omega
                have hmulA : (c.1 / h / 2) * (2 * h) + h = h * (c.1 / h) := by
                  conv_rhs => rw [h1]
                  ring
                have hmulB : (c.1 / h / 2 + 1) * (2 * h) = h * (c.1 / h) + h := by
                  conv_rhs => rw [h1]
                  ring
                have hlo : (c.1 / h / 2) * (2 * h) ≤ c.1 - 1 := by omega
                have hhi : c.1 - 1 < (c.1 / h / 2 + 1) * (2 * h) := by omega
                have hge : c.1 / h / 2 ≤ (c.1 - 1) / (2 * h) :=
                  (Nat.le_div_iff_mul_le (by omega : 0 < 2 * h)).mpr hlo
                have hlt2 : (c.1 - 1) / (2 * h) < c.1 / h / 2 + 1 :=
                  Nat.div_lt_of_lt_mul (by linarith)
                omega
              have hq : 2 * j.1 + 1 = c.1 / h := by omega
              have hmul1 : (2 * j.1 + 1) * h = h * (c.1 / h) := by rw [hq, Nat.mul_comm]
              have hmul2 : 2 * (j.1 + 1) * h = (2 * j.1 + 1) * h + h := by ring
              omega
          refine hv _ (List.mem_map.mpr ⟨(ℓ, j), hmem_finProd ℓ j, rfl⟩) ?_
          rw [hrange_eq hM_eq]
          set d := 2 * (j.1 + 1) * h - c.1
          rcases hr_pair with hr0 | hr1
          · refine ⟨⟨(b₂ - 1) / 2 - d, by omega⟩, ?_⟩
            rw [(evenLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2]
            have hy1 : (b₂ - 1) / 2 - d ≤ (b₂ - 1) / 2 := by omega
            rw [cPathFun_of_le hy1]
            congr 1 <;> (ext; dsimp [ℓ, d, h] at hrem ⊢; omega)
          · refine ⟨⟨(b₂ - 1) / 2 + 1 + (b₁ - 2) + d, by omega⟩, ?_⟩
            rw [(evenLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2]
            have hn1 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) + d ≤ (b₂ - 1) / 2) := by omega
            have hn2 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) + d < (b₂ - 1) / 2 + 1 + (b₁ - 2)) :=
              by omega
            rw [cPathFun_of_ge hn1 hn2]
            dsimp only
            congr 1 <;> (ext; dsimp [ℓ, d, h] at hrem ⊢; omega)
        · -- Class 2: `rMin % 2 = 1`, `c < 2 * n₂ * h ∧ (c / h) % 2 = 0`
          have hcond : rMin % 2 = 1 ∧ c.1 < 2 * n₂ * h ∧ (c.1 / h) % 2 = 0 := by
            simp only [vclass] at hcl
            split_ifs at hcl with h1 h2 h3
            · simp [Fin.ext_iff] at hcl
            · simp [Fin.ext_iff] at hcl
            · exact ⟨by omega, h3⟩
            · simp [Fin.ext_iff] at hcl
          let ℓ : Fin (n₁ / 2) := ⟨(rMin - 1) / 2, by omega⟩
          let j : Fin n₂ := ⟨c.1 / (2 * h), Nat.div_lt_of_lt_mul (by linarith)⟩
          have hrem : (2 * j.1 + 1) * h - h ≤ c.1 ∧ c.1 ≤ (2 * j.1 + 1) * h := by
            have hdiv := Nat.div_add_mod c.1 h
            have hlt := Nat.mod_lt c.1 (by omega : 0 < h)
            have hj_eq : j.1 = (c.1 / h) / 2 := by
              change c.1 / (2 * h) = (c.1 / h) / 2
              rw [Nat.mul_comm 2 h, ← Nat.div_div_eq_div_mul]
            have hq : 2 * j.1 = c.1 / h := by omega
            have hmul1 : 2 * j.1 * h = h * (c.1 / h) := by rw [hq, Nat.mul_comm]
            have hmul2 : (2 * j.1 + 1) * h = 2 * j.1 * h + h := by ring
            omega
          refine hv _ (List.mem_map.mpr ⟨(ℓ, j), hmem_finProd ℓ j, rfl⟩) ?_
          rw [hrange_eq hM_eq]
          set d := (2 * j.1 + 1) * h - c.1
          rcases hr_pair with hr0 | hr1
          · refine ⟨⟨(b₂ - 1) / 2 - d, by omega⟩, ?_⟩
            rw [(oddLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2]
            have hy1 : (b₂ - 1) / 2 - d ≤ (b₂ - 1) / 2 := by omega
            rw [cPathFun_of_le hy1]
            congr 1 <;> (ext; dsimp [ℓ, d, h] at hrem ⊢; omega)
          · refine ⟨⟨(b₂ - 1) / 2 + 1 + (b₁ - 2) + d, by omega⟩, ?_⟩
            rw [(oddLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2]
            have hn1 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) + d ≤ (b₂ - 1) / 2) := by omega
            have hn2 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) + d < (b₂ - 1) / 2 + 1 + (b₁ - 2)) :=
              by omega
            rw [cPathFun_of_ge hn1 hn2]
            dsimp only
            congr 1 <;> (ext; dsimp [ℓ, d, h] at hrem ⊢; omega)
        · -- Class 3: `rMin % 2 = 1`, `¬ (c < 2 * n₂ * h ∧ (c / h) % 2 = 0)`
          have hcond : rMin % 2 = 1 ∧ ¬ (c.1 < 2 * n₂ * h ∧ (c.1 / h) % 2 = 0) := by
            simp only [vclass] at hcl
            split_ifs at hcl with h1 h2 h3
            · simp [Fin.ext_iff] at hcl
            · simp [Fin.ext_iff] at hcl
            · simp [Fin.ext_iff] at hcl
            · exact ⟨by omega, h3⟩
          have hc_pos : 0 < c.1 := by
            by_contra h0
            have hc0 : c.1 = 0 := by omega
            exact hcond.2 ⟨by nlinarith, by simp [hc0]⟩
          let ℓ : Fin (n₁ / 2) := ⟨(rMin - 1) / 2, by omega⟩
          let j : Fin n₂ := ⟨(c.1 - 1) / (2 * h), Nat.div_lt_of_lt_mul (by
            have : 2 * h * n₂ = 2 * n₂ * h := by ring
            omega)⟩
          have hrem : (2 * j.1 + 1) * h ≤ c.1 ∧ c.1 ≤ (2 * j.1 + 1) * h + h := by
            by_cases htop : c.1 = 2 * n₂ * h
            · have hj_eq : j.1 = n₂ - 1 := by
                change (c.1 - 1) / (2 * h) = n₂ - 1
                have hmul : 2 * n₂ * h = 2 * h * (n₂ - 1) + 2 * h := by
                  cases n₂ with | zero => omega | succ m => simp; ring
                have hsub : c.1 - 1 = 2 * h * (n₂ - 1) + (2 * h - 1) := by omega
                rw [hsub, Nat.mul_add_div (by omega : 0 < 2 * h),
                  Nat.div_eq_of_lt (by omega : 2 * h - 1 < 2 * h)]
                omega
              have h2j : 2 * (j.1 + 1) = 2 * n₂ := by omega
              have : (2 * j.1 + 1) * h + h = 2 * (j.1 + 1) * h := by ring
              rw [h2j] at this
              omega
            · have hclt : c.1 < 2 * n₂ * h := by omega
              have hq_odd : (c.1 / h) % 2 = 1 := by have := hcond.2; omega
              have hdiv := Nat.div_add_mod c.1 h
              have hlt := Nat.mod_lt c.1 (by omega : 0 < h)
              have hj_eq : j.1 = (c.1 / h) / 2 := by
                change (c.1 - 1) / (2 * h) = (c.1 / h) / 2
                have h1 : (c.1 / h) = 2 * ((c.1 / h) / 2) + 1 := by omega
                have hmulA : (c.1 / h / 2) * (2 * h) + h = h * (c.1 / h) := by
                  conv_rhs => rw [h1]
                  ring
                have hmulB : (c.1 / h / 2 + 1) * (2 * h) = h * (c.1 / h) + h := by
                  conv_rhs => rw [h1]
                  ring
                have hlo : (c.1 / h / 2) * (2 * h) ≤ c.1 - 1 := by omega
                have hhi : c.1 - 1 < (c.1 / h / 2 + 1) * (2 * h) := by omega
                have hge : c.1 / h / 2 ≤ (c.1 - 1) / (2 * h) :=
                  (Nat.le_div_iff_mul_le (by omega : 0 < 2 * h)).mpr hlo
                have hlt2 : (c.1 - 1) / (2 * h) < c.1 / h / 2 + 1 :=
                  Nat.div_lt_of_lt_mul (by linarith)
                omega
              have hq : 2 * j.1 + 1 = c.1 / h := by omega
              have hmul1 : (2 * j.1 + 1) * h = h * (c.1 / h) := by rw [hq, Nat.mul_comm]
              omega
          refine hv _ (List.mem_map.mpr ⟨(ℓ, j), hmem_finProd ℓ j, rfl⟩) ?_
          rw [hrange_eq hM_eq]
          set d := c.1 - (2 * j.1 + 1) * h
          rcases hr_pair with hr0 | hr1
          · refine ⟨⟨(b₂ - 1) / 2 - d, by omega⟩, ?_⟩
            rw [(oddRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2]
            have hy1 : (b₂ - 1) / 2 - d ≤ (b₂ - 1) / 2 := by omega
            rw [cPathFun_of_le hy1]
            congr 1 <;> (ext; dsimp [ℓ, d, h] at hrem ⊢; omega)
          · refine ⟨⟨(b₂ - 1) / 2 + 1 + (b₁ - 2) + d, by omega⟩, ?_⟩
            rw [(oddRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j).2.2]
            have hn1 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) + d ≤ (b₂ - 1) / 2) := by omega
            have hn2 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) + d < (b₂ - 1) / 2 + 1 + (b₁ - 2)) :=
              by omega
            rw [cPathFun_of_ge hn1 hn2]
            dsimp only
            congr 1 <;> (ext; dsimp [ℓ, d, h] at hrem ⊢; omega)
  -- Product `stepH.perm * σV 0 * σV 1 * σV 2 * σV 3 = liftBlackPerm m.perm`!
  have hprod :
      σV ⟨3, by omega⟩ * σV ⟨2, by omega⟩ * σV ⟨1, by omega⟩ * σV ⟨0, by omega⟩ * stepH.perm =
        liftBlackPerm m.perm := by
    ext v
    cases v with
    | redEven ℓ j t =>
      simp only [Equiv.Perm.mul_apply, liftBlackPerm, Equiv.coe_fn_mk]
      rfl
    | redOdd ℓ j t =>
      simp only [Equiv.Perm.mul_apply, liftBlackPerm, Equiv.coe_fn_mk]
      rfl
    | black r c =>
      simp only [Equiv.Perm.mul_apply, liftBlackPerm, Equiv.coe_fn_mk]
      by_cases hrow : (m.perm (r, c)).1 = r
      · -- Horizontal move (or fixed): `stepH` does it, and none of `σV i` move it!
        have hH : stepH.perm (.black r c) = .black r (m.perm (r, c)).2 := by
          change fH (.black r c) = _; simp [fH, hrow]
        have hnoV : ∀ idx : Fin 4, ¬ isVertClass idx r (m.perm (r, c)).2 := by
          intro idx ⟨_, hne, _⟩
          have heq : (r, (m.perm (r, c)).2) = m.perm (r, c) := Prod.ext hrow.symm rfl
          rw [heq, m.perm_perm] at hne
          exact hne rfl
        rw [hH]
        simp only [hσV_black, ite_eq_right (hnoV _), hrow]
      · -- Vertical move: `stepH` fixes it, and the unique `idx₀ = vclass (min ...) c` moves it!
        have hH : stepH.perm (.black r c) = .black r c := by
          change fH (.black r c) = _; simp [fH, hrow]
        have hcol : (m.perm (r, c)).2 = c := by
          have hmne : m.perm (r, c) ≠ (r, c) := fun h ↦ hrow (congrArg Prod.fst h)
          rcases m.adj_of_ne (r, c) hmne with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2.symm
          · exact absurd h2.symm hrow
        set idx₀ := vclass (min r.1 (m.perm (r, c)).1.1) c.1
        have his0 : isVertClass idx₀ r c := ⟨hcol, hrow, rfl⟩
        have hnot_other : ∀ idx : Fin 4, idx ≠ idx₀ →
            ¬ isVertClass idx r c ∧ ¬ isVertClass idx (m.perm (r, c)).1 c := by
          intro idx hne
          refine ⟨fun h ↦ hne h.2.2.symm, fun h ↦ ?_⟩
          have heq : ((m.perm (r, c)).1, c) = m.perm (r, c) := Prod.ext rfl hcol.symm
          have hcl := h.2.2
          rw [heq, m.perm_perm, min_comm] at hcl
          exact hne hcl.symm
        rw [hH, hcol]
        match hidx : idx₀ with
        | ⟨0, _⟩ =>
          have h0 : isVertClass ⟨0, by omega⟩ r c := hidx ▸ his0
          have h1 := (hnot_other ⟨1, by omega⟩ (by simp)).2
          have h2 := (hnot_other ⟨2, by omega⟩ (by simp)).2
          have h3 := (hnot_other ⟨3, by omega⟩ (by simp)).2
          simp only [hσV_black, ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        | ⟨1, _⟩ =>
          have h0 := (hnot_other ⟨0, by omega⟩ (by simp)).1
          have h1 : isVertClass ⟨1, by omega⟩ r c := hidx ▸ his0
          have h2 := (hnot_other ⟨2, by omega⟩ (by simp)).2
          have h3 := (hnot_other ⟨3, by omega⟩ (by simp)).2
          simp only [hσV_black, ite_eq_right h0, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
        | ⟨2, _⟩ =>
          have h0 := (hnot_other ⟨0, by omega⟩ (by simp)).1
          have h1 := (hnot_other ⟨1, by omega⟩ (by simp)).1
          have h2 : isVertClass ⟨2, by omega⟩ r c := hidx ▸ his0
          have h3 := (hnot_other ⟨3, by omega⟩ (by simp)).2
          simp only [hσV_black, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
        | ⟨3, _⟩ =>
          have h0 := (hnot_other ⟨0, by omega⟩ (by simp)).1
          have h1 := (hnot_other ⟨1, by omega⟩ (by simp)).1
          have h2 := (hnot_other ⟨2, by omega⟩ (by simp)).1
          have h3 : isVertClass ⟨3, by omega⟩ r c := hidx ▸ his0
          simp only [hσV_black, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  have hconn := brickwallGraph_connected hn₁ hn₂ hb₁ hb₂ hodd
  have hreal : ∀ τ : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂),
      ∃ p : RoutingProtocol (brickwallGraph n₁ n₂ b₁ b₂), RoutingProtocol.perm p = τ :=
    fun τ ↦ let ⟨p, hp, _⟩ := RoutingProtocol.exists_of_connected hconn τ; ⟨p, hp⟩
  have hstepH : routingDist (brickwallGraph n₁ n₂ b₁ b₂) stepH.perm ≤ 1 :=
    (routingDist_le_of_protocol [stepH] (by simp)).trans (by simp)
  have h1 := routingDist_mul_le (hreal stepH.perm) (hreal (σV ⟨0, by omega⟩))
  have h2 := routingDist_mul_le (hreal (σV ⟨0, by omega⟩ * stepH.perm)) (hreal (σV ⟨1, by omega⟩))
  have h3 := routingDist_mul_le (hreal (σV ⟨1, by omega⟩ * (σV ⟨0, by omega⟩ * stepH.perm)))
    (hreal (σV ⟨2, by omega⟩))
  have h4 := routingDist_mul_le
    (hreal (σV ⟨2, by omega⟩ * (σV ⟨1, by omega⟩ * (σV ⟨0, by omega⟩ * stepH.perm))))
    (hreal (σV ⟨3, by omega⟩))
  have hassoc :
      σV ⟨3, by omega⟩ *
          (σV ⟨2, by omega⟩ * (σV ⟨1, by omega⟩ * (σV ⟨0, by omega⟩ * stepH.perm))) =
        liftBlackPerm m.perm := by
    simpa only [mul_assoc] using hprod
  rw [hassoc] at h4
  have d0 := hσV_dist ⟨0, by omega⟩
  have d1 := hσV_dist ⟨1, by omega⟩
  have d2 := hσV_dist ⟨2, by omega⟩
  have d3 := hσV_dist ⟨3, by omega⟩
  omega

/-- **Eq. (`eq:brackwall-black`)** of arXiv:2402.02403: every black-only permutation `σ` on
`brickwallGraph n₁ n₂ b₁ b₂` (fixing all red vertices) can be routed in at most
`30 * (b₁ + b₂) * (n₁ + b₂ * n₂)` rounds. -/
theorem routingDist_brickwall_black {n₁ n₂ b₁ b₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂)
    (σ : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂))
    (hblack : ∀ v, v.isBlack = false → σ v = v) :
    routingDist (brickwallGraph n₁ n₂ b₁ b₂) σ ≤ 30 * (b₁ + b₂) * (n₁ + b₂ * n₂) := by
  classical
  -- Extract the underlying grid permutation `ρ` on `Fin (n₁ + 1) × Fin (n₂ * (b₂ - 1) + 1)`
  have hσ_black : ∀ r c, ∃ r' c', σ (.black r c) = .black r' c' := by
    intro r c
    cases hval : σ (.black r c) with
    | black r' c' => exact ⟨r', c', rfl⟩
    | redEven ℓ j t =>
      exfalso
      have hfix := hblack (.redEven ℓ j t) (BrickwallVertex.isBlack_redEven ℓ j t)
      have := σ.injective (hval.trans hfix.symm)
      cases this
    | redOdd ℓ j t =>
      exfalso
      have hfix := hblack (.redOdd ℓ j t) (BrickwallVertex.isBlack_redOdd ℓ j t)
      have := σ.injective (hval.trans hfix.symm)
      cases this
  have hσinv_black : ∀ v, v.isBlack = false → σ⁻¹ v = v := by
    intro v hv
    apply σ.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hblack v hv]
  have hσinv_b : ∀ r c, ∃ r' c', σ⁻¹ (.black r c) = .black r' c' := by
    intro r c
    cases hval : σ⁻¹ (.black r c) with
    | black r' c' => exact ⟨r', c', rfl⟩
    | redEven ℓ j t =>
      exfalso
      have hfix := hσinv_black _ (BrickwallVertex.isBlack_redEven ℓ j t)
      have := σ⁻¹.injective (hval.trans hfix.symm)
      cases this
    | redOdd ℓ j t =>
      exfalso
      have hfix := hσinv_black _ (BrickwallVertex.isBlack_redOdd ℓ j t)
      have := σ⁻¹.injective (hval.trans hfix.symm)
      cases this
  let ρ : Equiv.Perm (Fin (n₁ + 1) × Fin (n₂ * (b₂ - 1) + 1)) :=
    { toFun := fun p ↦ ((hσ_black p.1 p.2).choose, (hσ_black p.1 p.2).choose_spec.choose)
      invFun := fun p ↦ ((hσinv_b p.1 p.2).choose, (hσinv_b p.1 p.2).choose_spec.choose)
      left_inv := fun p ↦ by
        dsimp only
        have h1 : σ (.black p.1 p.2) =
            .black (hσ_black p.1 p.2).choose (hσ_black p.1 p.2).choose_spec.choose :=
          (hσ_black p.1 p.2).choose_spec.choose_spec
        have h2 : σ⁻¹ (σ (.black p.1 p.2)) =
            .black (hσinv_b (hσ_black p.1 p.2).choose (hσ_black p.1 p.2).choose_spec.choose).choose
              (hσinv_b (hσ_black p.1 p.2).choose
                (hσ_black p.1 p.2).choose_spec.choose).choose_spec.choose :=
          (congrArg (fun x ↦ σ⁻¹ x) h1).trans (hσinv_b (hσ_black p.1 p.2).choose
            (hσ_black p.1 p.2).choose_spec.choose).choose_spec.choose_spec
        have h3 := (Equiv.symm_apply_apply σ (.black p.1 p.2)).symm.trans h2
        rcases BrickwallVertex.black.inj h3 with ⟨hr, hc⟩
        exact Prod.ext hr.symm hc.symm
      right_inv := fun p ↦ by
        dsimp only
        have h1 : σ⁻¹ (.black p.1 p.2) =
            .black (hσinv_b p.1 p.2).choose (hσinv_b p.1 p.2).choose_spec.choose :=
          (hσinv_b p.1 p.2).choose_spec.choose_spec
        have h2 : σ (σ⁻¹ (.black p.1 p.2)) =
            .black (hσ_black (hσinv_b p.1 p.2).choose (hσinv_b p.1 p.2).choose_spec.choose).choose
              (hσ_black (hσinv_b p.1 p.2).choose
                (hσinv_b p.1 p.2).choose_spec.choose).choose_spec.choose :=
          (congrArg σ h1).trans (hσ_black (hσinv_b p.1 p.2).choose
            (hσinv_b p.1 p.2).choose_spec.choose).choose_spec.choose_spec
        have h3 := (Equiv.apply_symm_apply σ (.black p.1 p.2)).symm.trans h2
        rcases BrickwallVertex.black.inj h3 with ⟨hr, hc⟩
        exact Prod.ext hr.symm hc.symm }
  have hσ_eq : σ = liftBlackPerm ρ := by
    ext v
    cases v with
    | black r c => exact (hσ_black r c).choose_spec.choose_spec
    | redEven ℓ j t => exact hblack _ (BrickwallVertex.isBlack_redEven ℓ j t)
    | redOdd ℓ j t => exact hblack _ (BrickwallVertex.isBlack_redOdd ℓ j t)
  -- Now simulate an optimal grid routing protocol for `ρ`!
  have hgrid_conn : (pathGraph (n₁ + 1) □ pathGraph (n₂ * (b₂ - 1) + 1)).Connected :=
    (pathGraph_connected (by omega)).boxProd (pathGraph_connected (by omega))
  obtain ⟨pG, hpG_len, hpG_perm⟩ := exists_protocol_eq_routingDist_of_connected hgrid_conn ρ
  have hconn := brickwallGraph_connected hn₁ hn₂ hb₁ hb₂ hodd
  have hsim_prot : ∀ q : RoutingProtocol (pathGraph (n₁ + 1) □ pathGraph (n₂ * (b₂ - 1) + 1)),
      routingDist (brickwallGraph n₁ n₂ b₁ b₂) (liftBlackPerm (RoutingProtocol.perm q)) ≤
        (1 + 4 * (b₁ + b₂)) * q.length := by
    intro q
    induction q with
    | nil =>
      have h1 : liftBlackPerm (b₁ := b₁)
          (1 : Equiv.Perm (Fin (n₁ + 1) × Fin (n₂ * (b₂ - 1) + 1))) = 1 := by
        ext v; cases v <;> rfl
      simp [h1]
    | cons m ms ih =>
      have hmul : liftBlackPerm (b₁ := b₁) (RoutingProtocol.perm (m :: ms)) =
          liftBlackPerm (b₁ := b₁) (RoutingProtocol.perm ms) *
            liftBlackPerm (b₁ := b₁) m.perm := by
        ext v
        cases v with
        | black r c => simp [liftBlackPerm, RoutingProtocol.perm_cons, Equiv.Perm.mul_apply]
        | redEven _ _ _ => rfl
        | redOdd _ _ _ => rfl
      rw [hmul, List.length_cons]
      have hre1 : ∃ p : RoutingProtocol (brickwallGraph n₁ n₂ b₁ b₂),
          RoutingProtocol.perm p = liftBlackPerm (b₁ := b₁) m.perm :=
        let ⟨p, hp, _⟩ :=
          RoutingProtocol.exists_of_connected hconn (liftBlackPerm (b₁ := b₁) m.perm)
        ⟨p, hp⟩
      have hre2 : ∃ p : RoutingProtocol (brickwallGraph n₁ n₂ b₁ b₂),
          RoutingProtocol.perm p = liftBlackPerm (b₁ := b₁) (RoutingProtocol.perm ms) :=
        let ⟨p, hp, _⟩ :=
          RoutingProtocol.exists_of_connected hconn
            (liftBlackPerm (b₁ := b₁) (RoutingProtocol.perm ms))
        ⟨p, hp⟩
      have htri := routingDist_mul_le hre1 hre2
      have hm := sim_grid_matchingStep hn₁ hn₂ hb₁ hb₂ hodd m
      nlinarith
  have hgrid_rt : pG.length ≤ 3 * (n₁ + 1 + n₂ * (b₂ - 1) + 1) := by
    have hrt := routingNumber_gridGraph_le (n₁ + 1) (n₂ * (b₂ - 1) + 1)
    have hle := routingDist_le_routingNumber (pathGraph (n₁ + 1) □ pathGraph (n₂ * (b₂ - 1) + 1)) ρ
    have hmin : min (n₁ + 1) (n₂ * (b₂ - 1) + 1) ≤ (n₁ + 1) + (n₂ * (b₂ - 1) + 1) := by omega
    have hmax : max (n₁ + 1) (n₂ * (b₂ - 1) + 1) ≤ (n₁ + 1) + (n₂ * (b₂ - 1) + 1) := by omega
    omega
  have hbound1 : routingDist (brickwallGraph n₁ n₂ b₁ b₂) σ ≤
      (1 + 4 * (b₁ + b₂)) * pG.length := by
    rw [hσ_eq, ← hpG_perm]
    exact hsim_prot pG
  have h5 : 1 + 4 * (b₁ + b₂) ≤ 5 * (b₁ + b₂) := by omega
  have h6 : 3 * (n₁ + 1 + n₂ * (b₂ - 1) + 1) ≤ 6 * (n₁ + b₂ * n₂) := by
    have hbn : 3 ≤ b₂ * n₂ := by nlinarith
    have : n₂ * (b₂ - 1) ≤ b₂ * n₂ := by
      calc n₂ * (b₂ - 1) ≤ n₂ * b₂ := Nat.mul_le_mul_left n₂ (Nat.sub_le _ _)
        _ = b₂ * n₂ := Nat.mul_comm _ _
    omega
  calc routingDist (brickwallGraph n₁ n₂ b₁ b₂) σ
      ≤ (1 + 4 * (b₁ + b₂)) * pG.length := hbound1
    _ ≤ (5 * (b₁ + b₂)) * (6 * (n₁ + b₂ * n₂)) :=
        Nat.mul_le_mul h5 (hgrid_rt.trans h6)
    _ = 30 * (b₁ + b₂) * (n₁ + b₂ * n₂) := by ring

end Papers.arxiv_2402_02403
