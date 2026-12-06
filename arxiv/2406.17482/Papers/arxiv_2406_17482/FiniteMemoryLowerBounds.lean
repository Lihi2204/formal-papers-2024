module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Rasmus Ibsen-Jensen, David
   Purser, Patrick Totzke, Pierre Vandenhove, "The Power of Counting Steps in Quantitative
   Games", arXiv:2406.17482, https://arxiv.org/abs/2406.17482. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17482.Defs
import Papers.arxiv_2406_17482.Payoffs
import Papers.arxiv_2406_17482.OpenAndUniform
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Uniformity (`fig:nonUniformPiTwo`) and Cyclic Finite-Memory Lower Bound

This module formalizes:
- **Section 6 Non-Uniformity Remark** (`fig:nonUniformPiTwo`, `main.tex:603-606, 1046-1092`):
  `tpSupGe_not_uniform_stepCounterFinMem`.
- **Lemma `lem:FMnotSufficient`** (`main.tex:338, 342, 371, 377`):
  `finMem_insufficient_mpSupGe_tpSupInf_tpSupGe`, a finitely branching 1-player arena with weights
  in `{-1, 0, 1}` where Player 1 wins `TPsupinf`, `MPsupg`, `MPsupge`, `TPsupg`, and `TPsupge`, yet
  no finite-memory strategy wins any of them.

## Main results

- `Papers.arxiv_2406_17482.tpSupGe_not_uniform_stepCounterFinMem`
- `Papers.arxiv_2406_17482.finMem_insufficient_mpSupGe_tpSupInf_tpSupGe`

## References

- Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, Pierre Vandenhove,
  *The Power of Counting Steps in Quantitative Games*, arXiv:2406.17482 (2024).
-/

public section

namespace Papers.arxiv_2406_17482

open Cslib

/-! ### Private Helpers -/

private theorem tpWord_singleton' (q : ℚ) : tpWord [q] = q := by
  simp [tpWord_eq_sum]

private theorem tpPrefix_succ (w : ωSequence ℚ) (n : ℕ) :
    tpPrefix w (n + 1) = tpPrefix w n + w n := by
  rw [tpPrefix_eq_tpWord_take, tpPrefix_eq_tpWord_take, ωSequence.take_succ', tpWord_append,
    tpWord_singleton']

private theorem not_mem_objTPsupGe_of_eventually_le {w : ωSequence ℚ} {N : ℕ} {c : ℚ}
    (hc : c < 0) (hbdd : ∀ j ≥ N, tpPrefix w j ≤ c) : w ∉ objTPsupGe := by
  intro hw
  rw [mem_objTPsupGe_iff_open] at hw
  obtain ⟨m, hm⟩ := exists_nat_gt (-(1 : ℚ) / c)
  let M : ℕ := max (max N m) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hmem := hw M hM1
  rw [mem_objTPsupGeOpen_iff] at hmem
  rcases hmem with ⟨j, hjM, htp⟩
  have hjN : N ≤ j := le_trans (le_trans (le_max_left N m) (le_max_left _ 1)) hjM
  have hjle : tpPrefix w j ≤ c := hbdd j hjN
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hmc : -(1 : ℚ) / c < (M : ℚ) := by
    have : (m : ℚ) ≤ (M : ℚ) := by
      exact_mod_cast (le_trans (le_max_right N m) (le_max_left _ 1))
    linarith
  have hneg_c : 0 < -c := by linarith
  have h1 : 1 < (M : ℚ) * (-c) := by
    have hdiv : 1 / (-c) < (M : ℚ) := by
      have : -(1 : ℚ) / c = 1 / (-c) := by ring
      rwa [← this]
    rwa [div_lt_iff₀ hneg_c] at hdiv
  have h2 : (-(1 : ℚ) / (M : ℚ)) * (M : ℚ) = -1 := by field_simp
  have h3 : (-(1 : ℚ) / (M : ℚ)) * (M : ℚ) ≤ c * (M : ℚ) :=
    mul_le_mul_of_nonneg_right (le_trans htp hjle) (le_of_lt hM_pos)
  nlinarith

private theorem not_mem_objTPsupInf_of_not_objTPsupGe {w : ωSequence ℚ}
    (h : w ∉ objTPsupGe) : w ∉ objTPsupInf := by
  intro hinf
  apply h
  rw [mem_objTPsupInf] at hinf
  rw [mem_objTPsupGe, hinf]
  exact le_top

private theorem mem_objTPsupGe_of_mem_objTPsupInf {w : ωSequence ℚ}
    (h : w ∈ objTPsupInf) : w ∈ objTPsupGe := by
  rw [mem_objTPsupInf] at h
  rw [mem_objTPsupGe, h]
  exact le_top

private theorem mem_objMPsupGe_of_mem_objTPsupInf {w : ωSequence ℚ}
    (h : w ∈ objTPsupInf) : w ∈ objMPsupGe := by
  rw [mem_objTPsupInf_iff] at h
  rw [mem_objMPsupGe_iff]
  intro m hm i hi
  rw [mem_objMPsupGeOpen_iff]
  have h1 := h 1 le_rfl i hi
  rw [mem_objTPsupInfOpen_iff] at h1
  rcases h1 with ⟨j, hij, htp⟩
  refine ⟨j, hij, ?_⟩
  rw [mpPrefix_eq]
  have hj_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hnonneg : (0 : ℚ) ≤ tpPrefix w j / (j : ℚ) :=
    div_nonneg (by push_cast at htp; linarith) (le_of_lt hj_pos)
  have hneg : -(1 : ℚ) / (m : ℚ) ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.2 (div_nonneg zero_le_one (le_of_lt hm_pos))
  exact le_trans hneg hnonneg

private theorem memory_choose_eq' {V E C M : Type*} {A : Arena V E C}
    (σ : MemoryStrategy A M) {v₁ v₂ : V} (hv : v₁ = v₂)
    (hp₁ : A.owner v₁ = .p1) (hp₂ : A.owner v₂ = .p1) {m₁ m₂ : M} (hm : m₁ = m₂) :
    σ.choose v₁ hp₁ m₁ = σ.choose v₂ hp₂ m₂ := by
  subst hv; subst hm; rfl

private theorem onePlayer_memStrategy_periodic' {V E C M : Type*} {A : Arena V E C}
    (hone : ∀ v : V, A.owner v = .p1) {v₀ : V} (σ : MemoryStrategy A M)
    {ρ : Play A v₀} (hρ : (σ.toStrategy v₀).PlayConsistent ρ)
    {n₁ n₂ : ℕ} (hvert : ρ.vertex n₁ = ρ.vertex n₂)
    (hmem : σ.mem.eval (ρ.take n₁) = σ.mem.eval (ρ.take n₂)) :
    ∀ t : ℕ, ρ.vertex (n₁ + t) = ρ.vertex (n₂ + t) ∧
      σ.mem.eval (ρ.take (n₁ + t)) = σ.mem.eval (ρ.take (n₂ + t)) ∧
      ρ.edges (n₁ + t) = ρ.edges (n₂ + t) := by
  have hbase : ∀ t : ℕ, ρ.vertex (n₁ + t) = ρ.vertex (n₂ + t) ∧
      σ.mem.eval (ρ.take (n₁ + t)) = σ.mem.eval (ρ.take (n₂ + t)) := by
    intro t
    induction t with
    | zero => exact ⟨hvert, hmem⟩
    | succ t ih =>
      rcases ih with ⟨hv, hm⟩
      have he1 := (Strategy.playConsistent_iff _ _).1 hρ (n₁ + t) (hone _)
      have he2 := (Strategy.playConsistent_iff _ _).1 hρ (n₂ + t) (hone _)
      rw [MemoryStrategy.toStrategy_choose] at he1 he2
      have hv_tk : (ρ.take (n₁ + t)).target = (ρ.take (n₂ + t)).target := by
        simpa [Play.target_take] using hv
      have hedge : ρ.edges (n₁ + t) = ρ.edges (n₂ + t) := by
        rw [he1, he2]
        exact memory_choose_eq' σ hv_tk _ _ hm
      have hv' : ρ.vertex (n₁ + (t + 1)) = ρ.vertex (n₂ + (t + 1)) := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, Play.vertex_succ, Play.vertex_succ, hedge]
      have hm' : σ.mem.eval (ρ.take (n₁ + (t + 1))) = σ.mem.eval (ρ.take (n₂ + (t + 1))) := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, Play.take_succ, Play.take_succ,
          MemoryStructure.eval_snoc, MemoryStructure.eval_snoc, hm, hedge]
      exact ⟨hv', hm'⟩
  intro t
  rcases hbase t with ⟨hv, hm⟩
  have he1 := (Strategy.playConsistent_iff _ _).1 hρ (n₁ + t) (hone _)
  have he2 := (Strategy.playConsistent_iff _ _).1 hρ (n₂ + t) (hone _)
  rw [MemoryStrategy.toStrategy_choose] at he1 he2
  have hv_tk : (ρ.take (n₁ + t)).target = (ρ.take (n₂ + t)).target := by
    simpa [Play.target_take] using hv
  refine ⟨hv, hm, ?_⟩
  rw [he1, he2]
  exact memory_choose_eq' σ hv_tk _ _ hm

/-! ### Non-Uniformity Remark (`fig:nonUniformPiTwo`, `main.tex:603-606, 1046-1092`) -/

/-- Vertices of the non-uniformity arena `fig:nonUniformPiTwo`. -/
inductive NonUnifV : Type
  | s (i : ℕ)
  | t (k : ℕ)
  | r0
  deriving DecidableEq

/-- Edges of `nonUniformArena`. -/
inductive NonUnifE : Type
  | sToT (i : ℕ)
  | tNext (k : ℕ)
  | tExit (k : ℕ)
  | rLoop
  deriving DecidableEq

/-- The finitely branching 1-player arena of `fig:nonUniformPiTwo` (`main.tex:1046-1092`), in
which every `s_i` belongs to the winning region for `TPsupge`, yet no step-counter + finite-memory
strategy wins uniformly from all `s_i`. -/
def nonUniformArena : Arena NonUnifV NonUnifE ℚ where
  owner _ := .p1
  fromVertex
    | .sToT i => .s i
    | .tNext k => .t k
    | .tExit k => .t k
    | .rLoop => .r0
  toVertex
    | .sToT _ => .t 0
    | .tNext k => .t (k + 1)
    | .tExit _ => .r0
    | .rLoop => .r0
  col
    | .sToT i => -((i + 1 : ℕ) : ℚ)
    | .tNext _ => 0
    | .tExit k => (k : ℚ)
    | .rLoop => 0
  nonblocking
    | .s i => ⟨.sToT i, rfl⟩
    | .t k => ⟨.tNext k, rfl⟩
    | .r0 => ⟨.rLoop, rfl⟩

/-- `nonUniformArena` is finitely branching (out-degree at most 2). -/
theorem nonUniformArena_isFinitelyBranching : nonUniformArena.IsFinitelyBranching := by
  rw [Arena.isFinitelyBranching_iff]
  intro w
  cases w with
  | s i =>
    refine (Set.finite_singleton (NonUnifE.sToT i)).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e with
    | sToT j =>
      have hj : j = i := by simpa [nonUniformArena] using he
      subst hj; rfl
    | tNext _ | tExit _ | rLoop => simp [nonUniformArena] at he
  | t k =>
    refine ((Set.finite_singleton (NonUnifE.tNext k)).union
      (Set.finite_singleton (NonUnifE.tExit k))).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e with
    | tNext j =>
      have hj : j = k := by simpa [nonUniformArena] using he
      subst hj; exact Or.inl rfl
    | tExit j =>
      have hj : j = k := by simpa [nonUniformArena] using he
      subst hj; exact Or.inr rfl
    | sToT _ | rLoop => simp [nonUniformArena] at he
  | r0 =>
    refine (Set.finite_singleton NonUnifE.rLoop).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e <;> simp [nonUniformArena] at he ⊢

/-- **Section 6 Non-Uniformity Remark** (`fig:nonUniformPiTwo`, `main.tex:603-606, 1046-1092`):
in `nonUniformArena`, every `s_i` is in `WinningRegion objTPsupGe`, yet no step-counter +
finite-memory strategy is uniformly winning for `TPsupge`. -/
theorem tpSupGe_not_uniform_stepCounterFinMem :
    nonUniformArena.IsFinitelyBranching ∧
    (∀ i : ℕ, NonUnifV.s i ∈ nonUniformArena.WinningRegion objTPsupGe) ∧
    ∀ (F : Type*) [Finite F] (σ : StepCounterMemStrategy nonUniformArena F),
      ¬ σ.IsUniformlyWinning objTPsupGe := by
  have hwin_all : ∀ i : ℕ, NonUnifV.s i ∈ nonUniformArena.WinningRegion objTPsupGe := by
    intro i
    rw [Arena.mem_winningRegion_iff]
    let τ : MemorylessStrategy nonUniformArena :=
      { choose := fun w _ =>
          match w with
          | .s j => .sToT j
          | .t k => if k = i + 1 then .tExit k else .tNext k
          | .r0 => .rLoop
        choose_valid := fun w _ => by
          cases w with
          | s j => rfl
          | t k => dsimp only; split_ifs <;> rfl
          | r0 => rfl }
    refine ⟨τ.toStrategy (.s i), ?_⟩
    rw [Strategy.isWinning_iff]
    intro ρ hρ
    have hstep : ∀ n : ℕ, ρ.edges n = τ.choose (ρ.vertex n) rfl := by
      intro n
      have h := (Strategy.playConsistent_iff _ _).1 hρ n rfl
      rw [MemorylessStrategy.toStrategy_choose] at h
      simpa [Play.target_take] using h
    have he0 : ρ.edges 0 = .sToT i := by rw [hstep 0, Play.vertex_zero]
    have ht_walk : ∀ k ≤ i + 1, ρ.vertex (k + 1) = .t k ∧
        tpPrefix ρ.col (k + 1) = -((i + 1 : ℕ) : ℚ) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨by rw [Play.vertex_succ, he0]; rfl, ?_⟩
        rw [tpPrefix_succ, tpPrefix_zero, Play.col_apply, he0]
        change 0 + -((i + 1 : ℕ) : ℚ) = -((i + 1 : ℕ) : ℚ); ring
      | succ k ih =>
        rcases ih (by omega) with ⟨hvk, htpk⟩
        have hne : k ≠ i + 1 := by omega
        have hed : ρ.edges (k + 1) = .tNext k := by
          rw [hstep (k + 1), hvk]; simp [τ, hne]
        refine ⟨by rw [Play.vertex_succ, hed]; rfl, ?_⟩
        rw [tpPrefix_succ, Play.col_apply, hed, htpk]
        change -((i + 1 : ℕ) : ℚ) + 0 = -((i + 1 : ℕ) : ℚ); ring
    rcases ht_walk (i + 1) le_rfl with ⟨hv_ex, htp_ex⟩
    have he_ex : ρ.edges (i + 2) = .tExit (i + 1) := by
      rw [hstep (i + 2), hv_ex]; simp [τ]
    have hafter : ∀ d : ℕ, ρ.vertex (i + 3 + d) = .r0 ∧ tpPrefix ρ.col (i + 3 + d) = 0 := by
      intro d
      induction d with
      | zero =>
        refine ⟨by rw [Nat.add_zero, Play.vertex_succ, he_ex]; rfl, ?_⟩
        rw [Nat.add_zero, tpPrefix_succ, Play.col_apply, he_ex, htp_ex]
        change -((i + 1 : ℕ) : ℚ) + ((i + 1 : ℕ) : ℚ) = 0; ring
      | succ d ih =>
        have hed : ρ.edges (i + 3 + d) = .rLoop := by
          rw [hstep (i + 3 + d), ih.1]
        refine ⟨by rw [← Nat.add_assoc, Play.vertex_succ, hed]; rfl, ?_⟩
        rw [← Nat.add_assoc, tpPrefix_succ, Play.col_apply, hed, ih.2]
        change (0 : ℚ) + 0 = 0; ring
    rw [mem_objTPsupGe_iff_open]
    intro m hm
    rw [mem_objTPsupGeOpen_iff]
    refine ⟨i + 3 + m, by omega, ?_⟩
    rw [(hafter m).2, neg_div]
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    exact neg_nonpos.2 (div_nonneg zero_le_one (le_of_lt hm_pos))
  refine ⟨nonUniformArena_isFinitelyBranching, hwin_all, fun F _ σ hunif => ?_⟩
  rw [StepCounterMemStrategy.isUniformlyWinning_iff] at hunif
  obtain ⟨m₀, I, hI_inf, _, hI_eq⟩ := infinite_pigeonhole_principle
    (fun i : ℕ => σ.memUpdate 0 σ.init (.sToT i)) Set.infinite_univ
  obtain ⟨i₀, hi₀⟩ := hI_inf.nonempty
  obtain ⟨ρ₀, hρ₀_cons, _⟩ :=
    (σ.toStrategy (.s i₀)).exists_play_extending (Strategy.historyConsistent_nil _)
  have he0_zero : ∀ {i : ℕ} (ρ : Play nonUniformArena (.s i)), ρ.edges 0 = .sToT i := by
    intro i ρ
    have hv := ρ.valid_zero
    cases he : ρ.edges 0 with
    | sToT j =>
      have hj : j = i := by simpa [nonUniformArena, he] using hv
      subst hj; rfl
    | tNext _ | tExit _ | rLoop => simp [nonUniformArena, he] at hv
  have hbound_play : ∃ B : ℚ, ∀ j ≥ 1, tpPrefix ρ₀.col j ≤ B := by
    by_cases hex : ∃ n : ℕ, ∃ k : ℕ, ρ₀.edges (n + 1) = .tExit k
    · rcases hex with ⟨n₀, k₀, hn₀⟩
      have hfirst_r : ∀ d : ℕ, ρ₀.vertex (n₀ + 2 + d) = .r0 ∧
          ρ₀.edges (n₀ + 2 + d) = .rLoop := by
        intro d
        induction d with
        | zero =>
          have hv : ρ₀.vertex (n₀ + 2) = .r0 := by rw [Play.vertex_succ, hn₀]; rfl
          have he : ρ₀.edges (n₀ + 2) = .rLoop := by
            have hfv := ρ₀.fromVertex_edges (n₀ + 2)
            rw [hv] at hfv
            cases he' : ρ₀.edges (n₀ + 2) with
            | rLoop => rfl
            | sToT _ | tNext _ | tExit _ => simp [nonUniformArena, he'] at hfv
          exact ⟨by simpa using hv, by simpa using he⟩
        | succ d ih =>
          have hv : ρ₀.vertex (n₀ + 2 + (d + 1)) = .r0 := by
            rw [← Nat.add_assoc, Play.vertex_succ, ih.2]; rfl
          have he : ρ₀.edges (n₀ + 2 + (d + 1)) = .rLoop := by
            have hfv := ρ₀.fromVertex_edges (n₀ + 2 + (d + 1))
            rw [hv] at hfv
            cases he' : ρ₀.edges (n₀ + 2 + (d + 1)) with
            | rLoop => rfl
            | sToT _ | tNext _ | tExit _ => simp [nonUniformArena, he'] at hfv
          exact ⟨hv, he⟩
      have hconst : ∀ d : ℕ, tpPrefix ρ₀.col (n₀ + 2 + d) = tpPrefix ρ₀.col (n₀ + 2) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← Nat.add_assoc, tpPrefix_succ, Play.col_apply, (hfirst_r d).2, ih]
          change tpPrefix ρ₀.col (n₀ + 2) + 0 = tpPrefix ρ₀.col (n₀ + 2); ring
      let B : ℚ := (Finset.range (n₀ + 3)).sup' ⟨0, Finset.mem_range.2 (by omega)⟩
        (fun j => tpPrefix ρ₀.col j)
      refine ⟨B, fun j _ => ?_⟩
      by_cases hlt : j < n₀ + 3
      · exact Finset.le_sup' (fun k => tpPrefix ρ₀.col k) (Finset.mem_range.2 hlt)
      · have hge : n₀ + 2 ≤ j := by omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
        rw [hconst d]
        exact Finset.le_sup' (fun k => tpPrefix ρ₀.col k) (Finset.mem_range.2 (by omega))
    · push Not at hex
      have hzero : ∀ n : ℕ, nonUniformArena.col (ρ₀.edges (n + 1)) = 0 := by
        intro n
        have hv1 : ρ₀.vertex 1 = .t 0 := by rw [Play.vertex_succ, he0_zero ρ₀]; rfl
        have hno_s : ∀ m ≥ 1, ∀ i, ρ₀.vertex m ≠ .s i := by
          intro m hm i hvs
          cases m with
          | zero => omega
          | succ m =>
            rw [Play.vertex_succ] at hvs
            cases he' : ρ₀.edges m <;> simp [nonUniformArena, he'] at hvs
        cases he' : ρ₀.edges (n + 1) with
        | tNext _ => rfl
        | rLoop => rfl
        | tExit k => exact (hex n k he').elim
        | sToT i =>
          have hfv := ρ₀.fromVertex_edges (n + 1)
          rw [he'] at hfv
          exact (hno_s (n + 1) (Nat.succ_pos n) i hfv.symm).elim
      refine ⟨0, fun j hj => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      have hval : tpPrefix ρ₀.col (1 + d) = -((i₀ + 1 : ℕ) : ℚ) := by
        induction d with
        | zero =>
          rw [Nat.add_zero, tpPrefix_succ, tpPrefix_zero, Play.col_apply, he0_zero ρ₀]
          change 0 + -((i₀ + 1 : ℕ) : ℚ) = -((i₀ + 1 : ℕ) : ℚ); ring
        | succ d ih =>
          rw [← Nat.add_assoc, tpPrefix_succ, Play.col_apply, Nat.add_comm 1 d, hzero d,
            Nat.add_comm d 1, ih (by omega)]
          ring
      rw [hval]
      have : (0 : ℚ) ≤ ((i₀ + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  rcases hbound_play with ⟨B, hB⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (B + (i₀ : ℚ) + 1)
  have hex_i : ∃ i ∈ I, N ≤ i := by
    by_contra hno
    push Not at hno
    exact hI_inf ((Finset.finite_toSet (Finset.range N)).subset
      (fun i hi => by simpa using hno i hi))
  rcases hex_i with ⟨i, hiI, hNi⟩
  obtain ⟨ρ, hρ_cons, _⟩ :=
    (σ.toStrategy (.s i)).exists_play_extending (Strategy.historyConsistent_nil _)
  have hsame : ∀ n : ℕ, ρ.vertex (n + 1) = ρ₀.vertex (n + 1) ∧
      σ.evalMem (ρ.take (n + 1)) = σ.evalMem (ρ₀.take (n + 1)) ∧
      ρ.edges (n + 1) = ρ₀.edges (n + 1) := by
    have hbase : ∀ n : ℕ, ρ.vertex (n + 1) = ρ₀.vertex (n + 1) ∧
        σ.evalMem (ρ.take (n + 1)) = σ.evalMem (ρ₀.take (n + 1)) := by
      intro n
      induction n with
      | zero =>
        refine ⟨by rw [Play.vertex_succ, Play.vertex_succ, he0_zero ρ, he0_zero ρ₀]; rfl, ?_⟩
        rw [Play.take_succ ρ 0, StepCounterMemStrategy.evalMem_snoc,
          Play.take_succ ρ₀ 0, StepCounterMemStrategy.evalMem_snoc, he0_zero ρ, he0_zero ρ₀]
        have h0a : ρ.take 0 = History.nil nonUniformArena (.s i) := History.ext (by simp)
        have h0b : ρ₀.take 0 = History.nil nonUniformArena (.s i₀) := History.ext (by simp)
        rw [h0a, h0b, History.length_nil, History.length_nil, StepCounterMemStrategy.evalMem_nil,
          StepCounterMemStrategy.evalMem_nil, hI_eq i hiI, hI_eq i₀ hi₀]
      | succ n ih =>
        rcases ih with ⟨hv, hm⟩
        have he1 := (Strategy.playConsistent_iff _ _).1 hρ_cons (n + 1) rfl
        have he2 := (Strategy.playConsistent_iff _ _).1 hρ₀_cons (n + 1) rfl
        rw [StepCounterMemStrategy.toStrategy_choose] at he1 he2
        have hedge : ρ.edges (n + 1) = ρ₀.edges (n + 1) := by
          rw [he1, he2, Play.target_take, Play.target_take, Play.length_take, Play.length_take,
            hv, hm]
        refine ⟨by rw [Play.vertex_succ, Play.vertex_succ, hedge], ?_⟩
        rw [Play.take_succ ρ (n + 1), StepCounterMemStrategy.evalMem_snoc,
          Play.take_succ ρ₀ (n + 1), StepCounterMemStrategy.evalMem_snoc,
          Play.length_take, Play.length_take, hm, hedge]
    intro n
    rcases hbase n with ⟨hv, hm⟩
    have he1 := (Strategy.playConsistent_iff _ _).1 hρ_cons (n + 1) rfl
    have he2 := (Strategy.playConsistent_iff _ _).1 hρ₀_cons (n + 1) rfl
    rw [StepCounterMemStrategy.toStrategy_choose] at he1 he2
    refine ⟨hv, hm, ?_⟩
    rw [he1, he2, Play.target_take, Play.target_take, Play.length_take, Play.length_take, hv, hm]
  have hdiff : ∀ j ≥ 1, tpPrefix ρ.col j = tpPrefix ρ₀.col j + (i₀ : ℚ) - (i : ℚ) := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero =>
      rw [Nat.add_zero, tpPrefix_succ, tpPrefix_zero, tpPrefix_succ, tpPrefix_zero,
        Play.col_apply, Play.col_apply, he0_zero ρ, he0_zero ρ₀]
      change 0 + -((i + 1 : ℕ) : ℚ) = 0 + -((i₀ + 1 : ℕ) : ℚ) + (i₀ : ℚ) - (i : ℚ)
      push_cast; ring
    | succ d ih =>
      rw [← Nat.add_assoc, tpPrefix_succ, tpPrefix_succ, Play.col_apply, Play.col_apply,
        Nat.add_comm 1 d, (hsame d).2.2, Nat.add_comm d 1, ih (by omega)]
      ring
  have hρ_in : ρ.col ∈ objTPsupGe :=
    (Strategy.isWinning_iff _ _).1 (hunif (.s i) (hwin_all i)) ρ hρ_cons
  refine not_mem_objTPsupGe_of_eventually_le (N := 1) (c := -1) (by norm_num) (fun j hj => ?_) hρ_in
  rw [hdiff j hj]
  have hBj := hB j hj
  have hNi' : (N : ℚ) ≤ (i : ℚ) := by exact_mod_cast hNi
  linarith

/-! ### Lemma `lem:FMnotSufficient` (`main.tex:338, 342, 371, 377`) -/

/-- Vertices of the finitely branching 1-player cyclic arena proving `lem:FMnotSufficient` for
`MPsupge`, `TPsupinf`, and `TPsupge`. -/
inductive FMCycV : Type
  | v (k : ℕ)
  | up (k rem : ℕ)
  | down (rem : ℕ)
  deriving DecidableEq

/-- Edges of `fmCyclicArena`. -/
inductive FMCycE : Type
  | vNext (k : ℕ)
  | vExit (k : ℕ)
  | upStep (k rem : ℕ)
  | downStep (rem : ℕ)
  deriving DecidableEq

/-- Finitely branching 1-player arena with weights in `{-1, 0, 1}` where every excursion from
`v 0` back to `v 0` exiting at `v (k + 1)` achieves peak `+ (k + 1)` above its starting level
and net change `-1`. -/
def fmCyclicArena : Arena FMCycV FMCycE ℚ where
  owner _ := .p1
  fromVertex
    | .vNext k => .v k
    | .vExit k => .v (k + 1)
    | .upStep k rem => .up k rem
    | .downStep rem => .down rem
  toVertex
    | .vNext k => .v (k + 1)
    | .vExit k => .up (k + 1) (2 * k)
    | .upStep k 0 => .down k
    | .upStep k (rem + 1) => .up k rem
    | .downStep 0 => .v 0
    | .downStep (rem + 1) => .down rem
  col
    | .vNext _ => -1
    | .vExit _ => 1
    | .upStep _ _ => 1
    | .downStep _ => -1
  nonblocking
    | .v k => ⟨.vNext k, rfl⟩
    | .up k rem => ⟨.upStep k rem, rfl⟩
    | .down rem => ⟨.downStep rem, rfl⟩

/-- `fmCyclicArena` is finitely branching (out-degree at most 2). -/
theorem fmCyclicArena_isFinitelyBranching : fmCyclicArena.IsFinitelyBranching := by
  rw [Arena.isFinitelyBranching_iff]
  intro w
  cases w with
  | v k =>
    cases k with
    | zero =>
      refine (Set.finite_singleton (FMCycE.vNext 0)).subset ?_
      intro e he; rw [Arena.mem_outEdges] at he
      cases e with
      | vNext j =>
        have hj : j = 0 := by simpa [fmCyclicArena] using he
        subst hj; rfl
      | vExit _ | upStep _ _ | downStep _ => simp [fmCyclicArena] at he
    | succ k =>
      refine ((Set.finite_singleton (FMCycE.vNext (k + 1))).union
        (Set.finite_singleton (FMCycE.vExit k))).subset ?_
      intro e he; rw [Arena.mem_outEdges] at he
      cases e with
      | vNext j =>
        have hj : j = k + 1 := by simpa [fmCyclicArena] using he
        subst hj; exact Or.inl rfl
      | vExit j =>
        have hj : j = k := by simpa [fmCyclicArena] using he
        subst hj; exact Or.inr rfl
      | upStep _ _ | downStep _ => simp [fmCyclicArena] at he
  | up k rem =>
    refine (Set.finite_singleton (FMCycE.upStep k rem)).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e with
    | upStep j r =>
      have h : j = k ∧ r = rem := by simpa [fmCyclicArena] using he
      rcases h with ⟨rfl, rfl⟩; rfl
    | vNext _ | vExit _ | downStep _ => simp [fmCyclicArena] at he
  | down rem =>
    refine (Set.finite_singleton (FMCycE.downStep rem)).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e with
    | downStep r =>
      have hr : r = rem := by simpa [fmCyclicArena] using he
      subst hr; rfl
    | vNext _ | vExit _ | upStep _ _ => simp [fmCyclicArena] at he

private def fmCycPot : FMCycV → ℚ
  | .v k => -(k : ℚ)
  | .up k r => (k : ℚ) - ((r + 1 : ℕ) : ℚ)
  | .down r => (r : ℚ)

private theorem fmCycPot_step (e : FMCycE) :
    fmCyclicArena.col e =
      fmCycPot (fmCyclicArena.toVertex e) - fmCycPot (fmCyclicArena.fromVertex e) -
        (if e = .downStep 0 then 1 else 0) := by
  cases e with
  | vNext k => simp [fmCyclicArena, fmCycPot]
  | vExit k => simp [fmCyclicArena, fmCycPot]; ring
  | upStep k rem =>
    cases rem with
    | zero => simp [fmCyclicArena, fmCycPot]
    | succ rem => simp [fmCyclicArena, fmCycPot]
  | downStep rem =>
    cases rem with
    | zero => simp [fmCyclicArena, fmCycPot]
    | succ rem => simp [fmCyclicArena, fmCycPot]

private theorem fmCyc_tpPrefix_eq (ρ : Play fmCyclicArena (.v 0)) (n : ℕ) :
    tpPrefix ρ.col n = fmCycPot (ρ.vertex n) - ((ρ.take n).edges.count (.downStep 0) : ℚ) := by
  induction n with
  | zero =>
    rw [tpPrefix_zero, Play.vertex_zero, Play.edges_take, ωSequence.take_zero]
    simp [fmCycPot]
  | succ n ih =>
    rw [tpPrefix_succ, ih, Play.col_apply, fmCycPot_step (ρ.edges n),
      ρ.fromVertex_edges n, ← Play.vertex_succ ρ n, Play.take_succ, History.edges_snoc,
      List.count_append]
    by_cases h0 : ρ.edges n = .downStep 0
    · simp only [h0, ↓reduceIte, List.count_singleton_self, Nat.cast_add, Nat.cast_one]
      ring
    · have hc : List.count (FMCycE.downStep 0) [ρ.edges n] = 0 := by
        simp [h0]
      simp only [h0, ↓reduceIte, hc, add_zero]
      ring

/-- **Lemma `lem:FMnotSufficient` (cyclic finitely branching arena)** (`main.tex:338, 342, 371`):
in the finitely branching 1-player arena `fmCyclicArena` with weights in `{-1, 0, 1}`, Player 1
wins `TPsupinf`, `MPsupg`, `MPsupge`, `TPsupg`, and `TPsupge` from `v 0`, yet no finite-memory
strategy wins any of these five objectives. -/
theorem finMem_insufficient_mpSupGe_tpSupInf_tpSupGe :
    fmCyclicArena.IsFinitelyBranching ∧
    (∀ e, fmCyclicArena.col e = -1 ∨ fmCyclicArena.col e = 0 ∨ fmCyclicArena.col e = 1) ∧
    FMCycV.v 0 ∈ fmCyclicArena.WinningRegion objTPsupInf ∧
    FMCycV.v 0 ∈ fmCyclicArena.WinningRegion objMPsupGt ∧
    FMCycV.v 0 ∈ fmCyclicArena.WinningRegion objMPsupGe ∧
    FMCycV.v 0 ∈ fmCyclicArena.WinningRegion objTPsupGt ∧
    FMCycV.v 0 ∈ fmCyclicArena.WinningRegion objTPsupGe ∧
    ∀ (M : Type*) [Finite M] (σ : MemoryStrategy fmCyclicArena M),
      ¬ (σ.toStrategy (.v 0)).IsWinning objMPsupGt ∧
      ¬ (σ.toStrategy (.v 0)).IsWinning objMPsupGe ∧
      ¬ (σ.toStrategy (.v 0)).IsWinning objTPsupInf ∧
      ¬ (σ.toStrategy (.v 0)).IsWinning objTPsupGt ∧
      ¬ (σ.toStrategy (.v 0)).IsWinning objTPsupGe := by
  have hwt : ∀ e, fmCyclicArena.col e = -1 ∨ fmCyclicArena.col e = 0 ∨
      fmCyclicArena.col e = 1 := by
    intro e; cases e <;> simp [fmCyclicArena]
  let σWin : Strategy fmCyclicArena (.v 0) :=
    { choose := fun h _ =>
        match h.target with
        | .v 0 => .vNext 0
        | .v (k + 1) =>
          if h.length + 2 * h.edges.count (.downStep 0) ≤ 2 * k then
            .vExit k
          else
            .vNext (k + 1)
        | .up k r => .upStep k r
        | .down r => .downStep r
      choose_valid := fun h _ => by
        cases ht : h.target with
        | v k =>
          cases k with
          | zero => rfl
          | succ k => dsimp only; split_ifs <;> rfl
        | up k r => rfl
        | down r => rfl }
  have hwin_both : σWin.IsWinning objTPsupInf ∧ σWin.IsWinning objMPsupGt := by
    have hwin_aux : ∀ ρ, σWin.PlayConsistent ρ → ρ.col ∈ objTPsupInf ∧ ρ.col ∈ objMPsupGt := by
      intro ρ hρ
      have hstep : ∀ n : ℕ, ρ.edges n = σWin.choose (ρ.take n) rfl :=
        fun n => (Strategy.playConsistent_iff σWin ρ).1 hρ n rfl
      have hround : ∀ r n : ℕ,
          ρ.vertex n = .v 0 → (ρ.take n).edges.count (.downStep 0) = r →
          let k := n + 2 * r + 1
          ρ.vertex (n + (4 * k + 5)) = .v 0 ∧
          (ρ.take (n + (4 * k + 5))).edges.count (.downStep 0) = r + 1 ∧
          tpPrefix ρ.col (n + (3 * k + 3)) = ((n + r + 2 : ℕ) : ℚ) ∧
          (1 : ℚ) / 6 ≤ mpPrefix ρ.col (n + (3 * k + 3)) := by
        intro r n hvn hcnt
        dsimp only
        set k := n + 2 * r + 1
        have hwalk_v : ∀ j ≤ k + 1, ρ.vertex (n + j) = .v j ∧
            (ρ.take (n + j)).edges.count (.downStep 0) = r := by
          intro j hj
          induction j with
          | zero => exact ⟨by simpa using hvn, by simpa using hcnt⟩
          | succ j ih =>
            rcases ih (by omega) with ⟨hvj, hcj⟩
            have he := hstep (n + j)
            have htgt : (ρ.take (n + j)).target = .v j := by simpa [Play.target_take] using hvj
            have hlen : (ρ.take (n + j)).length = n + j := Play.length_take ρ (n + j)
            have hed : ρ.edges (n + j) = .vNext j := by
              dsimp only [σWin] at he
              rw [htgt] at he
              cases j with
              | zero => exact he
              | succ j' =>
                have hnot : ¬ (ρ.take (n + (j' + 1))).length +
                    2 * (ρ.take (n + (j' + 1))).edges.count (.downStep 0) ≤ 2 * j' := by
                  rw [hlen, hcj]; omega
                dsimp only at he
                split_ifs at he
                exact he
            refine ⟨by rw [← Nat.add_assoc, Play.vertex_succ, hed]; rfl, ?_⟩
            rw [← Nat.add_assoc, Play.take_succ, History.edges_snoc, List.count_append, hcj, hed]
            simp
        rcases hwalk_v (k + 1) le_rfl with ⟨hv_k1, hc_k1⟩
        have he_ex : ρ.edges (n + (k + 1)) = .vExit k := by
          have he := hstep (n + (k + 1))
          have htgt : (ρ.take (n + (k + 1))).target = .v (k + 1) := by
            simpa [Play.target_take] using hv_k1
          have hlen : (ρ.take (n + (k + 1))).length = n + (k + 1) := Play.length_take ρ _
          have hle : (ρ.take (n + (k + 1))).length +
              2 * (ρ.take (n + (k + 1))).edges.count (.downStep 0) ≤ 2 * k := by
            rw [hlen, hc_k1]; dsimp only [k]; omega
          dsimp only [σWin] at he
          rw [htgt] at he
          dsimp only at he
          split_ifs at he
          exact he
        have hv_up0 : ρ.vertex (n + k + 2) = .up (k + 1) (2 * k) := by
          have : n + k + 2 = n + (k + 1) + 1 := by omega
          rw [this, Play.vertex_succ, he_ex]; rfl
        have hc_up0 : (ρ.take (n + k + 2)).edges.count (.downStep 0) = r := by
          have : n + k + 2 = n + (k + 1) + 1 := by omega
          rw [this, Play.take_succ, History.edges_snoc, List.count_append, hc_k1, he_ex]; simp
        have hwalk_up : ∀ j ≤ 2 * k, ρ.vertex (n + k + 2 + j) = .up (k + 1) (2 * k - j) ∧
            (ρ.take (n + k + 2 + j)).edges.count (.downStep 0) = r := by
          intro j hj
          induction j with
          | zero => exact ⟨by simpa using hv_up0, by simpa using hc_up0⟩
          | succ j ih =>
            rcases ih (by omega) with ⟨hvj, hcj⟩
            have hpos : ∃ m, 2 * k - j = m + 1 := ⟨2 * k - j - 1, by omega⟩
            rcases hpos with ⟨m, hm⟩
            have hed : ρ.edges (n + k + 2 + j) = .upStep (k + 1) (m + 1) := by
              have he := hstep (n + k + 2 + j)
              have htgt : (ρ.take (n + k + 2 + j)).target = .up (k + 1) (m + 1) := by
                rw [Play.target_take, hvj, hm]
              dsimp only [σWin] at he; rw [htgt] at he; exact he
            refine ⟨?_, ?_⟩
            · rw [← Nat.add_assoc, Play.vertex_succ, hed]
              change FMCycV.up (k + 1) m = FMCycV.up (k + 1) (2 * k - (j + 1))
              congr 1; omega
            · rw [← Nat.add_assoc, Play.take_succ, History.edges_snoc, List.count_append, hcj, hed]
              simp
        rcases hwalk_up (2 * k) le_rfl with ⟨hv_u0, hc_u0⟩
        have hu0_idx : n + k + 2 + 2 * k = n + 3 * k + 2 := by omega
        have hv_u0' : ρ.vertex (n + 3 * k + 2) = .up (k + 1) 0 := by
          rw [← hu0_idx, hv_u0, Nat.sub_self]
        have hc_u0' : (ρ.take (n + 3 * k + 2)).edges.count (.downStep 0) = r := by
          rwa [← hu0_idx]
        have he_u0 : ρ.edges (n + 3 * k + 2) = .upStep (k + 1) 0 := by
          have he := hstep (n + 3 * k + 2)
          have htgt : (ρ.take (n + 3 * k + 2)).target = .up (k + 1) 0 := by
            simpa [Play.target_take] using hv_u0'
          dsimp only [σWin] at he; rw [htgt] at he; exact he
        have hv_d0 : ρ.vertex (n + 3 * k + 3) = .down (k + 1) := by
          have : n + 3 * k + 3 = (n + 3 * k + 2) + 1 := by omega
          rw [this, Play.vertex_succ, he_u0]; rfl
        have hc_d0 : (ρ.take (n + 3 * k + 3)).edges.count (.downStep 0) = r := by
          have : n + 3 * k + 3 = (n + 3 * k + 2) + 1 := by omega
          rw [this, Play.take_succ, History.edges_snoc, List.count_append, hc_u0', he_u0]; simp
        have hpeak : tpPrefix ρ.col (n + (3 * k + 3)) = ((n + r + 2 : ℕ) : ℚ) := by
          have : n + (3 * k + 3) = n + 3 * k + 3 := by omega
          rw [this, fmCyc_tpPrefix_eq, hv_d0, hc_d0]
          change ((k + 1 : ℕ) : ℚ) - (r : ℚ) = ((n + r + 2 : ℕ) : ℚ)
          simp only [k]; push_cast; ring
        have hmp_peak : (1 : ℚ) / 6 ≤ mpPrefix ρ.col (n + (3 * k + 3)) := by
          rw [mpPrefix_eq, hpeak, le_div_iff₀ (by
            exact_mod_cast (show 0 < n + (3 * k + 3) by omega))]
          have hlen_le : ((n + (3 * k + 3) : ℕ) : ℚ) ≤ 6 * ((n + r + 2 : ℕ) : ℚ) := by
            exact_mod_cast (show n + (3 * k + 3) ≤ 6 * (n + r + 2) by simp only [k]; omega)
          linarith
        have hwalk_dn : ∀ j ≤ k + 1, ρ.vertex (n + 3 * k + 3 + j) = .down (k + 1 - j) ∧
            (ρ.take (n + 3 * k + 3 + j)).edges.count (.downStep 0) = r := by
          intro j hj
          induction j with
          | zero => exact ⟨by simpa using hv_d0, by simpa using hc_d0⟩
          | succ j ih =>
            rcases ih (by omega) with ⟨hvj, hcj⟩
            have hpos : ∃ m, k + 1 - j = m + 1 := ⟨k - j, by omega⟩
            rcases hpos with ⟨m, hm⟩
            have hed : ρ.edges (n + 3 * k + 3 + j) = .downStep (m + 1) := by
              have he := hstep (n + 3 * k + 3 + j)
              have htgt : (ρ.take (n + 3 * k + 3 + j)).target = .down (m + 1) := by
                rw [Play.target_take, hvj, hm]
              dsimp only [σWin] at he; rw [htgt] at he; exact he
            refine ⟨?_, ?_⟩
            · rw [← Nat.add_assoc, Play.vertex_succ, hed]
              change FMCycV.down m = FMCycV.down (k + 1 - (j + 1))
              congr 1; omega
            · rw [← Nat.add_assoc, Play.take_succ, History.edges_snoc, List.count_append, hcj, hed]
              simp
        rcases hwalk_dn (k + 1) le_rfl with ⟨hv_dn0, hc_dn0⟩
        have hdn_idx : n + 3 * k + 3 + (k + 1) = n + 4 * k + 4 := by omega
        have hv_dn0' : ρ.vertex (n + 4 * k + 4) = .down 0 := by
          rw [← hdn_idx, hv_dn0, Nat.sub_self]
        have hc_dn0' : (ρ.take (n + 4 * k + 4)).edges.count (.downStep 0) = r := by
          rwa [← hdn_idx]
        have he_dn0 : ρ.edges (n + 4 * k + 4) = .downStep 0 := by
          have he := hstep (n + 4 * k + 4)
          have htgt : (ρ.take (n + 4 * k + 4)).target = .down 0 := by
            simpa [Play.target_take] using hv_dn0'
          dsimp only [σWin] at he; rw [htgt] at he; exact he
        have hfin_idx : n + (4 * k + 5) = (n + 4 * k + 4) + 1 := by omega
        refine ⟨by rw [hfin_idx, Play.vertex_succ, he_dn0]; rfl, ?_, hpeak, hmp_peak⟩
        rw [hfin_idx, Play.take_succ, History.edges_snoc, List.count_append, hc_dn0', he_dn0]
        simp
      let T : ℕ → ℕ := Nat.rec 0 (fun r tr => tr + (4 * (tr + 2 * r + 1) + 5))
      have hT_ge : ∀ r : ℕ, r ≤ T r := by
        intro r; induction r with
        | zero => exact le_rfl
        | succ r ih => change r + 1 ≤ T r + (4 * (T r + 2 * r + 1) + 5); omega
      have hT_inv : ∀ r : ℕ, ρ.vertex (T r) = .v 0 ∧
          (ρ.take (T r)).edges.count (.downStep 0) = r := by
        intro r
        induction r with
        | zero => refine ⟨by simp [T], ?_⟩; simp [T, Play.edges_take]
        | succ r ih =>
          have hr := hround r (T r) ih.1 ih.2
          exact ⟨hr.1, hr.2.1⟩
      constructor
      · rw [mem_objTPsupInf_iff]
        intro m hm i hi
        rw [mem_objTPsupInfOpen_iff]
        let r := max m i
        have hr := hround r (T r) (hT_inv r).1 (hT_inv r).2
        refine ⟨T r + (3 * (T r + 2 * r + 1) + 3), by have := hT_ge r; omega, ?_⟩
        rw [hr.2.2.1]
        exact_mod_cast (show m ≤ T r + r + 2 by have := le_max_left m i; omega)
      · rw [mem_objMPsupGt_iff]
        refine ⟨6, by omega, fun i _ => ?_⟩
        have hr := hround i (T i) (hT_inv i).1 (hT_inv i).2
        refine ⟨T i + (3 * (T i + 2 * i + 1) + 3), by have := hT_ge i; omega, ?_⟩
        simpa using hr.2.2.2
    exact ⟨(Strategy.isWinning_iff _ _).2 fun ρ hρ => (hwin_aux ρ hρ).1,
      (Strategy.isWinning_iff _ _).2 fun ρ hρ => (hwin_aux ρ hρ).2⟩
  have hwin_inf : FMCycV.v 0 ∈ fmCyclicArena.WinningRegion objTPsupInf :=
    (Arena.mem_winningRegion_iff _ _ _).2 ⟨σWin, hwin_both.1⟩
  have hwin_mp_gt : FMCycV.v 0 ∈ fmCyclicArena.WinningRegion objMPsupGt :=
    (Arena.mem_winningRegion_iff _ _ _).2 ⟨σWin, hwin_both.2⟩
  have hwin_mp : FMCycV.v 0 ∈ fmCyclicArena.WinningRegion objMPsupGe := by
    rw [Arena.mem_winningRegion_iff] at hwin_inf ⊢
    rcases hwin_inf with ⟨σ, hwin⟩
    refine ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_⟩
    exact mem_objMPsupGe_of_mem_objTPsupInf ((Strategy.isWinning_iff _ _).1 hwin ρ hρ)
  have hwin_tp_gt : FMCycV.v 0 ∈ fmCyclicArena.WinningRegion objTPsupGt := by
    rw [Arena.mem_winningRegion_iff] at hwin_inf ⊢
    rcases hwin_inf with ⟨σ, hwin⟩
    refine ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_⟩
    have h1 := (Strategy.isWinning_iff _ _).1 hwin ρ hρ
    rw [mem_objTPsupInf] at h1
    rw [mem_objTPsupGt, h1]
    exact EReal.coe_lt_top 0
  have hwin_tp : FMCycV.v 0 ∈ fmCyclicArena.WinningRegion objTPsupGe := by
    rw [Arena.mem_winningRegion_iff] at hwin_inf ⊢
    rcases hwin_inf with ⟨σ, hwin⟩
    refine ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_⟩
    exact mem_objTPsupGe_of_mem_objTPsupInf ((Strategy.isWinning_iff _ _).1 hwin ρ hρ)
  refine ⟨fmCyclicArena_isFinitelyBranching, hwt, hwin_inf, hwin_mp_gt, hwin_mp,
    hwin_tp_gt, hwin_tp, fun M _ σ => ?_⟩
  obtain ⟨ρ, hρ_cons, _⟩ :=
    (σ.toStrategy (.v 0)).exists_play_extending (Strategy.historyConsistent_nil _)
  have hnot_mp_and_tp : ρ.col ∉ objMPsupGe ∧ ρ.col ∉ objTPsupGe := by
    by_cases hinf_zero : { n : ℕ | ρ.vertex n = .v 0 }.Infinite
    · obtain ⟨m, t, ht_inf, ht_sub, ht_eq⟩ :=
        infinite_pigeonhole_principle (fun n => σ.mem.eval (ρ.take n)) hinf_zero
      obtain ⟨n₁, hn₁⟩ := ht_inf.nonempty
      obtain ⟨n₂, hn₂⟩ := (ht_inf.sdiff (Set.finite_singleton n₁)).nonempty
      have hne' : n₂ ≠ n₁ := fun h => hn₂.2 (Set.mem_singleton_iff.2 h)
      have hv1 : ρ.vertex n₁ = .v 0 := ht_sub hn₁
      have hv2 : ρ.vertex n₂ = .v 0 := ht_sub hn₂.1
      have hm1 : σ.mem.eval (ρ.take n₁) = m := ht_eq n₁ hn₁
      have hm2 : σ.mem.eval (ρ.take n₂) = m := ht_eq n₂ hn₂.1
      have hex_pair : ∃ a b : ℕ, a < b ∧ ρ.vertex a = .v 0 ∧ ρ.vertex b = .v 0 ∧
          σ.mem.eval (ρ.take a) = σ.mem.eval (ρ.take b) := by
        rcases lt_or_gt_of_ne hne' with hlt | hlt
        · exact ⟨n₂, n₁, hlt, hv2, hv1, hm2.trans hm1.symm⟩
        · exact ⟨n₁, n₂, hlt, hv1, hv2, hm1.trans hm2.symm⟩
      rcases hex_pair with ⟨a, b, hab, hva, hvb, hmab⟩
      have hper := onePlayer_memStrategy_periodic' (fun _ => rfl) σ hρ_cons
        (hva.trans hvb.symm) hmab
      let p := b - a
      have hp_pos : 0 < p := by omega
      have hlast_dn : ρ.edges (b - 1) = .downStep 0 := by
        have hvb' : fmCyclicArena.toVertex (ρ.edges (b - 1)) = .v 0 := by
          have : b = (b - 1) + 1 := by omega
          rw [this, Play.vertex_succ] at hvb
          exact hvb
        cases he : ρ.edges (b - 1) with
        | downStep r =>
          cases r with
          | zero => rfl
          | succ r => simp [fmCyclicArena, he] at hvb'
        | vNext _ | vExit _ => simp [fmCyclicArena, he] at hvb'
        | upStep _ r => cases r <;> simp [fmCyclicArena, he] at hvb'
      have hperiod_sum : tpPrefix ρ.col b ≤ tpPrefix ρ.col a - 1 := by
        rw [fmCyc_tpPrefix_eq ρ b, fmCyc_tpPrefix_eq ρ a, hva, hvb]
        have hsub : (ρ.take a).edges.count (.downStep 0) + 1 ≤
            (ρ.take b).edges.count (.downStep 0) := by
          have hba : b - 1 + 1 = b := by omega
          have hcnt_step : (ρ.take b).edges.count (.downStep 0) =
              (ρ.take (b - 1)).edges.count (.downStep 0) + 1 := by
            rw [← hba, Play.take_succ, History.edges_snoc, List.count_append, hlast_dn]
            simp
          have hcnt_mono : ∀ {x y : ℕ}, x ≤ y →
              (ρ.take x).edges.count (.downStep 0) ≤ (ρ.take y).edges.count (.downStep 0) := by
            intro x y hxy
            induction hxy with
            | refl => exact le_rfl
            | @step y _ ih =>
              rw [Play.take_succ, History.edges_snoc, List.count_append]
              omega
          have := hcnt_mono (show a ≤ b - 1 by omega)
          omega
        have : (((ρ.take a).edges.count (.downStep 0) : ℚ) + 1) ≤
            ((ρ.take b).edges.count (.downStep 0) : ℚ) := by exact_mod_cast hsub
        linarith
      have htp_shift : ∀ t : ℕ,
          tpPrefix ρ.col (b + t) - tpPrefix ρ.col b =
            tpPrefix ρ.col (a + t) - tpPrefix ρ.col a := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [← Nat.add_assoc, ← Nat.add_assoc, tpPrefix_succ, tpPrefix_succ, Play.col_apply,
            Play.col_apply, (hper t).2.2]
          linarith
      have htp_q : ∀ q r : ℕ, tpPrefix ρ.col (a + q * p + r) ≤
          tpPrefix ρ.col (a + r) - (q : ℚ) := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          have hstep_eq : a + (q + 1) * p + r = b + (q * p + r) := by
            have : (q + 1) * p = q * p + p := Nat.succ_mul q p
            omega
          rw [hstep_eq]
          have hsh := htp_shift (q * p + r)
          have h1 : tpPrefix ρ.col (b + (q * p + r)) ≤ tpPrefix ρ.col (a + (q * p + r)) - 1 := by
            linarith
          have h2 : tpPrefix ρ.col (a + (q * p + r)) = tpPrefix ρ.col (a + q * p + r) := by
            rw [Nat.add_assoc]
          rw [h2] at h1
          push_cast; linarith
      let Mmax : ℚ := (Finset.range b).sup' ⟨0, Finset.mem_range.2 (by omega)⟩
        (fun k => tpPrefix ρ.col k)
      have htp_le : ∀ j ≥ a, tpPrefix ρ.col j ≤ Mmax - (((j - a) / p : ℕ) : ℚ) := by
        intro j hja
        let q := (j - a) / p
        let r := (j - a) % p
        have hr_lt : r < p := Nat.mod_lt _ hp_pos
        have hdecomp : j = a + q * p + r := by
          have hdiv := Nat.div_add_mod (j - a) p
          have : q * p + r = j - a := by simpa [q, r, Nat.mul_comm] using hdiv
          omega
        have hle1 : tpPrefix ρ.col j ≤ tpPrefix ρ.col (a + r) - (q : ℚ) := by
          rw [hdecomp]; exact htp_q q r
        have hle2 : tpPrefix ρ.col (a + r) ≤ Mmax :=
          Finset.le_sup' (fun k => tpPrefix ρ.col k) (Finset.mem_range.2 (by omega))
        linarith
      constructor
      · intro hmp
        rw [mem_objMPsupGe_iff] at hmp
        let m_idx := 2 * p
        have hm_pos : 1 ≤ m_idx := by omega
        obtain ⟨K, hK⟩ := exists_nat_gt (2 * (Mmax + (a : ℚ) + (p : ℚ) + 1))
        let I0 := max (a + (K + 1) * p) 1
        have hmem := hmp m_idx hm_pos I0 (le_max_right _ _)
        rw [mem_objMPsupGeOpen_iff] at hmem
        rcases hmem with ⟨j, hjI, hmp_j⟩
        have hja : a ≤ j := by have : a + (K + 1) * p ≤ j := le_trans (le_max_left _ _) hjI; omega
        have hle_j := htp_le j hja
        have hj_pos : (0 : ℚ) < (j : ℚ) := by
          exact_mod_cast (show 0 < j by have : 1 ≤ j := le_trans (le_max_right _ _) hjI; omega)
        rw [mpPrefix_eq, le_div_iff₀ hj_pos] at hmp_j
        have hdiv : ((j - a) / p : ℕ) * p + (j - a) % p = j - a := by
          simpa [Nat.mul_comm] using Nat.div_add_mod (j - a) p
        have hmod_lt : (j - a) % p < p := Nat.mod_lt _ hp_pos
        have hq_ge : (j : ℚ) ≤ (((j - a) / p : ℕ) : ℚ) * (p : ℚ) + (a : ℚ) + (p : ℚ) := by
          have : j ≤ ((j - a) / p) * p + a + p := by omega
          exact_mod_cast this
        have hj_big : ((K + 1 : ℕ) : ℚ) * (p : ℚ) ≤ (j : ℚ) := by
          have : (K + 1) * p ≤ j := by
            have : a + (K + 1) * p ≤ j := le_trans (le_max_left _ _) hjI; omega
          exact_mod_cast this
        have hp_qpos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos
        have h2p_eq : (-(1 : ℚ) / (m_idx : ℚ)) * (j : ℚ) * (2 * (p : ℚ)) = -(j : ℚ) := by
          have hm_cast : (m_idx : ℚ) = 2 * (p : ℚ) := by simp [m_idx]
          rw [hm_cast]; field_simp
        have hmul_p : -(j : ℚ) ≤ (2 * (p : ℚ)) * tpPrefix ρ.col j := by
          have := mul_le_mul_of_nonneg_right hmp_j (show (0 : ℚ) ≤ 2 * (p : ℚ) by linarith)
          linarith
        have htp_mul : (2 * (p : ℚ)) * tpPrefix ρ.col j ≤
            (2 * (p : ℚ)) * Mmax - 2 * (((j - a) / p : ℕ) : ℚ) * (p : ℚ) := by
          nlinarith
        have hfinal : (j : ℚ) ≤ 2 * (p : ℚ) * Mmax + 2 * (a : ℚ) + 2 * (p : ℚ) := by nlinarith
        have h1 : (p : ℚ) * (K : ℚ) < (j : ℚ) := by
          have : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg K
          push_cast at hj_big; nlinarith
        have h2 : 2 * (p : ℚ) * Mmax + 2 * (a : ℚ) + 2 * (p : ℚ) ≤
            (p : ℚ) * (2 * (Mmax + (a : ℚ) + (p : ℚ) + 1)) := by
          have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pos
          have ha0 : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
          nlinarith
        nlinarith
      · obtain ⟨K, hK⟩ := exists_nat_gt (Mmax + 1)
        refine not_mem_objTPsupGe_of_eventually_le (N := a + K * p) (c := -1) (by norm_num)
          (fun j hj => ?_)
        have hja : a ≤ j := by omega
        have hq : K ≤ (j - a) / p := by
          rw [Nat.le_div_iff_mul_le hp_pos]; omega
        have hq' : (K : ℚ) ≤ (((j - a) / p : ℕ) : ℚ) := by exact_mod_cast hq
        have hle := htp_le j hja
        linarith
    · rw [Set.not_infinite] at hinf_zero
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, ρ.vertex n ≠ .v 0 := by
        by_cases hne : { n : ℕ | ρ.vertex n = .v 0 }.Nonempty
        · refine ⟨hinf_zero.toFinset.max' (hinf_zero.toFinset_nonempty.2 hne) + 1,
            fun n hn h0 => ?_⟩
          have := Finset.le_max' _ n (hinf_zero.mem_toFinset.2 h0)
          omega
        · exact ⟨0, fun n _ h0 => hne ⟨n, h0⟩⟩
      have hno_dn : ∀ r : ℕ, ∀ n ≥ N, ρ.vertex n = .down r → False := by
        intro r
        induction r with
        | zero =>
          intro n hn hvn
          have hfv := ρ.fromVertex_edges n
          rw [hvn] at hfv
          have hed : ρ.edges n = .downStep 0 := by
            cases he : ρ.edges n with
            | downStep j =>
              have hj : j = 0 := by simpa [fmCyclicArena, he] using hfv
              subst hj; rfl
            | vNext _ | vExit _ | upStep _ _ => simp [fmCyclicArena, he] at hfv
          exact hN (n + 1) (by omega) (by rw [Play.vertex_succ, hed]; rfl)
        | succ r ih =>
          intro n hn hvn
          have hfv := ρ.fromVertex_edges n
          rw [hvn] at hfv
          have hed : ρ.edges n = .downStep (r + 1) := by
            cases he : ρ.edges n with
            | downStep j =>
              have hj : j = r + 1 := by simpa [fmCyclicArena, he] using hfv
              subst hj; rfl
            | vNext _ | vExit _ | upStep _ _ => simp [fmCyclicArena, he] at hfv
          exact ih (n + 1) (by omega) (by rw [Play.vertex_succ, hed]; rfl)
      have hno_up : ∀ r k : ℕ, ∀ n ≥ N, ρ.vertex n = .up k r → False := by
        intro r
        induction r with
        | zero =>
          intro k n hn hvn
          have hfv := ρ.fromVertex_edges n
          rw [hvn] at hfv
          have hed : ρ.edges n = .upStep k 0 := by
            cases he : ρ.edges n with
            | upStep j s =>
              have h : j = k ∧ s = 0 := by simpa [fmCyclicArena, he] using hfv
              rcases h with ⟨rfl, rfl⟩; rfl
            | vNext _ | vExit _ | downStep _ => simp [fmCyclicArena, he] at hfv
          exact hno_dn k (n + 1) (by omega) (by rw [Play.vertex_succ, hed]; rfl)
        | succ r ih =>
          intro k n hn hvn
          have hfv := ρ.fromVertex_edges n
          rw [hvn] at hfv
          have hed : ρ.edges n = .upStep k (r + 1) := by
            cases he : ρ.edges n with
            | upStep j s =>
              have h : j = k ∧ s = r + 1 := by simpa [fmCyclicArena, he] using hfv
              rcases h with ⟨rfl, rfl⟩; rfl
            | vNext _ | vExit _ | downStep _ => simp [fmCyclicArena, he] at hfv
          exact ih k (n + 1) (by omega) (by rw [Play.vertex_succ, hed]; rfl)
      have hall_neg1 : ∀ n ≥ N, fmCyclicArena.col (ρ.edges n) = -1 := by
        intro n hn
        cases he : ρ.edges n with
        | vNext _ => rfl
        | downStep _ => rfl
        | vExit k =>
          exfalso
          exact hno_up (2 * k) (k + 1) (n + 1) (by omega) (by rw [Play.vertex_succ, he]; rfl)
        | upStep k r =>
          exfalso
          have hfv := ρ.fromVertex_edges n
          rw [he] at hfv
          exact hno_up r k n hn hfv.symm
      have htp_drop : ∀ d : ℕ, tpPrefix ρ.col (N + d) = tpPrefix ρ.col N - (d : ℚ) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← Nat.add_assoc, tpPrefix_succ, Play.col_apply, hall_neg1 (N + d) (by omega), ih]
          push_cast; ring
      constructor
      · intro hmp
        rw [mem_objMPsupGe_iff] at hmp
        obtain ⟨K, hK⟩ := exists_nat_gt (2 * (tpPrefix ρ.col N + (N : ℚ) + 1))
        have hmem := hmp 2 (by omega) (max (N + K) 1) (le_max_right _ _)
        rw [mem_objMPsupGeOpen_iff] at hmem
        rcases hmem with ⟨j, hj, hmp_j⟩
        have hjN : N ≤ j := by have : N + K ≤ j := le_trans (le_max_left _ _) hj; omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjN
        have hpos : (0 : ℚ) < ((N + d : ℕ) : ℚ) := by
          exact_mod_cast (show 0 < N + d by
            have : 1 ≤ N + d := le_trans (le_max_right _ _) hj; omega)
        rw [mpPrefix_eq, le_div_iff₀ hpos, htp_drop d] at hmp_j
        have hdK : (K : ℚ) ≤ (d : ℚ) := by
          exact_mod_cast (show K ≤ d by
            have : N + K ≤ N + d := le_trans (le_max_left _ _) hj; omega)
        push_cast at hmp_j
        linarith
      · obtain ⟨K, hK⟩ := exists_nat_gt (tpPrefix ρ.col N + 1)
        refine not_mem_objTPsupGe_of_eventually_le (N := N + K) (c := -1) (by norm_num)
          (fun j hj => ?_)
        have hjN : N ≤ j := by omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjN
        rw [htp_drop d]
        have hdK : (K : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show K ≤ d by omega)
        linarith
  refine ⟨fun hw => hnot_mp_and_tp.1 (by
      have hgt := (Strategy.isWinning_iff _ _).1 hw ρ hρ_cons
      rw [mem_objMPsupGt] at hgt
      rw [mem_objMPsupGe]
      exact le_of_lt hgt),
    fun hw => hnot_mp_and_tp.1 ((Strategy.isWinning_iff _ _).1 hw ρ hρ_cons),
    fun hw => not_mem_objTPsupInf_of_not_objTPsupGe hnot_mp_and_tp.2
      ((Strategy.isWinning_iff _ _).1 hw ρ hρ_cons),
    fun hw => hnot_mp_and_tp.2 (by
      have hgt := (Strategy.isWinning_iff _ _).1 hw ρ hρ_cons
      rw [mem_objTPsupGt] at hgt
      rw [mem_objTPsupGe]
      exact le_of_lt hgt),
    fun hw => hnot_mp_and_tp.2 ((Strategy.isWinning_iff _ _).1 hw ρ hρ_cons)⟩


end Papers.arxiv_2406_17482
