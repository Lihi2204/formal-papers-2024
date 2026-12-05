module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoga Mahara, "A Polynomial-Time Algorithm
   for Fair and Efficient Allocation with a Fixed Number of Agents", arXiv:2411.01810v1,
   https://arxiv.org/abs/2411.01810v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01810.Defs
public import Mathlib.Order.WithBot
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Algorithms 1, 2, and 3 for Fair and Efficient Allocation

Exact executable formalization of Section 3 (`main.tex:326-522`) of Ryoga Mahara,
*A Polynomial-Time Algorithm for Fair and Efficient Allocation with a Fixed Number of Agents*
(`arXiv:2411.01810`), parameterized over any linearly ordered field `K` (serving both `ℝ` for the
paper's real-valued statements and `ℚ` for exact polynomial-time Turing-machine computation):

* **Prefix sub-instances**: `prefixValuation`, `activeGoods`, `newGoods`, and **Observation 3.2**
  (`ob_hall_prefix`, `main.tex:347-359`).
* **Shortest paths in `G(x, p)`**: `AugWalk`, `augDist`, `reachableAgents`, `reachableGoods`,
  `AugPath`, and `findShortestPath`.
* **Algorithm 3 (`Transfer`, `main.tex:498-521`)**: `transferIndexA`, `transferIndexB`,
  `applyPathTransfer`, and `transferStep`.
* **Algorithm 2 (`FindSolution`, `main.tex:443-468`)**: `beta1`, `beta2`, `beta3`, `betaVal`,
  `betaFactor`, `priceIncreaseStep`, `findSolutionStep`, `findSolutionFuel`, and `findSolution`.
* **Algorithm 1 (`Main Algorithm`, `main.tex:360-377`)**: `addAgentBundle`, `initPriceForNew`,
  `mainAlgorithmAux`, and `mainAlgorithm`.
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible

section PrefixInstances

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K]

/-- Prefix additive valuation restricted to the first `k` agents (`k ≤ n`). -/
@[expose] def prefixValuation (W : AdditiveValuation n m K) {k : ℕ} (hk : k ≤ n) :
    AdditiveValuation k m K where
  weight i g := W.weight (Fin.castLE hk i) g
  weight_nonneg i g := W.weight_nonneg (Fin.castLE hk i) g

theorem prefixValuation_weight (W : AdditiveValuation n m K) {k : ℕ} (hk : k ≤ n)
    (i : Fin k) (g : Fin m) :
    (prefixValuation W hk).weight i g = W.weight (Fin.castLE hk i) g :=
  rfl

/-- Goods included in the current instance after adding the first `k` agents:
`ℳ_k = {g ∈ M | ∃ i < k, v_{i, g} > 0}` (`main.tex:334, 354`). -/
@[expose] def activeGoods (W : AdditiveValuation n m K) {k : ℕ} (hk : k ≤ n) : Finset (Fin m) :=
  valNeighbors (prefixValuation W hk) Finset.univ

/-- Newly added goods at outer iteration `k + 1`:
`M_{k+1} = {g ∈ M \ ℳ_k | v_{k, g} > 0}` (`main.tex:334, 369`). -/
@[expose] def newGoods (W : AdditiveValuation n m K) {k : ℕ} (hk : k < n) : Finset (Fin m) :=
  (Finset.univ \ activeGoods W hk.le).filter fun g => 0 < W.weight ⟨k, hk⟩ g

theorem mem_activeGoods_iff {W : AdditiveValuation n m K} {k : ℕ} (hk : k ≤ n) {g : Fin m} :
    g ∈ activeGoods W hk ↔ ∃ i : Fin k, 0 < W.weight (Fin.castLE hk i) g := by
  simp [activeGoods, mem_valNeighbors, prefixValuation]

theorem activeGoods_zero (W : AdditiveValuation n m K) :
    activeGoods W (Nat.zero_le n) = ∅ := by
  ext g
  simp [mem_activeGoods_iff]

theorem mem_newGoods_iff {W : AdditiveValuation n m K} {k : ℕ} (hk : k < n) {g : Fin m} :
    g ∈ newGoods W hk ↔ g ∉ activeGoods W hk.le ∧ 0 < W.weight ⟨k, hk⟩ g := by
  simp [newGoods]

theorem disjoint_activeGoods_newGoods (W : AdditiveValuation n m K) {k : ℕ} (hk : k < n) :
    Disjoint (activeGoods W hk.le) (newGoods W hk) :=
  Finset.disjoint_left.2 fun _ hg hnew => (mem_newGoods_iff hk).1 hnew |>.1 hg

theorem activeGoods_succ (W : AdditiveValuation n m K) {k : ℕ} (hk : k < n) :
    activeGoods W (Nat.succ_le_of_lt hk) = activeGoods W hk.le ∪ newGoods W hk := by
  ext g
  simp only [Finset.mem_union, mem_activeGoods_iff, mem_newGoods_iff]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hlt : i.val < k
    · exact Or.inl ⟨⟨i.val, hlt⟩, hi⟩
    · have heq : i.val = k := by omega
      have hcast : Fin.castLE (Nat.succ_le_of_lt hk) i = ⟨k, hk⟩ := Fin.ext heq
      rw [hcast] at hi
      by_cases hold : ∃ j : Fin k, 0 < W.weight (Fin.castLE hk.le j) g
      · exact Or.inl hold
      · exact Or.inr ⟨hold, hi⟩
  · rintro (⟨i, hi⟩ | ⟨_, hi⟩)
    · exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last k, hi⟩

theorem activeGoods_full {W : AdditiveValuation n m K} (hvalid : IsValidInstance W) :
    activeGoods W le_rfl = Finset.univ := by
  ext g
  simp only [mem_activeGoods_iff, Fin.castLE_rfl, Finset.mem_univ, iff_true]
  exact hvalid.1 g

theorem weight_eq_zero_of_lt_of_mem_newGoods {W : AdditiveValuation n m K} {k : ℕ} (hk : k < n)
    {j : Fin k} {g : Fin m} (hg : g ∈ newGoods W hk) :
    W.weight (Fin.castLE hk.le j) g = 0 := by
  have hnot : g ∉ activeGoods W hk.le := (mem_newGoods_iff hk).1 hg |>.1
  have hle : W.weight (Fin.castLE hk.le j) g ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact hnot ((mem_activeGoods_iff hk.le).2 ⟨j, hpos⟩)
  exact le_antisymm hle (W.weight_nonneg _ g)

/-- Valuation neighborhood restricted to a subset `active ⊆ M`. -/
@[expose] def valNeighborsOn {k : ℕ} (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (S : Finset (Fin k)) : Finset (Fin m) :=
  active.filter fun g => ∃ i ∈ S, 0 < W.weight i g

theorem mem_valNeighborsOn {k : ℕ} {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {S : Finset (Fin k)} {g : Fin m} :
    g ∈ valNeighborsOn W active S ↔ g ∈ active ∧ ∃ i ∈ S, 0 < W.weight i g := by
  simp [valNeighborsOn]

theorem valNeighborsOn_activeGoods (W : AdditiveValuation n m K) {k : ℕ} (hk : k ≤ n)
    (S : Finset (Fin k)) :
    valNeighborsOn (prefixValuation W hk) (activeGoods W hk) S =
      valNeighbors (prefixValuation W hk) S := by
  ext g
  rw [mem_valNeighborsOn, mem_valNeighbors, mem_activeGoods_iff]
  exact ⟨fun h => h.2, fun ⟨i, hi, hpos⟩ => ⟨⟨i, hpos⟩, ⟨i, hi, hpos⟩⟩⟩

/-- **Observation 3.2 (`ob:hall`, `main.tex:347-359`)**: if `(N, M, V)` satisfies Hall's condition,
then every prefix instance `([k], ℳ_k, V_k)` satisfies Hall's condition (both before and after
adding agent `k`). -/
theorem ob_hall_prefix {W : AdditiveValuation n m K} (hhall : SatisfiesHallCondition W)
    {k : ℕ} (hk : k ≤ n) :
    SatisfiesHallCondition (prefixValuation W hk) ∧
      ∀ S : Finset (Fin k),
        S.card ≤ (valNeighborsOn (prefixValuation W hk) (activeGoods W hk) S).card := by
  have hhall_k : SatisfiesHallCondition (prefixValuation W hk) := fun S => by
    let emb : Fin k ↪ Fin n := Fin.castLEEmb hk
    have hEq : valNeighbors (prefixValuation W hk) S = valNeighbors W (S.map emb) := by
      ext g
      simp only [mem_valNeighbors, Finset.mem_map, prefixValuation, emb, Fin.castLEEmb_apply]
      constructor
      · rintro ⟨i, hi, hpos⟩
        exact ⟨Fin.castLE hk i, ⟨i, hi, rfl⟩, hpos⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, hpos⟩
        exact ⟨i, hi, hpos⟩
    rw [hEq, ← Finset.card_map emb]
    exact hhall (S.map emb)
  exact ⟨hhall_k, fun S => by rw [valNeighborsOn_activeGoods]; exact hhall_k S⟩

end PrefixInstances

/-! ### Shortest paths and reachability in the augmented MBB graph `G(x, p)` -/

section AugmentedGraph

variable {k m : ℕ} {K : Type*} [Field K] [LinearOrder K]

/-- An agent-level walk of length `r` (corresponding to a directed walk of length `2r` in the
bipartite augmented MBB graph `G(x, p)`) from agent `u` to agent `v`. -/
@[expose] def AugWalk (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) : ℕ → Fin k → Fin k → Prop
  | 0, u, v => u = v
  | r + 1, u, v => ∃ w : Fin k, AugWalk W active A p r u w ∧ AugStep W active A p w v

theorem augWalk_trans {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {r₁ r₂ : ℕ} {u v w : Fin k}
    (h₁ : AugWalk W active A p r₁ u v) (h₂ : AugWalk W active A p r₂ v w) :
    AugWalk W active A p (r₁ + r₂) u w := by
  induction r₂ generalizing w with
  | zero => exact h₂ ▸ h₁
  | succ r₂ ih =>
    obtain ⟨z, hz, hstep⟩ := h₂
    exact ⟨z, ih hz, hstep⟩

theorem exists_augWalk_lt_card {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {r : ℕ} {u v : Fin k}
    (hw : AugWalk W active A p r u v) :
    ∃ r' < k, AugWalk W active A p r' u v := by
  induction r using Nat.strong_induction_on generalizing v with
  | ind r ih =>
    by_cases hr : r < k
    · exact ⟨r, hr, hw⟩
    · have hseq : ∀ t (w : Fin k), AugWalk W active A p t u w →
          ∃ f : Fin (t + 1) → Fin k,
            f 0 = u ∧ f ⟨t, Nat.lt_succ_self t⟩ = w ∧
              ∀ s : Fin t, AugStep W active A p (f s.castSucc) (f s.succ) := by
        intro t
        induction t with
        | zero =>
          intro w hw0
          refine ⟨fun _ => u, rfl, hw0, fun s => s.elim0⟩
        | succ t iht =>
          intro w ⟨z, htz, hstep⟩
          obtain ⟨f, hf0, hft, hsteps⟩ := iht z htz
          refine ⟨Fin.snoc f w, ?_, ?_, ?_⟩
          · rw [show (0 : Fin (t + 1 + 1)) = (0 : Fin (t + 1)).castSucc from rfl,
              Fin.snoc_castSucc, hf0]
          · rw [show (⟨t + 1, Nat.lt_succ_self (t + 1)⟩ : Fin (t + 1 + 1)) = Fin.last (t + 1)
              from rfl, Fin.snoc_last]
          · intro s
            refine Fin.lastCases ?_ (fun s' => ?_) s
            · rw [show (Fin.last t).castSucc = (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).castSucc
                from rfl, Fin.snoc_castSucc,
                show (Fin.last t).succ = Fin.last (t + 1) from rfl, Fin.snoc_last, hft]
              exact hstep
            · rw [show s'.castSucc.castSucc = (s'.castSucc).castSucc from rfl, Fin.snoc_castSucc,
                show s'.castSucc.succ = (s'.succ).castSucc from rfl, Fin.snoc_castSucc]
              exact hsteps s'
      obtain ⟨f, hf0, hfr, hsteps⟩ := hseq r v hw
      have hnotinj : ¬ Function.Injective f := fun hinj => by
        have hle := Fintype.card_le_of_injective f hinj
        simp only [Fintype.card_fin] at hle
        omega
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
      wlog hlt : a < b generalizing a b
      · exact this b a hab_eq.symm hab_ne.symm (lt_of_le_of_ne (not_lt.1 hlt) hab_ne.symm)
      have hwalk_seg : ∀ (c : Fin (r + 1)) (δ : ℕ) (hcd : c.val + δ < r + 1),
          AugWalk W active A p δ (f c) (f ⟨c.val + δ, hcd⟩) := by
        intro c δ
        induction δ with
        | zero => intro _; rfl
        | succ δ ihδ =>
          intro hcd
          have hd' : c.val + δ < r + 1 := by omega
          have hd_lt : c.val + δ < r := by omega
          have hlast : (⟨c.val + (δ + 1), hcd⟩ : Fin (r + 1)) =
              (⟨c.val + δ, hd_lt⟩ : Fin r).succ := Fin.ext (by simp; omega)
          rw [hlast]
          exact ⟨f ⟨c.val + δ, hd'⟩, ihδ hd', hsteps ⟨c.val + δ, hd_lt⟩⟩
      have hw1 : AugWalk W active A p a.val u (f a) := by
        have h := hwalk_seg 0 a.val (by simpa using a.isLt)
        simpa [hf0] using h
      have hw2 : AugWalk W active A p (r - b.val) (f b) v := by
        have h := hwalk_seg b (r - b.val) (by omega)
        have hidx : (⟨b.val + (r - b.val), by omega⟩ : Fin (r + 1)) =
            ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by simp; omega)
        rw [hidx, hfr] at h
        exact h
      rw [← hab_eq] at hw2
      have hshort : AugWalk W active A p (a.val + (r - b.val)) u v := augWalk_trans hw1 hw2
      exact ih (a.val + (r - b.val)) (by omega) hshort

/-- One Bellman–Ford / BFS distance-relaxation step on the agent graph of `G(x, p)`. -/
@[expose] def augDistStep (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (d : Fin k → ℕ) (j : Fin k) : ℕ :=
  let preds := Finset.univ.filter fun u : Fin k => AugStep W active A p u j
  if h : preds.Nonempty then
    min (d j) ((preds.image fun u => min k (d u + 1)).min' (h.image _))
  else
    d j

/-- Initial distance vector `0` on `L` and `k` outside `L`. -/
@[expose] def augDistInit (L : Finset (Fin k)) (i : Fin k) : ℕ :=
  if i ∈ L then 0 else k

theorem augDistStep_eq_dite (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (d : Fin k → ℕ) (j : Fin k) :
    augDistStep W active A p d j =
      let preds := Finset.univ.filter fun u : Fin k => AugStep W active A p u j
      if h : preds.Nonempty then
        min (d j) ((preds.image fun u => min k (d u + 1)).min' (h.image _))
      else d j :=
  rfl

theorem augDistInit_eq_ite (L : Finset (Fin k)) (i : Fin k) :
    augDistInit L i = if i ∈ L then 0 else k :=
  rfl

/-- Shortest agent-path distance from `L` in `G(x, p)` (capped at `k`, which signals
unreachability), matching `level(i, t)` (`main.tex:692-694`) when `L = {k_last}`. -/
@[expose] def augDist (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) : Fin k → ℕ :=
  (augDistStep W active A p)^[k] (augDistInit L)

private theorem augDistStep_le_self (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (d : Fin k → ℕ) (j : Fin k) :
    augDistStep W active A p d j ≤ d j := by
  dsimp only [augDistStep]
  split_ifs
  · exact Nat.min_le_left _ _
  · exact le_rfl

private theorem augDistStep_le_of_step (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (d : Fin k → ℕ) {u j : Fin k}
    (hstep : AugStep W active A p u j) :
    augDistStep W active A p d j ≤ min k (d u + 1) := by
  have hu : u ∈ Finset.univ.filter (fun w : Fin k => AugStep W active A p w j) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ u, hstep⟩
  have hne : (Finset.univ.filter fun w : Fin k => AugStep W active A p w j).Nonempty := ⟨u, hu⟩
  dsimp only [augDistStep]
  rw [dite_eq_left hne]
  exact (Nat.min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu))

private theorem augDistStep_iter_le_k (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) (t : ℕ) (i : Fin k) :
    ((augDistStep W active A p)^[t] (augDistInit L)) i ≤ k := by
  induction t with
  | zero =>
    dsimp [augDistInit]
    split_ifs <;> omega
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (augDistStep_le_self W active A p _ i).trans ih

private theorem augDistStep_iter_le_of_walk (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) :
    ∀ {t r : ℕ} {i : Fin k}, r ≤ t → (∃ s ∈ L, AugWalk W active A p r s i) →
      ((augDistStep W active A p)^[t] (augDistInit L)) i ≤ r
  | t, 0, i, _, ⟨s, hs, hEq⟩ => by
    subst hEq
    clear * - hs
    induction t with
    | zero => simp [augDistInit, hs]
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (augDistStep_le_self W active A p _ s).trans ih
  | 0, r + 1, _, hle, _ => by omega
  | t + 1, r + 1, i, hle, ⟨s, hs, w, hw, hstep⟩ => by
    rw [Function.iterate_succ_apply']
    have ih := augDistStep_iter_le_of_walk W active A p L (t := t) (r := r) (i := w)
      (by omega) ⟨s, hs, hw⟩
    exact (augDistStep_le_of_step W active A p _ hstep).trans ((Nat.min_le_right _ _).trans
      (Nat.add_le_add_right ih 1))

private theorem augDistStep_iter_exists_walk (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) :
    ∀ (t : ℕ) (i : Fin k),
      ((augDistStep W active A p)^[t] (augDistInit L)) i < k →
        ∃ s ∈ L, AugWalk W active A p (((augDistStep W active A p)^[t] (augDistInit L)) i) s i
  | 0, i, hlt => by
    dsimp [augDistInit] at hlt ⊢
    split_ifs at hlt ⊢ with hi
    · exact ⟨i, hi, rfl⟩
    · omega
  | t + 1, i, hlt => by
    rw [Function.iterate_succ_apply'] at hlt ⊢
    set d := (augDistStep W active A p)^[t] (augDistInit L)
    dsimp only [augDistStep] at hlt ⊢
    set preds := Finset.univ.filter fun u : Fin k => AugStep W active A p u i
    split_ifs at hlt ⊢ with hne
    · rcases min_cases (d i) ((preds.image fun u => min k (d u + 1)).min' (hne.image _))
        with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hlt ⊢
        exact augDistStep_iter_exists_walk W active A p L t i hlt
      · rw [hmin] at hlt ⊢
        obtain ⟨u, hu_mem, hu_eq⟩ :=
          Finset.mem_image.1 (Finset.min'_mem (preds.image fun u => min k (d u + 1)) (hne.image _))
        have hstep : AugStep W active A p u i := (Finset.mem_filter.1 hu_mem).2
        rw [← hu_eq] at hlt ⊢
        have hdu : d u + 1 < k := by omega
        have hmin_u : min k (d u + 1) = d u + 1 := Nat.min_eq_right hdu.le
        rw [hmin_u]
        have hdu_lt : ((augDistStep W active A p)^[t] (augDistInit L)) u < k := by
          change d u < k; omega
        obtain ⟨s, hs, hwalk⟩ := augDistStep_iter_exists_walk W active A p L t u hdu_lt
        exact ⟨s, hs, u, hwalk, hstep⟩
    · exact augDistStep_iter_exists_walk W active A p L t i hlt

theorem augDist_le_k (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) (i : Fin k) :
    augDist W active A p L i ≤ k :=
  augDistStep_iter_le_k W active A p L k i

theorem augDist_le_of_walk {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {L : Finset (Fin k)} {r : ℕ} {s i : Fin k}
    (hs : s ∈ L) (hw : AugWalk W active A p r s i) :
    augDist W active A p L i ≤ r := by
  by_cases hr : r ≤ k
  · exact augDistStep_iter_le_of_walk W active A p L hr ⟨s, hs, hw⟩
  · exact (augDist_le_k W active A p L i).trans (by omega)

theorem augDist_exists_walk {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {L : Finset (Fin k)} {i : Fin k}
    (hlt : augDist W active A p L i < k) :
    ∃ s ∈ L, AugWalk W active A p (augDist W active A p L i) s i :=
  augDistStep_iter_exists_walk W active A p L k i hlt

theorem augDist_lt_k_iff {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {L : Finset (Fin k)} {i : Fin k} :
    augDist W active A p L i < k ↔ ∃ r : ℕ, ∃ s ∈ L, AugWalk W active A p r s i := by
  constructor
  · intro hlt
    obtain ⟨s, hs, hw⟩ := augDist_exists_walk hlt
    exact ⟨augDist W active A p L i, s, hs, hw⟩
  · rintro ⟨r, s, hs, hw⟩
    obtain ⟨r', hr', hw'⟩ := exists_augWalk_lt_card hw
    exact (augDist_le_of_walk hs hw').trans_lt hr'

theorem augDist_eq_zero_iff {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {L : Finset (Fin k)} {i : Fin k}
    (hk : 0 < k) : augDist W active A p L i = 0 ↔ i ∈ L := by
  constructor
  · intro h0
    obtain ⟨s, hs, hw⟩ := augDist_exists_walk (by omega : augDist W active A p L i < k)
    rw [h0] at hw
    exact hw ▸ hs
  · intro hi
    exact Nat.eq_zero_of_le_zero (augDist_le_of_walk (r := 0) hi rfl)

theorem augDist_le_succ_of_step {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {L : Finset (Fin k)} {u j : Fin k}
    (hstep : AugStep W active A p u j) :
    augDist W active A p L j ≤ augDist W active A p L u + 1 := by
  by_cases hu : augDist W active A p L u < k
  · obtain ⟨s, hs, hw⟩ := augDist_exists_walk hu
    exact augDist_le_of_walk hs ⟨u, hw, hstep⟩
  · have hge := augDist_le_k W active A p L j
    omega

theorem augDist_exists_pred {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {L : Finset (Fin k)} {j : Fin k} {r : ℕ}
    (hEq : augDist W active A p L j = r + 1) (hlt : r + 1 < k) :
    ∃ u : Fin k, augDist W active A p L u = r ∧ AugStep W active A p u j := by
  obtain ⟨s, hs, hw⟩ := augDist_exists_walk (hEq.symm ▸ hlt)
  rw [hEq] at hw
  obtain ⟨u, hwu, hstep⟩ := hw
  refine ⟨u, ?_, hstep⟩
  have hle : augDist W active A p L u ≤ r := augDist_le_of_walk hs hwu
  have hge : r + 1 ≤ augDist W active A p L u + 1 := hEq ▸ augDist_le_succ_of_step hstep
  omega

/-- Agents reachable from `L` via directed paths in `G(x, p)` (`R_𝒩`, `main.tex:390`). -/
@[expose] def reachableAgents (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun i => augDist W active A p L i < k

/-- Goods reachable from `L` via directed paths in `G(x, p)` (`R_ℳ`, `main.tex:390`). -/
@[expose] def reachableGoods (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) : Finset (Fin m) :=
  active.filter fun g => ∃ i ∈ reachableAgents W active A p L, g ∈ mbbSetOn W active p i

theorem mem_reachableAgents_iff {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {L : Finset (Fin k)} {i : Fin k} :
    i ∈ reachableAgents W active A p L ↔ augDist W active A p L i < k := by
  simp [reachableAgents]

theorem mem_reachableGoods_iff {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {L : Finset (Fin k)} {g : Fin m} :
    g ∈ reachableGoods W active A p L ↔
      g ∈ active ∧ ∃ i ∈ reachableAgents W active A p L, g ∈ mbbSetOn W active p i := by
  simp [reachableGoods]

theorem subset_reachableAgents {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {L : Finset (Fin k)} (hk : 0 < k) :
    L ⊆ reachableAgents W active A p L := fun i hi => by
  have h0 : augDist W active A p L i = 0 := (augDist_eq_zero_iff hk).2 hi
  exact mem_reachableAgents_iff.2 (h0.symm ▸ hk)

/-- Under the MBB invariant `x_i ⊆ MBB_i` and `A.allocatedGoods = active`, the reachable goods
`R_ℳ` are precisely the goods currently held by reachable agents `R_𝒩`. -/
theorem mem_reachableGoods_iff_owner_reachable {W : AdditiveValuation k m K}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K} {L : Finset (Fin k)}
    (halloc : A.allocatedGoods = active) (hmbb : IsMBBAllocationOn W active A p) {g : Fin m} :
    g ∈ reachableGoods W active A p L ↔
      ∃ i ∈ reachableAgents W active A p L, g ∈ A.bundle i := by
  rw [mem_reachableGoods_iff]
  constructor
  · rintro ⟨hg, u, hu, hgmbb⟩
    have hg_alloc : g ∈ A.allocatedGoods := halloc.symm ▸ hg
    obtain ⟨j, hj⟩ := BundleAllocation.mem_allocatedGoods.1 hg_alloc
    refine ⟨j, ?_, hj⟩
    rw [mem_reachableAgents_iff, augDist_lt_k_iff] at hu ⊢
    obtain ⟨r, s, hs, hw⟩ := hu
    exact ⟨r + 1, s, hs, u, hw, g, hg, hgmbb, hj⟩
  · rintro ⟨i, hi, hgi⟩
    have hg_act : g ∈ active := halloc ▸ BundleAllocation.mem_allocatedGoods.2 ⟨i, hgi⟩
    exact ⟨hg_act, i, hi, hmbb i hgi⟩

/-- An explicit alternating path `P = (i_0, g_1, i_1, ..., g_ℓ, i_ℓ)` in `G(x, p)`. -/
structure AugPath (k m : ℕ) where
  /-- Half-length `ℓ` (number of goods / agent steps along the path). -/
  len : ℕ
  /-- Agents `i_0, ..., i_ℓ` along the path. -/
  agent : Fin (len + 1) → Fin k
  /-- Goods `g_1, ..., g_ℓ` along the path (0-indexed: `good r` is `g_{r+1}`). -/
  good : Fin len → Fin m

/-- Validity of an `AugPath` as a shortest path from `L` to `K` in `G(x, p)`. -/
structure IsShortestAugPath (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L Kset : Finset (Fin k))
    (P : AugPath k m) : Prop where
  /-- Starting agent lies in `L`. -/
  start_mem : P.agent 0 ∈ L
  /-- Ending agent lies in `K`. -/
  end_mem : P.agent ⟨P.len, Nat.lt_succ_self P.len⟩ ∈ Kset
  /-- Every step `(i_r, g_{r+1}, i_{r+1})` consists of an MBB edge and an allocation edge. -/
  step_valid : ∀ r : Fin P.len,
    P.good r ∈ active ∧ P.good r ∈ mbbSetOn W active p (P.agent r.castSucc) ∧
      P.good r ∈ A.bundle (P.agent r.succ)
  /-- Every agent on the path sits at exact shortest-path level `r`. -/
  agent_level : ∀ r : Fin (P.len + 1), augDist W active A p L (P.agent r) = r.val
  /-- Every reachable agent in `K` has distance at least `P.len`. -/
  min_len : ∀ j ∈ Kset, P.len ≤ augDist W active A p L j

theorem IsShortestAugPath.agent_injective {W : AdditiveValuation k m K}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    {L Kset : Finset (Fin k)} {P : AugPath k m}
    (hP : IsShortestAugPath W active A p L Kset P) : Function.Injective P.agent := by
  intro r₁ r₂ hEq
  have h1 := hP.agent_level r₁
  have h2 := hP.agent_level r₂
  rw [hEq] at h1
  exact Fin.ext (h1.symm.trans h2)

theorem IsShortestAugPath.good_injective {W : AdditiveValuation k m K}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    {L Kset : Finset (Fin k)} {P : AugPath k m}
    (hP : IsShortestAugPath W active A p L Kset P) : Function.Injective P.good := by
  intro r₁ r₂ hEq
  have h1 := (hP.step_valid r₁).2.2
  have h2 := (hP.step_valid r₂).2.2
  rw [hEq] at h1
  have hagent := A.eq_of_mem_bundle h1 h2
  have hs := hP.agent_injective hagent
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val hs))

/-- Append one step `(g, target)` to the end of an `AugPath`. -/
@[expose] def AugPath.snoc (P : AugPath k m) (g : Fin m) (target : Fin k) : AugPath k m where
  len := P.len + 1
  agent := Fin.snoc P.agent target
  good := Fin.snoc P.good g

theorem AugPath.snoc_len (P : AugPath k m) (g : Fin m) (target : Fin k) :
    (P.snoc g target).len = P.len + 1 :=
  rfl

theorem AugPath.snoc_agent (P : AugPath k m) (g : Fin m) (target : Fin k) :
    (P.snoc g target).agent = Fin.snoc P.agent target :=
  rfl

theorem AugPath.snoc_good (P : AugPath k m) (g : Fin m) (target : Fin k) :
    (P.snoc g target).good = Fin.snoc P.good g :=
  rfl

/-- Computable reconstruction of a shortest path of length `r` ending at `target` with
`augDist target = r < k`. -/
@[expose] def reconstructPathAux (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) :
    (r : ℕ) → (target : Fin k) →
      augDist W active A p L target = r → r < k → AugPath k m
  | 0, target, _, _ =>
      { len := 0, agent := fun _ => target, good := Fin.elim0 }
  | r + 1, target, hEq, hlt =>
      let preds := Finset.univ.filter fun u : Fin k =>
        augDist W active A p L u = r ∧ AugStep W active A p u target
      have hne : preds.Nonempty := by
        obtain ⟨u, hu, hstep⟩ := augDist_exists_pred hEq hlt
        exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu, hstep⟩⟩
      let u := preds.min' hne
      have hu_spec : augDist W active A p L u = r ∧ AugStep W active A p u target :=
        (Finset.mem_filter.1 (preds.min'_mem hne)).2
      let goods := active.filter fun g : Fin m =>
        g ∈ mbbSetOn W active p u ∧ g ∈ A.bundle target
      have hg_ne : goods.Nonempty := by
        obtain ⟨g, hg, hmbb, hbun⟩ := hu_spec.2
        exact ⟨g, Finset.mem_filter.2 ⟨hg, hmbb, hbun⟩⟩
      let g := goods.min' hg_ne
      (reconstructPathAux W active A p L r u hu_spec.1 (by omega)).snoc g target

theorem reconstructPathAux_zero (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) (target : Fin k)
    (hEq : augDist W active A p L target = 0) (hlt : 0 < k) :
    reconstructPathAux W active A p L 0 target hEq hlt =
      { len := 0, agent := fun _ => target, good := Fin.elim0 } :=
  rfl

theorem reconstructPathAux_succ (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) (r : ℕ) (target : Fin k)
    (hEq : augDist W active A p L target = r + 1) (hlt : r + 1 < k) :
    reconstructPathAux W active A p L (r + 1) target hEq hlt =
      let preds := Finset.univ.filter fun u : Fin k =>
        augDist W active A p L u = r ∧ AugStep W active A p u target
      have hne : preds.Nonempty := by
        obtain ⟨u, hu, hstep⟩ := augDist_exists_pred hEq hlt
        exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu, hstep⟩⟩
      let u := preds.min' hne
      have hu_spec : augDist W active A p L u = r ∧ AugStep W active A p u target :=
        (Finset.mem_filter.1 (preds.min'_mem hne)).2
      let goods := active.filter fun g : Fin m =>
        g ∈ mbbSetOn W active p u ∧ g ∈ A.bundle target
      have hg_ne : goods.Nonempty := by
        obtain ⟨g, hg, hmbb, hbun⟩ := hu_spec.2
        exact ⟨g, Finset.mem_filter.2 ⟨hg, hmbb, hbun⟩⟩
      let g := goods.min' hg_ne
      (reconstructPathAux W active A p L r u hu_spec.1 (by omega)).snoc g target :=
  rfl

private theorem reconstructPathAux_spec (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) :
    ∀ (r : ℕ) (target : Fin k) (hEq : augDist W active A p L target = r) (hlt : r < k),
      let P := reconstructPathAux W active A p L r target hEq hlt
      P.len = r ∧
      P.agent 0 ∈ L ∧
      P.agent ⟨P.len, Nat.lt_succ_self P.len⟩ = target ∧
      (∀ s : Fin P.len,
        P.good s ∈ active ∧ P.good s ∈ mbbSetOn W active p (P.agent s.castSucc) ∧
          P.good s ∈ A.bundle (P.agent s.succ)) ∧
      (∀ s : Fin (P.len + 1), augDist W active A p L (P.agent s) = s.val)
  | 0, target, hEq, hlt => by
    dsimp only [reconstructPathAux]
    refine ⟨rfl, (augDist_eq_zero_iff (by omega)).1 hEq, rfl, fun s => s.elim0, fun s => ?_⟩
    have hs : s.val = 0 := by omega
    simpa [hs] using hEq
  | r + 1, target, hEq, hlt => by
    dsimp only [reconstructPathAux]
    set preds := Finset.univ.filter fun u : Fin k =>
      augDist W active A p L u = r ∧ AugStep W active A p u target
    have hne : preds.Nonempty := by
      obtain ⟨u, hu, hstep⟩ := augDist_exists_pred hEq hlt
      exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu, hstep⟩⟩
    set u := preds.min' hne
    have hu_spec : augDist W active A p L u = r ∧ AugStep W active A p u target :=
      (Finset.mem_filter.1 (preds.min'_mem hne)).2
    set goods := active.filter fun g : Fin m =>
      g ∈ mbbSetOn W active p u ∧ g ∈ A.bundle target
    have hg_ne : goods.Nonempty := by
      obtain ⟨g, hg, hmbb, hbun⟩ := hu_spec.2
      exact ⟨g, Finset.mem_filter.2 ⟨hg, hmbb, hbun⟩⟩
    set g := goods.min' hg_ne
    have hg_spec : g ∈ active ∧ g ∈ mbbSetOn W active p u ∧ g ∈ A.bundle target := by
      have hmem := Finset.mem_filter.1 (goods.min'_mem hg_ne)
      exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
    have ih := reconstructPathAux_spec W active A p L r u hu_spec.1 (by omega)
    set Q := reconstructPathAux W active A p L r u hu_spec.1 (by omega)
    obtain ⟨hQlen, hQ0, hQend, hQsteps, hQlvl⟩ := ih
    refine ⟨by simp [AugPath.snoc, hQlen], ?_, ?_, ?_, ?_⟩
    · have hsnoc : (Q.snoc g target).agent 0 = Q.agent 0 :=
        Fin.snoc_castSucc (α := fun _ => Fin k) target Q.agent 0
      exact hsnoc.symm ▸ hQ0
    · have hl : (⟨Q.len + 1, Nat.lt_succ_self (Q.len + 1)⟩ : Fin (Q.len + 1 + 1)) =
          Fin.last (Q.len + 1) := rfl
      simp [AugPath.snoc, hl]
    · intro s
      dsimp only [AugPath.snoc] at s ⊢
      refine Fin.lastCases ?_ (fun s' => ?_) s
      · have hcs : (Fin.last Q.len).castSucc = Fin.castSucc ⟨Q.len, Nat.lt_succ_self Q.len⟩ := rfl
        have hsu : (Fin.last Q.len).succ = Fin.last (Q.len + 1) := rfl
        rw [Fin.snoc_last, hcs, Fin.snoc_castSucc, hsu, Fin.snoc_last, hQend]
        exact hg_spec
      · have hcs : s'.castSucc.castSucc = (s'.castSucc).castSucc := rfl
        have hsu : s'.castSucc.succ = (s'.succ).castSucc := rfl
        rw [Fin.snoc_castSucc, hcs, Fin.snoc_castSucc, hsu, Fin.snoc_castSucc]
        exact hQsteps s'
    · intro s
      dsimp only [AugPath.snoc] at s ⊢
      refine Fin.lastCases ?_ (fun s' => ?_) s
      · rw [Fin.snoc_last, hEq, hQlen, Fin.val_last]
      · rw [Fin.snoc_castSucc, Fin.val_castSucc]
        exact hQlvl s'

/-- Computably finds a shortest directed path in `G(x, p)` from `L` to `Kset` whenever
`(Kset ∩ reachableAgents).Nonempty` (`main.tex:505`). -/
@[expose] def findShortestPath (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L Kset : Finset (Fin k))
    (hne : (Kset ∩ reachableAgents W active A p L).Nonempty) : AugPath k m :=
  let reachK := Kset ∩ reachableAgents W active A p L
  let minD := (reachK.image (augDist W active A p L)).min' (hne.image _)
  let minTargets := reachK.filter fun j => augDist W active A p L j = minD
  have hmt : minTargets.Nonempty := by
    obtain ⟨j, hj, hjEq⟩ :=
      Finset.mem_image.1 (Finset.min'_mem (reachK.image (augDist W active A p L)) (hne.image _))
    exact ⟨j, Finset.mem_filter.2 ⟨hj, hjEq⟩⟩
  let target := minTargets.min' hmt
  have htarget_mem : target ∈ reachK ∧ augDist W active A p L target = minD :=
    Finset.mem_filter.1 (minTargets.min'_mem hmt)
  have hlt : minD < k := htarget_mem.2 ▸
    mem_reachableAgents_iff.1 (Finset.mem_inter.1 htarget_mem.1).2
  reconstructPathAux W active A p L minD target htarget_mem.2 hlt

theorem isShortestAugPath_findShortestPath (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L Kset : Finset (Fin k))
    (hne : (Kset ∩ reachableAgents W active A p L).Nonempty) :
    IsShortestAugPath W active A p L Kset (findShortestPath W active A p L Kset hne) := by
  dsimp only [findShortestPath]
  set reachK := Kset ∩ reachableAgents W active A p L
  set minD := (reachK.image (augDist W active A p L)).min' (hne.image _)
  set minTargets := reachK.filter fun j => augDist W active A p L j = minD
  have hmt : minTargets.Nonempty := by
    obtain ⟨j, hj, hjEq⟩ :=
      Finset.mem_image.1 (Finset.min'_mem (reachK.image (augDist W active A p L)) (hne.image _))
    exact ⟨j, Finset.mem_filter.2 ⟨hj, hjEq⟩⟩
  set target := minTargets.min' hmt
  have htarget_mem : target ∈ reachK ∧ augDist W active A p L target = minD :=
    Finset.mem_filter.1 (minTargets.min'_mem hmt)
  have hlt : minD < k := htarget_mem.2 ▸
    mem_reachableAgents_iff.1 (Finset.mem_inter.1 htarget_mem.1).2
  obtain ⟨hlen, h0, hend, hsteps, hlvl⟩ :=
    reconstructPathAux_spec W active A p L minD target htarget_mem.2 hlt
  refine ⟨h0, hend.symm ▸ (Finset.mem_inter.1 htarget_mem.1).1, hsteps, hlvl, fun j hj => ?_⟩
  rw [hlen]
  by_cases hjr : j ∈ reachableAgents W active A p L
  · exact Finset.min'_le (reachK.image (augDist W active A p L)) _
      (Finset.mem_image_of_mem _ (Finset.mem_inter.2 ⟨hj, hjr⟩))
  · have hge : k ≤ augDist W active A p L j := not_lt.1 (mt mem_reachableAgents_iff.2 hjr)
    exact hlt.le.trans hge

end AugmentedGraph

/-! ### Algorithm 3 (`Transfer`, `main.tex:498-521`) -/

section TransferAlg

variable {k m : ℕ} {K : Type*} [Field K] [LinearOrder K]

/-- Critical index `a ∈ {1, ..., P.len}`: smallest positive index along `P` with
`p(x_{i_a} \ {g_a}) ≥ max(x, p̂)` (`main.tex:506`). -/
@[expose] def transferIndexA (hk : 0 < k) (A : BundleAllocation k m) (p : Fin m → K)
    (P : AugPath k m) : ℕ :=
  let cands := (Finset.univ : Finset (Fin P.len)).filter fun r =>
    maxViolation hk A p ≤ spending p (A.bundle (P.agent r.succ) \ {P.good r})
  if h : cands.Nonempty then (cands.min' h).val + 1 else P.len

/-- Critical index `b ∈ {0, ..., a - 1}`: largest index `1 ≤ r < a` with
`p(x_{i_r} ∪ {g_{r+1}} \ {g_r}) ≤ max(x, p̂)`, or `0` if none exists (`main.tex:507`). -/
@[expose] def transferIndexB (hk : 0 < k) (A : BundleAllocation k m) (p : Fin m → K)
    (P : AugPath k m) (a : ℕ) : ℕ :=
  let cands := (Finset.univ : Finset (Fin P.len)).filter fun r =>
    1 ≤ r.val ∧ r.val < a ∧
      spending p (insert (P.good r) (A.bundle (P.agent r.castSucc)) \
        {P.good ⟨r.val - 1, by omega⟩}) ≤ maxViolation hk A p
  if h : cands.Nonempty then (cands.max' h).val else 0

theorem transferIndexA_eq_dite (hk : 0 < k) (A : BundleAllocation k m) (p : Fin m → K)
    (P : AugPath k m) :
    transferIndexA hk A p P =
      let cands := (Finset.univ : Finset (Fin P.len)).filter fun r =>
        maxViolation hk A p ≤ spending p (A.bundle (P.agent r.succ) \ {P.good r})
      if h : cands.Nonempty then (cands.min' h).val + 1 else P.len :=
  rfl

theorem transferIndexB_eq_dite (hk : 0 < k) (A : BundleAllocation k m) (p : Fin m → K)
    (P : AugPath k m) (a : ℕ) :
    transferIndexB hk A p P a =
      let cands := (Finset.univ : Finset (Fin P.len)).filter fun r =>
        1 ≤ r.val ∧ r.val < a ∧
          spending p (insert (P.good r) (A.bundle (P.agent r.castSucc)) \
            {P.good ⟨r.val - 1, by omega⟩}) ≤ maxViolation hk A p
      if h : cands.Nonempty then (cands.max' h).val else 0 :=
  rfl

theorem transferIndexA_spec {hk : 0 < k} {A : BundleAllocation k m} {p : Fin m → K}
    {P : AugPath k m} (hlen : 0 < P.len)
    (hlast : maxViolation hk A p ≤
      spending p (A.bundle (P.agent ⟨P.len, Nat.lt_succ_self P.len⟩) \
        {P.good ⟨P.len - 1, by omega⟩})) :
    let a := transferIndexA hk A p P
    1 ≤ a ∧ a ≤ P.len ∧
      (∀ ha : a - 1 < P.len,
        maxViolation hk A p ≤
          spending p (A.bundle (P.agent (⟨a - 1, ha⟩ : Fin P.len).succ) \
            {P.good ⟨a - 1, ha⟩})) ∧
      ∀ (r : Fin P.len), r.val + 1 < a →
        spending p (A.bundle (P.agent r.succ) \ {P.good r}) < maxViolation hk A p := by
  dsimp only [transferIndexA]
  set cands := (Finset.univ : Finset (Fin P.len)).filter fun r =>
    maxViolation hk A p ≤ spending p (A.bundle (P.agent r.succ) \ {P.good r})
  have hne : cands.Nonempty := by
    refine ⟨⟨P.len - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have hsu : (⟨P.len - 1, by omega⟩ : Fin P.len).succ = ⟨P.len, Nat.lt_succ_self P.len⟩ :=
      Fin.ext (by simp; omega)
    simpa [hsu] using hlast
  rw [dite_eq_left hne]
  set r₀ := cands.min' hne
  have hr₀ : maxViolation hk A p ≤ spending p (A.bundle (P.agent r₀.succ) \ {P.good r₀}) :=
    (Finset.mem_filter.1 (cands.min'_mem hne)).2
  refine ⟨by omega, by omega, fun ha => ?_, fun r hlt => ?_⟩
  · have hEq : (⟨r₀.val + 1 - 1, ha⟩ : Fin P.len) = r₀ := Fin.ext (by simp)
    simpa [hEq] using hr₀
  · by_contra hge
    push Not at hge
    have hmem : r ∈ cands := Finset.mem_filter.2 ⟨Finset.mem_univ r, hge⟩
    have hle : r₀ ≤ r := cands.min'_le r hmem
    have : r₀.val ≤ r.val := hle
    omega

theorem transferIndexB_spec {hk : 0 < k} {A : BundleAllocation k m} {p : Fin m → K}
    {P : AugPath k m} {a : ℕ} (ha_pos : 1 ≤ a) :
    let b := transferIndexB hk A p P a
    b < a ∧
      (∀ (hb_pos : 1 ≤ b) (hb_lt : b < P.len),
        spending p (insert (P.good ⟨b, hb_lt⟩)
          (A.bundle (P.agent (⟨b, hb_lt⟩ : Fin P.len).castSucc)) \
          {P.good ⟨b - 1, by omega⟩}) ≤ maxViolation hk A p) ∧
      ∀ (r : Fin P.len), b < r.val → r.val < a →
        maxViolation hk A p <
          spending p (insert (P.good r) (A.bundle (P.agent r.castSucc)) \
            {P.good ⟨r.val - 1, by omega⟩}) := by
  dsimp only [transferIndexB]
  set cands := (Finset.univ : Finset (Fin P.len)).filter fun r =>
    1 ≤ r.val ∧ r.val < a ∧
      spending p (insert (P.good r) (A.bundle (P.agent r.castSucc)) \
        {P.good ⟨r.val - 1, by omega⟩}) ≤ maxViolation hk A p
  split_ifs with hne
  · set r₀ := cands.max' hne
    have hr₀ := (Finset.mem_filter.1 (cands.max'_mem hne)).2
    refine ⟨hr₀.2.1, fun _ hb_lt => ?_, fun r hgt hlt => ?_⟩
    · have hEq : (⟨r₀.val, hb_lt⟩ : Fin P.len) = r₀ := Fin.ext rfl
      simpa [hEq] using hr₀.2.2
    · by_contra hle
      push Not at hle
      have hmem : r ∈ cands :=
        Finset.mem_filter.2 ⟨Finset.mem_univ r, by omega, hlt, hle⟩
      have hle_max : r ≤ r₀ := Finset.le_max' cands r hmem
      have hval_le : r.val ≤ r₀.val := hle_max
      have hgt' : r₀.val < r.val := hgt
      omega
  · refine ⟨by omega, fun hb_pos _ => by omega, fun r hgt hlt => ?_⟩
    by_contra hle
    push Not at hle
    exact hne ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, by omega, hlt, hle⟩⟩

/-- Look up the unique path position `r : Fin (P.len + 1)` of agent `i` on `P`, if any. -/
@[expose] def pathPos (P : AugPath k m) (i : Fin k) : Option (Fin (P.len + 1)) :=
  (List.finRange (P.len + 1)).find? fun r => decide (P.agent r = i)

theorem pathPos_eq_some_iff {P : AugPath k m} (hinj : Function.Injective P.agent)
    {i : Fin k} {r : Fin (P.len + 1)} :
    pathPos P i = some r ↔ P.agent r = i := by
  constructor
  · intro h
    have hpred := List.find?_some h
    simpa using hpred
  · intro hEq
    cases hfind : pathPos P i with
    | none =>
      have hnone := List.find?_eq_none.1 hfind r (List.mem_finRange r)
      simp [hEq] at hnone
    | some r' =>
      have hpred : P.agent r' = i := by simpa using List.find?_some hfind
      have hr : r' = r := hinj (hpred.trans hEq.symm)
      rw [hr]

theorem pathPos_eq_none_iff {P : AugPath k m} {i : Fin k} :
    pathPos P i = none ↔ ∀ r : Fin (P.len + 1), P.agent r ≠ i := by
  rw [pathPos, List.find?_eq_none]
  simp [List.mem_finRange]

/-- Bundle assigned to agent `i` by Algorithm 3 (`main.tex:508-518`) along subpath `[b, a]` of `P`.
-/
@[expose] def transferBundle (A : BundleAllocation k m) (P : AugPath k m)
    (b a : ℕ) (ha : a ≤ P.len) (i : Fin k) : Finset (Fin m) :=
  match pathPos P i with
  | none => A.bundle i
  | some r =>
    if h1 : r.val = a ∧ b < a then
      A.bundle i \ {P.good ⟨a - 1, by omega⟩}
    else if h2 : r.val = b ∧ b < a then
      insert (P.good ⟨b, by omega⟩) (A.bundle i)
    else if h3 : b < r.val ∧ r.val < a then
      insert (P.good ⟨r.val, by omega⟩) (A.bundle i) \ {P.good ⟨r.val - 1, by omega⟩}
    else
      A.bundle i

theorem transferBundle_eq_match (A : BundleAllocation k m) (P : AugPath k m)
    (b a : ℕ) (ha : a ≤ P.len) (i : Fin k) :
    transferBundle A P b a ha i =
      match pathPos P i with
      | none => A.bundle i
      | some r =>
        if h1 : r.val = a ∧ b < a then
          A.bundle i \ {P.good ⟨a - 1, by omega⟩}
        else if h2 : r.val = b ∧ b < a then
          insert (P.good ⟨b, by omega⟩) (A.bundle i)
        else if h3 : b < r.val ∧ r.val < a then
          insert (P.good ⟨r.val, by omega⟩) (A.bundle i) \ {P.good ⟨r.val - 1, by omega⟩}
        else
          A.bundle i :=
  rfl

theorem mem_transferBundle_moved {A : BundleAllocation k m} {P : AugPath k m}
    {b a : ℕ} (hba : b < a) (ha : a ≤ P.len)
    (hinjA : Function.Injective P.agent) (hinjG : Function.Injective P.good)
    (hmem : ∀ r : Fin P.len, P.good r ∈ A.bundle (P.agent r.succ))
    {c : Fin P.len} (hbc : b ≤ c.val) (hca : c.val < a) {i : Fin k} :
    P.good c ∈ transferBundle A P b a ha i ↔ i = P.agent c.castSucc := by
  have hnot_other : ∀ j : Fin k, P.good c ∈ A.bundle j → j = P.agent c.succ := fun j hj =>
    A.eq_of_mem_bundle hj (hmem c)
  dsimp only [transferBundle]
  cases hpos : pathPos P i with
  | none =>
    have hne : i ≠ P.agent c.castSucc := fun hEq =>
      (pathPos_eq_none_iff.1 hpos c.castSucc) hEq.symm
    have hne_succ : i ≠ P.agent c.succ := fun hEq =>
      (pathPos_eq_none_iff.1 hpos c.succ) hEq.symm
    simp only [hne, iff_false]
    exact fun h => hne_succ (hnot_other i h)
  | some r =>
    have hri : P.agent r = i := (pathPos_eq_some_iff hinjA).1 hpos
    subst hri
    have hi_iff : P.agent r = P.agent c.castSucc ↔ r.val = c.val := by
      constructor
      · intro h; exact congrArg Fin.val (hinjA h)
      · intro h; exact congrArg P.agent (Fin.ext h)
    rw [hi_iff]
    dsimp only
    split_ifs with h1 h2 h3
    · have hrc : r.val ≠ c.val := by omega
      simp only [hrc, iff_false, Finset.mem_sdiff, Finset.mem_singleton]
      rintro ⟨hmem_r, hne_good⟩
      have hsucc : r = c.succ := hinjA (hnot_other _ hmem_r)
      have hcval : c.val = a - 1 := by have := congrArg Fin.val hsucc; simp at this; omega
      exact hne_good (congrArg P.good (Fin.ext hcval))
    · simp only [Finset.mem_insert]
      constructor
      · rintro (hEq | hmem_r)
        · have hv := congrArg Fin.val (hinjG hEq)
          dsimp only at hv
          omega
        · have hsucc : r = c.succ := hinjA (hnot_other _ hmem_r)
          have hv := congrArg Fin.val hsucc
          simp only [Fin.val_succ] at hv
          omega
      · intro hrc
        exact Or.inl (congrArg P.good (Fin.ext (show c.val = b by omega)))
    · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hEq | hmem_r, hne_good⟩
        · have hv := congrArg Fin.val (hinjG hEq)
          dsimp only at hv
          omega
        · have hsucc : r = c.succ := hinjA (hnot_other _ hmem_r)
          have hv := congrArg Fin.val hsucc
          simp only [Fin.val_succ] at hv
          have hcval : c.val = r.val - 1 := by omega
          exact (hne_good (congrArg P.good (Fin.ext hcval))).elim
      · intro hrc
        refine ⟨Or.inl (congrArg P.good (Fin.ext hrc.symm)), fun hEq => ?_⟩
        have hv := congrArg Fin.val (hinjG hEq)
        dsimp only at hv
        omega
    · have hrc : r.val ≠ c.val := by omega
      simp only [hrc, iff_false]
      intro hmem_r
      have hsucc : r = c.succ := hinjA (hnot_other _ hmem_r)
      have hv := congrArg Fin.val hsucc
      simp only [Fin.val_succ] at hv
      omega

theorem mem_transferBundle_unmoved {A : BundleAllocation k m} {P : AugPath k m}
    {b a : ℕ} (ha : a ≤ P.len) {g : Fin m}
    (hnot : ∀ c : Fin P.len, b ≤ c.val → c.val < a → P.good c ≠ g) (i : Fin k) :
    g ∈ transferBundle A P b a ha i ↔ g ∈ A.bundle i := by
  dsimp only [transferBundle]
  cases pathPos P i with
  | none => rfl
  | some r =>
    dsimp only
    split_ifs with h1 h2 h3
    · have hne : P.good ⟨a - 1, by omega⟩ ≠ g :=
        hnot ⟨a - 1, by omega⟩ (show b ≤ a - 1 by omega) (show a - 1 < a by omega)
      simp [hne.symm]
    · have hne : P.good ⟨b, by omega⟩ ≠ g :=
        hnot ⟨b, by omega⟩ (le_refl b) h2.2
      simp [hne.symm]
    · have hne1 : P.good ⟨r.val, by omega⟩ ≠ g :=
        hnot ⟨r.val, by omega⟩ (show b ≤ r.val by omega) h3.2
      have hne2 : P.good ⟨r.val - 1, by omega⟩ ≠ g :=
        hnot ⟨r.val - 1, by omega⟩ (show b ≤ r.val - 1 by omega) (show r.val - 1 < a by omega)
      simp [hne1.symm, hne2.symm]
    · rfl

/-- Simultaneous path transfer as a `BundleAllocation` (`main.tex:508-519`). -/
@[expose] def applyPathTransfer (A : BundleAllocation k m) (P : AugPath k m)
    (b a : ℕ) (hba : b < a) (ha : a ≤ P.len)
    (hinjA : Function.Injective P.agent) (hinjG : Function.Injective P.good)
    (hmem : ∀ r : Fin P.len, P.good r ∈ A.bundle (P.agent r.succ)) :
    BundleAllocation k m where
  bundle := transferBundle A P b a ha
  pairwiseDisjoint x y hxy := Finset.disjoint_left.2 fun g hgx hgy => by
    by_cases hmov : ∃ c : Fin P.len, b ≤ c.val ∧ c.val < a ∧ P.good c = g
    · obtain ⟨c, hbc, hca, rfl⟩ := hmov
      have hx := (mem_transferBundle_moved hba ha hinjA hinjG hmem hbc hca).1 hgx
      have hy := (mem_transferBundle_moved hba ha hinjA hinjG hmem hbc hca).1 hgy
      exact hxy (hx.trans hy.symm)
    · push Not at hmov
      have hx := (mem_transferBundle_unmoved ha hmov x).1 hgx
      have hy := (mem_transferBundle_unmoved ha hmov y).1 hgy
      exact hxy (A.eq_of_mem_bundle hx hy)

theorem allocatedGoods_applyPathTransfer (A : BundleAllocation k m) (P : AugPath k m)
    (b a : ℕ) (hba : b < a) (ha : a ≤ P.len)
    (hinjA : Function.Injective P.agent) (hinjG : Function.Injective P.good)
    (hmem : ∀ r : Fin P.len, P.good r ∈ A.bundle (P.agent r.succ)) :
    (applyPathTransfer A P b a hba ha hinjA hinjG hmem).allocatedGoods = A.allocatedGoods := by
  ext g
  simp only [BundleAllocation.mem_allocatedGoods, applyPathTransfer]
  by_cases hmov : ∃ c : Fin P.len, b ≤ c.val ∧ c.val < a ∧ P.good c = g
  · obtain ⟨c, hbc, hca, rfl⟩ := hmov
    exact ⟨fun _ => ⟨P.agent c.succ, hmem c⟩,
      fun _ => ⟨P.agent c.castSucc,
        (mem_transferBundle_moved hba ha hinjA hinjG hmem hbc hca).2 rfl⟩⟩
  · push Not at hmov
    simp [mem_transferBundle_unmoved ha hmov]

/-- **Algorithm 3 (`Transfer`, `main.tex:498-521`)**: given `(A, p)` with `K ∩ R_N ≠ ∅`, finds a
shortest path `P` from `L` to `K`, computes critical indices `a` and `b`, and returns the
reallocated `BundleAllocation` (returning `A` unchanged if preconditions are violated). -/
@[expose] def transferStep (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) : BundleAllocation k m :=
  let L := minSpenderSet hk A p
  let Kset := maxViolatorSet hk A p
  if hne : (Kset ∩ reachableAgents W active A p L).Nonempty then
    let P := findShortestPath W active A p L Kset hne
    let a := transferIndexA hk A p P
    let b := transferIndexB hk A p P a
    if hba : b < a ∧ a ≤ P.len then
      let hP := isShortestAugPath_findShortestPath W active A p L Kset hne
      applyPathTransfer A P b a hba.1 hba.2 hP.agent_injective hP.good_injective
        (fun r => (hP.step_valid r).2.2)
    else
      A
  else
    A

theorem transferStep_eq_dite (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) :
    transferStep W hk active A p =
      let L := minSpenderSet hk A p
      let Kset := maxViolatorSet hk A p
      if hne : (Kset ∩ reachableAgents W active A p L).Nonempty then
        let P := findShortestPath W active A p L Kset hne
        let a := transferIndexA hk A p P
        let b := transferIndexB hk A p P a
        if hba : b < a ∧ a ≤ P.len then
          let hP := isShortestAugPath_findShortestPath W active A p L Kset hne
          applyPathTransfer A P b a hba.1 hba.2 hP.agent_injective hP.good_injective
            (fun r => (hP.step_valid r).2.2)
        else A
      else A :=
  rfl

end TransferAlg

/-! ### Algorithm 2 (`FindSolution`, `main.tex:443-468`) -/

section FindSolutionAlg

variable {k m : ℕ} {K : Type*} [Field K] [LinearOrder K]

/-- Price-increase rate `β_1 = min_{j ∈ R_N, g ∈ active \ R_M, v_{jg} > 0} (p_g * α_j / v_{jg})`
in `WithTop K` (`main.tex:398, 454`). -/
@[expose] def beta1 (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) : WithTop K :=
  let RN := reachableAgents W active A p L
  let RM := reachableGoods W active A p L
  let pairs := (RN ×ˢ (active \ RM)).filter fun jg => 0 < W.weight jg.1 jg.2
  pairs.inf fun jg => ((p jg.2 * mbbRatioOn W active p jg.1 / W.weight jg.1 jg.2 : K) : WithTop K)

/-- Price-increase rate `β_2 = min_{j ∈ R_N, p̂(x_j) > 0} (max(x, p̂) / p̂(x_j))` in `WithTop K`
(`main.tex:399, 456`). -/
@[expose] def beta2 (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) : WithTop K :=
  let RN := reachableAgents W active A p L
  let cands := RN.filter fun j => 0 < hatPrice p (A.bundle j)
  cands.inf fun j => ((maxViolation hk A p / hatPrice p (A.bundle j) : K) : WithTop K)

/-- Price-increase rate `β_3 = max(x, p̂) / p(x_k)` (or `⊤` if `p(x_k) ≤ 0`) in `WithTop K`, where
`k` is the most recently added agent `⟨k - 1, _⟩` (`main.tex:400, 458`). -/
@[expose] def beta3 (hk : 0 < k) (A : BundleAllocation k m) (p : Fin m → K) : WithTop K :=
  let lastAgent : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  if 0 < spending p (A.bundle lastAgent) then
    ((maxViolation hk A p / spending p (A.bundle lastAgent) : K) : WithTop K)
  else
    ⊤

/-- Combined price-increase rate `β = min {β_1, β_2, β_3}` in `WithTop K` (`main.tex:402, 460`). -/
@[expose] def betaVal (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) : WithTop K :=
  let L := minSpenderSet hk A p
  min (beta1 W active A p L) (min (beta2 W hk active A p L) (beta3 hk A p))

/-- Concrete scalar multiplier `β : K` extracted from `betaVal` (defaulting to `1` if `⊤`). -/
@[expose] def betaFactor (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) : K :=
  match betaVal W hk active A p with
  | (b : K) => b
  | ⊤ => 1

/-- Price-increasing step of Algorithm 2 (`main.tex:454-463`): multiplies `p_g` by `β` for every
`g ∈ R_M` and leaves all other prices unchanged. -/
@[expose] def priceIncreaseStep (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) : Fin m → K :=
  let L := minSpenderSet hk A p
  let RM := reachableGoods W active A p L
  let β := betaFactor W hk active A p
  fun g => if g ∈ RM then β * p g else p g

/-- One iteration of Algorithm 2 (`FindSolution`, `main.tex:449-465`). Idempotent once `pEF1`
holds (`maxViolation ≤ minSpending`). -/
@[expose] def findSolutionStep (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (st : BundleAllocation k m × (Fin m → K)) : BundleAllocation k m × (Fin m → K) :=
  let A := st.1
  let p := st.2
  if maxViolation hk A p ≤ minSpending hk A p then
    (A, p)
  else
    let L := minSpenderSet hk A p
    let Kset := maxViolatorSet hk A p
    if (Kset ∩ reachableAgents W active A p L).Nonempty then
      (transferStep W hk active A p, p)
    else
      (A, priceIncreaseStep W hk active A p)

/-- Iteration budget `(k - 1) * Nat.choose (m + k) k` from Lemma 4.6 (`lem:find`,
`main.tex:711`). -/
@[expose] def findSolutionFuel (k m : ℕ) : ℕ :=
  (k - 1) * Nat.choose (m + k) k

/-- **Algorithm 2 (`FindSolution`, `main.tex:443-468`)**: iterates `findSolutionStep` up to
`findSolutionFuel k m` times (proved in `Termination.lean` to reach a `pEF1` fixed point). -/
@[expose] def findSolution (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (st : BundleAllocation k m × (Fin m → K)) : BundleAllocation k m × (Fin m → K) :=
  (findSolutionStep W hk active)^[findSolutionFuel k m] st

theorem beta1_eq_inf (W : AdditiveValuation k m K) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) :
    beta1 W active A p L =
      ((reachableAgents W active A p L ×ˢ (active \ reachableGoods W active A p L)).filter
        fun jg => 0 < W.weight jg.1 jg.2).inf fun jg =>
          ((p jg.2 * mbbRatioOn W active p jg.1 / W.weight jg.1 jg.2 : K) : WithTop K) :=
  rfl

theorem beta2_eq_inf (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (L : Finset (Fin k)) :
    beta2 W hk active A p L =
      ((reachableAgents W active A p L).filter fun j => 0 < hatPrice p (A.bundle j)).inf fun j =>
        ((maxViolation hk A p / hatPrice p (A.bundle j) : K) : WithTop K) :=
  rfl

theorem beta3_eq_ite (hk : 0 < k) (A : BundleAllocation k m) (p : Fin m → K) :
    beta3 hk A p =
      let lastAgent : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
      if 0 < spending p (A.bundle lastAgent) then
        ((maxViolation hk A p / spending p (A.bundle lastAgent) : K) : WithTop K)
      else ⊤ :=
  rfl

theorem betaVal_eq_min (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) :
    betaVal W hk active A p =
      let L := minSpenderSet hk A p
      min (beta1 W active A p L) (min (beta2 W hk active A p L) (beta3 hk A p)) :=
  rfl

theorem betaFactor_eq_match (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) :
    betaFactor W hk active A p =
      match betaVal W hk active A p with
      | (b : K) => b
      | ⊤ => 1 :=
  rfl

theorem priceIncreaseStep_eq_ite (W : AdditiveValuation k m K) (hk : 0 < k)
    (active : Finset (Fin m)) (A : BundleAllocation k m) (p : Fin m → K) (g : Fin m) :
    priceIncreaseStep W hk active A p g =
      if g ∈ reachableGoods W active A p (minSpenderSet hk A p) then
        betaFactor W hk active A p * p g
      else p g :=
  rfl

theorem findSolutionStep_eq_ite (W : AdditiveValuation k m K) (hk : 0 < k)
    (active : Finset (Fin m)) (st : BundleAllocation k m × (Fin m → K)) :
    findSolutionStep W hk active st =
      if maxViolation hk st.1 st.2 ≤ minSpending hk st.1 st.2 then
        (st.1, st.2)
      else if (maxViolatorSet hk st.1 st.2 ∩
          reachableAgents W active st.1 st.2 (minSpenderSet hk st.1 st.2)).Nonempty then
        (transferStep W hk active st.1 st.2, st.2)
      else
        (st.1, priceIncreaseStep W hk active st.1 st.2) :=
  rfl

theorem findSolutionFuel_eq_mul_choose (k m : ℕ) :
    findSolutionFuel k m = (k - 1) * Nat.choose (m + k) k :=
  rfl

theorem findSolution_eq_iterate (W : AdditiveValuation k m K) (hk : 0 < k)
    (active : Finset (Fin m)) (st : BundleAllocation k m × (Fin m → K)) :
    findSolution W hk active st = (findSolutionStep W hk active)^[findSolutionFuel k m] st :=
  rfl

end FindSolutionAlg

/-! ### Algorithm 1 (`Main Algorithm`, `main.tex:360-377`) -/

section MainAlg

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K]

/-- Extends an allocation `A` on `k` agents (with `A.allocatedGoods = activeGoods W hk.le`) by
assigning `newGoods W hk` to the newly added agent `k` (`main.tex:370`). -/
@[expose] def addAgentBundle (W : AdditiveValuation n m K) {k : ℕ} (hk : k < n)
    (A : BundleAllocation k m) (halloc : A.allocatedGoods = activeGoods W hk.le) :
    BundleAllocation (k + 1) m where
  bundle := Fin.snoc A.bundle (newGoods W hk)
  pairwiseDisjoint x y hxy := by
    dsimp only
    revert hxy
    refine Fin.lastCases ?_ (fun x' => ?_) x
    · refine Fin.lastCases (fun h => (h rfl).elim) (fun y' _ => ?_) y
      rw [Fin.snoc_last, Fin.snoc_castSucc]
      have hsub : A.bundle y' ⊆ activeGoods W hk.le := fun g hg =>
        halloc ▸ BundleAllocation.mem_allocatedGoods.2 ⟨y', hg⟩
      exact (disjoint_activeGoods_newGoods W hk).symm.mono_right hsub
    · refine Fin.lastCases (fun _ => ?_) (fun y' hne => ?_) y
      · rw [Fin.snoc_castSucc, Fin.snoc_last]
        have hsub : A.bundle x' ⊆ activeGoods W hk.le := fun g hg =>
          halloc ▸ BundleAllocation.mem_allocatedGoods.2 ⟨x', hg⟩
        exact (disjoint_activeGoods_newGoods W hk).mono_left hsub
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact A.pairwiseDisjoint (fun hEq => hne (congrArg Fin.castSucc hEq))

theorem allocatedGoods_addAgentBundle (W : AdditiveValuation n m K) {k : ℕ} (hk : k < n)
    (A : BundleAllocation k m) (halloc : A.allocatedGoods = activeGoods W hk.le) :
    (addAgentBundle W hk A halloc).allocatedGoods = activeGoods W (Nat.succ_le_of_lt hk) := by
  ext g
  rw [BundleAllocation.mem_allocatedGoods, activeGoods_succ W hk, Finset.mem_union, ← halloc,
    BundleAllocation.mem_allocatedGoods]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i hi
    · intro hg; exact Or.inr (by simpa [addAgentBundle] using hg)
    · intro hg; exact Or.inl ⟨i', by simpa [addAgentBundle] using hg⟩
  · rintro (⟨i', hi'⟩ | hg)
    · exact ⟨i'.castSucc, by simpa [addAgentBundle] using hi'⟩
    · exact ⟨Fin.last k, by simpa [addAgentBundle] using hg⟩

/-- Initial prices assigned to `newGoods W hk` in line 4 of Algorithm 1 (`main.tex:336, 370`):
`p_g = (v_{k, g} * min_{h ∈ ℳ} p_h) / (m * max_{h ∈ M} v_{k, h})`, with `min_{h ∈ ∅} p_h = 1`. -/
@[expose] def initPriceForNew (W : AdditiveValuation n m K) {k : ℕ} (hk : k < n)
    (p : Fin m → K) : Fin m → K :=
  let active := activeGoods W hk.le
  let Mnew := newGoods W hk
  let minP : K := if h : active.Nonempty then (active.image p).min' (h.image _) else 1
  let maxV : K :=
    if h : (Finset.univ : Finset (Fin m)).Nonempty then
      (Finset.univ.image (W.weight ⟨k, hk⟩)).max' (h.image _)
    else
      1
  fun g => if g ∈ Mnew then W.weight ⟨k, hk⟩ g * minP / ((m : K) * maxV) else p g

/-- Unconditional bundle extension used in recursive Algorithm 1 (agrees with `addAgentBundle`
whenever `A.allocatedGoods = activeGoods W hk.le`). -/
@[expose] def addAgentBundleSafe (W : AdditiveValuation n m K) {k : ℕ} (hk : k < n)
    (A : BundleAllocation k m) : BundleAllocation (k + 1) m :=
  if h : A.allocatedGoods = activeGoods W hk.le then
    addAgentBundle W hk A h
  else
    { bundle := Fin.snoc A.bundle ∅
      pairwiseDisjoint := fun x y hxy => by
        dsimp only
        revert hxy
        refine Fin.lastCases ?_ (fun x' => ?_) x
        · refine Fin.lastCases (fun h => (h rfl).elim) (fun y' _ => ?_) y
          simp
        · refine Fin.lastCases (fun _ => by simp) (fun y' hne => ?_) y
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact A.pairwiseDisjoint (fun hEq => hne (congrArg Fin.castSucc hEq)) }

/-- State after the first `k` outer iterations of Algorithm 1 (`main.tex:368-374`). -/
@[expose] def mainAlgorithmAux (W : AdditiveValuation n m K) :
    (k : ℕ) → (hk : k ≤ n) → BundleAllocation k m × (Fin m → K)
  | 0, _ => (BundleAllocation.empty, fun _ => 1)
  | k + 1, hk =>
    let hk_lt : k < n := Nat.lt_of_succ_le hk
    let prev := mainAlgorithmAux W k hk_lt.le
    let Ainit := addAgentBundleSafe W hk_lt prev.1
    let pinit := initPriceForNew W hk_lt prev.2
    findSolution (prefixValuation W hk) (Nat.succ_pos k) (activeGoods W hk) (Ainit, pinit)

/-- **Algorithm 1 (`Main Algorithm`, `main.tex:360-377`)**: returns the final `(allocation, price)`
pair after sequentially adding all `n` agents. -/
@[expose] def mainAlgorithm (W : AdditiveValuation n m K) :
    BundleAllocation n m × (Fin m → K) :=
  mainAlgorithmAux W n le_rfl

theorem addAgentBundle_bundle (W : AdditiveValuation n m K) {k : ℕ} (hk : k < n)
    (A : BundleAllocation k m) (halloc : A.allocatedGoods = activeGoods W hk.le) :
    (addAgentBundle W hk A halloc).bundle = Fin.snoc A.bundle (newGoods W hk) :=
  rfl

theorem initPriceForNew_eq_ite (W : AdditiveValuation n m K) {k : ℕ} (hk : k < n)
    (p : Fin m → K) (g : Fin m) :
    initPriceForNew W hk p g =
      let active := activeGoods W hk.le
      let minP : K := if h : active.Nonempty then (active.image p).min' (h.image _) else 1
      let maxV : K :=
        if h : (Finset.univ : Finset (Fin m)).Nonempty then
          (Finset.univ.image (W.weight ⟨k, hk⟩)).max' (h.image _)
        else 1
      if g ∈ newGoods W hk then W.weight ⟨k, hk⟩ g * minP / ((m : K) * maxV) else p g :=
  rfl

theorem addAgentBundleSafe_of_eq (W : AdditiveValuation n m K) {k : ℕ} (hk : k < n)
    {A : BundleAllocation k m} (halloc : A.allocatedGoods = activeGoods W hk.le) :
    addAgentBundleSafe W hk A = addAgentBundle W hk A halloc := by
  dsimp only [addAgentBundleSafe]
  exact dite_eq_left halloc

theorem mainAlgorithmAux_zero (W : AdditiveValuation n m K) (hk : 0 ≤ n) :
    mainAlgorithmAux W 0 hk = (BundleAllocation.empty, fun _ => 1) :=
  rfl

theorem mainAlgorithmAux_succ (W : AdditiveValuation n m K) {k : ℕ} (hk : k + 1 ≤ n) :
    mainAlgorithmAux W (k + 1) hk =
      let hk_lt : k < n := Nat.lt_of_succ_le hk
      let prev := mainAlgorithmAux W k hk_lt.le
      findSolution (prefixValuation W hk) (Nat.succ_pos k) (activeGoods W hk)
        (addAgentBundleSafe W hk_lt prev.1, initPriceForNew W hk_lt prev.2) :=
  rfl

end MainAlg

end Papers.arxiv_2411_01810
