module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Fonseca Faraj, Ernestine Großmann,
   Felix Joos, Thomas Möller, Christian Schulz, "Engineering Weighted Connectivity Augmentation
   Algorithms", arXiv:2402.07753, https://arxiv.org/abs/2402.07753. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2402_07753.CactusAndMST
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Disposability Check (Theorem 3) and `MSTConnect` (Algorithm 2)

Formalizes Theorem 3 (`\label{thm:linearTimeCheck}`, `main.tex:404-414`) and Algorithm 2
(`MSTConnect`, `main.tex:372-396, 415-416`) of `arXiv:2402.07753` on top of
`Cslib.Algorithms.Lean.MaxFlow`, `Cslib.Algorithms.Lean.Kruskal`, and `Cslib.CostIsBigO`.

## Main definitions

- `cactusNetwork`, `cactusAugNetwork`, `liftFlowToAug`: flow networks for the weighted cactus `C`
  and the augmented graph `C' = (V_c, E_c ∪ S')`.
- `AdjListValid`, `adjSize`, `simpleGraphAdj`: adjacency-list representation for sparse flow
  networks.
- `resSearch`: executable residual-graph search returning both an augmenting path (if one exists)
  and the exact number of vertex-expansion and edge-scan operations performed.
- `twoRoundCactusFlow`, `disposableCheck`: the three-round max-flow disposability checker from
  Theorem 3 (at most two augmenting-path rounds in `C` followed by one residual reachability check
  in `C'`).
- `mstConnectPrune`, `kruskalDescList`, `mstConnect`: Algorithm 2 (`MSTConnect`).

## Main results

- `isSwapValid_iff_forall_minCutBetween_gt`, `isDisposable_iff_minCutBetween_gt`: reduction of
  swap validity and link disposability to pairwise minimum cuts / maximum flows.
- `cactus_two_round_maxFlow`: at most two Ford–Fulkerson rounds on `C` always attain a maximum
  `u`-`v`-flow of value `2 * k`.
- `exists_augPath_after_cactus_flow_iff_minCutBetween_gt`: after saturating `C` to `2 * k`, one
  additional Ford–Fulkerson iteration in `C'` decides whether the `u`-`v`-connectivity exceeds `k`.
- `isAcyclic_card_edgeFinset_le`, `two_mul_card_cactus_union_forest_le`: sparse edge bound
  `2 * |E_c ∪ F| ≤ 5 * (|V_c| - 1)`.
- `disposableCheck_correct`, `disposableCheck_steps_le`, `disposableCheck_costIsBigO`:
  **Theorem 3 (`thm:linearTimeCheck`)** — exact correctness and `O(|V_c|)` step complexity.
- `mstConnect_spec`: correctness, minimality, cost monotonicity, and `O(|V_c|^2)` pruning-phase
  step bound for `MSTConnect` (`algo:mst`, `main.tex:415-416`).
-/

public section

namespace Papers.arxiv_2402_07753

open Cslib.WeightedCut Cslib.Algorithms.Lean.MaxFlow

/-! ### Reduction of Swap Validity and Disposability to Pairwise Min-Cuts -/

section DisposabilityCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Multi-link swap validity characterization (`main.tex:408-409, 559`): given a valid WCAP
augmentation `S` of a weighted cactus `C`, replacing `Lout ⊆ S` with loop-free `Lin ⊆ Lc` produces
a valid augmentation `S' = (S \ Lout) ∪ Lin` if and only if for every removed link `s(u, v) ∈ Lout`,
the pairwise minimum `u`-`v`-cut in `C ∪ S'` strictly exceeds `2 * k`. -/
theorem isSwapValid_iff_forall_minCutBetween_gt (hVc : 2 ≤ Fintype.card V)
    {C : SimpleGraph V} (hC : IsCactus C) (k : ℕ)
    {Lc S Lout Lin : Finset (Sym2 V)}
    (hS : IsValidWCAP (cactusWeightDoubled C k) Lc S 2)
    (hLout_sub : Lout ⊆ S)
    (hLin_sub : Lin ⊆ Lc) (hLin_nd : ∀ l ∈ Lin, ¬ l.IsDiag) :
    let S' := (S \ Lout) ∪ Lin
    IsValidWCAP (cactusWeightDoubled C k) Lc S' 2 ↔
      ∀ u v : V, s(u, v) ∈ Lout →
        2 * k < minCutBetween (addLinkWeights (cactusWeightDoubled C k) S' 2) u v := by
  intro S'
  have hS'_sub : S' ⊆ Lc := Finset.union_subset (Finset.sdiff_subset.trans hS.subset) hLin_sub
  have hS'_nd : ∀ l ∈ S', ¬ l.IsDiag := by
    intro l hl
    rcases Finset.mem_union.mp hl with h1 | h2
    · exact hS.no_diag l (Finset.mem_sdiff.mp h1).1
    · exact hLin_nd l h2
  have hminC : minCut (cactusWeightDoubled C k) = 2 * k :=
    minCut_cactusWeightDoubled hC hVc k
  constructor
  · intro hS' u v huv
    have hne : u ≠ v := fun heq => hS.no_diag s(u, v) (hLout_sub huv) (by simp [heq])
    rw [Nat.lt_iff_add_one_le, le_minCutBetween_iff _ hne]
    intro X huX hvX
    have hnt : IsNonTrivialCut X := ⟨⟨u, huX⟩, fun h => hvX (h ▸ Finset.mem_univ v)⟩
    have hlt : 2 * k < cutWeight (addLinkWeights (cactusWeightDoubled C k) S' 2) X := by
      calc
        2 * k = minCut (cactusWeightDoubled C k) := hminC.symm
        _ < minCut (addLinkWeights (cactusWeightDoubled C k) S' 2) := hS'.minCut_lt
        _ ≤ cutWeight (addLinkWeights (cactusWeightDoubled C k) S' 2) X :=
          minCut_le_cutWeight _ hnt
    omega
  · intro hcuts
    refine ⟨hS'_sub, hS'_nd, ?_⟩
    rw [hminC, Nat.lt_iff_add_one_le, le_minCut_iff hVc]
    intro A hA
    by_cases hcross_out : ∃ l ∈ Lout, SimpleGraph.crossesCut A l = true
    · obtain ⟨l, hl, hcross⟩ := hcross_out
      induction l using Sym2.ind with
      | _ u v =>
        rw [crossesCut_mk_iff] at hcross
        rcases hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hlt := hcuts u v hl
          have hle := minCutBetween_le_cutWeight
            (addLinkWeights (cactusWeightDoubled C k) S' 2) hu hv
          omega
        · have hlt := hcuts v u (Sym2.eq_swap ▸ hl)
          have hle := minCutBetween_le_cutWeight
            (addLinkWeights (cactusWeightDoubled C k) S' 2) hv hu
          omega
    · push Not at hcross_out
      have hsub_cross : S.filter (fun l => SimpleGraph.crossesCut A l) ⊆
          S'.filter (fun l => SimpleGraph.crossesCut A l) := by
        intro l hl
        rw [Finset.mem_filter] at hl ⊢
        refine ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl.1, fun hlout => ?_⟩), hl.2⟩
        exact hcross_out l hlout hl.2
      have hle_wt : cutWeight (addLinkWeights (cactusWeightDoubled C k) S 2) A ≤
          cutWeight (addLinkWeights (cactusWeightDoubled C k) S' 2) A := by
        rw [cutWeight_addLinkWeights, cutWeight_addLinkWeights]
        have hc := Finset.card_le_card hsub_cross
        omega
      have hlt_S : 2 * k < cutWeight (addLinkWeights (cactusWeightDoubled C k) S 2) A := by
        calc
          2 * k = minCut (cactusWeightDoubled C k) := hminC.symm
          _ < minCut (addLinkWeights (cactusWeightDoubled C k) S 2) := hS.minCut_lt
          _ ≤ cutWeight (addLinkWeights (cactusWeightDoubled C k) S 2) A :=
            minCut_le_cutWeight _ hA
      omega

/-- Single-link disposability characterization (`main.tex:408-409`): for a valid augmentation `S`
and link `s(u, v) ∈ S`, `S.erase s(u, v)` is still a valid augmentation iff the minimum `u`-`v`-cut
in `C ∪ (S \ {s(u, v)})` strictly exceeds `2 * k`. -/
theorem isDisposable_iff_minCutBetween_gt (hVc : 2 ≤ Fintype.card V)
    {C : SimpleGraph V} (hC : IsCactus C) (k : ℕ)
    {Lc S : Finset (Sym2 V)}
    (hS : IsValidWCAP (cactusWeightDoubled C k) Lc S 2)
    {u v : V} (huv : s(u, v) ∈ S) :
    IsValidWCAP (cactusWeightDoubled C k) Lc (S.erase s(u, v)) 2 ↔
      2 * k < minCutBetween
        (addLinkWeights (cactusWeightDoubled C k) (S.erase s(u, v)) 2) u v := by
  have heq : (S \ {s(u, v)}) ∪ ∅ = S.erase s(u, v) := by
    ext e
    simp [and_comm]
  have hswap := isSwapValid_iff_forall_minCutBetween_gt hVc hC k hS
    (Lout := {s(u, v)}) (Lin := ∅) (Finset.singleton_subset_iff.mpr huv)
    (Finset.empty_subset _) (fun _ h => absurd h (Finset.notMem_empty _))
  dsimp only at hswap
  rw [heq] at hswap
  rw [hswap]
  constructor
  · intro h
    exact h u v (Finset.mem_singleton_self _)
  · intro h x y hxy
    have hmg :=
      isMultigraph_addLinkWeights (isMultigraph_cactusWeightDoubled C k) (S.erase s(u, v)) 2
    rw [Finset.mem_singleton] at hxy
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · rw [minCutBetween_comm hmg]
      exact h

end DisposabilityCharacterization

/-! ### Two-Round Cactus Max-Flow and One-Round Residual Check -/

section CactusTwoRoundFlow

variable {V : Type*}

/-- Directed flow network on the weighted cactus `C` with source `u` and sink `v`. -/
noncomputable def cactusNetwork (C : SimpleGraph V) (k : ℕ) (u v : V) : Network V :=
  ⟨cactusWeightDoubled C k, u, v⟩

/-- Directed flow network on the augmented graph `C' = C ∪ S` with source `u` and sink `v`. -/
noncomputable def cactusAugNetwork [DecidableEq V] (C : SimpleGraph V) (k : ℕ)
    (S : Finset (Sym2 V)) (u v : V) : Network V :=
  ⟨addLinkWeights (cactusWeightDoubled C k) S 2, u, v⟩

/-- Lift a feasible flow on `cactusNetwork C k u v` to `cactusAugNetwork C k S u v` without
changing arc flow values. -/
def liftFlowToAug [Fintype V] [DecidableEq V] {C : SimpleGraph V} {k : ℕ} {u v : V}
    (f : (cactusNetwork C k u v).Flow) (S : Finset (Sym2 V)) :
    (cactusAugNetwork C k S u v).Flow where
  toFun := f.toFun
  le_cap x y := by
    change f.toFun x y ≤ addLinkWeights (cactusWeightDoubled C k) S 2 x y
    rw [addLinkWeights_apply]
    exact (f.le_cap x y).trans (Nat.le_add_right _ _)
  conserve := f.conserve

theorem value_liftFlowToAug [Fintype V] [DecidableEq V] {C : SimpleGraph V} {k : ℕ} {u v : V}
    (f : (cactusNetwork C k u v).Flow) (S : Finset (Sym2 V)) :
    (liftFlowToAug f S).value = f.value := by
  unfold Network.Flow.value Network.Flow.netOut
  rfl

theorem cutCapacity_cactusNetwork [Fintype V] [DecidableEq V] (C : SimpleGraph V) (k : ℕ)
    (u v : V) (X : Finset V) :
    (cactusNetwork C k u v).cutCapacity X = cutWeight (cactusWeightDoubled C k) X := by
  rfl

theorem cutCapacity_cactusAugNetwork [Fintype V] [DecidableEq V] (C : SimpleGraph V) (k : ℕ)
    (S : Finset (Sym2 V)) (u v : V) (X : Finset V) :
    (cactusAugNetwork C k S u v).cutCapacity X =
      cutWeight (addLinkWeights (cactusWeightDoubled C k) S 2) X := by
  rfl

/-- Every arc capacity in `cactusNetwork C k u v` is a multiple of `k`. -/
theorem dvd_cactusNetwork_cap (C : SimpleGraph V) (k : ℕ) (u v x y : V) :
    k ∣ (cactusNetwork C k u v).cap x y := by
  classical
  change k ∣ cactusWeightDoubled C k x y
  by_cases hadj : C.Adj x y
  · by_cases hb : C.IsBridge s(x, y)
    · rw [cactusWeightDoubled_of_bridge hadj hb]
      exact ⟨2, by ring⟩
    · rw [cactusWeightDoubled_of_not_bridge hadj hb]
  · rw [cactusWeightDoubled_eq_zero_of_not_adj hadj]
    exact dvd_zero k

variable [Fintype V]

/-- If every arc flow of `f` in `cactusNetwork C k u v` is divisible by `k`, then every residual
capacity is divisible by `k`. -/
theorem dvd_resCap_of_dvd_flow {C : SimpleGraph V} {k : ℕ} {u v : V}
    {f : (cactusNetwork C k u v).Flow} (hdvd : ∀ x y, k ∣ f x y) (x y : V) :
    k ∣ f.resCap x y := by
  unfold Network.Flow.resCap
  exact dvd_add (Nat.dvd_sub (dvd_cactusNetwork_cap C k u v x y) (hdvd x y)) (hdvd y x)

/-- If every residual capacity of `f` is divisible by `k`, then the bottleneck of any augmenting
path `p` is divisible by `k` and at least `k`. -/
theorem dvd_and_le_bottleneck_of_dvd_flow {C : SimpleGraph V} {k : ℕ} {u v : V}
    (huv : u ≠ v) {f : (cactusNetwork C k u v).Flow} (hdvd : ∀ x y, k ∣ f x y)
    {p : List V} (hp : f.IsAugmentingPath p) :
    k ∣ f.bottleneck p ∧ k ≤ f.bottleneck p := by
  have hne : pathArcs p ≠ [] := pathArcs_ne_nil_of_head?_ne_getLast? huv hp.head? hp.getLast?
  obtain ⟨e, _, heq⟩ := f.exists_mem_pathArcs_resCap_eq_bottleneck hne
  have hdiv : k ∣ f.bottleneck p := heq ▸ dvd_resCap_of_dvd_flow hdvd e.1 e.2
  have hpos : 0 < f.bottleneck p := f.bottleneck_pos huv hp
  exact ⟨hdiv, Nat.le_of_dvd hpos hdiv⟩

/-- Bottleneck augmentation preserves divisibility of every arc flow by `k`. -/
theorem dvd_augmentByBottleneck [DecidableEq V] {C : SimpleGraph V} {k : ℕ} {u v : V}
    (huv : u ≠ v) {f : (cactusNetwork C k u v).Flow} (hdvd : ∀ x y, k ∣ f x y)
    {p : List V} (hp : f.IsAugmentingPath p) (x y : V) :
    k ∣ (f.augmentByBottleneck p hp) x y := by
  have hδ : k ∣ f.bottleneck p := (dvd_and_le_bottleneck_of_dvd_flow huv hdvd hp).1
  change k ∣ f.augmentFun p (f.bottleneck p) x y
  unfold Network.Flow.augmentFun
  have hdvd_min : ∀ a b : ℕ, k ∣ a → k ∣ b → k ∣ min a b := fun a b ha hb => by
    rcases le_total a b with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  split_ifs
  · exact dvd_add (hdvd x y) (Nat.dvd_sub hδ (hdvd_min _ _ hδ (hdvd y x)))
  · exact Nat.dvd_sub (hdvd x y) (hdvd_min _ _ hδ (hdvd x y))
  · exact hdvd x y

/-- Every feasible flow in `cactusNetwork C k u v` has value at most `2 * k`. -/
theorem value_le_two_mul_k_cactus {C : SimpleGraph V} (hC : IsCactus C) (k : ℕ)
    {u v : V} (huv : u ≠ v) (f : (cactusNetwork C k u v).Flow) :
    f.value ≤ (2 * k : ℤ) := by
  classical
  obtain ⟨X, hu, hv, hX⟩ := exists_cutWeight_eq_minCutBetween (cactusWeightDoubled C k) huv
  have hle := f.value_le_cutCapacity (S := X) ⟨hu, hv⟩
  rw [cutCapacity_cactusNetwork, hX, minCutBetween_cactusWeightDoubled hC k huv] at hle
  simpa using hle

/-- If a flow in `cactusNetwork C k u v` has value strictly less than `2 * k`, then it admits an
augmenting path. -/
theorem exists_augPath_of_value_lt_two_mul_k {C : SimpleGraph V} (hC : IsCactus C) (k : ℕ)
    {u v : V} (huv : u ≠ v) {f : (cactusNetwork C k u v).Flow} (hlt : f.value < (2 * k : ℤ)) :
    ∃ p, f.IsAugmentingPath p := by
  classical
  by_contra hno
  have hmax : f.IsMaxFlow := (f.isMaxFlow_iff_not_exists_augmentingPath huv).mpr hno
  obtain ⟨X, hX, hval⟩ := (f.isMaxFlow_iff_exists_cut_value_eq huv).mp hmax
  have hge : 2 * k ≤ (cactusNetwork C k u v).cutCapacity X := by
    rw [cutCapacity_cactusNetwork, ← minCutBetween_cactusWeightDoubled hC k huv]
    exact minCutBetween_le_cutWeight _ hX.1 hX.2
  omega

/-- **Two-round cactus flow saturation (`main.tex:411`)**: in a weighted cactus `C` with `k > 0`
and `u ≠ v`, any sequence of at most two Ford–Fulkerson bottleneck augmentations starting from the
zero flow attains a maximum `u`-`v`-flow of value exactly `2 * k`. -/
theorem cactus_two_round_maxFlow [DecidableEq V] {C : SimpleGraph V} (hC : IsCactus C) {k : ℕ}
    (hk : 0 < k) {u v : V} (huv : u ≠ v) :
    let N := cactusNetwork C k u v
    let f₀ := Network.Flow.zero N
    ∃ p₁, ∃ hp₁ : f₀.IsAugmentingPath p₁,
      let f₁ := f₀.augmentByBottleneck p₁ hp₁
      f₁.value = (2 * k : ℤ) ∨
        ∃ p₂, ∃ hp₂ : f₁.IsAugmentingPath p₂,
          (f₁.augmentByBottleneck p₂ hp₂).value = (2 * k : ℤ) := by
  intro N f₀
  have hval0 : f₀.value = 0 := by simp [f₀, Network.Flow.value, Network.Flow.netOut]
  have hdvd0 : ∀ x y, k ∣ f₀ x y := fun _ _ => dvd_zero k
  obtain ⟨p₁, hp₁⟩ := exists_augPath_of_value_lt_two_mul_k hC k huv (f := f₀) (by omega)
  refine ⟨p₁, hp₁, ?_⟩
  let f₁ := f₀.augmentByBottleneck p₁ hp₁
  have hval1 : f₁.value = (f₀.bottleneck p₁ : ℤ) := by
    rw [f₀.value_augmentByBottleneck huv hp₁, hval0, zero_add]
  have hle1 : f₁.value ≤ (2 * k : ℤ) := value_le_two_mul_k_cactus hC k huv f₁
  have hb1 := dvd_and_le_bottleneck_of_dvd_flow huv hdvd0 hp₁
  rcases eq_or_lt_of_le hle1 with hEq | hlt
  · exact Or.inl hEq
  · right
    have hdvd1 : ∀ x y, k ∣ f₁ x y := dvd_augmentByBottleneck huv hdvd0 hp₁
    obtain ⟨p₂, hp₂⟩ := exists_augPath_of_value_lt_two_mul_k hC k huv hlt
    refine ⟨p₂, hp₂, ?_⟩
    have hb2 := dvd_and_le_bottleneck_of_dvd_flow huv hdvd1 hp₂
    have hval2 : (f₁.augmentByBottleneck p₂ hp₂).value = f₁.value + (f₁.bottleneck p₂ : ℤ) :=
      f₁.value_augmentByBottleneck huv hp₂
    have hle2 : (f₁.augmentByBottleneck p₂ hp₂).value ≤ (2 * k : ℤ) :=
      value_le_two_mul_k_cactus hC k huv _
    change (f₁.augmentByBottleneck p₂ hp₂).value = (2 * k : ℤ)
    omega

/-- **One-round residual check (`main.tex:412`)**: given ANY feasible flow `fC` on `C` of value
`2 * k`, lifting `fC` into `C' = C ∪ S'` yields an augmenting `u`-`v`-path if and only if
`2 * k < minCutBetween (C ∪ S') u v`. -/
theorem exists_augPath_after_cactus_flow_iff_minCutBetween_gt [DecidableEq V]
    {C : SimpleGraph V} {k : ℕ} {u v : V} (huv : u ≠ v)
    {fC : (cactusNetwork C k u v).Flow} (hfC : fC.value = (2 * k : ℤ))
    (S' : Finset (Sym2 V)) :
    (∃ p, (liftFlowToAug fC S').IsAugmentingPath p) ↔
      2 * k < minCutBetween (addLinkWeights (cactusWeightDoubled C k) S' 2) u v := by
  let f' := liftFlowToAug fC S'
  have hval' : f'.value = (2 * k : ℤ) := (value_liftFlowToAug fC S').trans hfC
  constructor
  · rintro ⟨p, hp⟩
    have hlt : (2 * k : ℤ) < (f'.augmentByBottleneck p hp).value := by
      rw [← hval']
      exact f'.lt_value_augmentByBottleneck huv hp
    rw [Nat.lt_iff_add_one_le, le_minCutBetween_iff _ huv]
    intro X huX hvX
    have hle := (f'.augmentByBottleneck p hp).value_le_cutCapacity (S := X) ⟨huX, hvX⟩
    rw [cutCapacity_cactusAugNetwork] at hle
    omega
  · intro hlt
    by_contra hno
    have hmax : f'.IsMaxFlow := (f'.isMaxFlow_iff_not_exists_augmentingPath huv).mpr hno
    obtain ⟨X, hX, hEq⟩ := (f'.isMaxFlow_iff_exists_cut_value_eq huv).mp hmax
    rw [cutCapacity_cactusAugNetwork, hval'] at hEq
    have huX : u ∈ X := hX.1
    have hvX : v ∉ X := hX.2
    have hle := minCutBetween_le_cutWeight (addLinkWeights (cactusWeightDoubled C k) S' 2)
      huX hvX
    omega

/-- Combined flow characterization of Theorem 3 (`main.tex:408-412`): link `s(u, v) ∈ S` is
disposable iff lifting a `2 * k`-value cactus flow `fC` into `C ∪ (S \ {s(u, v)})` admits a single
augmenting path. -/
theorem disposable_iff_exists_augPath_after_cactus_flow [DecidableEq V] (hVc : 2 ≤ Fintype.card V)
    {C : SimpleGraph V} (hC : IsCactus C) (k : ℕ)
    {Lc S : Finset (Sym2 V)} (hS : IsValidWCAP (cactusWeightDoubled C k) Lc S 2)
    {u v : V} (huv : s(u, v) ∈ S)
    {fC : (cactusNetwork C k u v).Flow} (hfC : fC.value = (2 * k : ℤ)) :
    IsValidWCAP (cactusWeightDoubled C k) Lc (S.erase s(u, v)) 2 ↔
      ∃ p, (liftFlowToAug fC (S.erase s(u, v))).IsAugmentingPath p := by
  have hne : u ≠ v := fun h => hS.no_diag s(u, v) huv (by simp [h])
  rw [isDisposable_iff_minCutBetween_gt hVc hC k hS huv,
    exists_augPath_after_cactus_flow_iff_minCutBetween_gt hne hfC]

end CactusTwoRoundFlow

/-! ### Sparse Edge Bound for Cactus Plus Spanning Forest (`main.tex:413`) -/

section SparseEdgeCount

variable {V : Type*} [Fintype V]

/-- Every finite acyclic graph (forest) has at most `|V| - 1` edges. -/
theorem isAcyclic_card_edgeFinset_le {F : SimpleGraph V} [DecidableRel F.Adj]
    (hF : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hfe : F.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u _ => exact False.elim (IsEmpty.false u)
    simp [hfe]
  · obtain ⟨T, hFT, hTmax⟩ :=
      SimpleGraph.exists_maximal_isAcyclic_of_le_isAcyclic (G := (⊤ : SimpleGraph V)) le_top hF
    have htop_conn : (⊤ : SimpleGraph V).Connected := by
      refine ⟨fun u v => ?_⟩
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable (by simp [huv])
    have hTtree : T.IsTree := (htop_conn.maximal_le_isAcyclic_iff_isTree le_top).mp hTmax
    have hTcard : T.edgeFinset.card + 1 = Fintype.card V := hTtree.card_edgeFinset
    have hle : F.edgeFinset.card ≤ T.edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hFT)
    omega

/-- The union of a cactus graph `C` and any acyclic graph (spanning forest) `F` on `V` has at most
`5 * (|V| - 1) / 2` edges (`2 * m ≤ 5 * (|V_c| - 1)`, `main.tex:413`). -/
theorem two_mul_card_cactus_union_forest_le {C F : SimpleGraph V}
    [DecidableRel C.Adj] [DecidableRel F.Adj] [DecidableEq V]
    (hC : IsCactus C) (hF : F.IsAcyclic) :
    2 * (C.edgeFinset ∪ F.edgeFinset).card ≤ 5 * (Fintype.card V - 1) := by
  have h1 := hC.two_mul_card_edgeFinset_le
  have h2 := isAcyclic_card_edgeFinset_le hF
  have h3 := Finset.card_union_le C.edgeFinset F.edgeFinset
  omega

end SparseEdgeCount

/-! ### Executable Instrumented Residual-Graph Search and Theorem 3 (`O(|V_c|)`) -/

section InstrumentedSearch

variable {V : Type*} [Fintype V]

/-- Validity of an adjacency-list representation `adj : V → List V` for a flow network `N`: every
vertex pair with positive capacity in either direction appears in `adj`, and each list is
duplicate-free. -/
structure AdjListValid (N : Network V) (adj : V → List V) : Prop where
  /-- Every arc with positive forward or backward capacity is listed. -/
  complete : ∀ u v, (0 < N.cap u v ∨ 0 < N.cap v u) → v ∈ adj u
  /-- Adjacency lists have no duplicate entries. -/
  nodup : ∀ u, (adj u).Nodup

/-- Total length `∑ u, (adj u).length` of an adjacency-list representation. -/
def adjSize (adj : V → List V) : ℕ :=
  ∑ u : V, (adj u).length

/-- Canonical adjacency list of a simple graph `G` (using `Finset.toList` of neighbor finsets). -/
noncomputable def simpleGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : List V :=
  (G.neighborFinset u).toList

/-- The total length of `simpleGraphAdj G` is twice the number of edges of `G`. -/
theorem adjSize_simpleGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjSize (simpleGraphAdj G) = 2 * G.edgeFinset.card := by
  unfold adjSize simpleGraphAdj
  have hlen : ∀ u : V, (G.neighborFinset u).toList.length = G.degree u := fun u => by
    rw [Finset.length_toList, SimpleGraph.card_neighborFinset_eq_degree]
  simp_rw [hlen]
  exact G.sum_degrees_eq_twice_card_edges

/-- The canonical adjacency list of `C` is valid for `cactusNetwork C k u v`. -/
theorem adjListValid_cactusNetwork (C : SimpleGraph V) [DecidableRel C.Adj] (k : ℕ) (u v : V) :
    AdjListValid (cactusNetwork C k u v) (simpleGraphAdj C) where
  complete x y hcap := by
    rw [simpleGraphAdj, Finset.mem_toList, SimpleGraph.mem_neighborFinset]
    rcases hcap with h1 | h2
    · by_contra hna
      have h0 : (cactusNetwork C k u v).cap x y = 0 := cactusWeightDoubled_eq_zero_of_not_adj hna
      omega
    · by_contra hna
      have h0 : (cactusNetwork C k u v).cap y x = 0 :=
        cactusWeightDoubled_eq_zero_of_not_adj (fun h => hna h.symm)
      omega
  nodup x := Finset.nodup_toList _

variable [DecidableEq V]

/-- The canonical adjacency list of `C ⊔ linkSimpleGraph S` is valid for
`cactusAugNetwork C k S u v`. -/
theorem adjListValid_cactusAugNetwork (C : SimpleGraph V)
    (k : ℕ) (S : Finset (Sym2 V)) [DecidableRel (C ⊔ linkSimpleGraph S).Adj] (u v : V) :
    AdjListValid (cactusAugNetwork C k S u v) (simpleGraphAdj (C ⊔ linkSimpleGraph S)) where
  complete x y hcap := by
    rw [simpleGraphAdj, Finset.mem_toList, SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj]
    have hmem : ∀ a b, 0 < (cactusAugNetwork C k S u v).cap a b →
        C.Adj a b ∨ (linkSimpleGraph S).Adj a b := by
      intro a b hpos
      change 0 < addLinkWeights (cactusWeightDoubled C k) S 2 a b at hpos
      rw [addLinkWeights_apply] at hpos
      by_cases hadj : C.Adj a b
      · exact Or.inl hadj
      · right
        rw [cactusWeightDoubled_eq_zero_of_not_adj hadj, zero_add] at hpos
        by_contra hnotL
        have hnot : ¬ (a ≠ b ∧ s(a, b) ∈ S) := fun ⟨hne, hS⟩ =>
          hnotL ((linkSimpleGraph_adj S a b).mpr ⟨hS, hne⟩)
        rw [linkWeight_apply_of_not_mem hnot] at hpos
        omega
    rcases hcap with h1 | h2
    · exact hmem x y h1
    · rcases hmem y x h2 with hC | hL
      · exact Or.inl hC.symm
      · exact Or.inr hL.symm
  nodup x := Finset.nodup_toList _

/-- Internal state of the instrumented residual-graph search (`resSearch`). -/
private structure SearchState (V : Type*) where
  visited : Finset V
  expanded : Finset V
  queue : List V
  pathOf : V → Option (List V)
  steps : ℕ

/-- Invariant maintained by `resSearch` on `(N, adj, f)`. -/
private structure SearchInv {N : Network V} (adj : V → List V) (f : N.Flow)
    (st : SearchState V) : Prop where
  src_mem : N.s ∈ st.visited
  queue_nodup : st.queue.Nodup
  disjoint_exp_q : Disjoint st.expanded st.queue.toFinset
  union_eq : st.expanded ∪ st.queue.toFinset = st.visited
  path_some_iff : ∀ x, (st.pathOf x).isSome = true ↔ x ∈ st.visited
  path_valid : ∀ x p, st.pathOf x = some p →
    p.Nodup ∧ p.head? = some N.s ∧ p.getLast? = some x ∧
      (∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2) ∧ ∀ y ∈ p, y ∈ st.visited
  exp_closed : ∀ x ∈ st.expanded, ∀ y, 0 < f.resCap x y → y ∈ st.visited
  steps_eq : st.steps = st.expanded.card + ∑ x ∈ st.expanded, (adj x).length

/-- Scan a neighbor list `nbrs` of an expanded vertex `u` with path `pu`, discovering unvisited
vertices reachable across positive-residual arcs and charging 1 step per neighbor examined. -/
private def scanList {N : Network V} (f : N.Flow) (u : V) (pu : List V) :
    List V → SearchState V → SearchState V
  | [], st => st
  | v :: vs, st =>
    let st' : SearchState V :=
      if 0 < f.resCap u v ∧ v ∉ st.visited then
        { visited := insert v st.visited
          expanded := st.expanded
          queue := st.queue ++ [v]
          pathOf := fun x => if x = v then some (pu ++ [v]) else st.pathOf x
          steps := st.steps + 1 }
      else
        { st with steps := st.steps + 1 }
    scanList f u pu vs st'

/-- Fuel-bounded worklist search loop over the residual graph of `f`. -/
private def searchLoop {N : Network V} (adj : V → List V) (f : N.Flow) :
    ℕ → SearchState V → SearchState V
  | 0, st => st
  | fuel + 1, st =>
    match st.queue with
    | [] => st
    | u :: rest =>
      let stPop : SearchState V :=
        { visited := st.visited
          expanded := insert u st.expanded
          queue := rest
          pathOf := st.pathOf
          steps := st.steps + 1 }
      let pu := (st.pathOf u).getD [N.s]
      let stNext := scanList f u pu (adj u) stPop
      searchLoop adj f fuel stNext

/-- Executable instrumented residual-graph search returning `(augPath, steps)`: finds a simple
augmenting `s`-`t`-path if one exists, counting every vertex pop and neighbor scan. -/
def resSearch (N : Network V) (adj : V → List V) (f : N.Flow) : Option (List V) × ℕ :=
  let init : SearchState V :=
    { visited := {N.s}
      expanded := ∅
      queue := [N.s]
      pathOf := fun x => if x = N.s then some [N.s] else none
      steps := 0 }
  let final := searchLoop adj f (Fintype.card V) init
  (final.pathOf N.t, final.steps)

private theorem scanList_props {N : Network V} (f : N.Flow) (u : V) (pu : List V)
    (hpu_nd : pu.Nodup) (hpu_head : pu.head? = some N.s) (hpu_last : pu.getLast? = some u)
    (hpu_arcs : ∀ e ∈ pathArcs pu, 0 < f.resCap e.1 e.2) :
    ∀ (nbrs : List V) (st : SearchState V),
      (∀ y ∈ pu, y ∈ st.visited) →
      st.queue.Nodup →
      Disjoint st.expanded st.queue.toFinset →
      st.expanded ∪ st.queue.toFinset = st.visited →
      (∀ x, (st.pathOf x).isSome = true ↔ x ∈ st.visited) →
      (∀ x p, st.pathOf x = some p →
        p.Nodup ∧ p.head? = some N.s ∧ p.getLast? = some x ∧
          (∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2) ∧ ∀ y ∈ p, y ∈ st.visited) →
      let st' := scanList f u pu nbrs st
      st.visited ⊆ st'.visited ∧
      st'.expanded = st.expanded ∧
      st'.queue.Nodup ∧
      Disjoint st'.expanded st'.queue.toFinset ∧
      st'.expanded ∪ st'.queue.toFinset = st'.visited ∧
      (∀ x, (st'.pathOf x).isSome = true ↔ x ∈ st'.visited) ∧
      (∀ x p, st'.pathOf x = some p →
        p.Nodup ∧ p.head? = some N.s ∧ p.getLast? = some x ∧
          (∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2) ∧ ∀ y ∈ p, y ∈ st'.visited) ∧
      (∀ w ∈ nbrs, 0 < f.resCap u w → w ∈ st'.visited) ∧
      st'.steps = st.steps + nbrs.length := by
  intro nbrs
  induction nbrs with
  | nil =>
    intro st _ hnd hdisj hunion hsome hval
    exact ⟨Finset.Subset.refl _, rfl, hnd, hdisj, hunion, hsome, hval,
      fun _ h => absurd h (List.not_mem_nil), by simp [scanList]⟩
  | cons v vs ih =>
    intro st hpu_vis hnd hdisj hunion hsome hval
    dsimp only [scanList]
    split_ifs with hcond
    · have hv_not_exp : v ∉ st.expanded := fun h =>
        hcond.2 (hunion ▸ Finset.mem_union_left _ h)
      have hv_not_q : v ∉ st.queue := fun h =>
        hcond.2 (hunion ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr h))
      let st1 : SearchState V :=
        { visited := insert v st.visited
          expanded := st.expanded
          queue := st.queue ++ [v]
          pathOf := fun x => if x = v then some (pu ++ [v]) else st.pathOf x
          steps := st.steps + 1 }
      have hpu_vis1 : ∀ y ∈ pu, y ∈ st1.visited :=
        fun y hy => Finset.mem_insert_of_mem (hpu_vis y hy)
      have hnd1 : st1.queue.Nodup :=
        List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact fun h => hv_not_q (h ▸ ha)⟩
      have hdisj1 : Disjoint st1.expanded st1.queue.toFinset := by
        rw [Finset.disjoint_left]
        intro x hx hxq
        simp only [st1, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hxq
        rcases hxq with hq | rfl
        · exact Finset.disjoint_left.mp hdisj hx hq
        · exact hv_not_exp hx
      have hunion1 : st1.expanded ∪ st1.queue.toFinset = st1.visited := by
        ext x
        simp only [st1, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
        have hx := Finset.ext_iff.mp hunion x
        simp only [Finset.mem_union] at hx
        tauto
      have hsome1 : ∀ x, (st1.pathOf x).isSome = true ↔ x ∈ st1.visited := by
        intro x
        by_cases hxv : x = v
        · subst hxv; simp [st1]
        · simp [st1, hxv, hsome x]
      have hval1 : ∀ x p, st1.pathOf x = some p →
          p.Nodup ∧ p.head? = some N.s ∧ p.getLast? = some x ∧
            (∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2) ∧ ∀ y ∈ p, y ∈ st1.visited := by
        intro x p hp
        by_cases hxv : x = v
        · subst x
          simp only [st1, ↓reduceIte, Option.some.injEq] at hp
          subst hp
          have hpu_ne : pu ≠ [] := by
            intro hnil; rw [hnil] at hpu_head; simp at hpu_head
          have hv_not_pu : v ∉ pu := fun hv => hcond.2 (hpu_vis v hv)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · exact List.nodup_append.mpr ⟨hpu_nd, List.nodup_singleton v, fun a ha b hb => by
              rw [List.mem_singleton.mp hb]; exact fun h => hv_not_pu (h ▸ ha)⟩
          · rw [List.head?_append_of_ne_nil _ hpu_ne]; exact hpu_head
          · simp
          · intro e he
            rw [pathArcs_append_singleton hpu_ne hpu_last, List.mem_append, List.mem_singleton]
              at he
            rcases he with he1 | rfl
            · exact hpu_arcs e he1
            · exact hcond.1
          · intro y hy
            rcases List.mem_append.mp hy with hy1 | hy2
            · exact hpu_vis1 y hy1
            · rw [List.mem_singleton] at hy2; subst hy2; exact Finset.mem_insert_self _ _
        · simp only [st1, hxv, ↓reduceIte] at hp
          obtain ⟨h1, h2, h3, h4, h5⟩ := hval x p hp
          exact ⟨h1, h2, h3, h4, fun y hy => Finset.mem_insert_of_mem (h5 y hy)⟩
      obtain ⟨hsub2, hexp2, hnd2, hdisj2, hunion2, hsome2, hval2, hnbr2, hsteps2⟩ :=
        ih st1 hpu_vis1 hnd1 hdisj1 hunion1 hsome1 hval1
      refine ⟨(Finset.subset_insert v st.visited).trans hsub2, hexp2, hnd2, hdisj2, hunion2,
        hsome2, hval2, ?_, ?_⟩
      · intro w hw hres
        rcases List.mem_cons.mp hw with rfl | hvs
        · exact hsub2 (Finset.mem_insert_self _ _)
        · exact hnbr2 w hvs hres
      · simp only [List.length_cons, st1] at hsteps2 ⊢
        omega
    · let st1 : SearchState V := { st with steps := st.steps + 1 }
      obtain ⟨hsub2, hexp2, hnd2, hdisj2, hunion2, hsome2, hval2, hnbr2, hsteps2⟩ :=
        ih st1 hpu_vis hnd hdisj hunion hsome hval
      refine ⟨hsub2, hexp2, hnd2, hdisj2, hunion2, hsome2, hval2, ?_, ?_⟩
      · intro w hw hres
        rcases List.mem_cons.mp hw with rfl | hvs
        · have hv_vis : w ∈ st.visited := by
            by_contra hnv
            exact hcond ⟨hres, hnv⟩
          exact hsub2 hv_vis
        · exact hnbr2 w hvs hres
      · simp only [List.length_cons, st1] at hsteps2 ⊢
        omega

private theorem searchLoop_spec {N : Network V} {adj : V → List V}
    (hadj : AdjListValid N adj) (f : N.Flow) :
    ∀ (fuel : ℕ) (st : SearchState V),
      SearchInv adj f st →
      Fintype.card V - st.expanded.card ≤ fuel →
      let st' := searchLoop adj f fuel st
      SearchInv adj f st' ∧ st'.queue = [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hfuel
    have hcard_eq : st.expanded.card = Fintype.card V := by
      have hle : st.expanded.card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    have hexp_univ : st.expanded = Finset.univ := Finset.eq_univ_of_card st.expanded hcard_eq
    have hq_empty : st.queue = [] := by
      by_contra hne
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil st.queue hne
      exact Finset.disjoint_left.mp hinv.disjoint_exp_q
        (hexp_univ ▸ Finset.mem_univ x) (List.mem_toFinset.mpr hx)
    exact ⟨hinv, hq_empty⟩
  | succ n ih =>
    intro st hinv hfuel
    dsimp only [searchLoop]
    cases hq : st.queue with
    | nil => exact ⟨hinv, hq⟩
    | cons u rest =>
      dsimp only
      have hnd_q := hinv.queue_nodup
      rw [hq, List.nodup_cons] at hnd_q
      have hu_not_rest : u ∉ rest := hnd_q.1
      have hu_not_exp : u ∉ st.expanded := fun h =>
        Finset.disjoint_left.mp hinv.disjoint_exp_q h (by rw [hq]; simp)
      have hu_vis : u ∈ st.visited :=
        hinv.union_eq ▸ Finset.mem_union_right _ (by rw [hq]; simp)
      have hsome_u : (st.pathOf u).isSome = true := (hinv.path_some_iff u).mpr hu_vis
      obtain ⟨pu, hpu_eq⟩ := Option.isSome_iff_exists.mp hsome_u
      obtain ⟨hpu_nd, hpu_head, hpu_last, hpu_arcs, hpu_vis⟩ := hinv.path_valid u pu hpu_eq
      let stPop : SearchState V :=
        { visited := st.visited
          expanded := insert u st.expanded
          queue := rest
          pathOf := st.pathOf
          steps := st.steps + 1 }
      have hdisj_pop : Disjoint stPop.expanded stPop.queue.toFinset := by
        rw [Finset.disjoint_left]
        intro x hx hxr
        simp only [stPop, Finset.mem_insert, List.mem_toFinset] at hx hxr
        rcases hx with rfl | hx_exp
        · exact hu_not_rest hxr
        · exact Finset.disjoint_left.mp hinv.disjoint_exp_q hx_exp
            (by rw [hq]; exact List.mem_toFinset.mpr (List.mem_cons_of_mem u hxr))
      have hunion_pop : stPop.expanded ∪ stPop.queue.toFinset = stPop.visited := by
        ext x
        have hx := Finset.ext_iff.mp hinv.union_eq x
        simp only [Finset.mem_union, hq, List.toFinset_cons, Finset.mem_insert] at hx
        simp only [stPop, Finset.mem_union, Finset.mem_insert]
        tauto
      have hgetD : (st.pathOf u).getD [N.s] = pu := by simp [hpu_eq]
      rw [hgetD]
      obtain ⟨hsub, hexp_eq, hnd', hdisj', hunion', hsome', hval', hnbr', hsteps'⟩ :=
        scanList_props f u pu hpu_nd hpu_head hpu_last hpu_arcs (adj u) stPop
          hpu_vis hnd_q.2 hdisj_pop hunion_pop hinv.path_some_iff hinv.path_valid
      let stNext := scanList f u pu (adj u) stPop
      have hinv_next : SearchInv adj f stNext := by
        refine ⟨hsub hinv.src_mem, hnd', hdisj', hunion', hsome', hval', ?_, ?_⟩
        · intro x hx y hres
          rw [hexp_eq] at hx
          simp only [stPop, Finset.mem_insert] at hx
          rcases hx with rfl | hx_old
          · have hy_adj : y ∈ adj x := by
              apply hadj.complete x y
              unfold Network.Flow.resCap at hres
              have hle := f.le_cap y x
              omega
            exact hnbr' y hy_adj hres
          · exact hsub (hinv.exp_closed x hx_old y hres)
        · rw [hsteps', hexp_eq]
          simp only [stPop, Finset.card_insert_of_notMem hu_not_exp,
            Finset.sum_insert hu_not_exp, hinv.steps_eq]
          omega
      have hfuel' : Fintype.card V - stNext.expanded.card ≤ n := by
        rw [hexp_eq]
        simp only [stPop, Finset.card_insert_of_notMem hu_not_exp]
        have hlt : st.expanded.card < Fintype.card V := by
          have := Finset.card_le_univ (insert u st.expanded)
          rw [Finset.card_insert_of_notMem hu_not_exp] at this
          omega
        omega
      exact ih stNext hinv_next hfuel'

/-- Soundness, completeness, and exact linear step bound of `resSearch`:
1. If `resSearch` returns `some p`, then `p` is a valid simple augmenting path of `f`.
2. If `resSearch` returns `none`, then `f` has no augmenting path.
3. The total step count is at most `|V| + adjSize adj`. -/
theorem resSearch_spec {N : Network V} {adj : V → List V}
    (hadj : AdjListValid N adj) (f : N.Flow) :
    (∀ p, (resSearch N adj f).1 = some p → f.IsAugmentingPath p) ∧
    ((resSearch N adj f).1 = none → ¬ ∃ p, f.IsAugmentingPath p) ∧
    (resSearch N adj f).2 ≤ Fintype.card V + adjSize adj := by
  let init : SearchState V :=
    { visited := {N.s}
      expanded := ∅
      queue := [N.s]
      pathOf := fun x => if x = N.s then some [N.s] else none
      steps := 0 }
  have hinv0 : SearchInv adj f init := by
    refine ⟨Finset.mem_singleton_self _, List.nodup_singleton _, Finset.disjoint_empty_left _,
      by simp [init], ?_, ?_, fun x hx => absurd hx (Finset.notMem_empty x), by simp [init]⟩
    · intro x
      by_cases h : x = N.s <;> simp [init, h]
    · intro x p hp
      by_cases h : x = N.s
      · subst h
        simp only [init, ↓reduceIte, Option.some.injEq] at hp
        subst hp
        simp [init]
      · simp [init, h] at hp
  obtain ⟨hinvF, hqF⟩ := searchLoop_spec hadj f (Fintype.card V) init hinv0 (by simp [init])
  set final := searchLoop adj f (Fintype.card V) init
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4, _⟩ := hinvF.path_valid N.t p hp
    exact ⟨h1, h2, h3, h4⟩
  · intro hnone hex
    have hreach : f.ResReachable N.s N.t := (f.exists_augmentingPath_iff_resReachable).mp hex
    have hexp_eq_vis : final.expanded = final.visited := by
      have hu := hinvF.union_eq
      rw [hqF] at hu
      simpa using hu
    have hvis_all : ∀ w, f.ResReachable N.s w → w ∈ final.visited := by
      intro w hw
      induction hw with
      | refl => exact hinvF.src_mem
      | @tail b c _ hbc ih => exact hinvF.exp_closed b (hexp_eq_vis ▸ ih) c hbc
    have hvis_t : N.t ∈ final.visited := hvis_all N.t hreach
    have hsome := (hinvF.path_some_iff N.t).mpr hvis_t
    change (final.pathOf N.t).isSome = true at hsome
    change final.pathOf N.t = none at hnone
    rw [hnone] at hsome
    simp at hsome
  · change final.steps ≤ Fintype.card V + adjSize adj
    rw [hinvF.steps_eq, adjSize]
    have h1 : final.expanded.card ≤ Fintype.card V := Finset.card_le_univ _
    have h2 : ∑ x ∈ final.expanded, (adj x).length ≤ ∑ x : V, (adj x).length :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega

/-- Run at most two `resSearch` rounds on `cactusNetwork C k u v`, tracking elementary steps
(including path-augmentation updates of length `≤ |V|`). -/
noncomputable def twoRoundCactusFlow (C : SimpleGraph V) (k : ℕ) (u v : V)
    (adjC : V → List V) : (cactusNetwork C k u v).Flow × ℕ :=
  let N := cactusNetwork C k u v
  let f₀ := Network.Flow.zero N
  let r₁ := resSearch N adjC f₀
  match r₁.1 with
  | none => (f₀, r₁.2)
  | some p₁ =>
    if hp₁ : f₀.IsAugmentingPath p₁ then
      let f₁ := f₀.augmentByBottleneck p₁ hp₁
      let r₂ := resSearch N adjC f₁
      match r₂.1 with
      | none => (f₁, r₁.2 + p₁.length + r₂.2)
      | some p₂ =>
        if hp₂ : f₁.IsAugmentingPath p₂ then
          (f₁.augmentByBottleneck p₂ hp₂, r₁.2 + p₁.length + r₂.2 + p₂.length)
        else (f₁, r₁.2 + p₁.length + r₂.2)
    else (f₀, r₁.2)

/-- **Theorem 3 algorithm (`disposableCheck`, `main.tex:404-414`)**: compute a `2 * k`-flow on the
cactus `C` in at most two `resSearch` rounds, lift it into `C' = C ∪ (S \ {s(u, v)})`, and run one
final `resSearch` round on `C'`. Returns `(isDisposable, totalSteps)`. -/
noncomputable def disposableCheck (C : SimpleGraph V) (k : ℕ) (S : Finset (Sym2 V)) (u v : V)
    (adjC adjC' : V → List V) : Bool × ℕ :=
  let resC := twoRoundCactusFlow C k u v adjC
  let f' := liftFlowToAug resC.1 (S.erase s(u, v))
  let r₃ := resSearch (cactusAugNetwork C k (S.erase s(u, v)) u v) adjC' f'
  (r₃.1.isSome, resC.2 + r₃.2)

/-- Two-round cactus flow specification: `twoRoundCactusFlow` attains the maximum flow value
`2 * k` between any distinct vertices `u ≠ v` of a cactus `C` in at most
`4 * |V| + 2 * adjSize adjC` elementary graph-traversal steps. -/
theorem twoRoundCactusFlow_spec {C : SimpleGraph V} (hC : IsCactus C) {k : ℕ} (hk : 0 < k)
    {u v : V} (huv : u ≠ v) {adjC : V → List V}
    (hadjC : AdjListValid (cactusNetwork C k u v) adjC) :
    (twoRoundCactusFlow C k u v adjC).1.value = (2 * k : ℤ) ∧
      (twoRoundCactusFlow C k u v adjC).2 ≤ 4 * Fintype.card V + 2 * adjSize adjC := by
  unfold twoRoundCactusFlow
  dsimp only
  set N := cactusNetwork C k u v
  set f₀ := Network.Flow.zero N
  have hval0 : f₀.value = 0 := by simp [f₀, Network.Flow.value, Network.Flow.netOut]
  have hdvd0 : ∀ x y, k ∣ f₀ x y := fun _ _ => dvd_zero k
  obtain ⟨hsnd1, hcmp1, hst1⟩ := resSearch_spec hadjC f₀
  cases hr1 : (resSearch N adjC f₀).1 with
  | none =>
    exfalso
    exact hcmp1 hr1 (exists_augPath_of_value_lt_two_mul_k hC k huv (f := f₀) (by omega))
  | some p₁ =>
    dsimp only
    have hp₁ : f₀.IsAugmentingPath p₁ := hsnd1 p₁ hr1
    rw [dite_eq_left_of_eq_true (eq_true hp₁)]
    have hlen1 : p₁.length ≤ Fintype.card V := List.Nodup.length_le_card hp₁.nodup
    set f₁ := f₀.augmentByBottleneck p₁ hp₁
    have hval1 : f₁.value = (f₀.bottleneck p₁ : ℤ) := by
      rw [f₀.value_augmentByBottleneck huv hp₁, hval0, zero_add]
    have hb1 := dvd_and_le_bottleneck_of_dvd_flow huv hdvd0 hp₁
    have hle1 : f₁.value ≤ (2 * k : ℤ) := value_le_two_mul_k_cactus hC k huv f₁
    have hdvd1 : ∀ x y, k ∣ f₁ x y := dvd_augmentByBottleneck huv hdvd0 hp₁
    obtain ⟨hsnd2, hcmp2, hst2⟩ := resSearch_spec hadjC f₁
    cases hr2 : (resSearch N adjC f₁).1 with
    | none =>
      dsimp only
      have hno2 : ¬ ∃ p, f₁.IsAugmentingPath p := hcmp2 hr2
      have hge1 : (2 * k : ℤ) ≤ f₁.value := by
        by_contra hlt
        push Not at hlt
        exact hno2 (exists_augPath_of_value_lt_two_mul_k hC k huv hlt)
      exact ⟨le_antisymm hle1 hge1, by omega⟩
    | some p₂ =>
      dsimp only
      have hp₂ : f₁.IsAugmentingPath p₂ := hsnd2 p₂ hr2
      rw [dite_eq_left_of_eq_true (eq_true hp₂)]
      dsimp only
      have hlen2 : p₂.length ≤ Fintype.card V := List.Nodup.length_le_card hp₂.nodup
      have hb2 := dvd_and_le_bottleneck_of_dvd_flow huv hdvd1 hp₂
      have hval2 :
          (f₁.augmentByBottleneck p₂ hp₂).value = f₁.value + (f₁.bottleneck p₂ : ℤ) :=
        f₁.value_augmentByBottleneck huv hp₂
      have hle2 : (f₁.augmentByBottleneck p₂ hp₂).value ≤ (2 * k : ℤ) :=
        value_le_two_mul_k_cactus hC k huv _
      exact ⟨by omega, by omega⟩

/-- **Theorem 3 correctness (`thm:linearTimeCheck`, `main.tex:404-414`)**: `disposableCheck`
returns `true` if and only if `S \ {s(u, v)}` is still a valid WCAP augmentation of `C`. -/
theorem disposableCheck_correct (hVc : 2 ≤ Fintype.card V)
    {C : SimpleGraph V} (hC : IsCactus C) {k : ℕ} (hk : 0 < k)
    {Lc S : Finset (Sym2 V)} (hS : IsValidWCAP (cactusWeightDoubled C k) Lc S 2)
    {u v : V} (huv : s(u, v) ∈ S)
    {adjC adjC' : V → List V}
    (hadjC : AdjListValid (cactusNetwork C k u v) adjC)
    (hadjC' : AdjListValid (cactusAugNetwork C k (S.erase s(u, v)) u v) adjC') :
    (disposableCheck C k S u v adjC adjC').1 = true ↔
      IsValidWCAP (cactusWeightDoubled C k) Lc (S.erase s(u, v)) 2 := by
  have hne : u ≠ v := fun h => hS.no_diag s(u, v) huv (by simp [h])
  obtain ⟨hfC_val, _⟩ := twoRoundCactusFlow_spec hC hk hne hadjC
  rw [disposable_iff_exists_augPath_after_cactus_flow hVc hC k hS huv hfC_val]
  unfold disposableCheck
  dsimp only
  let f' := liftFlowToAug (twoRoundCactusFlow C k u v adjC).1 (S.erase s(u, v))
  obtain ⟨hsnd3, hcmp3, _⟩ := resSearch_spec hadjC' f'
  cases hr3 : (resSearch (cactusAugNetwork C k (S.erase s(u, v)) u v) adjC' f').1 with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact hcmp3 hr3
  | some p =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨p, hsnd3 p hr3⟩

/-- **Theorem 3 linear step bound (`thm:linearTimeCheck`, `main.tex:404-414`)**: when `S` is a
subset of a spanning forest `F` of `C_L`, using the canonical adjacency lists of `C` and
`C ∪ (S \ {l})`, `disposableCheck` executes at most `16 * |V_c|` elementary graph-traversal
steps. -/
theorem disposableCheck_steps_le {C F : SimpleGraph V} [DecidableRel C.Adj] [DecidableRel F.Adj]
    (hC : IsCactus C) (hF : F.IsAcyclic) {k : ℕ} (hk : 0 < k)
    {S : Finset (Sym2 V)} (hSF : S ⊆ F.edgeFinset)
    {u v : V} (huv : u ≠ v)
    [DecidableRel (C ⊔ linkSimpleGraph (S.erase s(u, v))).Adj] :
    (disposableCheck C k S u v (simpleGraphAdj C)
      (simpleGraphAdj (C ⊔ linkSimpleGraph (S.erase s(u, v))))).2 ≤
        16 * Fintype.card V := by
  have hadjC := adjListValid_cactusNetwork C k u v
  have hadjC' := adjListValid_cactusAugNetwork C k (S.erase s(u, v)) u v
  obtain ⟨_, hstepsC⟩ := twoRoundCactusFlow_spec hC hk huv hadjC
  let f' := liftFlowToAug (twoRoundCactusFlow C k u v (simpleGraphAdj C)).1 (S.erase s(u, v))
  obtain ⟨_, _, hsteps3⟩ := resSearch_spec hadjC' f'
  have hszC : adjSize (simpleGraphAdj C) ≤ 3 * Fintype.card V := by
    rw [adjSize_simpleGraphAdj]
    have h := hC.two_mul_card_edgeFinset_le
    omega
  have hsub_union : (C ⊔ linkSimpleGraph (S.erase s(u, v))).edgeFinset ⊆
      C.edgeFinset ∪ F.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y =>
      rcases he with h1 | h2
      · exact Or.inl h1
      · right
        have hmem : s(x, y) ∈ S.erase s(u, v) := ((linkSimpleGraph_adj _ x y).mp h2).1
        exact SimpleGraph.mem_edgeFinset.mp (hSF (Finset.mem_of_mem_erase hmem))
  have hszC' : adjSize (simpleGraphAdj (C ⊔ linkSimpleGraph (S.erase s(u, v)))) ≤
      5 * Fintype.card V := by
    rw [adjSize_simpleGraphAdj]
    have hle := Finset.card_le_card hsub_union
    have hcf := two_mul_card_cactus_union_forest_le hC hF
    omega
  change (twoRoundCactusFlow C k u v (simpleGraphAdj C)).2 +
    (resSearch (cactusAugNetwork C k (S.erase s(u, v)) u v)
      (simpleGraphAdj (C ⊔ linkSimpleGraph (S.erase s(u, v)))) f').2 ≤ _
  omega

/-- Bundled instance of Theorem 3 (`thm:linearTimeCheck`) for asymptotic `Cslib.CostIsBigO`
reporting across all finite vertex sizes `n = |V_c|`. -/
structure DisposableCheckInstance where
  /-- Number of cactus vertices `|V_c|`. -/
  n : ℕ
  /-- The cactus graph `C` on `Fin n`. -/
  C : SimpleGraph (Fin n)
  /-- Decidability of adjacency in `C`. -/
  decC : DecidableRel C.Adj
  /-- Proof that `C` is a cactus. -/
  hC : IsCactus C
  /-- Target edge connectivity `k > 0`. -/
  k : ℕ
  /-- Connectivity positivity. -/
  hk : 0 < k
  /-- Spanning forest `F` containing the current link set `S`. -/
  F : SimpleGraph (Fin n)
  /-- Decidability of adjacency in `F`. -/
  decF : DecidableRel F.Adj
  /-- Acyclicity of `F`. -/
  hF : F.IsAcyclic
  /-- Current link subset `S ⊆ E(F)`. -/
  S : Finset (Sym2 (Fin n))
  /-- Inclusion `S ⊆ E(F)`. -/
  hSF : S ⊆ F.edgeFinset
  /-- First endpoint of the tested link `l = s(u, v)`. -/
  u : Fin n
  /-- Second endpoint of the tested link. -/
  v : Fin n
  /-- Distinct endpoints. -/
  huv : u ≠ v

/-- Step count of `disposableCheck` on a bundled `DisposableCheckInstance`. -/
noncomputable def disposableCheckCost (inst : DisposableCheckInstance) : ℕ := by
  classical
  let _ := inst.decC
  exact (disposableCheck inst.C inst.k inst.S inst.u inst.v (simpleGraphAdj inst.C)
    (simpleGraphAdj (inst.C ⊔ linkSimpleGraph (inst.S.erase s(inst.u, inst.v))))).2

/-- **Theorem 3 asymptotic `O(|V_c|)` complexity (`thm:linearTimeCheck`, `main.tex:404-414`)**:
checking whether `L_MST \ {l}` is still an augmentation runs in `O(|V_c|)` operations. -/
theorem disposableCheck_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ => (n : ℝ))
      DisposableCheckInstance.n disposableCheckCost := by
  refine Cslib.CostIsBigO.of_le_add_mul 0 16 fun inst => ?_
  classical
  let _ := inst.decC
  let _ := inst.decF
  have h := disposableCheck_steps_le inst.hC inst.hF inst.hk inst.hSF inst.huv
  simpa [disposableCheckCost] using h

end InstrumentedSearch

/-! ### Algorithm 2 (`MSTConnect`, `main.tex:372-396, 415-416`) -/

section MSTConnect

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-link linear-time disposability step used by `mstConnectPrune`. -/
noncomputable def mstConnectStep (C : SimpleGraph V) [DecidableRel C.Adj] (k : ℕ)
    (l : Sym2 V) (S : Finset (Sym2 V)) : Bool × ℕ := by
  classical
  exact
    let u := l.out.1
    let v := l.out.2
    disposableCheck C k S u v (simpleGraphAdj C)
      (simpleGraphAdj (C ⊔ linkSimpleGraph (S.erase s(u, v))))

/-- Pruning loop of Algorithm 2 (`MSTConnect`, `main.tex:386-389`): inspect each candidate link in
order, removing it whenever the linear-time disposability check confirms it is disposable, and
accumulating the total elementary step count. -/
noncomputable def mstConnectPrune (C : SimpleGraph V) [DecidableRel C.Adj] (k : ℕ) :
    List (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) × ℕ
  | [], S => (S, 0)
  | l :: ls, S =>
    let res := mstConnectStep C k l S
    let S' := if res.1 then S.erase l else S
    let tail := mstConnectPrune C k ls S'
    (tail.1, res.2 + tail.2)

/-- Descending cost-sorted edge list from Kruskal's minimum spanning forest (`main.tex:384-385`).
-/
noncomputable def kruskalDescList {n : ℕ} (Lc : Finset (Sym2 (Fin n)))
    [DecidableRel (linkSimpleGraph Lc).Adj] (cost : Sym2 (Fin n) → ℝ) :
    List (Sym2 (Fin n)) :=
  ((Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph Lc) cost).map
    Cslib.Algorithms.Lean.Kruskal.WeightedEdge.sym2).reverse

/-- **Algorithm 2 (`MSTConnect`, `main.tex:372-396`)**: compute a minimum spanning forest of `C_L`
via Kruskal's algorithm, sort its links in descending order of cost, and iteratively remove
disposable links using the linear-time disposability checker. -/
noncomputable def mstConnect {n : ℕ} (C : SimpleGraph (Fin n)) [DecidableRel C.Adj]
    (k : ℕ) (Lc : Finset (Sym2 (Fin n))) [DecidableRel (linkSimpleGraph Lc).Adj]
    (cost : Sym2 (Fin n) → ℝ) : Finset (Sym2 (Fin n)) × ℕ :=
  let F := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
    (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph Lc) cost)
  mstConnectPrune C k (kruskalDescList Lc cost) F.edgeFinset

private theorem isValidWCAP_mono_subset (hVc : 2 ≤ Fintype.card V) (W : V → V → ℕ)
    {L S₁ S₂ : Finset (Sym2 V)} (hsub : S₁ ⊆ S₂) (hS₂L : S₂ ⊆ L) (hnd₂ : ∀ l ∈ S₂, ¬ l.IsDiag)
    {wLink : ℕ} (hw : 0 < wLink) (hval₁ : IsValidWCAP W L S₁ wLink) :
    IsValidWCAP W L S₂ wLink := by
  rw [isValidWCAP_iff_coversAllMinCuts hVc W hS₂L hnd₂ hw, coversAllMinCuts_iff]
  have hcov₁ := (isValidWCAP_iff_coversAllMinCuts hVc W hval₁.subset hval₁.no_diag hw).mp hval₁
  rw [coversAllMinCuts_iff] at hcov₁
  intro c hc
  obtain ⟨l, hl, hcross⟩ := hcov₁ c hc
  exact ⟨l, hsub hl, hcross⟩

private theorem mstConnectPrune_spec (hVc : 2 ≤ Fintype.card V)
    {C F : SimpleGraph V} [DecidableRel C.Adj] [DecidableRel F.Adj]
    (hC : IsCactus C) (hF : F.IsAcyclic) {k : ℕ} (hk : 0 < k)
    {Lc : Finset (Sym2 V)} :
    ∀ (ls : List (Sym2 V)) (S : Finset (Sym2 V)),
      IsValidWCAP (cactusWeightDoubled C k) Lc S 2 →
      S ⊆ F.edgeFinset →
      ls.Nodup →
      (∀ l ∈ ls, l ∈ S) →
      let out := mstConnectPrune C k ls S
      out.1 ⊆ S ∧
      IsValidWCAP (cactusWeightDoubled C k) Lc out.1 2 ∧
      (∀ l ∈ ls, l ∈ out.1 → ¬ IsValidWCAP (cactusWeightDoubled C k) Lc (out.1.erase l) 2) ∧
      out.2 ≤ ls.length * (16 * Fintype.card V) := by
  intro ls
  induction ls with
  | nil =>
    intro S hS _ _ _
    exact ⟨Finset.Subset.refl S, hS, fun _ h => absurd h (List.not_mem_nil),
      by simp [mstConnectPrune]⟩
  | cons l ls ih =>
    intro S hS hSF hnd_ls hls
    rw [List.nodup_cons] at hnd_ls
    have hlS : l ∈ S := hls l List.mem_cons_self
    have hpair : s(l.out.1, l.out.2) = l := Quot.out_eq l
    have huvS : s(l.out.1, l.out.2) ∈ S := by rwa [hpair]
    have hne : l.out.1 ≠ l.out.2 :=
      fun heq => hS.no_diag s(l.out.1, l.out.2) huvS (by simp [heq])
    set res := mstConnectStep C k l S
    have hcorr : res.1 = true ↔ IsValidWCAP (cactusWeightDoubled C k) Lc (S.erase l) 2 := by
      unfold res mstConnectStep
      dsimp only
      classical
      have hc := disposableCheck_correct hVc hC hk hS huvS
        (adjListValid_cactusNetwork C k l.out.1 l.out.2)
        (adjListValid_cactusAugNetwork C k (S.erase s(l.out.1, l.out.2)) l.out.1 l.out.2)
      rw [hc, hpair]
    have hsteps : res.2 ≤ 16 * Fintype.card V := by
      unfold res mstConnectStep
      dsimp only
      classical
      exact disposableCheck_steps_le hC hF hk hSF hne
    set S' := if res.1 then S.erase l else S
    have hS'_sub : S' ⊆ S := by
      by_cases h : res.1 <;> simp [S', h, Finset.erase_subset]
    have hS'_val : IsValidWCAP (cactusWeightDoubled C k) Lc S' 2 := by
      by_cases h : res.1
      · simp only [S', h, ↓reduceIte]
        exact hcorr.mp h
      · simp only [S', h]
        exact hS
    have hS'_F : S' ⊆ F.edgeFinset := hS'_sub.trans hSF
    have hls' : ∀ e ∈ ls, e ∈ S' := by
      intro e he
      have heS : e ∈ S := hls e (List.mem_cons_of_mem l he)
      have he_ne : e ≠ l := fun h => hnd_ls.1 (h ▸ he)
      by_cases h : res.1
      · simp only [S', h, ↓reduceIte, Finset.mem_erase]
        exact ⟨he_ne, heS⟩
      · simp only [S', h]
        exact heS
    obtain ⟨hout_sub, hout_val, hout_min, hout_steps⟩ :=
      ih S' hS'_val hS'_F hnd_ls.2 hls'
    dsimp only [mstConnectPrune]
    refine ⟨hout_sub.trans hS'_sub, hout_val, ?_, ?_⟩
    · intro e he he_out
      rcases List.mem_cons.mp he with he_eq | he_ls
      · subst he_eq
        by_cases h : res.1
        · exfalso
          have hmem' : e ∈ S' := hout_sub he_out
          simp only [S', h, ↓reduceIte, Finset.mem_erase] at hmem'
          exact hmem'.1 rfl
        · intro hval_er
          have hsub_er : (mstConnectPrune C k ls S').1.erase e ⊆ S.erase e :=
            Finset.erase_subset_erase e (hout_sub.trans hS'_sub)
          have hS_er_val : IsValidWCAP (cactusWeightDoubled C k) Lc (S.erase e) 2 :=
            isValidWCAP_mono_subset hVc _ hsub_er
              ((Finset.erase_subset e S).trans hS.subset)
              (fun x hx => hS.no_diag x (Finset.mem_of_mem_erase hx)) (by omega) hval_er
          exact h (hcorr.mpr hS_er_val)
      · exact hout_min e he_ls he_out
    · simp only [List.length_cons, Nat.succ_mul]
      linarith

/-- **Algorithm 2 (`MSTConnect`, `main.tex:372-396, 415-416`)**: correctness, minimality, cost
improvement over `L_MST`, and `O(|V_c|^2)` pruning-phase step bound (`≤ 16 * |V_c|^2`). -/
theorem mstConnect_spec {n : ℕ} (hn : 2 ≤ n) {C : SimpleGraph (Fin n)} [DecidableRel C.Adj]
    (hC : IsCactus C) {k : ℕ} (hk : 0 < k)
    {Lc : Finset (Sym2 (Fin n))} (hnd : ∀ l ∈ Lc, ¬ l.IsDiag)
    [DecidableRel (linkSimpleGraph Lc).Adj]
    (cost : Sym2 (Fin n) → ℝ) (hcost_nonneg : ∀ l ∈ Lc, 0 ≤ cost l)
    (hfeas : ∃ S, IsValidWCAP (cactusWeightDoubled C k) Lc S 2) :
    let F := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph Lc) cost)
    let out := mstConnect C k Lc cost
    out.1 ⊆ F.edgeFinset ∧
    IsValidWCAP (cactusWeightDoubled C k) Lc out.1 2 ∧
    (∀ l ∈ out.1, ¬ IsValidWCAP (cactusWeightDoubled C k) Lc (out.1.erase l) 2) ∧
    setCost cost out.1 ≤ setCost cost F.edgeFinset ∧
    out.2 ≤ 16 * n * n := by
  classical
  intro F out
  obtain ⟨_, hF_val, _⟩ := kruskalGraph_isValidWCAP hn hC k hnd cost hfeas
  have hkr_acyc : Cslib.Algorithms.Lean.Kruskal.IsAcyclic
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph Lc) cost) :=
    Cslib.Algorithms.Lean.Kruskal.kruskalEdges_isAcyclic _
  have hF_acyc : F.IsAcyclic := hkr_acyc.toSimpleGraph_isAcyclic
  have hnd_desc : (kruskalDescList Lc cost).Nodup := by
    unfold kruskalDescList
    exact List.nodup_reverse.mpr hkr_acyc.nodup_map_sym2
  have hmem_desc : ∀ l, l ∈ kruskalDescList Lc cost ↔ l ∈ F.edgeFinset := by
    intro l
    unfold kruskalDescList
    rw [List.mem_reverse]
    have hno_loops : ∀ e ∈ Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph Lc) cost,
        e.u ≠ e.v := ((Cslib.Algorithms.Lean.Kruskal.isAcyclic_iff_toSimpleGraph _).mp hkr_acyc).2.2
    have hfin := Cslib.Algorithms.Lean.Kruskal.edgeFinset_toSimpleGraph_of_no_loops hno_loops
    change l ∈ _ ↔ l ∈ (Cslib.Algorithms.Lean.Kruskal.toSimpleGraph _).edgeFinset
    rw [hfin, List.mem_toFinset]
  have hlen_desc : (kruskalDescList Lc cost).length ≤ n := by
    unfold kruskalDescList
    rw [List.length_reverse, List.length_map]
    have hcard : F.edgeFinset.card =
        (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph Lc) cost).length :=
      hkr_acyc.card_edgeFinset_toSimpleGraph
    have hle := isAcyclic_card_edgeFinset_le hF_acyc
    simp only [Fintype.card_fin] at hle
    omega
  obtain ⟨hout_sub, hout_val, hout_min, hout_steps⟩ :=
    mstConnectPrune_spec (by simpa using hn) hC hF_acyc hk (kruskalDescList Lc cost)
      F.edgeFinset hF_val (Finset.Subset.refl _) hnd_desc (fun l hl => (hmem_desc l).mp hl)
  refine ⟨hout_sub, hout_val, fun l hl => hout_min l ((hmem_desc l).mpr (hout_sub hl)) hl, ?_, ?_⟩
  · rw [setCost_eq_sum, setCost_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hout_sub fun l hl _ =>
      hcost_nonneg l (hF_val.subset hl)
  · simp only [Fintype.card_fin] at hout_steps
    calc
      out.2 ≤ (kruskalDescList Lc cost).length * (16 * n) := hout_steps
      _ ≤ n * (16 * n) := Nat.mul_le_mul_right _ hlen_desc
      _ = 16 * n * n := by ring

end MSTConnect

end Papers.arxiv_2402_07753
