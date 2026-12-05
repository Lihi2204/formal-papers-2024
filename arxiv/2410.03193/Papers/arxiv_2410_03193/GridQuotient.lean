module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.Defs
public import PaperLib.Combinatorics.SimpleGraph.FibonacciCubeDecomp
public import PaperLib.Combinatorics.GraphMinor.Contraction

import Mathlib.Tactic

/-!
# Grid Decomposition and Fibonacci Quotient of Horadam Cubes

This module formalizes Theorem 3 and its concrete examples from Section 3 of Luka Podrug,
*"Horadam cubes"* (`arXiv:2410.03193v1`), under standard Lean axioms:

* the projection `rhoMap` into `FibonacciString n` (for `1 ≤ a`), its exact range `range_rhoMap`
  and range cardinality `card_range_rhoMap` ($F_{n+2}$ for $\Pi^{a,b}_{n+1}$, i.e., $F_{n+1}$ for
  $\Pi^{a,b}_n$), and disjointness/partition of its fibers;
* the grid fiber isomorphism `rhoFiberIsoGrid` identifying each fiber $\rho^{-1}(w)$ with
  `boxPower (n + 1 - 2 * k) (pathGraph a) □ boxPower k (pathGraph b)` of cardinality
  $a^{n + 1 - 2k} b^k$ (`card_rhoFiber`, `card_horadamVertex_eq_sum_rhoFiber`, for all `b : ℕ`);
* the quotient graph isomorphism `horadamQuotientIsoFibonacciCube` identifying
  $\Pi^{a,b}_n / \rho$ with `fibonacciCube (n - 1)` ($\Gamma_{n-1}$) for `1 ≤ a, 1 ≤ b, 1 ≤ n`,
  with quotient vertex counts `natCard_quotient_rhoSetoid` and `card_quotient_rhoSetoid`;
* concrete witnesses for $\Pi^{3,2}_3$ and the Jacobsthal cube $\Pi^{1,2}_5$.

## Main declarations

* `Papers.arxiv_2410_03193.rhoMap`, `Papers.arxiv_2410_03193.rhoMap_zero_eq_false`,
  `Papers.arxiv_2410_03193.range_rhoMap`, `Papers.arxiv_2410_03193.card_range_rhoMap`,
  `Papers.arxiv_2410_03193.rhoFiber_disjoint`,
  `Papers.arxiv_2410_03193.iUnion_rhoFiber_eq_univ`
* `Papers.arxiv_2410_03193.rhoFiberIsoGrid`, `Papers.arxiv_2410_03193.card_rhoFiber`,
  `Papers.arxiv_2410_03193.card_horadamVertex_eq_sum_rhoFiber`
* `Papers.arxiv_2410_03193.rhoSetoid`, `Papers.arxiv_2410_03193.rhoLiftVertex`,
  `Papers.arxiv_2410_03193.horadamQuotientIsoFibonacciCube`,
  `Papers.arxiv_2410_03193.natCard_quotient_rhoSetoid`,
  `Papers.arxiv_2410_03193.card_quotient_rhoSetoid`
* `Papers.arxiv_2410_03193.horadamQuotient323IsoPathGraph3`,
  `Papers.arxiv_2410_03193.horadamQuotient125IsoFibonacciCube4`

## Source correspondence

Corresponds to Section 3 lines 446–560 of `main.tex`
(`arXiv:2410.03193v1`), including Theorem 3 and Figure
`\label{fig:dec of Pi_3^(3,2) and Jacobsthal}`.

## Formalization notes

Theorem 3 (`\label{tm:decomposition II}`, `main.tex` lines 451–467) inherits the standing Section 2
condition $a, b \ge 0$, yet requires $a \ge 1$ and $b \ge 1$: when $a = 0$, $\rho$ does not map
into Fibonacci strings (`00` maps to `11`), and when $b = 0$ (e.g. $a = 1, b = 0, n = 2$),
$\Pi^{1,0}_2$ is a single vertex so $|\rho(V(\Pi^{1,0}_2))| = 1 \ne F_3 = 2$.
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

private lemma horadamVertex_zero_lt {a b n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (w : HoradamVertex a b n) : w.1 ⟨0, hn⟩ < a := by
  have hw := (isHoradamList_ofFn_iff ha w.1).mp w.2
  by_contra hge
  push Not at hge
  obtain ⟨j, hj, _⟩ := hw.2 ⟨0, hn⟩ hge
  dsimp only at hj
  omega

private lemma horadamVertex_head_lt {a b n : ℕ} (ha : 1 ≤ a) (w : HoradamVertex a b (n + 1)) :
    w.1 0 < a :=
  horadamVertex_zero_lt ha (Nat.succ_pos n) w

/-! ### 1. Projection `rhoMap`, range, and grid fibers (Theorem 3) -/

private lemma isFibonacciString_rho {a b n : ℕ} (ha : 1 ≤ a) (v : HoradamVertex a b n) :
    IsFibonacciString (fun i : Fin n ↦ decide (a ≤ v.1 i)) := by
  rw [isFibonacciString_iff]
  intro i hi ⟨h1, h2⟩
  simp only [decide_eq_true_eq] at h1 h2
  have hv := (isHoradamList_ofFn_iff ha v.1).mp v.2
  obtain ⟨j, hj, hvj⟩ := hv.2 ⟨i.val + 1, hi⟩ h2
  dsimp only at hj
  have hji : j = i := Fin.ext (by omega)
  rw [hji] at hvj
  omega

/-- The projection $\rho : V(\Pi^{a,b}_n) \to \mathcal{F}_n$ mapping letters `< a` to `false` (`0`)
and letters `≥ a` to `true` (`1`), defined for `1 ≤ a`. -/
def rhoMap {a b n : ℕ} (ha : 1 ≤ a) (v : HoradamVertex a b n) : FibonacciString n :=
  ⟨fun i ↦ decide (a ≤ v.1 i), isFibonacciString_rho ha v⟩

/-- Definitional unfolding of `rhoMap`. -/
theorem rhoMap_def {a b n : ℕ} (ha : 1 ≤ a) (v : HoradamVertex a b n) :
    (rhoMap ha v : Fin n → Bool) = fun i ↦ decide (a ≤ v.1 i) := by rfl

@[simp, grind =]
theorem rhoMap_apply {a b n : ℕ} (ha : 1 ≤ a) (v : HoradamVertex a b n) (i : Fin n) :
    (rhoMap ha v).1 i = decide (a ≤ v.1 i) := by rfl

/-- Every image `rhoMap ha v` of a nonempty Horadam vertex starts with `false` (`0`). -/
theorem rhoMap_zero_eq_false {a b n : ℕ} (ha : 1 ≤ a) (v : HoradamVertex a b (n + 1)) :
    (rhoMap ha v).1 0 = false := by
  have h0 : v.1 0 < a := horadamVertex_head_lt ha v
  rw [rhoMap_apply]
  exact decide_eq_false (by omega)

private lemma isHoradamList_rhoSection {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (w : FibonacciString n) (hw0 : ∀ h0 : 0 < n, w.1 ⟨0, h0⟩ = false) :
    IsHoradamList a b (List.ofFn fun i : Fin n ↦ if w.1 i then a else 0) := by
  rw [isHoradamList_ofFn_iff ha]
  refine ⟨fun i ↦ ?_, fun i hle ↦ ?_⟩
  · split_ifs <;> omega
  · have hwi : w.1 i = true := by cases h : w.1 i <;> simp_all
    have hi0 : 0 < i.val := by
      by_contra h0
      have hi_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hi_eq : i = ⟨0, hi_pos⟩ := Fin.ext (by dsimp only; omega)
      have hfalse := hw0 hi_pos
      rw [← hi_eq, hwi] at hfalse
      cases hfalse
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have hj_val : j.val + 1 = i.val := by dsimp [j]; omega
    have hj_succ : (⟨j.val + 1, by omega⟩ : Fin n) = i := Fin.ext hj_val
    have hnot := (isFibonacciString_iff.mp w.2) j (by omega)
    have hwj : w.1 j = false := by
      cases h : w.1 j
      · rfl
      · exfalso; apply hnot; exact ⟨h, by rwa [hj_succ]⟩
    refine ⟨j, hj_val.symm, ?_⟩
    simp [hwj]

private def rhoSection {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (w : FibonacciString n)
    (hw0 : ∀ h0 : 0 < n, w.1 ⟨0, h0⟩ = false) : HoradamVertex a b n :=
  ⟨fun i ↦ if w.1 i then a else 0, isHoradamList_rhoSection ha hb w hw0⟩

private lemma rhoMap_rhoSection {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (w : FibonacciString n)
    (hw0 : ∀ h0 : 0 < n, w.1 ⟨0, h0⟩ = false) :
    rhoMap ha (b := b) (rhoSection ha hb w hw0) = w := by
  apply Subtype.ext; ext i
  rw [rhoMap_apply]
  by_cases hw : w.1 i = true
  · simp [rhoSection, hw]
  · have hf : w.1 i = false := Bool.eq_false_iff.mpr hw
    simp [rhoSection, hf]; omega

/-- Exact range of `rhoMap` on length `n + 1` (for `1 ≤ a` and `1 ≤ b`): all Fibonacci strings of
length `n + 1` beginning with `false` (`0`). -/
theorem range_rhoMap {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    Set.range (rhoMap (b := b) (n := n + 1) ha) =
      { w : FibonacciString (n + 1) | w.1 0 = false } := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact rhoMap_zero_eq_false ha v
  · intro hw
    have hw0 : ∀ _ : 0 < n + 1, w.1 0 = false := fun _ ↦ hw
    exact ⟨rhoSection ha hb w hw0, rhoMap_rhoSection ha hb w hw0⟩

/-- Cardinality of the image of `rhoMap` on `HoradamVertex a b (n + 1)` equals `Nat.fib (n + 2)`
(matching $F_{n+1}$ for $\Pi^{a,b}_n$, `n ≥ 1`). -/
theorem card_range_rhoMap {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    Fintype.card (Set.range (rhoMap (b := b) (n := n + 1) ha)) = Nat.fib (n + 2) := by
  have hr := range_rhoMap (b := b) ha hb n
  let e₁ : Set.range (rhoMap (b := b) (n := n + 1) ha) ≃
      { w : FibonacciString (n + 1) // w.1 0 = false } :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, by rwa [hr] at hw⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, by rwa [hr]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr (e₁.trans (fibonacciStringHeadZeroEquiv n)), card_fibonacciString]

/-- Distinct Fibonacci strings `w₁ ≠ w₂` have vertex-disjoint fibers under `rhoMap`. -/
theorem rhoFiber_disjoint {a b n : ℕ} (ha : 1 ≤ a) {w₁ w₂ : FibonacciString n} (hne : w₁ ≠ w₂) :
    Disjoint { v : HoradamVertex a b n | rhoMap ha v = w₁ }
      { v : HoradamVertex a b n | rhoMap ha v = w₂ } := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  exact hne (hv₁.symm.trans hv₂)

/-- The fibers of `rhoMap` over its range partition `HoradamVertex a b n`. -/
theorem iUnion_rhoFiber_eq_univ {a b n : ℕ} (ha : 1 ≤ a) :
    (⋃ w ∈ Set.range (rhoMap (b := b) (n := n) ha),
        { v : HoradamVertex a b n | rhoMap ha v = w }) = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨rhoMap ha v, ⟨v, rfl⟩, rfl⟩

private abbrev truePosFinset {n : ℕ} (w : FibonacciString (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i ↦ w.1 i = true

private abbrev predPosFinset {n : ℕ} (w : FibonacciString (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j ↦ ∃ h : j.val + 1 < n + 1, w.1 ⟨j.val + 1, h⟩ = true

private abbrev freePosFinset {n : ℕ} (w : FibonacciString (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ \ (truePosFinset w ∪ predPosFinset w)

private lemma disjoint_truePosFinset_predPosFinset {n : ℕ} (w : FibonacciString (n + 1)) :
    Disjoint (truePosFinset w) (predPosFinset w) := by
  rw [Finset.disjoint_left]
  intro i hiT hiP
  simp only [truePosFinset, predPosFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hiT hiP
  obtain ⟨h, hw_succ⟩ := hiP
  exact (isFibonacciString_iff.mp w.2) i h ⟨hiT, hw_succ⟩

private lemma pos_of_mem_truePosFinset {n : ℕ} {w : FibonacciString (n + 1)}
    (hw : w.1 0 = false) {i : Fin (n + 1)} (hi : i ∈ truePosFinset w) : 0 < i.val := by
  simp only [truePosFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_contra h0
  have hi_eq : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
  rw [hi_eq, hw] at hi
  cases hi

private lemma card_predPosFinset {n : ℕ} (w : FibonacciString (n + 1)) (hw : w.1 0 = false) :
    (predPosFinset w).card = (truePosFinset w).card := by
  symm
  refine Finset.card_bij (fun i _ ↦ ⟨i.val - 1, by omega⟩) ?_ ?_ ?_
  · intro i hi
    have hi0 := pos_of_mem_truePosFinset hw hi
    simp only [truePosFinset, predPosFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨by omega, ?_⟩
    have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp only; omega)
    rwa [hidx]
  · intro i₁ hi₁ i₂ hi₂ heq
    have hi₁0 := pos_of_mem_truePosFinset hw hi₁
    have hi₂0 := pos_of_mem_truePosFinset hw hi₂
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro j hj
    simp only [predPosFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨h, hsucc⟩ := hj
    refine ⟨⟨j.val + 1, h⟩, ?_, Fin.ext (by dsimp only; omega)⟩
    simp only [truePosFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsucc

private lemma card_freePosFinset {n : ℕ} (w : FibonacciString (n + 1)) (hw : w.1 0 = false) :
    (freePosFinset w).card = n + 1 - 2 * (truePosFinset w).card := by
  rw [freePosFinset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint (disjoint_truePosFinset_predPosFinset w),
    card_predPosFinset w hw, Finset.card_univ, Fintype.card_fin]
  omega

private lemma rhoFiber_mem_predPos_eq_zero {a b n : ℕ} (ha : 1 ≤ a)
    {w : FibonacciString (n + 1)} {v : HoradamVertex a b (n + 1)} (hv : rhoMap ha v = w)
    {i : Fin (n + 1)} (hi : i ∈ predPosFinset w) : v.1 i = 0 := by
  simp only [predPosFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨h, hsucc⟩ := hi
  have hrho := congrArg (fun z : FibonacciString (n + 1) ↦ z.1 ⟨i.val + 1, h⟩) hv
  rw [rhoMap_apply, hsucc] at hrho
  obtain ⟨j, hj, hvj⟩ := ((isHoradamList_ofFn_iff ha v.1).mp v.2).2 ⟨i.val + 1, h⟩
    (of_decide_eq_true hrho)
  dsimp only at hj
  have hji : j = i := Fin.ext (by omega)
  rwa [← hji]

private lemma rhoFiber_mem_freePos_lt {a b n : ℕ} (ha : 1 ≤ a)
    {w : FibonacciString (n + 1)} {v : HoradamVertex a b (n + 1)} (hv : rhoMap ha v = w)
    {i : Fin (n + 1)} (hi : i ∈ freePosFinset w) : v.1 i < a := by
  have hnotT : i ∉ truePosFinset w := by
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hi
    exact hi.2.1
  have hw_false : w.1 i = false :=
    Bool.eq_false_iff.mpr (by simpa [truePosFinset] using hnotT)
  have hrho := congrArg (fun z : FibonacciString (n + 1) ↦ z.1 i) hv
  rw [rhoMap_apply, hw_false] at hrho
  exact Nat.lt_of_not_le (of_decide_eq_false hrho)

private lemma rhoFiber_mem_truePos_ge {a b n : ℕ} (ha : 1 ≤ a)
    {w : FibonacciString (n + 1)} {v : HoradamVertex a b (n + 1)} (hv : rhoMap ha v = w)
    {i : Fin (n + 1)} (hi : i ∈ truePosFinset w) : a ≤ v.1 i := by
  have hwi : w.1 i = true := by simpa [truePosFinset] using hi
  have hrho := congrArg (fun z : FibonacciString (n + 1) ↦ z.1 i) hv
  rw [rhoMap_apply, hwi] at hrho
  exact of_decide_eq_true hrho

private lemma mem_predPos_of_not_true_not_free {n : ℕ} {w : FibonacciString (n + 1)}
    {i : Fin (n + 1)} (hT : i ∉ truePosFinset w) (hF : i ∉ freePosFinset w) :
    i ∈ predPosFinset w := by
  by_contra hP
  exact hF (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_union.mpr ⟨hT, hP⟩⟩)

private lemma isHoradamList_rhoFiber_inv {a b n : ℕ} (ha : 1 ≤ a)
    (w : FibonacciString (n + 1)) (hw : w.1 0 = false)
    (f : Fin (n + 1 - 2 * (truePosFinset w).card) → Fin a)
    (g : Fin (truePosFinset w).card → Fin b) :
    let eT := (truePosFinset w).orderIsoOfFin rfl
    let eF := (freePosFinset w).orderIsoOfFin (card_freePosFinset w hw)
    let coord : Fin (n + 1) → ℕ := fun i ↦
      if hiT : i ∈ truePosFinset w then a + (g (eT.symm ⟨i, hiT⟩)).val
      else if hiF : i ∈ freePosFinset w then (f (eF.symm ⟨i, hiF⟩)).val
      else 0
    IsHoradamList a b (List.ofFn coord) := by
  dsimp only
  set eT := (truePosFinset w).orderIsoOfFin rfl
  set eF := (freePosFinset w).orderIsoOfFin (card_freePosFinset w hw)
  rw [isHoradamList_ofFn_iff ha]
  refine ⟨fun i ↦ ?_, fun i hle ↦ ?_⟩
  · split_ifs with hiT hiF
    · exact Nat.add_lt_add_left (g _).isLt a
    · exact Nat.lt_of_lt_of_le (f _).isLt (Nat.le_add_right a b)
    · omega
  · have hiT : i ∈ truePosFinset w := by
      by_contra hnot
      change a ≤ if hiT : i ∈ truePosFinset w then _ else _ at hle
      rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))] at hle
      split_ifs at hle with hiF
      · exact absurd hle (Nat.not_le_of_lt (f _).isLt)
      · omega
    have hi0 := pos_of_mem_truePosFinset hw hiT
    let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have hj_val : j.val + 1 = i.val := by dsimp [j]; omega
    have hjP : j ∈ predPosFinset w := by
      simp only [predPosFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ?_⟩
      have hidx : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext hj_val
      have hwi : w.1 i = true := by simpa [truePosFinset] using hiT
      rwa [hidx]
    have hjT : j ∉ truePosFinset w :=
      Finset.disjoint_right.mp (disjoint_truePosFinset_predPosFinset w) hjP
    have hjF : j ∉ freePosFinset w := fun hm ↦
      (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ hjP)
    refine ⟨j, hj_val.symm, ?_⟩
    rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hjT h)),
      dite_eq_right_iff.mpr (fun h ↦ False.elim (hjF h))]

private lemma rhoMap_rhoFiber_inv {a b n : ℕ} (ha : 1 ≤ a)
    (w : FibonacciString (n + 1)) (hw : w.1 0 = false)
    (f : Fin (n + 1 - 2 * (truePosFinset w).card) → Fin a)
    (g : Fin (truePosFinset w).card → Fin b) :
    let eT := (truePosFinset w).orderIsoOfFin rfl
    let eF := (freePosFinset w).orderIsoOfFin (card_freePosFinset w hw)
    let coord : Fin (n + 1) → ℕ := fun i ↦
      if hiT : i ∈ truePosFinset w then a + (g (eT.symm ⟨i, hiT⟩)).val
      else if hiF : i ∈ freePosFinset w then (f (eF.symm ⟨i, hiF⟩)).val
      else 0
    rhoMap ha ⟨coord, isHoradamList_rhoFiber_inv ha w hw f g⟩ = w := by
  apply Subtype.ext; ext i
  rw [rhoMap_apply]
  dsimp only
  split_ifs with hiT hiF
  · have hwi : w.1 i = true := by simpa [truePosFinset] using hiT
    rw [hwi]; exact decide_eq_true (Nat.le_add_right a _)
  · have hwi : w.1 i ≠ true := by
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hiF
      simpa [truePosFinset] using hiF.2.1
    rw [Bool.eq_false_iff.mpr hwi]; exact decide_eq_false (Nat.not_le_of_lt (f _).isLt)
  · have hwi : w.1 i ≠ true := by simpa [truePosFinset] using hiT
    rw [Bool.eq_false_iff.mpr hwi]; exact decide_eq_false (by omega)

/-- **Theorem 3 (Grid decomposition of fibers)**: for `1 ≤ a`, `b : ℕ`, and any
`w : FibonacciString (n + 1)` with `w.1 0 = false` having `k` `true` entries, the subgraph of
`horadamCube a b (n + 1)` induced by the fiber `{v | rhoMap ha v = w}` is isomorphic to the
grid `boxPower (n + 1 - 2 * k) (pathGraph a) □ boxPower k (pathGraph b)`. -/
def rhoFiberIsoGrid {a b n : ℕ} (ha : 1 ≤ a) (w : FibonacciString (n + 1))
    (hw : w.1 0 = false) :
    (horadamCube a b (n + 1)).induce { v | rhoMap ha v = w } ≃g
      boxPower (n + 1 - 2 * (Finset.univ.filter fun i ↦ w.1 i = true).card) (pathGraph a) □
        boxPower (Finset.univ.filter fun i ↦ w.1 i = true).card (pathGraph b) :=
  let eT := (truePosFinset w).orderIsoOfFin rfl
  let eF := (freePosFinset w).orderIsoOfFin (card_freePosFinset w hw)
  let toFun : ↥{ v : HoradamVertex a b (n + 1) | rhoMap ha v = w } →
      (Fin (n + 1 - 2 * (truePosFinset w).card) → Fin a) ×
        (Fin (truePosFinset w).card → Fin b) := fun ⟨v, hv⟩ ↦
    (fun r ↦ ⟨v.1 (eF r).1, rhoFiber_mem_freePos_lt ha hv (eF r).2⟩,
      fun s ↦ ⟨v.1 (eT s).1 - a, by
        have := horadamVertex_lt v (eT s).1
        have := rhoFiber_mem_truePos_ge ha hv (eT s).2
        omega⟩)
  let invFun :
      (Fin (n + 1 - 2 * (truePosFinset w).card) → Fin a) ×
          (Fin (truePosFinset w).card → Fin b) →
        ↥{ v : HoradamVertex a b (n + 1) | rhoMap ha v = w } := fun (f, g) ↦
    ⟨⟨fun i ↦
        if hiT : i ∈ truePosFinset w then a + (g (eT.symm ⟨i, hiT⟩)).val
        else if hiF : i ∈ freePosFinset w then (f (eF.symm ⟨i, hiF⟩)).val
        else 0,
      isHoradamList_rhoFiber_inv ha w hw f g⟩,
      rhoMap_rhoFiber_inv ha w hw f g⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun ⟨v, hv⟩ ↦ by
      apply Subtype.ext; apply Subtype.ext; ext i
      change (if hiT : i ∈ truePosFinset w then _ else _) = v.1 i
      split_ifs with hiT hiF
      · have hle := rhoFiber_mem_truePos_ge ha hv hiT
        have hsub : (eT (eT.symm ⟨i, hiT⟩)).1 = i := congrArg Subtype.val (eT.apply_symm_apply _)
        dsimp only; rw [hsub]; omega
      · exact congrArg (fun j ↦ v.1 j.1) (eF.apply_symm_apply ⟨i, hiF⟩)
      · exact (rhoFiber_mem_predPos_eq_zero ha hv (mem_predPos_of_not_true_not_free hiT hiF)).symm
    right_inv := fun (f, g) ↦ by
      ext r
      · have hrF := (eF r).2
        have hrT : (eF r).1 ∉ truePosFinset w := by
          simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hrF; exact hrF.2.1
        change (if hiT : (eF r).1 ∈ truePosFinset w then _ else _) = (f r).val
        rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hrT h))]
        simp [hrF, eF.symm_apply_apply]
      · have hsT := (eT r).2
        change (if hiT : (eT r).1 ∈ truePosFinset w then _ else _) - a = (g r).val
        simp [hsT, eT.symm_apply_apply]
    map_rel_iff' := by
      intro ⟨u, hu⟩ ⟨v, hv⟩
      change (boxPower _ (pathGraph a) □ boxPower _ (pathGraph b)).Adj
          (toFun ⟨u, hu⟩) (toFun ⟨v, hv⟩) ↔ (horadamCube a b (n + 1)).Adj u v
      dsimp only [toFun]
      simp only [horadamCube_adj, boxProd_adj, boxPower_adj, pathGraph_adj]
      constructor
      · rintro (⟨⟨r, hr_adj, hr_eq⟩, hg_eq⟩ | ⟨⟨s, hs_adj, hs_eq⟩, hf_eq⟩)
        · refine ⟨(eF r).1, hr_adj, fun j hj ↦ ?_⟩
          by_cases hjT : j ∈ truePosFinset w
          · have hgs := congrArg Fin.val (congrFun hg_eq (eT.symm ⟨j, hjT⟩))
            have hsub : (eT (eT.symm ⟨j, hjT⟩)).1 = j :=
              congrArg Subtype.val (eT.apply_symm_apply _)
            dsimp only at hgs; rw [hsub] at hgs
            have := rhoFiber_mem_truePos_ge ha hu hjT
            have := rhoFiber_mem_truePos_ge ha hv hjT
            omega
          · by_cases hjF : j ∈ freePosFinset w
            · have hr'_ne : eF.symm ⟨j, hjF⟩ ≠ r := fun h ↦ hj (by
                have h1 := congrArg (fun t ↦ (eF t).1) h
                rwa [congrArg Subtype.val (eF.apply_symm_apply ⟨j, hjF⟩)] at h1)
              have hfr := congrArg Fin.val (hr_eq _ hr'_ne)
              have hsub : (eF (eF.symm ⟨j, hjF⟩)).1 = j :=
                congrArg Subtype.val (eF.apply_symm_apply _)
              dsimp only at hfr; rwa [hsub] at hfr
            · have hjP := mem_predPos_of_not_true_not_free hjT hjF
              rw [rhoFiber_mem_predPos_eq_zero ha hu hjP, rhoFiber_mem_predPos_eq_zero ha hv hjP]
        · have := rhoFiber_mem_truePos_ge ha hu (eT s).2
          have := rhoFiber_mem_truePos_ge ha hv (eT s).2
          refine ⟨(eT s).1, by omega, fun j hj ↦ ?_⟩
          by_cases hjT : j ∈ truePosFinset w
          · have hs'_ne : eT.symm ⟨j, hjT⟩ ≠ s := fun h ↦ hj (by
              have h1 := congrArg (fun t ↦ (eT t).1) h
              rwa [congrArg Subtype.val (eT.apply_symm_apply ⟨j, hjT⟩)] at h1)
            have hgs := congrArg Fin.val (hs_eq _ hs'_ne)
            have hsub : (eT (eT.symm ⟨j, hjT⟩)).1 = j :=
              congrArg Subtype.val (eT.apply_symm_apply _)
            dsimp only at hgs; rw [hsub] at hgs
            have := rhoFiber_mem_truePos_ge ha hu hjT
            have := rhoFiber_mem_truePos_ge ha hv hjT
            omega
          · by_cases hjF : j ∈ freePosFinset w
            · have hfr := congrArg Fin.val (congrFun hf_eq (eF.symm ⟨j, hjF⟩))
              have hsub : (eF (eF.symm ⟨j, hjF⟩)).1 = j :=
                congrArg Subtype.val (eF.apply_symm_apply _)
              dsimp only at hfr; rwa [hsub] at hfr
            · have hjP := mem_predPos_of_not_true_not_free hjT hjF
              rw [rhoFiber_mem_predPos_eq_zero ha hu hjP, rhoFiber_mem_predPos_eq_zero ha hv hjP]
      · rintro ⟨i, hi, hj⟩
        by_cases hiT : i ∈ truePosFinset w
        · have hsub : (eT (eT.symm ⟨i, hiT⟩)).1 = i :=
            congrArg Subtype.val (eT.apply_symm_apply _)
          have := rhoFiber_mem_truePos_ge ha hu hiT
          have := rhoFiber_mem_truePos_ge ha hv hiT
          refine Or.inr ⟨⟨eT.symm ⟨i, hiT⟩, ?_, fun s hs ↦ Fin.ext ?_⟩,
              funext fun r ↦ Fin.ext ?_⟩
          · rw [hsub]; omega
          · exact congrArg (· - a)
              (hj (eT s).1 (fun h ↦ hs (eT.injective (Subtype.ext (h.trans hsub.symm)))))
          · refine hj (eF r).1 (fun h ↦ ?_)
            have hrF := (eF r).2
            simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hrF
            exact hrF.2.1 (h ▸ hiT)
        · by_cases hiF : i ∈ freePosFinset w
          · have hsub : (eF (eF.symm ⟨i, hiF⟩)).1 = i :=
              congrArg Subtype.val (eF.apply_symm_apply _)
            refine Or.inl ⟨⟨eF.symm ⟨i, hiF⟩, ?_, fun r hr ↦ Fin.ext ?_⟩,
                funext fun s ↦ Fin.ext ?_⟩
            · rwa [hsub]
            · exact hj (eF r).1 (fun h ↦ hr (eF.injective (Subtype.ext (h.trans hsub.symm))))
            · exact congrArg (· - a) (hj (eT s).1 (fun h ↦ hiT (h ▸ (eT s).2)))
          · have hiP := mem_predPos_of_not_true_not_free hiT hiF
            rw [rhoFiber_mem_predPos_eq_zero ha hu hiP,
              rhoFiber_mem_predPos_eq_zero ha hv hiP] at hi
            omega }

/-- Exact vertex count of each grid fiber $\rho^{-1}(w)$:
`a ^ (n + 1 - 2 * k w) * b ^ k w`. -/
theorem card_rhoFiber {a b n : ℕ} (ha : 1 ≤ a) (w : FibonacciString (n + 1))
    (hw : w.1 0 = false) :
    Fintype.card { v : HoradamVertex a b (n + 1) // rhoMap ha v = w } =
      a ^ (n + 1 - 2 * (Finset.univ.filter fun i ↦ w.1 i = true).card) *
        b ^ (Finset.univ.filter fun i ↦ w.1 i = true).card := by
  let eSet : { v : HoradamVertex a b (n + 1) // rhoMap ha v = w } ≃
      ↥{ v : HoradamVertex a b (n + 1) | rhoMap ha v = w } :=
    Equiv.subtypeEquivRight fun _ ↦ iff_of_eq Set.mem_ofPred_eq.symm
  rw [Fintype.card_congr (eSet.trans (rhoFiberIsoGrid ha w hw).toEquiv)]
  simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]

/-- Vertex-count decomposition of $\Pi^{a,b}_{n+1}$ into $F_{n+2}$ disjoint grids
$P_a^{n + 1 - 2k} \square P_b^k$. -/
theorem card_horadamVertex_eq_sum_rhoFiber {a b : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    Fintype.card (HoradamVertex a b (n + 1)) =
      ∑ w : { w : FibonacciString (n + 1) // w.1 0 = false },
        a ^ (n + 1 - 2 * (Finset.univ.filter fun i ↦ w.1.1 i = true).card) *
          b ^ (Finset.univ.filter fun i ↦ w.1.1 i = true).card := by
  let e : HoradamVertex a b (n + 1) ≃
      Σ w : { w : FibonacciString (n + 1) // w.1 0 = false },
        { v : HoradamVertex a b (n + 1) // rhoMap ha v = w.1 } :=
    { toFun := fun v ↦ ⟨⟨rhoMap ha v, rhoMap_zero_eq_false ha v⟩, ⟨v, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨w, hw⟩, ⟨v, hv⟩⟩; dsimp only at hv; subst hv; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun w _ ↦ card_rhoFiber ha w.1 w.2

/-! ### 2. Quotient graph isomorphism (Theorem 3 continued) -/

/-- Equivalence relation on `HoradamVertex a b n` identifying vertices with the same image under
`rhoMap ha`. -/
def rhoSetoid {a b n : ℕ} (ha : 1 ≤ a) : Setoid (HoradamVertex a b n) :=
  Setoid.ker (rhoMap ha)

/-- Characterization of `rhoSetoid`: two Horadam vertices are equivalent iff their `rhoMap`
projections agree. -/
@[simp, grind =]
theorem rhoSetoid_rel_iff {a b n : ℕ} (ha : 1 ≤ a) (u v : HoradamVertex a b n) :
    (rhoSetoid ha).r u v ↔ rhoMap ha u = rhoMap ha v := by rfl

private lemma isFibonacciString_tail_general {n : ℕ} (hn : 1 ≤ n) (w : FibonacciString n) :
    IsFibonacciString (fun i : Fin (n - 1) ↦ w.1 ⟨i.val + 1, by omega⟩) := by
  rw [isFibonacciString_iff]
  intro i hi ⟨h1, h2⟩
  have h2' : w.1 ⟨(i.val + 1) + 1, by omega⟩ = true := by
    convert h2 using 2
  exact (isFibonacciString_iff.mp w.2) ⟨i.val + 1, by omega⟩ (by dsimp only; omega) ⟨h1, h2'⟩

private lemma isHoradamList_rhoLiftVertex {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (z : FibonacciString (n - 1)) :
    IsHoradamList a b (List.ofFn fun i : Fin n ↦
      if h0 : i.val = 0 then 0 else if z.1 ⟨i.val - 1, by omega⟩ then a else 0) := by
  rw [isHoradamList_ofFn_iff ha]
  refine ⟨fun i ↦ ?_, fun i hle ↦ ?_⟩
  · split_ifs <;> omega
  · have hi0 : i.val ≠ 0 := fun h0 ↦ by simp only [h0, ↓reduceDIte] at hle; omega
    simp only [hi0, ↓reduceDIte] at hle
    have hzi : z.1 ⟨i.val - 1, by omega⟩ = true := by
      cases h : z.1 ⟨i.val - 1, by omega⟩ <;> simp_all
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have hj_val : j.val + 1 = i.val := by dsimp [j]; omega
    refine ⟨j, hj_val.symm, ?_⟩
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · have hnot := (isFibonacciString_iff.mp z.2) ⟨j.val - 1, by dsimp [j]; omega⟩
        (by dsimp [j]; omega)
      have hsucc : (⟨(⟨j.val - 1, by dsimp [j]; omega⟩ : Fin (n - 1)).val + 1,
          by dsimp [j]; omega⟩ : Fin (n - 1)) = ⟨i.val - 1, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      have hzj : z.1 ⟨j.val - 1, by dsimp [j]; omega⟩ = false := by
        cases h : z.1 ⟨j.val - 1, by dsimp [j]; omega⟩
        · rfl
        · exfalso; apply hnot; exact ⟨h, by rwa [hsucc]⟩
      simp [hj0, hzj]

/-- Canonical lift of a Fibonacci string `z : FibonacciString (n - 1)` to a representative
vertex in `HoradamVertex a b n` (having `0` at index `0`, and `a` vs `0` according to `z`). -/
def rhoLiftVertex {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (z : FibonacciString (n - 1)) : HoradamVertex a b n :=
  ⟨fun i ↦ if h0 : i.val = 0 then 0 else if z.1 ⟨i.val - 1, by omega⟩ then a else 0,
    isHoradamList_rhoLiftVertex ha hb hn z⟩

private lemma rhoMap_rhoLiftVertex {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (z : FibonacciString (n - 1)) (i : Fin n) :
    (rhoMap ha (b := b) (rhoLiftVertex ha hb hn z)).1 i =
      if h0 : i.val = 0 then false else z.1 ⟨i.val - 1, by omega⟩ := by
  rw [rhoMap_apply]
  dsimp only [rhoLiftVertex]
  by_cases h0 : i.val = 0
  · simp [h0]; omega
  · simp only [h0, ↓reduceDIte]
    cases hz : z.1 ⟨i.val - 1, by omega⟩
    · simp; omega
    · simp

private lemma rhoMap_eq_of_tail_eq {a b n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    {u v : HoradamVertex a b n}
    (htail : ∀ i : Fin (n - 1), (rhoMap ha u).1 ⟨i.val + 1, by omega⟩ =
      (rhoMap ha v).1 ⟨i.val + 1, by omega⟩) :
    rhoMap ha u = rhoMap ha v := by
  apply Subtype.ext; ext i
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
    have hu0 := horadamVertex_zero_lt ha hn u
    have hv0 := horadamVertex_zero_lt ha hn v
    rw [hi_eq, rhoMap_apply, rhoMap_apply, decide_eq_false (by omega), decide_eq_false (by omega)]
  · have hidx : (⟨(⟨i.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp only; omega)
    simpa [hidx] using htail ⟨i.val - 1, by omega⟩

private lemma mk_eq_mk_rhoLiftVertex_tail {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (u : HoradamVertex a b n) :
    Quotient.mk (rhoSetoid ha) u = Quotient.mk (rhoSetoid ha) (rhoLiftVertex ha hb hn
      ⟨fun i ↦ (rhoMap ha u).1 ⟨i.val + 1, by omega⟩,
        isFibonacciString_tail_general hn (rhoMap ha u)⟩) := by
  apply Quotient.sound
  change (rhoSetoid ha).r _ _
  rw [rhoSetoid_rel_iff]
  refine rhoMap_eq_of_tail_eq ha hn fun i ↦ ?_
  rw [rhoMap_rhoLiftVertex ha hb hn _ ⟨i.val + 1, by omega⟩]
  have h0 : i.val + 1 ≠ 0 := by omega
  simp only [h0, ↓reduceDIte]
  rfl

private lemma horadamQuotient_adj_of_succ {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    {z₁ z₂ : FibonacciString (n - 1)} {k : Fin (n - 1)}
    (hk1 : z₁.1 k = true) (hk2 : z₂.1 k = false)
    (hother : ∀ m : Fin (n - 1), m ≠ k → z₁.1 m = z₂.1 m) :
    ((horadamCube a b n).quotientGraph (rhoSetoid ha)).Adj
      (Quotient.mk (rhoSetoid ha) (rhoLiftVertex ha hb hn z₁))
      (Quotient.mk (rhoSetoid ha) (rhoLiftVertex ha hb hn z₂)) := by
  let v₁ := rhoLiftVertex ha hb hn z₁
  let l : Fin n := ⟨k.val + 1, by omega⟩
  have hl0 : l.val ≠ 0 := by dsimp [l]; omega
  have hv₁_l : v₁.1 l = a := by
    simp only [v₁, rhoLiftVertex, hl0, ↓reduceDIte]
    have hidx : (⟨l.val - 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext rfl
    rw [hidx, hk1]; simp
  let v₂_fn : Fin n → ℕ := fun i ↦ if i = l then a - 1 else v₁.1 i
  have hv₂_list : IsHoradamList a b (List.ofFn v₂_fn) := by
    rw [isHoradamList_ofFn_iff ha]
    refine ⟨fun i ↦ ?_, fun i hle ↦ ?_⟩
    · dsimp only [v₂_fn]; split_ifs <;> [omega; exact horadamVertex_lt v₁ i]
    · have hil : i ≠ l := fun h ↦ by
        dsimp only [v₂_fn] at hle; simp only [h, ↓reduceIte] at hle; omega
      have hv₁_le : a ≤ v₁.1 i := by
        dsimp only [v₂_fn] at hle; rwa [ite_eq_right_iff.mpr (fun h ↦ False.elim (hil h))] at hle
      obtain ⟨j, hj, hvj⟩ := ((isHoradamList_ofFn_iff ha v₁.1).mp v₁.2).2 i hv₁_le
      have hjl : j ≠ l := fun h ↦ by rw [h, hv₁_l] at hvj; omega
      exact ⟨j, hj, by dsimp only [v₂_fn]; rwa [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjl h))]⟩
  let v₂ : HoradamVertex a b n := ⟨v₂_fn, hv₂_list⟩
  have hv₂_eq : Quotient.mk (rhoSetoid ha) v₂ =
      Quotient.mk (rhoSetoid ha) (rhoLiftVertex ha hb hn z₂) := by
    apply Quotient.sound
    change (rhoSetoid ha).r v₂ (rhoLiftVertex ha hb hn z₂)
    rw [rhoSetoid_rel_iff]
    apply Subtype.ext; ext i
    rw [rhoMap_apply, rhoMap_rhoLiftVertex ha hb hn z₂ i]
    by_cases hil : i = l
    · subst hil
      have hv₂_l : v₂.1 l = a - 1 := by simp [v₂, v₂_fn]
      simp only [hv₂_l, hl0, ↓reduceDIte]
      have hidx : (⟨l.val - 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext rfl
      rw [hidx, hk2]
      exact decide_eq_false (by omega)
    · have hv₂_i : v₂.1 i = v₁.1 i := by simp [v₂, v₂_fn, hil]
      rw [hv₂_i, ← rhoMap_apply ha v₁ i, rhoMap_rhoLiftVertex ha hb hn z₁ i]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceDIte]
        have hk_ne : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ k := fun h ↦ hil (Fin.ext (by
          have hval := congrArg Fin.val h; dsimp only [l] at hval ⊢; omega))
        rw [hother _ hk_ne]
  have hadj12 : (horadamCube a b n).Adj v₁ v₂ := by
    rw [horadamCube_adj]
    refine ⟨l, Or.inr ?_, fun j hj ↦ ?_⟩
    · have hv₂_l : v₂.1 l = a - 1 := by simp [v₂, v₂_fn]
      omega
    · simp [v₂, v₂_fn, hj]
  have hcne : Quotient.mk (rhoSetoid ha) (rhoLiftVertex ha hb hn z₁) ≠
      Quotient.mk (rhoSetoid ha) (rhoLiftVertex ha hb hn z₂) := by
    intro heq
    have hrho := @Quotient.exact _ (rhoSetoid ha) _ _ heq
    change (rhoSetoid ha).r _ _ at hrho
    rw [rhoSetoid_rel_iff] at hrho
    have hpt := congrArg (fun w : FibonacciString n ↦ w.1 l) hrho
    simp only [rhoMap_rhoLiftVertex ha hb hn, hl0, ↓reduceDIte] at hpt
    have hidx : (⟨l.val - 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext rfl
    rw [hidx, hk1, hk2] at hpt
    cases hpt
  exact quotientGraph_adj_iff.mpr ⟨hcne, v₁, v₂, hadj12, rfl, hv₂_eq⟩

/-- **Theorem 3 (Quotient graph isomorphism)**: for `1 ≤ a`, `1 ≤ b`, and `1 ≤ n`, the quotient
graph `(horadamCube a b n).quotientGraph (rhoSetoid ha)` ($\Pi^{a,b}_n / \rho$) is isomorphic to
the Fibonacci cube `fibonacciCube (n - 1)` ($\Gamma_{n-1}$). -/
def horadamQuotientIsoFibonacciCube {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    (horadamCube a b n).quotientGraph (rhoSetoid ha) ≃g fibonacciCube (n - 1) where
  toFun := Quotient.lift
    (fun v ↦ ⟨fun i : Fin (n - 1) ↦ (rhoMap ha v).1 ⟨i.val + 1, by omega⟩,
      isFibonacciString_tail_general hn (rhoMap ha v)⟩)
    (fun v₁ v₂ h ↦ by
      change (rhoSetoid ha).r v₁ v₂ at h
      rw [rhoSetoid_rel_iff] at h
      apply Subtype.ext; ext i
      exact congrArg (fun w : FibonacciString n ↦ w.1 ⟨i.val + 1, by omega⟩) h)
  invFun z := Quotient.mk (rhoSetoid ha) (rhoLiftVertex ha hb hn z)
  left_inv c := by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    dsimp only
    rw [Quotient.lift_mk]
    exact (mk_eq_mk_rhoLiftVertex_tail ha hb hn v).symm
  right_inv z := by
    apply Subtype.ext; ext i
    dsimp only
    rw [Quotient.lift_mk]
    dsimp only
    rw [rhoMap_rhoLiftVertex ha hb hn z ⟨i.val + 1, by omega⟩]
    have h0 : i.val + 1 ≠ 0 := by omega
    simp only [h0, ↓reduceDIte]
    have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext rfl
    rw [hidx]
  map_rel_iff' {c₁ c₂} := by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c₂
    constructor
    · intro hadj
      rw [fibonacciCube_adj] at hadj
      obtain ⟨k, hk, hm⟩ := hadj
      dsimp only at hk hm
      let z₁ : FibonacciString (n - 1) :=
        ⟨fun i ↦ (rhoMap ha u).1 ⟨i.val + 1, by omega⟩,
          isFibonacciString_tail_general hn (rhoMap ha u)⟩
      let z₂ : FibonacciString (n - 1) :=
        ⟨fun i ↦ (rhoMap ha v).1 ⟨i.val + 1, by omega⟩,
          isFibonacciString_tail_general hn (rhoMap ha v)⟩
      rw [mk_eq_mk_rhoLiftVertex_tail ha hb hn u, mk_eq_mk_rhoLiftVertex_tail ha hb hn v]
      cases hz1 : z₁.1 k
      · have hz2 : z₂.1 k = true := by
          cases h2 : z₂.1 k <;> [exact False.elim (hk (hz1.trans h2.symm)); rfl]
        exact (horadamQuotient_adj_of_succ ha hb hn hz2 hz1 (fun m hne ↦ (hm m hne).symm)).symm
      · have hz2 : z₂.1 k = false := by
          cases h2 : z₂.1 k <;> [rfl; exact False.elim (hk (hz1.trans h2.symm))]
        exact horadamQuotient_adj_of_succ ha hb hn hz1 hz2 hm
    · intro hadj
      obtain ⟨hcne, x, y, hxy, hx, hy⟩ := quotientGraph_adj_iff.mp hadj
      have hrx : rhoMap ha x = rhoMap ha u := @Quotient.exact _ (rhoSetoid ha) _ _ hx
      have hry : rhoMap ha y = rhoMap ha v := @Quotient.exact _ (rhoSetoid ha) _ _ hy
      obtain ⟨i, _, hj⟩ := horadamCube_adj.mp hxy
      have hi0 : i.val ≠ 0 := fun h0 ↦ hcne (hx.symm.trans ((Quotient.sound (by
        change (rhoSetoid ha).r x y
        rw [rhoSetoid_rel_iff]
        refine rhoMap_eq_of_tail_eq ha hn fun m ↦ ?_
        have hne : (⟨m.val + 1, by omega⟩ : Fin n) ≠ i := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact absurd (hv.trans h0) (Nat.succ_ne_zero m.val)
        rw [rhoMap_apply, rhoMap_apply, hj _ hne])).trans hy))
      let k : Fin (n - 1) := ⟨i.val - 1, by omega⟩
      have hne_fib : (fun m : Fin (n - 1) ↦ (rhoMap ha u).1 ⟨m.val + 1, by omega⟩) ≠
          (fun m : Fin (n - 1) ↦ (rhoMap ha v).1 ⟨m.val + 1, by omega⟩) := fun heq ↦ hcne
        (Quotient.sound (rhoMap_eq_of_tail_eq ha hn fun m ↦ congrFun heq m))
      have hag : ∀ m : Fin (n - 1), m ≠ k →
          (rhoMap ha u).1 ⟨m.val + 1, by omega⟩ = (rhoMap ha v).1 ⟨m.val + 1, by omega⟩ := by
        intro m hm
        have hm_ne : (⟨m.val + 1, by omega⟩ : Fin n) ≠ i := fun h ↦ hm (Fin.ext (by
          have hval := congrArg Fin.val h; dsimp only [k] at hval ⊢; omega))
        have hxm := congrArg (fun w : FibonacciString n ↦ w.1 ⟨m.val + 1, by omega⟩) hrx
        have hym := congrArg (fun w : FibonacciString n ↦ w.1 ⟨m.val + 1, by omega⟩) hry
        rw [← hxm, ← hym, rhoMap_apply, rhoMap_apply, hj _ hm_ne]
      rw [fibonacciCube_adj]
      refine ⟨k, fun hkk ↦ hne_fib (funext fun m ↦ ?_), hag⟩
      by_cases hmk : m = k
      · exact hmk ▸ hkk
      · exact hag m hmk

@[simp, grind =]
theorem horadamQuotientIsoFibonacciCube_apply {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : 1 ≤ n) (v : HoradamVertex a b n) (i : Fin (n - 1)) :
    (horadamQuotientIsoFibonacciCube ha hb hn (Quotient.mk (rhoSetoid ha) v)).1 i =
      (rhoMap ha v).1 ⟨i.val + 1, by omega⟩ := by rfl

@[simp, grind =]
theorem horadamQuotientIsoFibonacciCube_symm_apply {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : 1 ≤ n) (z : FibonacciString (n - 1)) :
    (horadamQuotientIsoFibonacciCube ha hb hn).symm z =
      Quotient.mk (rhoSetoid ha) (rhoLiftVertex ha hb hn z) := by rfl

/-- `Nat.card` version of the quotient vertex count `|V(Π^{a,b}_n / ρ)| = F_{n+1}` for
`1 ≤ a, 1 ≤ b, 1 ≤ n`. -/
theorem natCard_quotient_rhoSetoid {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    Nat.card (Quotient (rhoSetoid (b := b) (n := n) ha)) = Nat.fib (n + 1) := by
  rw [Nat.card_congr (horadamQuotientIsoFibonacciCube ha hb hn).toEquiv, Nat.card_eq_fintype_card,
    card_fibonacciString]
  have hn1 : n - 1 + 2 = n + 1 := by omega
  rw [hn1]

/-- `Fintype.card` version of the quotient vertex count `|V(Π^{a,b}_n / ρ)| = F_{n+1}` for
`1 ≤ a, 1 ≤ b, 1 ≤ n`. -/
theorem card_quotient_rhoSetoid {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    [Fintype (Quotient (rhoSetoid (b := b) (n := n) ha))] :
    Fintype.card (Quotient (rhoSetoid (b := b) (n := n) ha)) = Nat.fib (n + 1) := by
  rw [Fintype.card_congr (horadamQuotientIsoFibonacciCube ha hb hn).toEquiv, card_fibonacciString]
  have hn1 : n - 1 + 2 = n + 1 := by omega
  rw [hn1]

/-! ### 3. Concrete witnesses from Section 3 (Figure `fig:dec of Pi_3^(3,2) and Jacobsthal`) -/

/-- The quotient graph $\Pi^{3,2}_3 / \rho$ is isomorphic to $\Gamma_2 \simeq_g P_3$. -/
def horadamQuotient323IsoPathGraph3 :
    (horadamCube 3 2 3).quotientGraph (rhoSetoid (by decide : 1 ≤ 3)) ≃g pathGraph 3 :=
  (horadamQuotientIsoFibonacciCube (by decide) (by decide) (by decide)).trans
    fibonacciCubeTwoIsoPathGraphThree

/-- The quotient graph $\Pi^{3,2}_3 / \rho$ has $3 = F_4$ vertices (`Nat.fib 4`). -/
theorem natCard_quotient_rhoSetoid_323 :
    Nat.card (Quotient (rhoSetoid (a := 3) (b := 2) (n := 3) (by decide))) = 3 := by
  rw [natCard_quotient_rhoSetoid (by decide) (by decide) (by decide)]
  decide

/-- The quotient graph $\Pi^{1,2}_5 / \rho$ is isomorphic to $\Gamma_4$. -/
def horadamQuotient125IsoFibonacciCube4 :
    (horadamCube 1 2 5).quotientGraph (rhoSetoid (by decide : 1 ≤ 1)) ≃g fibonacciCube 4 :=
  horadamQuotientIsoFibonacciCube (by decide) (by decide) (by decide)

/-- The quotient graph $\Pi^{1,2}_5 / \rho$ has $8 = F_6$ vertices (`Nat.fib 6`). -/
theorem natCard_quotient_rhoSetoid_125 :
    Nat.card (Quotient (rhoSetoid (a := 1) (b := 2) (n := 5) (by decide))) = 8 := by
  rw [natCard_quotient_rhoSetoid (by decide) (by decide) (by decide)]
  decide

/-- Concrete fiber cardinalities in $\Pi^{3,2}_3$: the `000`-fiber has $3^3 = 27$ vertices
($P_3^{\square 3}$), and the `001`-fiber has $3^1 \cdot 2^1 = 6$ vertices ($P_3 \square P_2$). -/
example :
    let w000 : FibonacciString 3 := ⟨![false, false, false], by decide⟩
    let w001 : FibonacciString 3 := ⟨![false, false, true], by decide⟩
    Fintype.card { v : HoradamVertex 3 2 3 // rhoMap (by decide) v = w000 } = 27 ∧
      Fintype.card { v : HoradamVertex 3 2 3 // rhoMap (by decide) v = w001 } = 6 := by
  constructor <;> [rw [card_rhoFiber (by decide) _ rfl];
    rw [card_rhoFiber (by decide) _ rfl]] <;> decide

/-- Concrete fiber cardinalities in the Jacobsthal cube $\Pi^{1,2}_5$: fibers with $0, 1, 2$ ones
have cardinalities $1^5 = 1$, $1^3 \cdot 2 = 2$, and $1 \cdot 2^2 = 4$, respectively. -/
example :
    let w0 : FibonacciString 5 := ⟨![false, false, false, false, false], by decide⟩
    let w1 : FibonacciString 5 := ⟨![false, false, false, false, true], by decide⟩
    let w2 : FibonacciString 5 := ⟨![false, true, false, true, false], by decide⟩
    Fintype.card { v : HoradamVertex 1 2 5 // rhoMap (by decide) v = w0 } = 1 ∧
      Fintype.card { v : HoradamVertex 1 2 5 // rhoMap (by decide) v = w1 } = 2 ∧
      Fintype.card { v : HoradamVertex 1 2 5 // rhoMap (by decide) v = w2 } = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [card_rhoFiber (by decide) _ rfl];
    rw [card_rhoFiber (by decide) _ rfl];
    rw [card_rhoFiber (by decide) _ rfl]] <;> decide

end Papers.arxiv_2410_03193
