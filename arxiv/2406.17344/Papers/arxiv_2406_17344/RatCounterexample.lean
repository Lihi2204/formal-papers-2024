module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Rat
public import Papers.arxiv_2406_17344.Capacity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incomplete-Field Counterexample to Base-Vertex Capacity Invariance over `ℚ`

This module constructs an explicit connected locally finite weighted graph `b : ℤ → ℤ → ℚ` on the
doubly infinite path `ℤ` together with an exhaustion `Kseq` of `ℤ` such that:
- `HasEffectiveCapacity b Kseq 0` holds (`effectiveCap b Kseq 0 = 2` in `OrderTopology ℚ`), while
- `¬ HasEffectiveCapacity b Kseq 1` (`capFin b (Kseq n) 1` converges in `ℝ` to the irrational limit
  `(-4 + 8 √2) / 7` and therefore has no limit in `ℚ`).

This witnesses the necessity of uniform completeness (`[CompleteSpace K]`) for full base-vertex
invariance of `HasEffectiveCapacity`.

## Main declarations

- `intPathGraph`, `isOrderedFieldGraph_intPathGraph`, `capFin_intPathGraph_Icc`
- `exists_rat_graph_hasEffectiveCapacity_not_forall`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 2.1, lines 319–321):
  sharpness companion to `\label{Thm::ind}` (Theorem 2.9 Part 1).

## Formalization Notes

- **Sharpness counterexample for Theorem 2.9 Part 1 (`\label{Thm::ind}`, lines 319–321)**: Over the
  incomplete ordered field `K = ℚ`, `exists_rat_graph_hasEffectiveCapacity_not_forall` exhibits a
  weighted path graph on `ℤ` with positive rational edge conductances whose finite-set capacities at
  `0` converge to `2 ∈ ℚ` while those at `1` have no limit in `ℚ`, confirming that uniform
  completeness of `K` in `hasEffectiveCapacity_of_hasEffectiveCapacity` cannot be omitted.
-/

public section

namespace Papers.arxiv_2406_17344

section RatCounterexample

private lemma sum_Ico_add_one_right {M : Type*} [AddCommMonoid M] {a b : ℤ} (hab : a ≤ b)
    (f : ℤ → M) :
    ∑ k ∈ Finset.Ico a (b + 1), f k = (∑ k ∈ Finset.Ico a b, f k) + f b := by
  have heq : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp), add_comm]

private lemma sum_Ico_add_one_left {M : Type*} [AddCommMonoid M] {a b : ℤ} (hab : a < b)
    (f : ℤ → M) :
    ∑ k ∈ Finset.Ico a b, f k = f a + ∑ k ∈ Finset.Ico (a + 1) b, f k := by
  have heq : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp)]

private noncomputable def approxBelowAux (r : ℝ) (hr : 0 < r) :
    ℕ → {q : ℚ // 0 < q ∧ (q : ℝ) < r}
  | 0 =>
    let q₀ := Classical.choose (exists_rat_btwn (half_lt_self hr))
    have hq₀ := Classical.choose_spec (exists_rat_btwn (half_lt_self hr))
    ⟨q₀, Rat.cast_pos.mp ((half_pos hr).trans hq₀.1), hq₀.2⟩
  | n + 1 =>
    let prev := approxBelowAux r hr n
    have hlow : max (prev.1 : ℝ) (r - r / (2 : ℝ) ^ (n + 2)) < r :=
      max_lt prev.2.2 (sub_lt_self r (div_pos hr (pow_pos two_pos (n + 2))))
    let q := Classical.choose (exists_rat_btwn hlow)
    have hq := Classical.choose_spec (exists_rat_btwn hlow)
    ⟨q, Rat.cast_pos.mp ((Rat.cast_pos.mpr prev.2.1).trans ((le_max_left _ _).trans_lt hq.1)),
      hq.2⟩

private noncomputable def approxBelow (r : ℝ) (hr : 0 < r) (n : ℕ) : ℚ :=
  (approxBelowAux r hr n).1

private lemma approxBelow_pos (r : ℝ) (hr : 0 < r) (n : ℕ) : 0 < approxBelow r hr n :=
  (approxBelowAux r hr n).2.1

private lemma approxBelow_strictMono (r : ℝ) (hr : 0 < r) (n : ℕ) :
    approxBelow r hr n < approxBelow r hr (n + 1) := by
  have hlow : max ((approxBelowAux r hr n).1 : ℝ) (r - r / (2 : ℝ) ^ (n + 2)) < r :=
    max_lt (approxBelowAux r hr n).2.2 (sub_lt_self r (div_pos hr (pow_pos two_pos (n + 2))))
  have h := (Classical.choose_spec (exists_rat_btwn hlow)).1
  exact Rat.cast_lt.mp ((le_max_left _ _).trans_lt h)

private lemma tendsto_approxBelow (r : ℝ) (hr : 0 < r) :
    Filter.Tendsto (fun n ↦ (approxBelow r hr n : ℝ)) Filter.atTop (nhds r) := by
  have hlo : ∀ n : ℕ, r - r / (2 : ℝ) ^ (n + 1) < (approxBelow r hr n : ℝ) := by
    rintro (_ | k)
    · have h0 := (Classical.choose_spec (exists_rat_btwn (half_lt_self hr))).1
      change r / 2 < (approxBelow r hr 0 : ℝ) at h0; linarith
    · have hlow : max ((approxBelowAux r hr k).1 : ℝ) (r - r / (2 : ℝ) ^ (k + 2)) < r :=
        max_lt (approxBelowAux r hr k).2.2 (sub_lt_self r (div_pos hr (pow_pos two_pos (k + 2))))
      exact (le_max_right _ _).trans_lt (Classical.choose_spec (exists_rat_btwn hlow)).1
  rw [tendsto_order]
  refine ⟨fun l hl ↦ ?_, fun u hu ↦ Filter.eventually_atTop.mpr
    ⟨0, fun n _ ↦ (approxBelowAux r hr n).2.2.trans hu⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (r / (r - l))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have h2pow : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast (Nat.lt_succ_self n).trans_le (Nat.le_of_lt Nat.lt_two_pow_self)
  have hdiv_lt : r / (2 : ℝ) ^ (n + 1) < r - l := by
    have hgt : r / (r - l) < (2 : ℝ) ^ (n + 1) := (hN.trans_le (by exact_mod_cast hn)).trans h2pow
    exact (div_lt_iff₀ (by positivity)).mpr
      ((div_lt_iff₀ (sub_pos.mpr hl)).mp hgt |>.trans_eq (mul_comm _ _))
  linarith [hlo n]

/-- Doubly infinite path graph on `ℤ` with edge resistance `r k` on `{k, k + 1}`. -/
def intPathGraph {K : Type*} [Field K] (r : ℤ → K) (i j : ℤ) : K :=
  if j = i + 1 then (r i)⁻¹ else if i = j + 1 then (r j)⁻¹ else 0

private lemma isWeightedGraph_intPathGraph {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r : ℤ → K} (hr : ∀ k, 0 < r k) :
    IsWeightedGraph (intPathGraph r) :=
  isWeightedGraph_iff.mpr
    ⟨fun i j ↦ by dsimp [intPathGraph]; split_ifs <;> positivity [hr i, hr j],
     fun i j ↦ by dsimp [intPathGraph]; split_ifs with h1 h2 h3 <;> first | rfl | omega,
     fun i ↦ by dsimp [intPathGraph]; split_ifs <;> first | rfl | omega⟩

private lemma isConnectedSubset_intPathGraph_Icc {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r : ℤ → K} (hr : ∀ k, 0 < r k) (A B : ℤ) :
    IsConnectedSubset (intPathGraph r) (Set.Icc A B) := by
  have hb := isWeightedGraph_intPathGraph hr
  refine isConnectedSubset_iff.mpr fun x hx y hy ↦ ?_
  have hfwd : ∀ u v : ℤ, u ∈ Set.Icc A B → v ∈ Set.Icc A B → u ≤ v →
      ∃ (n : ℕ) (γ : Fin (n + 1) → ℤ),
        γ 0 = u ∧ γ (Fin.last n) = v ∧ IsGraphPath (intPathGraph r) (Set.Icc A B) γ := by
    intro u v hu hv huv
    let n := (v - u).toNat
    refine ⟨n, fun k ↦ u + k.1, by simp, by simp [Fin.last, n]; omega,
      isGraphPath_iff.mpr ⟨fun k ↦ ⟨by linarith [hu.1], ?_⟩, fun k ↦ ?_⟩⟩
    · have hk : (k.1 : ℤ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.2
      have hn_eq : (n : ℤ) = v - u := Int.toNat_of_nonneg (by omega)
      linarith [hv.2]
    · rw [graphAdj_iff]; dsimp [intPathGraph]
      split_ifs <;> first | exact inv_pos.mpr (hr _) | omega
  rcases le_total x y with hxy | hyx
  · exact hfwd x y hx hy hxy
  · obtain ⟨n, γ, h0, hlast, hpath⟩ := hfwd y x hy hx hyx
    exact ⟨n, fun k ↦ γ k.rev, by simpa using hlast, by simpa using h0, hpath.reverse hb⟩

/-- For positive resistances `0 < r k`, `intPathGraph r` is a connected locally finite weighted
graph on `ℤ`. -/
theorem isOrderedFieldGraph_intPathGraph {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r : ℤ → K} (hr : ∀ k, 0 < r k) :
    IsOrderedFieldGraph (intPathGraph r) := by
  have hadj_iff : ∀ i j : ℤ, GraphAdj (intPathGraph r) i j ↔ j = i + 1 ∨ i = j + 1 := fun i j ↦ by
    rw [graphAdj_iff]; dsimp [intPathGraph]; split_ifs with h1 h2
    · exact ⟨fun _ ↦ .inl h1, fun _ ↦ inv_pos.mpr (hr i)⟩
    · exact ⟨fun _ ↦ .inr h2, fun _ ↦ inv_pos.mpr (hr j)⟩
    · exact ⟨fun h ↦ False.elim (lt_irrefl 0 h), fun h ↦ False.elim (h.elim h1 h2)⟩
  refine isOrderedFieldGraph_iff.mpr ⟨isWeightedGraph_intPathGraph hr,
    isConnectedGraph_iff.mpr fun x y ↦ ?_,
    isLocallyFiniteGraph_iff.mpr fun i ↦ ({i - 1, i + 1} : Finset ℤ).finite_toSet.subset
      fun j hj ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rcases (hadj_iff i j).mp hj with h1 | h2 <;> omega⟩
  obtain ⟨n, γ, h0, hlast, hpath⟩ :=
    (isConnectedSubset_intPathGraph_Icc hr (min x y) (max x y)).exists_path
      ⟨min_le_left x y, le_max_left x y⟩ ⟨min_le_right x y, le_max_right x y⟩
  exact ⟨n, γ, h0, hlast, hpath.mono (Set.subset_univ _)⟩

/-- Exact parallel-series capacity formula on a finite interval `Set.Icc A B` of `intPathGraph r`.
-/
theorem capFin_intPathGraph_Icc {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r : ℤ → K} (hr : ∀ k, 0 < r k) {A a B : ℤ}
    (hAa : A ≤ a) (haB : a ≤ B) :
    capFin (intPathGraph r) (Set.Icc A B) a =
      (∑ k ∈ Finset.Ico (A - 1) a, r k)⁻¹ + (∑ k ∈ Finset.Ico a (B + 1), r k)⁻¹ := by
  have hg := isOrderedFieldGraph_intPathGraph hr
  have hK : (Set.Icc A B).Finite := Set.finite_Icc A B
  have hconn := isConnectedSubset_intPathGraph_Icc hr A B
  let Lres : K := ∑ k ∈ Finset.Ico (A - 1) a, r k
  let Rres : K := ∑ k ∈ Finset.Ico a (B + 1), r k
  have hL_pos : 0 < Lres := Finset.sum_pos (fun k _ ↦ hr k)
    ⟨A - 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hR_pos : 0 < Rres := Finset.sum_pos (fun k _ ↦ hr k)
    ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let v : ℤ → K := fun x ↦
    if x ≤ A - 1 then 0
    else if x ≤ a then (∑ k ∈ Finset.Ico (A - 1) x, r k) / Lres
    else if x ≤ B + 1 then (∑ k ∈ Finset.Ico x (B + 1), r k) / Rres
    else 0
  have hv_left : ∀ x, A - 1 ≤ x → x ≤ a → v x = (∑ k ∈ Finset.Ico (A - 1) x, r k) / Lres := by
    intro x h1 h2; dsimp [v]; split_ifs
    · have hxA : x = A - 1 := by omega
      subst hxA; simp
    · rfl
  have hv_right : ∀ x, a ≤ x → x ≤ B + 1 → v x = (∑ k ∈ Finset.Ico x (B + 1), r k) / Rres := by
    intro x h1 h2; dsimp [v]; split_ifs
    · omega
    · have hxa : x = a := by omega
      subst hxa; dsimp [Lres, Rres]; rw [div_self hL_pos.ne', div_self hR_pos.ne']
    · rfl
  have hflux : ∀ x : ℤ, vertexWeight (intPathGraph r) x * graphLaplacian (intPathGraph r) v x =
      (r (x - 1))⁻¹ * (v x - v (x - 1)) + (r x)⁻¹ * (v x - v (x + 1)) := fun x ↦ by
    rw [vertexWeight_mul_graphLaplacian hg.isWeighted hg.isLocallyFinite]
    have hsupp : Function.support (fun y ↦ intPathGraph r x y * (v x - v y)) ⊆
        ({x - 1, x + 1} : Finset ℤ) := fun y hy ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      have hby : intPathGraph r x y ≠ 0 := fun h0 ↦ hy (by simp [h0])
      dsimp [intPathGraph] at hby; split_ifs at hby with h1 h2
      · right; omega
      · left; omega
      · exact False.elim (hby rfl)
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair (by omega)]
    have hxm1 : intPathGraph r x (x - 1) = (r (x - 1))⁻¹ := by
      dsimp [intPathGraph]; split_ifs <;> first | rfl | omega
    have hxp1 : intPathGraph r x (x + 1) = (r x)⁻¹ := by
      dsimp [intPathGraph]; split_ifs <;> first | rfl | omega
    rw [hxm1, hxp1]
  have hv_sol : IsDirichletSolution (intPathGraph r) (Set.Icc A B) a v := by
    refine isDirichletSolution_iff.mpr ⟨fun x hxK hxa ↦ ?_, ?_, fun x hx ↦ ?_⟩
    · rw [Set.mem_Icc] at hxK
      have hvw_pos : 0 < vertexWeight (intPathGraph r) x :=
        (show 0 < intPathGraph r x (x + 1) by
          dsimp [intPathGraph]; split_ifs <;> first | exact inv_pos.mpr (hr x) | omega).trans_le
          (le_vertexWeight hg.isWeighted hg.isLocallyFinite x (x + 1))
      suffices vertexWeight (intPathGraph r) x * graphLaplacian (intPathGraph r) v x = 0 from
        (mul_eq_zero.mp this).resolve_left hvw_pos.ne'
      rw [hflux x]
      rcases lt_or_gt_of_ne hxa with hxa_lt | hxa_gt
      · have hs1 : ∑ k ∈ Finset.Ico (A - 1) x, r k =
            (∑ k ∈ Finset.Ico (A - 1) (x - 1), r k) + r (x - 1) := by
          simpa using sum_Ico_add_one_right (a := A - 1) (b := x - 1) (by omega) r
        have hs2 : ∑ k ∈ Finset.Ico (A - 1) (x + 1), r k =
            (∑ k ∈ Finset.Ico (A - 1) x, r k) + r x :=
          sum_Ico_add_one_right (by omega) r
        rw [hv_left (x - 1) (by omega) (by omega), hv_left x (by omega) (by omega),
          hv_left (x + 1) (by omega) (by omega), hs2, hs1]
        field_simp [(hr (x - 1)).ne', (hr x).ne', hL_pos.ne']; ring
      · have hs1 : ∑ k ∈ Finset.Ico (x - 1) (B + 1), r k =
            r (x - 1) + ∑ k ∈ Finset.Ico x (B + 1), r k := by
          simpa using sum_Ico_add_one_left (a := x - 1) (b := B + 1) (by omega) r
        have hs2 : ∑ k ∈ Finset.Ico x (B + 1), r k =
            r x + ∑ k ∈ Finset.Ico (x + 1) (B + 1), r k :=
          sum_Ico_add_one_left (by omega) r
        rw [hv_right (x - 1) (by omega) (by omega), hv_right x (by omega) (by omega),
          hv_right (x + 1) (by omega) (by omega), hs1, hs2]
        field_simp [(hr (x - 1)).ne', (hr x).ne', hR_pos.ne']; ring
    · rw [hv_left a (by omega) le_rfl, div_self hL_pos.ne']
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · have hle : x ≤ A - 1 := by omega
        simp [v, hle]
      · rcases eq_or_lt_of_le (show B + 1 ≤ x by omega) with rfl | hgt2
        · rw [hv_right (B + 1) (by omega) le_rfl]; simp
        · have h1 : ¬ (x ≤ A - 1) := by omega
          have h2 : ¬ (x ≤ a) := by omega
          have h3 : ¬ (x ≤ B + 1) := by omega
          simp [v, h1, h2, h3]
  have hv_eq := eq_dirichletSol_of_isDirichletSolution hg.isWeighted hg.isLocallyFinite
    hK hconn ⟨hAa, haB⟩ hv_sol
  rw [capFin_def, ← hv_eq, mul_comm, hflux a,
    hv_left a (by omega) le_rfl, hv_left (a - 1) (by omega) (by omega),
    hv_right (a + 1) (by omega) (by omega)]
  have hsL : Lres = (∑ k ∈ Finset.Ico (A - 1) (a - 1), r k) + r (a - 1) := by
    dsimp [Lres]; simpa using sum_Ico_add_one_right (a := A - 1) (b := a - 1) (by omega) r
  have hsR : Rres = r a + ∑ k ∈ Finset.Ico (a + 1) (B + 1), r k :=
    sum_Ico_add_one_left (by omega) r
  change (r (a - 1))⁻¹ * (Lres / Lres - (∑ k ∈ Finset.Ico (A - 1) (a - 1), r k) / Lres) +
      (r a)⁻¹ * (Lres / Lres - (∑ k ∈ Finset.Ico (a + 1) (B + 1), r k) / Rres) =
    Lres⁻¹ + Rres⁻¹
  rw [div_self hL_pos.ne']
  have hsubL : 1 - (∑ k ∈ Finset.Ico (A - 1) (a - 1), r k) / Lres = r (a - 1) / Lres := by
    field_simp [hL_pos.ne']; linarith [hsL]
  have hsubR : 1 - (∑ k ∈ Finset.Ico (a + 1) (B + 1), r k) / Rres = r a / Rres := by
    field_simp [hR_pos.ne']; linarith [hsR]
  rw [hsubL, hsubR]; field_simp [(hr (a - 1)).ne', (hr a).ne', hL_pos.ne', hR_pos.ne']

private def telescopeSteps (α : ℕ → ℚ) : ℕ → ℚ
  | 0 => α 0
  | k + 1 => α (k + 1) - α k

private lemma telescopeSteps_pos {α : ℕ → ℚ} (h0 : 0 < α 0) (hmono : ∀ k, α k < α (k + 1)) :
    ∀ j, 0 < telescopeSteps α j
  | 0 => h0
  | k + 1 => sub_pos.mpr (hmono k)

private lemma sum_telescopeSteps (α : ℕ → ℚ) :
    ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), telescopeSteps α j = α m
  | 0 => by simp [telescopeSteps]
  | k + 1 => by rw [Finset.sum_range_succ, sum_telescopeSteps α k]; dsimp [telescopeSteps]; ring

private lemma tendsto_rat_iff_tendsto_real {u : ℕ → ℚ} {c : ℚ} :
    Filter.Tendsto u Filter.atTop (nhds c) ↔
      Filter.Tendsto (fun n ↦ (u n : ℝ)) Filter.atTop (nhds (c : ℝ)) := by
  simp only [tendsto_order]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩⟩
  · obtain ⟨q, hql, hqc⟩ := exists_rat_btwn hl
    exact (hlo q (Rat.cast_lt.mp hqc)).mono fun _ hn ↦ hql.trans (Rat.cast_lt.mpr hn)
  · obtain ⟨q, hcq, hqr⟩ := exists_rat_btwn hr
    exact (hhi q (Rat.cast_lt.mp hcq)).mono fun _ hn ↦ (Rat.cast_lt.mpr hn).trans hqr
  · exact (hlo l (by exact_mod_cast hl)).mono fun _ hn ↦ Rat.cast_lt.mp hn
  · exact (hhi r (by exact_mod_cast hr)).mono fun _ hn ↦ Rat.cast_lt.mp hn

/-- Incomplete-field counterexample on `ℚ`: there exist a connected locally finite weighted graph
`b : ℤ → ℤ → ℚ` and an exhaustion `Kseq` of `ℤ` such that `HasEffectiveCapacity b Kseq 0` holds
(`effectiveCap b Kseq 0 = 2`), while `¬ HasEffectiveCapacity b Kseq 1`. -/
theorem exists_rat_graph_hasEffectiveCapacity_not_forall :
    ∃ (b : ℤ → ℤ → ℚ) (Kseq : ℕ → Set ℤ),
      IsOrderedFieldGraph b ∧
      IsExhaustion b Kseq ∧
      HasEffectiveCapacity b Kseq 0 ∧
      ¬ HasEffectiveCapacity b Kseq 1 := by
  have hrL_pos : 0 < 2 - Real.sqrt 2 := sub_pos.mpr (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
  have hrR_pos : 0 < 1 + Real.sqrt 2 := by positivity
  let α : ℕ → ℚ := approxBelow (2 - Real.sqrt 2) hrL_pos
  let β : ℕ → ℚ := approxBelow (1 + Real.sqrt 2) hrR_pos
  let r : ℤ → ℚ := fun k ↦
    if k < 0 then telescopeSteps α (-k - 1).toNat
    else if k = 0 then 1
    else telescopeSteps β (k - 1).toNat
  have hr_pos : ∀ k : ℤ, 0 < r k := fun k ↦ by
    dsimp [r]; split_ifs
    · exact telescopeSteps_pos (approxBelow_pos _ hrL_pos 0) (approxBelow_strictMono _ hrL_pos) _
    · exact one_pos
    · exact telescopeSteps_pos (approxBelow_pos _ hrR_pos 0) (approxBelow_strictMono _ hrR_pos) _
  let b : ℤ → ℤ → ℚ := intPathGraph r
  let Kseq : ℕ → Set ℤ := fun n ↦ Set.Icc (-(n + 1 : ℤ)) (n + 2)
  have hg : IsOrderedFieldGraph b := isOrderedFieldGraph_intPathGraph hr_pos
  have hEx : IsExhaustion b Kseq := isExhaustion_iff.mpr
    ⟨fun m n hmn z hz ↦ by simp only [Kseq, Set.mem_Icc] at hz ⊢; constructor <;> omega,
     fun _ ↦ Set.finite_Icc _ _,
     fun _ ↦ isConnectedSubset_intPathGraph_Icc hr_pos _ _,
     Set.eq_univ_of_forall fun z ↦
       Set.mem_iUnion.mpr ⟨z.natAbs, by simp only [Kseq, Set.mem_Icc]; constructor <;> omega⟩⟩
  have hIcoL : ∀ n : ℕ, ∑ k ∈ Finset.Ico (-(n + 2 : ℤ)) 0, r k = α (n + 1) := fun n ↦ by
    rw [← sum_telescopeSteps α (n + 1)]
    refine Finset.sum_nbij' (fun k : ℤ ↦ (-k - 1).toNat) (fun j : ℕ ↦ -(j : ℤ) - 1)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; omega) (fun _ _ ↦ by omega)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; simp [r, hk.2])
  have hIcoR : ∀ n : ℕ, ∑ k ∈ Finset.Ico (1 : ℤ) (n + 3), r k = β (n + 1) := fun n ↦ by
    rw [← sum_telescopeSteps β (n + 1)]
    refine Finset.sum_nbij' (fun k : ℤ ↦ (k - 1).toNat) (fun j : ℕ ↦ (j : ℤ) + 1)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; omega) (fun _ _ ↦ by omega)
      (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        have h1 : ¬ (k < 0) := by omega
        have h2 : k ≠ 0 := by omega
        simp [r, h1, h2])
  have hcap0 : ∀ n : ℕ, capFin b (Kseq n) 0 = (α (n + 1))⁻¹ + (1 + β (n + 1))⁻¹ := fun n ↦ by
    have hc := capFin_intPathGraph_Icc hr_pos (A := -(n + 1 : ℤ)) (a := 0) (B := n + 2)
      (by omega) (by omega)
    have h0R : ∑ k ∈ Finset.Ico (0 : ℤ) (n + 3), r k = 1 + β (n + 1) := by
      rw [sum_Ico_add_one_left (by omega), zero_add, hIcoR n]; simp [r]
    rwa [show -(n + 1 : ℤ) - 1 = -(n + 2 : ℤ) by ring,
      show (n + 2 : ℤ) + 1 = n + 3 by ring, hIcoL n, h0R] at hc
  have hcap1 : ∀ n : ℕ, capFin b (Kseq n) 1 = (α (n + 1) + 1)⁻¹ + (β (n + 1))⁻¹ := fun n ↦ by
    have hc := capFin_intPathGraph_Icc hr_pos (A := -(n + 1 : ℤ)) (a := 1) (B := n + 2)
      (by omega) (by omega)
    have hL1 : ∑ k ∈ Finset.Ico (-(n + 2 : ℤ)) 1, r k = α (n + 1) + 1 := by
      have hs := sum_Ico_add_one_right (a := -(n + 2 : ℤ)) (b := 0) (by omega) r
      simp only [zero_add] at hs
      rw [hs, hIcoL n]; simp [r]
    rwa [show -(n + 1 : ℤ) - 1 = -(n + 2 : ℤ) by ring,
      show (n + 2 : ℤ) + 1 = n + 3 by ring, hL1, hIcoR n] at hc
  have htendα : Filter.Tendsto (fun n ↦ (α (n + 1) : ℝ)) Filter.atTop (nhds (2 - Real.sqrt 2)) :=
    (tendsto_approxBelow _ hrL_pos).comp (Filter.tendsto_add_atTop_nat 1)
  have htendβ : Filter.Tendsto (fun n ↦ (β (n + 1) : ℝ)) Filter.atTop (nhds (1 + Real.sqrt 2)) :=
    (tendsto_approxBelow _ hrR_pos).comp (Filter.tendsto_add_atTop_nat 1)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htend0_real : Filter.Tendsto (fun n ↦ ((capFin b (Kseq n) 0 : ℚ) : ℝ)) Filter.atTop
      (nhds ((2 : ℚ) : ℝ)) := by
    have hlim_eq : (2 - Real.sqrt 2)⁻¹ + (1 + (1 + Real.sqrt 2))⁻¹ = ((2 : ℚ) : ℝ) := by
      push_cast; field_simp [hrL_pos.ne', (by linarith : (1 : ℝ) + (1 + Real.sqrt 2) ≠ 0)]
      ring_nf; rw [hsq2]; ring
    rw [← hlim_eq, show (fun n ↦ ((capFin b (Kseq n) 0 : ℚ) : ℝ)) =
        fun n ↦ (α (n + 1) : ℝ)⁻¹ + (1 + (β (n + 1) : ℝ))⁻¹ by
          ext n; rw [hcap0 n]; push_cast; rfl]
    exact (htendα.inv₀ hrL_pos.ne').add ((tendsto_const_nhds.add htendβ).inv₀ (by linarith))
  have htend1_real : Filter.Tendsto (fun n ↦ ((capFin b (Kseq n) 1 : ℚ) : ℝ)) Filter.atTop
      (nhds ((-4 + 8 * Real.sqrt 2) / 7)) := by
    have hlim_eq : ((2 - Real.sqrt 2) + 1)⁻¹ + (1 + Real.sqrt 2)⁻¹ =
        (-4 + 8 * Real.sqrt 2) / 7 := by
      field_simp [(by linarith : (2 - Real.sqrt 2) + 1 ≠ 0), hrR_pos.ne']
      ring_nf; rw [show (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 by ring, hsq2]; ring
    rw [← hlim_eq, show (fun n ↦ ((capFin b (Kseq n) 1 : ℚ) : ℝ)) =
        fun n ↦ ((α (n + 1) : ℝ) + 1)⁻¹ + (β (n + 1) : ℝ)⁻¹ by
          ext n; rw [hcap1 n]; push_cast; rfl]
    exact ((htendα.add tendsto_const_nhds).inv₀ (by linarith)).add (htendβ.inv₀ hrR_pos.ne')
  refine ⟨b, Kseq, hg, hEx,
    hasEffectiveCapacity_iff.mpr ⟨2, tendsto_rat_iff_tendsto_real.mpr htend0_real⟩, fun hCap1 ↦ ?_⟩
  rcases hasEffectiveCapacity_iff.mp hCap1 with ⟨c, hc⟩
  have heq : (c : ℝ) = (-4 + 8 * Real.sqrt 2) / 7 :=
    tendsto_nhds_unique (tendsto_rat_iff_tendsto_real.mp hc) htend1_real
  exact irrational_sqrt_two ⟨(7 * c + 4) / 8, by push_cast; linarith⟩

end RatCounterexample

end Papers.arxiv_2406_17344

end
