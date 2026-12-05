module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.GreedyAlgorithm

import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Observation 2 and local reflex-vertex geometry

This module establishes the cyclic ordering of minimal contiguous guardings, **Observation 2
(`endpoint_obs`, `main.tex:368-371`)**, and the local exterior/interior cone characterization at a
reflex vertex of a simple counter-clockwise polygon for "Contiguous Boundary Guarding" (Biniaz,
Maheshwari, Mitchell, Odak, Polishchuk, Shermer, `arXiv:2412.15053`).

## Main results

* `Papers.arxiv_2412_15053.isMinimal_of_isOptimal`: every optimal contiguous guarding is minimal.
* `Papers.arxiv_2412_15053.exists_cyclic_ordering_of_isMinimal`: cyclic CCW ordering of minimal
  guardings by unique-point parameters.
* `Papers.arxiv_2412_15053.endpoint_obs`: **Observation 2 (`main.tex:368-371`)**.
* `Papers.arxiv_2412_15053.exists_ball_reflex_vertex_cone`: local exterior/interior cones at a
  reflex vertex.
* `Papers.arxiv_2412_15053.reflex_openSegment_halfplane_dichotomy`: both incident edges of a
  reflex vertex on a visible open segment lie on the same closed halfplane.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-! ### Minimality of optimal guardings and Observation 2 (`endpoint_obs`) -/

/-- Every optimal contiguous guarding of a simple polygon is minimal: removing any guard leaves
some boundary point uncovered. -/
theorem isMinimal_of_isOptimal {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    {Γ : ContiguousGuarding poly m} (hopt : Γ.IsOptimal) : Γ.IsMinimal := by
  rw [ContiguousGuarding.isOptimal_iff] at hopt
  rw [ContiguousGuarding.isMinimal_iff]
  intro i
  by_contra hnone
  push Not at hnone
  have hm_pos : 0 < m := Fin.pos i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  let Γ' : ContiguousGuarding poly k :=
    { guards := fun j => Γ.guards (i.succAbove j)
      covers_boundary := fun x hx => by
        obtain ⟨j, hji, hjx⟩ := hnone x hx
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
        exact ⟨j', hjx⟩ }
  have hle : optGuardNumber poly ≤ k := by
    rw [optGuardNumber_eq]
    exact Nat.sInf_le ⟨Γ'⟩
  omega

/-- Every minimal contiguous guarding of a simple polygon has at least one guard. -/
theorem pos_of_contiguousGuarding {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    (Γ : ContiguousGuarding poly m) : 0 < m := by
  obtain ⟨i, _⟩ := Γ.covers_boundary (poly.boundaryParam 0) (poly.boundaryParam_mem_boundary 0)
  exact Fin.pos i

/-- Any point of `poly.boundary ℝ` admits a unique boundary parameter in `[0, n)`. -/
theorem exists_boundaryParam_Ico {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {x : ℂ} (hx : x ∈ poly.boundary ℝ) :
    ∃ u ∈ Ico (0 : ℝ) (n : ℝ), poly.boundaryParam u = x := by
  rw [← boundaryArc_full_eq_boundary poly 0] at hx
  obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact ⟨t, ⟨ht.1, by linarith⟩, rfl⟩
  · refine ⟨0, ⟨le_rfl, hn_pos⟩, ?_⟩
    have h := poly.periodic_boundaryParam 0
    simpa using h.symm

/-- **Cyclic ordering of minimal guardings**: for any minimal contiguous guarding `Γ` with `m ≥ 2`
guards, there is a permutation `σ : Fin m ≃ Fin m` ordering the guards counter-clockwise by
strictly increasing unique-point parameters `0 ≤ u 0 < u 1 < ... < u (m - 1) < n` and integer
shifts `c : Fin m → ℤ` such that the shifted guard intervals `[a i, b i]` satisfy:
* `u i ∈ [a i, b i]`,
* `a i` lies strictly after the previous unique point and `b i` lies strictly before the next
  unique point (periodically modulo `n`), and
* `a (i + 1) ≤ b i` (adjacent guards overlap, and the last guard overlaps the first modulo `n`). -/
theorem exists_cyclic_ordering_of_isMinimal {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {m : ℕ} (hm : 2 ≤ m)
    (Γ : ContiguousGuarding poly m) (hmin : Γ.IsMinimal) :
    ∃ (σ : Fin m ≃ Fin m) (u a b : Fin m → ℝ),
      StrictMono u ∧
      (∀ i : Fin m, u i ∈ Ico (0 : ℝ) (n : ℝ)) ∧
      (∀ i : Fin m, poly.boundaryParam (u i) ∈ (Γ.guards (σ i)).arc ∧
        ∀ j : Fin m, j ≠ i → poly.boundaryParam (u i) ∉ (Γ.guards (σ j)).arc) ∧
      (∀ i : Fin m, ∃ c : ℤ,
        a i = (Γ.guards (σ i)).startParam + (c : ℝ) * (n : ℝ) ∧
        b i = (Γ.guards (σ i)).endParam + (c : ℝ) * (n : ℝ)) ∧
      (∀ i : Fin m, a i ≤ u i ∧ u i ≤ b i ∧ b i - a i < (n : ℝ)) ∧
      (∀ i : Fin m, (if h : i.val + 1 < m then a ⟨i.val + 1, h⟩ else a ⟨0, by omega⟩ + (n : ℝ))
        ≤ b i) ∧
      (∀ i : Fin m, b i <
        (if h : i.val + 1 < m then u ⟨i.val + 1, h⟩ else u ⟨0, by omega⟩ + (n : ℝ))) ∧
      (∀ i : Fin m,
        (if 0 < i.val then u ⟨i.val - 1, by have := i.isLt; omega⟩
         else u ⟨m - 1, by omega⟩ - (n : ℝ)) < a i) := by
  have : NeZero m := ⟨by omega⟩
  -- Pick a unique-point parameter `u₀ j ∈ [0, n)` for each guard `j : Fin m`.
  have hex_u : ∀ j : Fin m, ∃ u ∈ Ico (0 : ℝ) (n : ℝ),
      poly.boundaryParam u ∈ (Γ.guards j).arc ∧
        ∀ k : Fin m, k ≠ j → poly.boundaryParam u ∉ (Γ.guards k).arc := fun j => by
    obtain ⟨x, hxbd, hxnot⟩ := (ContiguousGuarding.isMinimal_iff.mp hmin) j
    obtain ⟨u, huI, rfl⟩ := exists_boundaryParam_Ico hxbd
    obtain ⟨k, hkx⟩ := Γ.covers_boundary _ hxbd
    have hkj : k = j := by_contra fun hne => hxnot k hne hkx
    exact ⟨u, huI, hkj ▸ hkx, hxnot⟩
  choose u₀ hu₀_Ico hu₀_in hu₀_out using hex_u
  have hu₀_inj : Function.Injective u₀ := by
    intro j₁ j₂ heq
    by_contra hne
    exact hu₀_out j₁ j₂ (Ne.symm hne) (heq ▸ hu₀_in j₂)
  -- Sort the indices `Fin m` by `u₀`.
  let U : Finset ℝ := Finset.univ.image u₀
  have hU_card : U.card = m := by
    rw [Finset.card_image_of_injective _ hu₀_inj, Finset.card_univ, Fintype.card_fin]
  let eU : Fin m ≃o U :=
    (Finset.orderIsoOfFin U hU_card)
  -- Recover the unique guard index `σ i` whose `u₀` equals `eU i`.
  have hex_σ : ∀ i : Fin m, ∃ j : Fin m, u₀ j = (eU i).val := fun i =>
    Finset.mem_image.mp (eU i).property |> fun ⟨j, _, hj⟩ => ⟨j, hj⟩
  choose σ_fun hσ_eq using hex_σ
  have hσ_inj : Function.Injective σ_fun := by
    intro i₁ i₂ heq
    apply eU.injective
    apply Subtype.ext
    rw [← hσ_eq i₁, ← hσ_eq i₂, heq]
  let σ : Fin m ≃ Fin m := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  let u : Fin m → ℝ := fun i => u₀ (σ i)
  have hu_strict : StrictMono u := by
    intro i₁ i₂ hlt
    change u₀ (σ_fun i₁) < u₀ (σ_fun i₂)
    rw [hσ_eq i₁, hσ_eq i₂]
    exact eU.strictMono hlt
  have hu_Ico : ∀ i : Fin m, u i ∈ Ico (0 : ℝ) (n : ℝ) := fun i => hu₀_Ico (σ i)
  have hu_uniq : ∀ i : Fin m, poly.boundaryParam (u i) ∈ (Γ.guards (σ i)).arc ∧
      ∀ j : Fin m, j ≠ i → poly.boundaryParam (u i) ∉ (Γ.guards (σ j)).arc := fun i =>
    ⟨hu₀_in (σ i), fun j hji => hu₀_out (σ i) (σ j) (fun h => hji (σ.injective h))⟩
  -- Shift each guard interval to contain `u i`.
  have hex_c : ∀ i : Fin m, ∃ c : ℤ,
      (Γ.guards (σ i)).startParam + (c : ℝ) * (n : ℝ) ≤ u i ∧
      u i ≤ (Γ.guards (σ i)).endParam + (c : ℝ) * (n : ℝ) := fun i =>
    (mem_guard_arc_iff_exists_int hs (Γ.guards (σ i)) (u i)).mp (hu_uniq i).1
  choose c hc_lo hc_hi using hex_c
  let a : Fin m → ℝ := fun i => (Γ.guards (σ i)).startParam + (c i : ℝ) * (n : ℝ)
  let b : Fin m → ℝ := fun i => (Γ.guards (σ i)).endParam + (c i : ℝ) * (n : ℝ)
  -- Helper: guard `i` cannot cover `u j + k * n` for `j ≠ i`.
  have hnot_cov_u : ∀ (i j : Fin m) (k : ℤ), j ≠ i →
      ¬ (a i ≤ u j + (k : ℝ) * (n : ℝ) ∧ u j + (k : ℝ) * (n : ℝ) ≤ b i) := by
    intro i j k hji ⟨hlo, hhi⟩
    apply (hu_uniq j).2 i hji.symm
    refine (mem_guard_arc_iff_exists_int hs (Γ.guards (σ i)) (u j)).mpr ⟨c i - k, ?_, ?_⟩
    · push_cast; dsimp only [a] at hlo; linarith
    · push_cast; dsimp only [b] at hhi; linarith
  -- Prove `b i < u_next i` and `u_prev i < a i`.
  have hb_lt_next : ∀ i : Fin m, b i <
      (if h : i.val + 1 < m then u ⟨i.val + 1, h⟩ else u ⟨0, by omega⟩ + (n : ℝ)) := by
    intro i
    split_ifs with hlt
    · set j : Fin m := ⟨i.val + 1, hlt⟩
      have hij : i < j := by change i.val < i.val + 1; omega
      have hne : j ≠ i := (ne_of_lt hij).symm
      by_contra hge; push Not at hge
      have h1 : a i ≤ u j + (0 : ℤ) * (n : ℝ) := by
        simp only [Int.cast_zero, zero_mul, add_zero]; exact le_trans (hc_lo i) (hu_strict hij).le
      have h2 : u j + (0 : ℤ) * (n : ℝ) ≤ b i := by
        simp only [Int.cast_zero, zero_mul, add_zero]; exact hge
      exact hnot_cov_u i j 0 hne ⟨h1, h2⟩
    · set j : Fin m := ⟨0, by omega⟩
      have hne : j ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp only [j] at this; omega
      by_contra hge; push Not at hge
      have hu_lt : u i < u j + (n : ℝ) := by linarith [(hu_Ico i).2, (hu_Ico j).1]
      have h1 : a i ≤ u j + ((1 : ℤ) : ℝ) * (n : ℝ) := by
        simp only [Int.cast_one, one_mul]; exact le_trans (hc_lo i) hu_lt.le
      have h2 : u j + ((1 : ℤ) : ℝ) * (n : ℝ) ≤ b i := by
        simp only [Int.cast_one, one_mul]; exact hge
      exact hnot_cov_u i j 1 hne ⟨h1, h2⟩
  have hprev_lt_a : ∀ i : Fin m,
      (if 0 < i.val then u ⟨i.val - 1, by have := i.isLt; omega⟩
       else u ⟨m - 1, by omega⟩ - (n : ℝ)) < a i := by
    intro i
    split_ifs with hpos
    · set j : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hji : j < i := by change i.val - 1 < i.val; omega
      have hne : j ≠ i := ne_of_lt hji
      by_contra hge; push Not at hge
      have h1 : a i ≤ u j + (0 : ℤ) * (n : ℝ) := by
        simp only [Int.cast_zero, zero_mul, add_zero]; exact hge
      have h2 : u j + (0 : ℤ) * (n : ℝ) ≤ b i := by
        simp only [Int.cast_zero, zero_mul, add_zero]; exact le_trans (hu_strict hji).le (hc_hi i)
      exact hnot_cov_u i j 0 hne ⟨h1, h2⟩
    · set j : Fin m := ⟨m - 1, by omega⟩
      have hne : j ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp only [j] at this; omega
      by_contra hge; push Not at hge
      have hu_lt : u j - (n : ℝ) < u i := by linarith [(hu_Ico j).2, (hu_Ico i).1]
      have h1 : a i ≤ u j + ((-1 : ℤ) : ℝ) * (n : ℝ) := by push_cast; linarith
      have h2 : u j + ((-1 : ℤ) : ℝ) * (n : ℝ) ≤ b i := by push_cast; linarith [hc_hi i]
      exact hnot_cov_u i j (-1) hne ⟨h1, h2⟩
  have hspan_lt : ∀ i : Fin m, b i - a i < (n : ℝ) := by
    intro i
    have h1 := hb_lt_next i
    have h2 := hprev_lt_a i
    split_ifs at h1 h2 with hlt hpos
    · have hj1 : u ⟨i.val + 1, hlt⟩ < (n : ℝ) := (hu_Ico _).2
      have hj2 : 0 ≤ u ⟨i.val - 1, by have := i.isLt; omega⟩ := (hu_Ico _).1
      linarith
    · have hj1 : u ⟨i.val + 1, hlt⟩ ≤ u ⟨m - 1, by omega⟩ := by
        by_cases heq : i.val + 1 = m - 1
        · have : (⟨i.val + 1, hlt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext heq
          rw [this]
        · exact (hu_strict (show (⟨i.val + 1, hlt⟩ : Fin m) < ⟨m - 1, by omega⟩ by
            change i.val + 1 < m - 1; omega)).le
      linarith
    · have hj0 : u ⟨0, by omega⟩ ≤ u ⟨i.val - 1, by have := i.isLt; omega⟩ := by
        by_cases heq : 0 = i.val - 1
        · have : (⟨0, by omega⟩ : Fin m) = ⟨i.val - 1, by have := i.isLt; omega⟩ := Fin.ext heq
          rw [this]
        · exact (hu_strict (show (⟨0, by omega⟩ : Fin m) < ⟨i.val - 1, by have := i.isLt; omega⟩ by
            change 0 < i.val - 1; omega)).le
      linarith
    · omega
  -- Helper: any parameter `t ∈ Ioo (u i) (u_next i)` can only be covered by guard `i` or `next i`.
  have hcover_between : ∀ (i : Fin m) (t : ℝ),
      u i < t →
      t < (if h : i.val + 1 < m then u ⟨i.val + 1, h⟩ else u ⟨0, by omega⟩ + (n : ℝ)) →
      ∀ j : Fin m, poly.boundaryParam t ∈ (Γ.guards (σ j)).arc →
        j = i ∨ j = (if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩) := by
    intro i t hlo hhi j hcov
    set iNext : Fin m := if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩
    by_contra hneither; push Not at hneither
    obtain ⟨d, hsd, hed⟩ := (mem_guard_arc_iff_exists_int hs (Γ.guards (σ j)) t).mp hcov
    -- The shifted unique point `u j + (d - c j) * n` lies in `[s_j + d*n, e_j + d*n]`,
    -- which cannot contain `u i` or `u_next i`, so `u j + (d - c j) * n ∈ Ioo (u i) (u_next i)`!
    set uj' : ℝ := u j + ((d - c j : ℤ) : ℝ) * (n : ℝ)
    have huj'_in : (Γ.guards (σ j)).startParam + (d : ℝ) * (n : ℝ) ≤ uj' ∧
        uj' ≤ (Γ.guards (σ j)).endParam + (d : ℝ) * (n : ℝ) := by
      dsimp only [uj']; push_cast; constructor <;> linarith [hc_lo j, hc_hi j]
    have hnot_ui : ¬ ((Γ.guards (σ j)).startParam + (d : ℝ) * (n : ℝ) ≤ u i ∧
        u i ≤ (Γ.guards (σ j)).endParam + (d : ℝ) * (n : ℝ)) := fun ⟨h1, h2⟩ =>
      (hu_uniq i).2 j hneither.1 ((mem_guard_arc_iff_exists_int hs (Γ.guards (σ j)) (u i)).mpr
        ⟨d, h1, h2⟩)
    have hnot_unext : ¬ ((Γ.guards (σ j)).startParam + (d : ℝ) * (n : ℝ) ≤
        (if h : i.val + 1 < m then u ⟨i.val + 1, h⟩ else u ⟨0, by omega⟩ + (n : ℝ)) ∧
        (if h : i.val + 1 < m then u ⟨i.val + 1, h⟩ else u ⟨0, by omega⟩ + (n : ℝ)) ≤
          (Γ.guards (σ j)).endParam + (d : ℝ) * (n : ℝ)) := by
      intro ⟨h1, h2⟩
      split_ifs at h1 h2 with hlt
      · have hjne : j ≠ iNext := hneither.2
        have hiNext_eq : iNext = ⟨i.val + 1, hlt⟩ := by simp [iNext, hlt]
        rw [hiNext_eq] at hjne
        exact (hu_uniq ⟨i.val + 1, hlt⟩).2 j hjne
          ((mem_guard_arc_iff_exists_int hs (Γ.guards (σ j)) _).mpr ⟨d, h1, h2⟩)
      · have hjne : j ≠ iNext := hneither.2
        have hiNext_eq : iNext = ⟨0, by omega⟩ := by simp [iNext, hlt]
        rw [hiNext_eq] at hjne
        refine (hu_uniq ⟨0, by omega⟩).2 j hjne
          ((mem_guard_arc_iff_exists_int hs (Γ.guards (σ j)) _).mpr ⟨d - 1, ?_, ?_⟩)
        · push_cast; linarith
        · push_cast; linarith
    have huj'_gt : u i < uj' := by
      by_contra hle; push Not at hle
      exact hnot_ui ⟨le_trans huj'_in.1 hle, le_trans hlo.le hed⟩
    have huj'_lt : uj' <
        (if h : i.val + 1 < m then u ⟨i.val + 1, h⟩ else u ⟨0, by omega⟩ + (n : ℝ)) := by
      by_contra hge; push Not at hge
      exact hnot_unext ⟨le_trans hsd hhi.le, le_trans hge huj'_in.2⟩
    -- But `u j ∈ [0, n)` and `u i ∈ [0, n)`, so `d - c j` must be `0` or `1`, contradicting order!
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    set k : ℤ := d - c j
    split_ifs at hhi huj'_lt with hlt
    · have hk0 : k = 0 := by
        have hlo_k : (-(n : ℝ)) < (k : ℝ) * (n : ℝ) := by
          dsimp only [uj', k] at huj'_gt; linarith [(hu_Ico i).1, (hu_Ico j).2]
        have hhi_k : (k : ℝ) * (n : ℝ) < (n : ℝ) := by
          dsimp only [uj', k] at huj'_lt; linarith [(hu_Ico ⟨i.val + 1, hlt⟩).2, (hu_Ico j).1]
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
        have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith
        have : (-1 : ℤ) < k := by exact_mod_cast hk_gt
        have : k < (1 : ℤ) := by exact_mod_cast hk_lt
        omega
      have huj_eq : uj' = u j := by dsimp only [uj']; rw [show d - c j = k from rfl, hk0]; simp
      rw [huj_eq] at huj'_gt huj'_lt
      have hj1 : i < j := hu_strict.lt_iff_lt.mp huj'_gt
      have hj2 : j < ⟨i.val + 1, hlt⟩ := hu_strict.lt_iff_lt.mp huj'_lt
      change i.val < j.val at hj1; change j.val < i.val + 1 at hj2; omega
    · have hlo_k : (-(n : ℝ)) < (k : ℝ) * (n : ℝ) := by
        dsimp only [uj', k] at huj'_gt; linarith [(hu_Ico i).1, (hu_Ico j).2]
      have hhi_k : (k : ℝ) * (n : ℝ) < 2 * (n : ℝ) := by
        dsimp only [uj', k] at huj'_lt; linarith [(hu_Ico ⟨0, by omega⟩).2, (hu_Ico j).1]
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
      have hk_lt : (k : ℝ) < (2 : ℝ) := by nlinarith
      have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hk_lt' : k < (2 : ℤ) := by exact_mod_cast hk_lt
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with hk0 | hk1
      · have huj_eq : uj' = u j := by dsimp only [uj']; rw [show d - c j = k from rfl, hk0]; simp
        rw [huj_eq] at huj'_gt
        have hj1 : i < j := hu_strict.lt_iff_lt.mp huj'_gt
        change i.val < j.val at hj1; omega
      · have huj_eq : uj' = u j + (n : ℝ) := by
          dsimp only [uj']; rw [show d - c j = k from rfl, hk1]; simp
        rw [huj_eq] at huj'_lt
        have hj2 : j < ⟨0, by omega⟩ := hu_strict.lt_iff_lt.mp (by linarith)
        change j.val < 0 at hj2; omega
  -- Deduce `a_next i ≤ b i`!
  have ha_next_le_b : ∀ i : Fin m,
      (if h : i.val + 1 < m then a ⟨i.val + 1, h⟩ else a ⟨0, by omega⟩ + (n : ℝ)) ≤ b i := by
    intro i
    by_contra hlt; push Not at hlt
    set aNext := if h : i.val + 1 < m then a ⟨i.val + 1, h⟩ else a ⟨0, by omega⟩ + (n : ℝ)
    set uNext := if h : i.val + 1 < m then u ⟨i.val + 1, h⟩ else u ⟨0, by omega⟩ + (n : ℝ)
    set t := (b i + aNext) / 2
    have haNext_le_uNext : aNext ≤ uNext := by
      dsimp only [aNext, uNext]; split_ifs with h
      · exact hc_lo ⟨i.val + 1, h⟩
      · linarith [hc_lo ⟨0, by omega⟩]
    have ht_lo : u i < t := by dsimp only [t]; linarith [hc_hi i]
    have ht_hi : t < uNext := by dsimp only [t]; linarith
    obtain ⟨j₀, hj₀⟩ := Γ.covers_boundary _ (poly.boundaryParam_mem_boundary t)
    obtain ⟨j, rfl⟩ := σ.surjective j₀
    rcases hcover_between i t ht_lo ht_hi j hj₀ with hji | hjnext
    · -- Guard `i` covers `t ∈ Ioo (b i) uNext`: impossible since `b i - a i < n`!
      rw [hji] at hj₀
      obtain ⟨d, hsd, hed⟩ := (mem_guard_arc_iff_exists_int hs (Γ.guards (σ i)) t).mp hj₀
      rcases le_or_gt d (c i) with hdc | hcd
      · have hmul : (d : ℝ) * (n : ℝ) ≤ (c i : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdc) (Nat.cast_nonneg n)
        dsimp only [b, t] at hlt hed ⊢; linarith
      · have hge : (c i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hcd
        have hmul : ((c i : ℝ) + 1) * (n : ℝ) ≤ (d : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hge (Nat.cast_nonneg n)
        have hprev := hprev_lt_a i
        have hau : uNext ≤ a i + (n : ℝ) := by
          dsimp only [uNext]; split_ifs at hprev ⊢ with h1 h2
          · linarith [(hu_Ico ⟨i.val + 1, h1⟩).2, (hu_Ico ⟨i.val - 1, by have := i.isLt; omega⟩).1]
          · have : u ⟨i.val + 1, h1⟩ ≤ u ⟨m - 1, by omega⟩ := by
              by_cases heq : i.val + 1 = m - 1
              · rw [show (⟨i.val + 1, h1⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext heq]
              · exact (hu_strict (show (⟨i.val + 1, h1⟩ : Fin m) < ⟨m - 1, by omega⟩ by
                  change i.val + 1 < m - 1; omega)).le
            linarith
          · have : u ⟨0, by omega⟩ ≤ u ⟨i.val - 1, by have := i.isLt; omega⟩ := by
              by_cases heq : 0 = i.val - 1
              · rw [show (⟨0, by omega⟩ : Fin m) = ⟨i.val - 1, by have := i.isLt; omega⟩ from
                  Fin.ext heq]
              · exact (hu_strict (show (⟨0, by omega⟩ : Fin m) <
                  ⟨i.val - 1, by have := i.isLt; omega⟩ by change 0 < i.val - 1; omega)).le
            linarith
          · omega
        dsimp only [a] at hau; linarith
    · -- Next guard covers `t ∈ Ioo (b i) aNext`: impossible!
      rw [hjnext] at hj₀
      split_ifs at hj₀ hlt aNext uNext haNext_le_uNext ht_hi with h1
      · set j' : Fin m := ⟨i.val + 1, h1⟩
        obtain ⟨d, hsd, hed⟩ := (mem_guard_arc_iff_exists_int hs (Γ.guards (σ j')) t).mp hj₀
        rcases le_or_gt (c j') d with hcd | hdc
        · have hmul : (c j' : ℝ) * (n : ℝ) ≤ (d : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcd) (Nat.cast_nonneg n)
          simp only [aNext, a, t, h1, ↓reduceDIte] at hlt hsd ⊢; linarith
        · have hle : (d : ℝ) ≤ (c j' : ℝ) - 1 := by
            have : d + 1 ≤ c j' := Int.add_one_le_iff.mpr hdc
            have : (d : ℝ) + 1 ≤ (c j' : ℝ) := by exact_mod_cast this
            linarith
          have hmul : (d : ℝ) * (n : ℝ) ≤ ((c j' : ℝ) - 1) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)
          have hbj := hb_lt_next j'
          have hbu : b j' - (n : ℝ) ≤ u i := by
            split_ifs at hbj with h2
            · linarith [(hu_Ico ⟨j'.val + 1, h2⟩).2, (hu_Ico i).1]
            · have : u ⟨0, by omega⟩ ≤ u i := by
                by_cases heq : 0 = i.val
                · rw [show (⟨0, by omega⟩ : Fin m) = i from Fin.ext heq]
                · exact (hu_strict (show (⟨0, by omega⟩ : Fin m) < i by
                    change 0 < i.val; omega)).le
              linarith
          dsimp only [b] at hbu; linarith
      · set j' : Fin m := ⟨0, by omega⟩
        obtain ⟨d, hsd, hed⟩ := (mem_guard_arc_iff_exists_int hs (Γ.guards (σ j')) t).mp hj₀
        rcases le_or_gt (c j' + 1) d with hcd | hdc
        · have hmul : ((c j' : ℝ) + 1) * (n : ℝ) ≤ (d : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcd) (Nat.cast_nonneg n)
          simp only [aNext, a, t, h1, ↓reduceDIte] at hlt hsd ⊢; linarith
        · have hle : (d : ℝ) ≤ (c j' : ℝ) := by
            have : d ≤ c j' := by omega
            exact_mod_cast this
          have hmul : (d : ℝ) * (n : ℝ) ≤ (c j' : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)
          have hbj := hb_lt_next j'
          have hbu : b j' ≤ u i := by
            split_ifs at hbj with h2
            · have : u ⟨j'.val + 1, h2⟩ ≤ u i := by
                by_cases heq : j'.val + 1 = i.val
                · rw [show (⟨j'.val + 1, h2⟩ : Fin m) = i from Fin.ext heq]
                · exact (hu_strict (show (⟨j'.val + 1, h2⟩ : Fin m) < i by
                    change j'.val + 1 < i.val; dsimp only [j']; omega)).le
              linarith
            · dsimp only [j'] at h2; omega
          dsimp only [b] at hbu; linarith
  exact ⟨σ, u, a, b, hu_strict, hu_Ico, hu_uniq, fun i => ⟨c i, rfl, rfl⟩,
    fun i => ⟨hc_lo i, hc_hi i, hspan_lt i⟩, ha_next_le_b, hb_lt_next, hprev_lt_a⟩

/-- **Observation 2 (`endpoint-obs`, `main.tex:368-371`)**: in any minimal contiguous guarding `Γ`
with `m ≥ 2` guards (in particular, any optimal guarding of a non-star-shaped polygon), there is a
cyclic ordering `σ : Fin m ≃ Fin m` of the guards along `∂P` such that for every guard `g =
Γ.guards (σ i)`:
* `g.firstEndpoint` is covered both by `g` and by the previous guard `Γ.guards (σ (prevVertex i))`,
* `g.lastEndpoint` is covered both by `g` and by the next guard `Γ.guards (σ (nextVertex i))`. -/
theorem endpoint_obs {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {m : ℕ} (hm : 2 ≤ m)
    (Γ : ContiguousGuarding poly m) (hmin : Γ.IsMinimal) :
    ∃ σ : Fin m ≃ Fin m, ∀ i : Fin m,
      ((Γ.guards (σ i)).firstEndpoint ∈ (Γ.guards (σ i)).arc ∧
        (Γ.guards (σ i)).firstEndpoint ∈ (Γ.guards (σ (prevVertex i))).arc) ∧
      ((Γ.guards (σ i)).lastEndpoint ∈ (Γ.guards (σ i)).arc ∧
        (Γ.guards (σ i)).lastEndpoint ∈ (Γ.guards (σ (nextVertex i))).arc) := by
  obtain ⟨σ, u, a, b, hu_strict, hu_Ico, _, hab_shift, hab_u, ha_next, hb_next, hprev_a⟩ :=
    exists_cyclic_ordering_of_isMinimal hs hm Γ hmin
  refine ⟨σ, fun i => ?_⟩
  have hfirst_self : (Γ.guards (σ i)).firstEndpoint ∈ (Γ.guards (σ i)).arc := by
    rw [ContiguousGuard.firstEndpoint_eq, ContiguousGuard.arc_eq, mem_boundaryArc_iff]
    exact ⟨_, ⟨le_rfl, (Γ.guards (σ i)).param_le⟩, rfl⟩
  have hlast_self : (Γ.guards (σ i)).lastEndpoint ∈ (Γ.guards (σ i)).arc := by
    rw [ContiguousGuard.lastEndpoint_eq, ContiguousGuard.arc_eq, mem_boundaryArc_iff]
    exact ⟨_, ⟨(Γ.guards (σ i)).param_le, le_rfl⟩, rfl⟩
  have hfirst_eq : (Γ.guards (σ i)).firstEndpoint = poly.boundaryParam (a i) := by
    obtain ⟨ci, ha_eq, _⟩ := hab_shift i
    rw [ContiguousGuard.firstEndpoint_eq, ha_eq, boundaryParam_add_int_period]
  have hlast_eq : (Γ.guards (σ i)).lastEndpoint = poly.boundaryParam (b i) := by
    obtain ⟨ci, _, hb_eq⟩ := hab_shift i
    rw [ContiguousGuard.lastEndpoint_eq, hb_eq, boundaryParam_add_int_period]
  have hrot_val : ∀ k : Fin m, (finRotate m k).val = if k.val + 1 < m then k.val + 1 else 0 := by
    intro k
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [finRotate_apply, Fin.val_add_one]
    split_ifs with h1 h2
    · have : k.val = m' := congrArg Fin.val h1; omega
    · rfl
    · rfl
    · exfalso; apply h1; apply Fin.ext; have := k.isLt; simp; omega
  have hnext_val : (nextVertex i).val = if i.val + 1 < m then i.val + 1 else 0 :=
    hrot_val i
  have hprev_val : (prevVertex i).val = if 0 < i.val then i.val - 1 else m - 1 := by
    have hr := hrot_val (prevVertex i)
    have heq : finRotate m (prevVertex i) = i := (finRotate m).apply_symm_apply i
    rw [heq] at hr
    have hlt := (prevVertex i).isLt
    split_ifs at hr ⊢ <;> omega
  refine ⟨⟨hfirst_self, ?_⟩, ⟨hlast_self, ?_⟩⟩
  · -- `firstEndpoint` of `i` is covered by `prevVertex i`.
    rw [hfirst_eq, mem_guard_arc_iff_exists_int hs]
    set p := prevVertex i
    change p.val = _ at hprev_val
    obtain ⟨cp, hap, hbp⟩ := hab_shift p
    have hha := ha_next p
    have hpa := hprev_a i
    split_ifs at hprev_val with hpos
    · have hp_lt : p.val + 1 < m := by have := i.isLt; omega
      have hpi : (⟨p.val + 1, hp_lt⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      have hha' : a i ≤ b p := by simpa [hp_lt, hpi] using hha
      have hup_eq : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin m) = p :=
        Fin.ext (by dsimp only; omega)
      have hpa' : u p < a i := by simpa [hpos, hup_eq] using hpa
      exact ⟨cp, by linarith [(hab_u p).1, hap], by linarith [hbp]⟩
    · have hp_nlt : ¬ p.val + 1 < m := by omega
      have hp0 : (⟨0, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      have hha' : a i + (n : ℝ) ≤ b p := by simpa [hp_nlt, hp0] using hha
      have hup_eq : (⟨m - 1, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
      have hpa' : u p - (n : ℝ) < a i := by simpa [hpos, hup_eq] using hpa
      refine ⟨cp - 1, ?_, ?_⟩
      · push_cast; linarith [(hab_u p).1, hap]
      · push_cast; linarith [hbp]
  · -- `lastEndpoint` of `i` is covered by `nextVertex i`.
    rw [hlast_eq, mem_guard_arc_iff_exists_int hs]
    set q := nextVertex i
    change q.val = _ at hnext_val
    obtain ⟨cq, haq, hbq⟩ := hab_shift q
    have hha := ha_next i
    have hbn := hb_next i
    split_ifs at hnext_val with hlt
    · have hq_eq : (⟨i.val + 1, hlt⟩ : Fin m) = q := Fin.ext (by dsimp only; omega)
      have hha' : a q ≤ b i := by simpa [hlt, hq_eq] using hha
      have hbn' : b i < u q := by simpa [hlt, hq_eq] using hbn
      exact ⟨cq, by linarith [haq], by linarith [(hab_u q).2.1, hbq]⟩
    · have hq_eq : (⟨0, by omega⟩ : Fin m) = q := Fin.ext (by dsimp only; omega)
      have hha' : a q + (n : ℝ) ≤ b i := by simpa [hlt, hq_eq] using hha
      have hbn' : b i < u q + (n : ℝ) := by simpa [hlt, hq_eq] using hbn
      refine ⟨cq + 1, ?_, ?_⟩
      · push_cast; linarith [haq]
      · push_cast; linarith [(hab_u q).2.1, hbq]

/-! ### Local cone at a reflex vertex -/

/-- **Local cone at a reflex vertex**: for a reflex vertex `r : Fin n` of a simple CCW polygon
`poly` (`cross d₁ d₂ < 0`, where `d₁ = poly r - poly (prevVertex r)` and
`d₂ = poly (nextVertex r) - poly r`), there exists `ρ > 0` such that inside
`Metric.ball (poly r) ρ`:
1. every point with `cross d₁ (z - poly r) < 0 ∧ cross d₂ (z - poly r) < 0` lies outside
   `polyRegion poly`, and
2. every point with `0 < cross d₁ (z - poly r) ∨ 0 < cross d₂ (z - poly r)` lies in
   `polyInterior poly`. -/
theorem exists_ball_reflex_vertex_cone {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (r : Fin n)
    (href : IsReflexVertex poly r) :
    ∃ ρ > 0, ∀ z ∈ Metric.ball (poly r) ρ,
      (cross (poly r - poly (prevVertex r)) (z - poly r) < 0 ∧
        cross (poly (nextVertex r) - poly r) (z - poly r) < 0 → z ∉ polyRegion poly) ∧
      (0 < cross (poly r - poly (prevVertex r)) (z - poly r) ∨
        0 < cross (poly (nextVertex r) - poly r) (z - poly r) → z ∈ polyInterior poly) := by
  set d₁ := poly r - poly (prevVertex r)
  set d₂ := poly (nextVertex r) - poly r
  have hd₁₂ : cross d₁ d₂ < 0 := by simpa [isReflexVertex_iff, d₁, d₂] using href
  have hd₁_ne : d₁ ≠ 0 := by
    have hnd := hs.hasNondegenerateEdges (prevVertex r)
    change poly (prevVertex r) ≠ poly (nextVertex (prevVertex r)) at hnd
    rw [nextVertex_prevVertex] at hnd
    exact sub_ne_zero.mpr hnd.symm
  have hd₂_ne : d₂ ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges r).symm
  -- Find a ball around `poly r` disjoint from every non-incident edge `E_j`.
  let K : Set ℂ := ⋃ (j : Fin n) (_ : j ≠ prevVertex r ∧ j ≠ r), poly.edgeSet ℝ j
  have hK_closed : IsClosed K := by
    refine isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => ?_
    rw [Polygon.edgeSet_eq_image_edgePath]
    have hcont : Continuous (poly.edgePath ℝ j) := by
      have hlin : (poly.edgePath ℝ j : ℝ → ℂ) =
          fun s => (1 - s) • poly j + s • poly (nextVertex j) := by
        funext s; exact AffineMap.lineMap_apply_module _ _ _
      rw [hlin]; fun_prop
    exact (isCompact_Icc.image hcont).isClosed
  have hr_notK : poly r ∉ K := by
    simp only [K, mem_iUnion]
    rintro ⟨j, ⟨hj1, hj2⟩, hjr⟩
    have hr_er : poly r ∈ poly.edgeSet ℝ r := poly.apply_mem_edgeSet_self ℝ r
    rcases hs.eq_vertex_of_mem_edgeSet hj2 hjr hr_er with ⟨hrot, _⟩ | ⟨hrot, hxv⟩
    · apply hj1
      have := congrArg (finRotate n).symm hrot.symm
      simpa [prevVertex_eq_finRotate_symm] using this
    · have : poly (nextVertex r) = poly r := by
        change poly (finRotate n r) = poly r; rw [← hrot]; exact hxv.symm
      exact hd₂_ne (sub_eq_zero.mpr this)
  obtain ⟨ρ₀, hρ₀, hball_K⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl (poly r) hr_notK
  set ρ := min ρ₀ (min (‖d₁‖ / 2) (‖d₂‖ / 2))
  have hρ : 0 < ρ :=
    lt_min hρ₀ (lt_min (div_pos (norm_pos_iff.mpr hd₁_ne) two_pos)
      (div_pos (norm_pos_iff.mpr hd₂_ne) two_pos))
  -- Any point in `ball (poly r) ρ` with `cross d₁ ≠ 0` and `cross d₂ ≠ 0` misses `poly.boundary`.
  have hmiss_bd_of_ne : ∀ {z : ℂ}, z ∈ Metric.ball (poly r) ρ →
      (cross d₁ (z - poly r) ≠ 0 ∧ cross d₂ (z - poly r) ≠ 0) → z ∉ poly.boundary ℝ := by
    intro z hz ⟨h1, h2⟩ hzbd
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzbd
    by_cases hje : j = prevVertex r
    · subst hje
      rw [Polygon.edgeSet_eq_image_edgePath] at hj
      obtain ⟨s, _, rfl⟩ := hj
      have hl : poly.edgePath ℝ (prevVertex r) s = (1 - s) • poly (prevVertex r) + s • poly r := by
        have := AffineMap.lineMap_apply_module (poly (prevVertex r))
          (poly (nextVertex (prevVertex r))) s
        change poly.edgePath ℝ (prevVertex r) s = _ at this
        rwa [nextVertex_prevVertex] at this
      rw [hl] at h1
      have hsub : (1 - s) • poly (prevVertex r) + s • poly r - poly r = -(1 - s) • d₁ := by
        dsimp only [d₁]; module
      rw [hsub, cross_smul_right, cross_self, mul_zero] at h1
      exact h1 rfl
    by_cases hjr : j = r
    · rw [hjr] at hj
      rw [Polygon.edgeSet_eq_image_edgePath] at hj
      obtain ⟨s, _, rfl⟩ := hj
      have hl : poly.edgePath ℝ r s = (1 - s) • poly r + s • poly (nextVertex r) :=
        AffineMap.lineMap_apply_module _ _ _
      rw [hl] at h2
      have hsub : (1 - s) • poly r + s • poly (nextVertex r) - poly r = s • d₂ := by
        dsimp only [d₂]; module
      rw [hsub, cross_smul_right, cross_self, mul_zero] at h2
      exact h2 rfl
    have hzK : z ∈ K := mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨⟨hje, hjr⟩, hj⟩⟩
    exact hball_K (Metric.ball_subset_ball (min_le_left _ _) hz) hzK
  -- Also `0 < cross d₁ (z - poly r)` misses `E_r` (since `cross d₁ (s • d₂) ≤ 0`), and `0 < cross
  -- d₂`
  -- misses `E_prev` (since `cross d₂ (-(1 - s) • d₁) ≤ 0`).
  have hmiss_I₁ : Disjoint {z ∈ Metric.ball (poly r) ρ | 0 < cross d₁ (z - poly r)}
      (poly.boundary ℝ) := by
    rw [Set.disjoint_left]
    rintro z ⟨hz, h1⟩ hzbd
    by_cases h2 : cross d₂ (z - poly r) = 0
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hzbd
      by_cases hjr : j = r
      · rw [hjr] at hj
        rw [Polygon.edgeSet_eq_image_edgePath] at hj
        obtain ⟨s, hsI, rfl⟩ := hj
        have hl : poly.edgePath ℝ r s = (1 - s) • poly r + s • poly (nextVertex r) :=
          AffineMap.lineMap_apply_module _ _ _
        rw [hl] at h1
        have hsub : (1 - s) • poly r + s • poly (nextVertex r) - poly r = s • d₂ := by
          dsimp only [d₂]; module
        rw [hsub, cross_smul_right] at h1
        nlinarith [hsI.1]
      · by_cases hje : j = prevVertex r
        · subst hje
          rw [Polygon.edgeSet_eq_image_edgePath] at hj
          obtain ⟨s, _, rfl⟩ := hj
          have hl : poly.edgePath ℝ (prevVertex r) s =
              (1 - s) • poly (prevVertex r) + s • poly r := by
            have := AffineMap.lineMap_apply_module (poly (prevVertex r))
              (poly (nextVertex (prevVertex r))) s
            change poly.edgePath ℝ (prevVertex r) s = _ at this
            rwa [nextVertex_prevVertex] at this
          rw [hl] at h1
          have hsub : (1 - s) • poly (prevVertex r) + s • poly r - poly r = -(1 - s) • d₁ := by
            dsimp only [d₁]; module
          rw [hsub, cross_smul_right, cross_self, mul_zero] at h1
          linarith
        · exact hball_K (Metric.ball_subset_ball (min_le_left _ _) hz)
            (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨⟨hje, hjr⟩, hj⟩⟩)
    · exact hmiss_bd_of_ne hz ⟨h1.ne', h2⟩ hzbd
  have hmiss_I₂ : Disjoint {z ∈ Metric.ball (poly r) ρ | 0 < cross d₂ (z - poly r)}
      (poly.boundary ℝ) := by
    rw [Set.disjoint_left]
    rintro z ⟨hz, h2⟩ hzbd
    by_cases h1 : cross d₁ (z - poly r) = 0
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hzbd
      by_cases hje : j = prevVertex r
      · subst hje
        rw [Polygon.edgeSet_eq_image_edgePath] at hj
        obtain ⟨s, hsI, rfl⟩ := hj
        have hl : poly.edgePath ℝ (prevVertex r) s =
            (1 - s) • poly (prevVertex r) + s • poly r := by
          have := AffineMap.lineMap_apply_module (poly (prevVertex r))
            (poly (nextVertex (prevVertex r))) s
          change poly.edgePath ℝ (prevVertex r) s = _ at this
          rwa [nextVertex_prevVertex] at this
        rw [hl] at h2
        have hsub : (1 - s) • poly (prevVertex r) + s • poly r - poly r = -(1 - s) • d₁ := by
          dsimp only [d₁]; module
        rw [hsub, cross_smul_right, cross_antisymm d₂ d₁] at h2
        nlinarith [hsI.2]
      · by_cases hjr : j = r
        · rw [hjr] at hj
          rw [Polygon.edgeSet_eq_image_edgePath] at hj
          obtain ⟨s, _, rfl⟩ := hj
          have hl : poly.edgePath ℝ r s = (1 - s) • poly r + s • poly (nextVertex r) :=
            AffineMap.lineMap_apply_module _ _ _
          rw [hl] at h2
          have hsub : (1 - s) • poly r + s • poly (nextVertex r) - poly r = s • d₂ := by
            dsimp only [d₂]; module
          rw [hsub, cross_smul_right, cross_self, mul_zero] at h2
          linarith
        · exact hball_K (Metric.ball_subset_ball (min_le_left _ _) hz)
            (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨⟨hje, hjr⟩, hj⟩⟩)
    · exact hmiss_bd_of_ne hz ⟨h1, h2.ne'⟩ hzbd
  -- Convexity of the 3 open sets:
  have hconv_lt : ∀ u : ℂ, Convex ℝ {z : ℂ | cross u (z - poly r) < 0} :=
    fun u x hx y hy a b ha hb hab => by
    have hsub : a • x + b • y - poly r = a • (x - poly r) + b • (y - poly r) := by
      have : a • x + b • y - poly r = a • x + b • y - (a + b) • poly r := by rw [hab, one_smul]
      rw [this]; module
    change cross u (a • x + b • y - poly r) < 0
    rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, one_mul, zero_add]; exact hy
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha' hx)
        (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
  have hconv_gt : ∀ u : ℂ, Convex ℝ {z : ℂ | 0 < cross u (z - poly r)} :=
    fun u x hx y hy a b ha hb hab => by
    have hsub : a • x + b • y - poly r = a • (x - poly r) + b • (y - poly r) := by
      have : a • x + b • y - poly r = a • x + b • y - (a + b) • poly r := by rw [hab, one_smul]
      rw [this]; module
    change 0 < cross u (a • x + b • y - poly r)
    rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, one_mul, zero_add]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  -- Witness a point in `E ∩ (polyRegion poly)ᶜ` and `I₂ ∩ polyInterior poly` near edge `r`,
  -- and a point in `I₁ ∩ polyInterior poly` near edge `prevVertex r`.
  set s₂ := min (1 / 2 : ℝ) (ρ / (4 * ‖d₂‖))
  have hs₂_Ioo : s₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos hρ (mul_pos (by norm_num) (norm_pos_iff.mpr hd₂_ne))),
     lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  obtain ⟨r₂, hr₂, hleft₂, hright₂⟩ := exists_ball_edge_halfdisks hs hccw r
    (show (r.val : ℝ) + s₂ ∈ Ioo (r.val : ℝ) ((r.val : ℝ) + 1) from
      ⟨by linarith [hs₂_Ioo.1], by linarith [hs₂_Ioo.2]⟩)
  have hbp₂ : poly.boundaryParam ((r.val : ℝ) + s₂) = poly r + s₂ • d₂ := by
    rw [poly.boundaryParam_natCast_add r (Ioo_subset_Icc_self hs₂_Ioo)]
    have hl : poly.edgePath ℝ r s₂ = (1 - s₂) • poly r + s₂ • poly (nextVertex r) :=
      AffineMap.lineMap_apply_module _ _ _
    rw [hl]; dsimp only [d₂]; module
  rw [hbp₂] at hleft₂ hright₂
  have hs₂_norm : s₂ * ‖d₂‖ ≤ ρ / 4 := by
    have h1 : s₂ ≤ ρ / (4 * ‖d₂‖) := min_le_right _ _
    have hmul : ρ / (4 * ‖d₂‖) * ‖d₂‖ = ρ / 4 := by
      field_simp [(norm_pos_iff.mpr hd₂_ne).ne']
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg d₂)).trans hmul.le
  -- Point `w_out = poly r + s₂ • d₂ - ε • (I * d₂)` is in `E ∩ (polyRegion poly)ᶜ`.
  have hI_d₂ : cross d₂ (Complex.I * d₂) = ‖d₂‖ ^ 2 := by
    simp only [cross_eq_re_im]; simp only [Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  set ε₂ := min (min (r₂ / (2 * ‖d₂‖)) (ρ / (4 * ‖d₂‖)))
    ((s₂ * (-cross d₁ d₂)) / (2 * (|cross d₁ (Complex.I * d₂)| + 1)))
  have hε₂_pos : 0 < ε₂ := by
    refine lt_min (lt_min (div_pos hr₂ (mul_pos two_pos (norm_pos_iff.mpr hd₂_ne)))
      (div_pos hρ (mul_pos (by norm_num) (norm_pos_iff.mpr hd₂_ne)))) ?_
    exact div_pos (mul_pos hs₂_Ioo.1 (by linarith)) (by positivity)
  have hε₂_ball₂ : ∀ sgn : ℝ, |sgn| = 1 →
      poly r + s₂ • d₂ + (sgn * ε₂) • (Complex.I * d₂) ∈ Metric.ball (poly r + s₂ • d₂) r₂ := by
    intro sgn hsgn
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, hsgn, one_mul,
      abs_of_pos hε₂_pos]
    have h1 : ε₂ ≤ r₂ / (2 * ‖d₂‖) := le_trans (min_le_left _ _) (min_le_left _ _)
    have hmul : r₂ / (2 * ‖d₂‖) * ‖d₂‖ = r₂ / 2 := by
      field_simp [(norm_pos_iff.mpr hd₂_ne).ne']
    have := (mul_le_mul_of_nonneg_right h1 (norm_nonneg d₂)).trans hmul.le
    linarith
  have hε₂_ballr : ∀ sgn : ℝ, |sgn| = 1 →
      poly r + s₂ • d₂ + (sgn * ε₂) • (Complex.I * d₂) ∈ Metric.ball (poly r) ρ := by
    intro sgn hsgn
    rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    have htr := norm_add_le (s₂ • d₂) ((sgn * ε₂) • (Complex.I * d₂))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₂_Ioo.1, norm_smul, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, hsgn, one_mul,
      abs_of_pos hε₂_pos] at htr
    have h1 : ε₂ ≤ ρ / (4 * ‖d₂‖) := le_trans (min_le_left _ _) (min_le_right _ _)
    have hmul : ρ / (4 * ‖d₂‖) * ‖d₂‖ = ρ / 4 := by
      field_simp [(norm_pos_iff.mpr hd₂_ne).ne']
    have := (mul_le_mul_of_nonneg_right h1 (norm_nonneg d₂)).trans hmul.le
    linarith
  set wOut := poly r + s₂ • d₂ + (-1 * ε₂) • (Complex.I * d₂)
  have hwOut_out : wOut ∉ polyRegion poly := by
    refine hright₂ ⟨hε₂_ball₂ (-1) (by norm_num), ?_⟩
    dsimp only [wOut]; rw [add_assoc, add_sub_cancel_left, cross_add_right, cross_smul_right,
      cross_self, mul_zero, zero_add, cross_smul_right, hI_d₂]
    have : 0 < ‖d₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd₂_ne)
    nlinarith
  have hwOut_E : wOut ∈ Metric.ball (poly r) ρ ∧
      cross d₁ (wOut - poly r) < 0 ∧ cross d₂ (wOut - poly r) < 0 := by
    refine ⟨hε₂_ballr (-1) (by norm_num), ?_, ?_⟩
    · dsimp only [wOut]; rw [add_assoc, add_sub_cancel_left, cross_add_right, cross_smul_right,
        cross_smul_right]
      have hle : ε₂ ≤ (s₂ * (-cross d₁ d₂)) / (2 * (|cross d₁ (Complex.I * d₂)| + 1)) :=
        min_le_right _ _
      have hmul : ε₂ * (|cross d₁ (Complex.I * d₂)| + 1) ≤ s₂ * (-cross d₁ d₂) / 2 := by
        have hpos : (0 : ℝ) < |cross d₁ (Complex.I * d₂)| + 1 := by positivity
        have h1 := mul_le_mul_of_nonneg_right hle hpos.le
        have h2 : (s₂ * (-cross d₁ d₂)) / (2 * (|cross d₁ (Complex.I * d₂)| + 1)) *
            (|cross d₁ (Complex.I * d₂)| + 1) = s₂ * (-cross d₁ d₂) / 2 := by
          field_simp [hpos.ne']
        linarith
      have habs := neg_abs_le (cross d₁ (Complex.I * d₂))
      have habs2 := le_abs_self (cross d₁ (Complex.I * d₂))
      nlinarith [hs₂_Ioo.1]
    · dsimp only [wOut]; rw [add_assoc, add_sub_cancel_left, cross_add_right, cross_smul_right,
        cross_self, mul_zero, zero_add, cross_smul_right, hI_d₂]
      have : 0 < ‖d₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd₂_ne)
      nlinarith
  set wIn₂ := poly r + s₂ • d₂ + (1 * ε₂) • (Complex.I * d₂)
  have hwIn₂_in : wIn₂ ∈ polyInterior poly := by
    refine hleft₂ ⟨hε₂_ball₂ 1 (by norm_num), ?_⟩
    dsimp only [wIn₂]; rw [add_assoc, add_sub_cancel_left, cross_add_right, cross_smul_right,
      cross_self, mul_zero, zero_add, cross_smul_right, hI_d₂]
    have : 0 < ‖d₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd₂_ne)
    nlinarith
  have hwIn₂_I₂ : wIn₂ ∈ Metric.ball (poly r) ρ ∧ 0 < cross d₂ (wIn₂ - poly r) := by
    refine ⟨hε₂_ballr 1 (by norm_num), ?_⟩
    dsimp only [wIn₂]; rw [add_assoc, add_sub_cancel_left, cross_add_right, cross_smul_right,
      cross_self, mul_zero, zero_add, cross_smul_right, hI_d₂]
    have : 0 < ‖d₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd₂_ne)
    nlinarith
  -- Witness `wIn₁ ∈ I₁ ∩ polyInterior poly` near edge `prevVertex r`.
  set s₁ := min (1 / 2 : ℝ) (ρ / (4 * ‖d₁‖))
  have hs₁_Ioo : s₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos hρ (mul_pos (by norm_num) (norm_pos_iff.mpr hd₁_ne))),
     lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  obtain ⟨r₁, hr₁, hleft₁, _⟩ := exists_ball_edge_halfdisks hs hccw (prevVertex r)
    (show ((prevVertex r).val : ℝ) + (1 - s₁) ∈
        Ioo ((prevVertex r).val : ℝ) (((prevVertex r).val : ℝ) + 1) from
      ⟨by linarith [hs₁_Ioo.2], by linarith [hs₁_Ioo.1]⟩)
  have hbp₁ : poly.boundaryParam (((prevVertex r).val : ℝ) + (1 - s₁)) = poly r - s₁ • d₁ := by
    rw [poly.boundaryParam_natCast_add (prevVertex r) ⟨by linarith [hs₁_Ioo.2],
      by linarith [hs₁_Ioo.1]⟩]
    have hl : poly.edgePath ℝ (prevVertex r) (1 - s₁) =
        (1 - (1 - s₁)) • poly (prevVertex r) + (1 - s₁) • poly r := by
      have := AffineMap.lineMap_apply_module (poly (prevVertex r))
        (poly (nextVertex (prevVertex r))) (1 - s₁)
      change poly.edgePath ℝ (prevVertex r) (1 - s₁) = _ at this
      rwa [nextVertex_prevVertex] at this
    rw [hl]; dsimp only [d₁]; module
  rw [hbp₁, nextVertex_prevVertex] at hleft₁
  have hI_d₁ : cross d₁ (Complex.I * d₁) = ‖d₁‖ ^ 2 := by
    simp only [cross_eq_re_im]; simp only [Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  set ε₁ := min (r₁ / (2 * ‖d₁‖)) (ρ / (4 * ‖d₁‖))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (div_pos hr₁ (mul_pos two_pos (norm_pos_iff.mpr hd₁_ne)))
      (div_pos hρ (mul_pos (by norm_num) (norm_pos_iff.mpr hd₁_ne)))
  set wIn₁ := poly r - s₁ • d₁ + ε₁ • (Complex.I * d₁)
  have hwIn₁_ball₁ : wIn₁ ∈ Metric.ball (poly r - s₁ • d₁) r₁ := by
    rw [Metric.mem_ball, dist_eq_norm]; dsimp only [wIn₁]
    rw [add_sub_cancel_left, norm_smul, norm_mul, Complex.norm_I, one_mul,
      Real.norm_eq_abs, abs_of_pos hε₁_pos]
    have h1 : ε₁ ≤ r₁ / (2 * ‖d₁‖) := min_le_left _ _
    have hmul : r₁ / (2 * ‖d₁‖) * ‖d₁‖ = r₁ / 2 := by
      field_simp [(norm_pos_iff.mpr hd₁_ne).ne']
    have := (mul_le_mul_of_nonneg_right h1 (norm_nonneg d₁)).trans hmul.le
    linarith
  have hwIn₁_ballr : wIn₁ ∈ Metric.ball (poly r) ρ := by
    rw [Metric.mem_ball, dist_eq_norm]; dsimp only [wIn₁]
    have hsub : poly r - s₁ • d₁ + ε₁ • (Complex.I * d₁) - poly r =
        (-s₁) • d₁ + ε₁ • (Complex.I * d₁) := by module
    rw [hsub]
    have htr := norm_add_le ((-s₁) • d₁) (ε₁ • (Complex.I * d₁))
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs₁_Ioo.1, norm_smul, norm_mul,
      Complex.norm_I, one_mul, Real.norm_eq_abs, abs_of_pos hε₁_pos] at htr
    have h1 : s₁ ≤ ρ / (4 * ‖d₁‖) := min_le_right _ _
    have h2 : ε₁ ≤ ρ / (4 * ‖d₁‖) := min_le_right _ _
    have hmul : ρ / (4 * ‖d₁‖) * ‖d₁‖ = ρ / 4 := by
      field_simp [(norm_pos_iff.mpr hd₁_ne).ne']
    have ha := (mul_le_mul_of_nonneg_right h1 (norm_nonneg d₁)).trans hmul.le
    have hb := (mul_le_mul_of_nonneg_right h2 (norm_nonneg d₁)).trans hmul.le
    linarith
  have hwIn₁_in : wIn₁ ∈ polyInterior poly := by
    refine hleft₁ ⟨hwIn₁_ball₁, ?_⟩
    have hsub : wIn₁ - poly (prevVertex r) = (1 - s₁) • d₁ + ε₁ • (Complex.I * d₁) := by
      dsimp only [wIn₁, d₁]; module
    rw [hsub, cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add,
      cross_smul_right, hI_d₁]
    exact mul_pos hε₁_pos (sq_pos_of_pos (norm_pos_iff.mpr hd₁_ne))
  have hwIn₁_I₁ : wIn₁ ∈ Metric.ball (poly r) ρ ∧ 0 < cross d₁ (wIn₁ - poly r) := by
    refine ⟨hwIn₁_ballr, ?_⟩
    have hsub : wIn₁ - poly r = (-s₁) • d₁ + ε₁ • (Complex.I * d₁) := by dsimp only [wIn₁]; module
    rw [hsub, cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add,
      cross_smul_right, hI_d₁]
    exact mul_pos hε₁_pos (sq_pos_of_pos (norm_pos_iff.mpr hd₁_ne))
  -- Connectedness gives the exact inclusions for `E`, `I₁`, `I₂`!
  refine ⟨ρ, hρ, fun z hz => ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩ hzP
    let E : Set ℂ := Metric.ball (poly r) ρ ∩
      ({w | cross d₁ (w - poly r) < 0} ∩ {w | cross d₂ (w - poly r) < 0})
    have hE_conn : IsPreconnected E :=
      ((convex_ball (poly r) ρ).inter ((hconv_lt d₁).inter (hconv_lt d₂))).isPreconnected
    have hE_disj : Disjoint E (poly.boundary ℝ) :=
      Set.disjoint_left.mpr fun w hw => hmiss_bd_of_ne hw.1 ⟨hw.2.1.ne, hw.2.2.ne⟩
    have hsub := hE_conn.subset_filledHull hE_disj ⟨z, ⟨hz, h1, h2⟩, by rwa [← polyRegion_eq]⟩
    exact hwOut_out (by rw [polyRegion_eq]; exact hsub ⟨hwOut_E.1, hwOut_E.2.1, hwOut_E.2.2⟩)
  · intro hor
    rcases hor with h1 | h2
    · let I₁ : Set ℂ := {w ∈ Metric.ball (poly r) ρ | 0 < cross d₁ (w - poly r)}
      have hI₁_conn : IsPreconnected I₁ :=
        ((convex_ball (poly r) ρ).inter (hconv_gt d₁)).isPreconnected
      have hI₁_sub : I₁ ⊆ polyRegion poly := by
        rw [polyRegion_eq]
        refine hI₁_conn.subset_filledHull hmiss_I₁ ⟨wIn₁, hwIn₁_I₁, ?_⟩
        rw [← polyRegion_eq]; rw [polyInterior_eq] at hwIn₁_in; exact interior_subset hwIn₁_in
      rw [polyInterior_eq_sdiff hs]
      exact ⟨hI₁_sub ⟨hz, h1⟩, Set.disjoint_left.mp hmiss_I₁ ⟨hz, h1⟩⟩
    · let I₂ : Set ℂ := {w ∈ Metric.ball (poly r) ρ | 0 < cross d₂ (w - poly r)}
      have hI₂_conn : IsPreconnected I₂ :=
        ((convex_ball (poly r) ρ).inter (hconv_gt d₂)).isPreconnected
      have hI₂_sub : I₂ ⊆ polyRegion poly := by
        rw [polyRegion_eq]
        refine hI₂_conn.subset_filledHull hmiss_I₂ ⟨wIn₂, hwIn₂_I₂, ?_⟩
        rw [← polyRegion_eq]; rw [polyInterior_eq] at hwIn₂_in; exact interior_subset hwIn₂_in
      rw [polyInterior_eq_sdiff hs]
      exact ⟨hI₂_sub ⟨hz, h2⟩, Set.disjoint_left.mp hmiss_I₂ ⟨hz, h2⟩⟩

/-- When a reflex vertex `poly r` lies on `openSegment ℝ g x` for a visible pair `Sees poly g x`,
both edges incident to `r` lie in the same closed halfplane of `x - g`, and moving `g` slightly
into the strictly opposite open halfplane preserves visibility near `r`. -/
theorem reflex_openSegment_halfplane_dichotomy {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g x : ℂ} (hsees : Sees poly g x) (r : Fin n) (href : IsReflexVertex poly r)
    (hr : poly r ∈ openSegment ℝ g x) :
    (0 ≤ cross (x - g) (poly (prevVertex r) - poly r) ∧
      0 ≤ cross (x - g) (poly (nextVertex r) - poly r)) ∨
    (cross (x - g) (poly (prevVertex r) - poly r) ≤ 0 ∧
      cross (x - g) (poly (nextVertex r) - poly r) ≤ 0) := by
  obtain ⟨ρ, hρ, hcone⟩ := exists_ball_reflex_vertex_cone hs hccw r href
  obtain ⟨α, β, hα, hβ, hαβ, hr_eq⟩ := hr
  by_cases hgx : g = x
  · subst hgx; left; simp
  have hu_ne : x - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hgx)
  have hnorm : 0 < ‖x - g‖ := norm_pos_iff.mpr hu_ne
  set τ := min (min α β / 2) (ρ / (2 * ‖x - g‖))
  have hτ : 0 < τ := lt_min (by positivity) (div_pos hρ (mul_pos two_pos hnorm))
  have hplus_mem : poly r + τ • (x - g) ∈ polyRegion poly := by
    refine hsees.segment_subset ⟨α - τ, β + τ, ?_, ?_, by linarith, ?_⟩
    · have : τ ≤ α / 2 :=
        le_trans (min_le_left _ _) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      linarith
    · linarith
    · rw [← hr_eq]; module
  have hminus_mem : poly r - τ • (x - g) ∈ polyRegion poly := by
    refine hsees.segment_subset ⟨α + τ, β - τ, ?_, ?_, by linarith, ?_⟩
    · linarith
    · have : τ ≤ β / 2 :=
        le_trans (min_le_left _ _) (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      linarith
    · rw [← hr_eq]; module
  have hplus_ball : poly r + τ • (x - g) ∈ Metric.ball (poly r) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hτ]
    have h1 : τ ≤ ρ / (2 * ‖x - g‖) := min_le_right _ _
    have hmul : ρ / (2 * ‖x - g‖) * ‖x - g‖ = ρ / 2 := by field_simp [hnorm.ne']
    have := (mul_le_mul_of_nonneg_right h1 hnorm.le).trans hmul.le
    linarith
  have hminus_ball : poly r - τ • (x - g) ∈ Metric.ball (poly r) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hτ]
    have h1 : τ ≤ ρ / (2 * ‖x - g‖) := min_le_right _ _
    have hmul : ρ / (2 * ‖x - g‖) * ‖x - g‖ = ρ / 2 := by field_simp [hnorm.ne']
    have := (mul_le_mul_of_nonneg_right h1 hnorm.le).trans hmul.le
    linarith
  set d₁ := poly r - poly (prevVertex r)
  set d₂ := poly (nextVertex r) - poly r
  have hnot_neg : ¬ (cross d₁ (x - g) < 0 ∧ cross d₂ (x - g) < 0) := by
    rintro ⟨h1, h2⟩
    refine (hcone _ hplus_ball).1 ⟨?_, ?_⟩ hplus_mem
    · rw [add_sub_cancel_left, cross_smul_right]; exact mul_neg_of_pos_of_neg hτ h1
    · rw [add_sub_cancel_left, cross_smul_right]; exact mul_neg_of_pos_of_neg hτ h2
  have hnot_pos : ¬ (0 < cross d₁ (x - g) ∧ 0 < cross d₂ (x - g)) := by
    rintro ⟨h1, h2⟩
    refine (hcone _ hminus_ball).1 ⟨?_, ?_⟩ hminus_mem
    · rw [sub_sub_cancel_left, cross_neg_right, cross_smul_right]; nlinarith
    · rw [sub_sub_cancel_left, cross_neg_right, cross_smul_right]; nlinarith
  have hprev_eq : cross (x - g) (poly (prevVertex r) - poly r) = cross d₁ (x - g) := by
    have : poly (prevVertex r) - poly r = -d₁ := by dsimp only [d₁]; abel
    rw [this, cross_neg_right, cross_antisymm (x - g) d₁, neg_neg]
  have hnext_eq : cross (x - g) (poly (nextVertex r) - poly r) = -cross d₂ (x - g) :=
    cross_antisymm (x - g) d₂
  rw [hprev_eq, hnext_eq]
  rcases le_or_gt 0 (cross d₁ (x - g)) with h1 | h1
  · rcases le_or_gt (cross d₂ (x - g)) 0 with h2 | h2
    · exact Or.inl ⟨h1, by linarith⟩
    · have h1_eq : cross d₁ (x - g) = 0 := by
        rcases eq_or_lt_of_le h1 with h0 | hpos
        · exact h0.symm
        · exact False.elim (hnot_pos ⟨hpos, h2⟩)
      exact Or.inr ⟨h1_eq.le, by linarith⟩
  · rcases le_or_gt 0 (cross d₂ (x - g)) with h2 | h2
    · exact Or.inr ⟨h1.le, by linarith⟩
    · exact False.elim (hnot_neg ⟨h1, h2⟩)


end Papers.arxiv_2412_15053
