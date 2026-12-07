module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, Sandi Klavžar, Dorota
   Kuziak, Jing Tian, "General position problems in strong and lexicographic products of
   graphs", arXiv:2408.15951v1, https://arxiv.org/abs/2408.15951v1, DOI:
   https://doi.org/10.1007/s40314-025-03547-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GeneralPosition.StrongResolving

import Papers.arxiv_2408_15951.Defs
import Papers.arxiv_2408_15951.OuterGeneralPosition
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The $C_n^+$ Graph Family and Dual General Position Evaluation

This module defines `cyclePlusPendant` ($C_n^+$, a cycle with one pendant vertex) and proves:

- `edist_cyclePlusPendant_some_some`, `edist_cyclePlusPendant_none_some`, and connectivity
  (`connected_cyclePlusPendant`).
- `simplicialNumber_cyclePlusPendant`: `(cyclePlusPendant n).simplicialNumber = 1` for `4 ≤ n`.
- `dualGeneralPositionNumber_cyclePlusPendant_five`: evaluates
  `(cyclePlusPendant 5).dualGeneralPositionNumber = 3`.
- **Counterexample family for $n \ge 6$** (`dualGeneralPositionNumber_cyclePlusPendant_of_six_le`,
  `dualGeneralPositionNumber_cyclePlusPendant_odd_of_three_le`,
  `dualGeneralPositionNumber_cyclePlusPendant_seven`): for every `6 ≤ n` (in particular every odd
  `C_{2k+1}^+` with `3 ≤ k`, e.g., `C_7^+`), `(cyclePlusPendant n).dualGeneralPositionNumber = 1`.
-/

public section

namespace Papers.arxiv_2408_15951

open SimpleGraph
open scoped SimpleGraph

section CyclePlusPendantAndIncomparability

/-- The graph $C_n^+$ obtained from `cycleGraph n` by attaching a pendant vertex `none` to the
base cycle vertex `some i` with `i.1 = 0`. -/
def cyclePlusPendant (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj u v := u.elim (v.elim False fun j ↦ j.1 = 0)
    fun i ↦ v.elim (i.1 = 0) fun j ↦ (cycleGraph n).Adj i j
  symm := ⟨fun u v h ↦ by
    rcases u with _ | i <;> rcases v with _ | j
    · exact h
    · exact h
    · exact h
    · exact (cycleGraph n).adj_symm h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | i
    · exact h
    · exact (cycleGraph n).loopless.irrefl i h⟩

/-- Definitional expansion of `cyclePlusPendant`. -/
lemma cyclePlusPendant_def (n : ℕ) (u v : Option (Fin n)) :
    (cyclePlusPendant n).Adj u v =
      u.elim (v.elim False fun j ↦ j.1 = 0)
        fun i ↦ v.elim (i.1 = 0) fun j ↦ (cycleGraph n).Adj i j := by
  rw [cyclePlusPendant]

/-- `none` is not adjacent to itself in `cyclePlusPendant n`. -/
theorem cyclePlusPendant_adj_none_none (n : ℕ) :
    ¬ (cyclePlusPendant n).Adj none none := by
  rw [cyclePlusPendant_def]; exact id

/-- Adjacency between `none` and `some j` in `cyclePlusPendant n`. -/
@[simp, grind =]
theorem cyclePlusPendant_adj_none_some (n : ℕ) (j : Fin n) :
    (cyclePlusPendant n).Adj none (some j) ↔ j.1 = 0 := by
  rw [cyclePlusPendant_def]; rfl

/-- Adjacency between `some i` and `none` in `cyclePlusPendant n`. -/
@[simp, grind =]
theorem cyclePlusPendant_adj_some_none (n : ℕ) (i : Fin n) :
    (cyclePlusPendant n).Adj (some i) none ↔ i.1 = 0 := by
  rw [cyclePlusPendant_def]; rfl

/-- Adjacency between `some i` and `some j` in `cyclePlusPendant n`. -/
@[simp, grind =]
theorem cyclePlusPendant_adj_some_some (n : ℕ) (i j : Fin n) :
    (cyclePlusPendant n).Adj (some i) (some j) ↔ (cycleGraph n).Adj i j := by
  rw [cyclePlusPendant_def]; rfl

/-- Full adjacency characterization of `cyclePlusPendant n`. -/
theorem cyclePlusPendant_adj (n : ℕ) (u v : Option (Fin n)) :
    (cyclePlusPendant n).Adj u v ↔
      u.elim (v.elim False fun j ↦ j.1 = 0)
        fun i ↦ v.elim (i.1 = 0) fun j ↦ (cycleGraph n).Adj i j := by
  rw [cyclePlusPendant_def]

/-- Decidable adjacency for `cyclePlusPendant n`. -/
scoped instance instDecidableRelCyclePlusPendantAdj (n : ℕ) :
    DecidableRel (cyclePlusPendant n).Adj
  | none, none => isFalse (cyclePlusPendant_adj_none_none n)
  | none, some j => decidable_of_iff (j.1 = 0) (cyclePlusPendant_adj_none_some n j).symm
  | some i, none => decidable_of_iff (i.1 = 0) (cyclePlusPendant_adj_some_none n i).symm
  | some i, some j =>
    decidable_of_iff ((cycleGraph n).Adj i j) (cyclePlusPendant_adj_some_some n i j).symm

/-- Canonical graph embedding `cycleGraph n ↪g cyclePlusPendant n` via `some`. -/
def cyclePlusPendantCycleEmb (n : ℕ) : cycleGraph n ↪g cyclePlusPendant n where
  toFun := some
  inj' := Option.some_injective _
  map_rel_iff' {_ _} := cyclePlusPendant_adj_some_some n _ _

@[simp]
theorem cyclePlusPendantCycleEmb_apply (n : ℕ) (i : Fin n) :
    cyclePlusPendantCycleEmb n i = some i := by
  rw [cyclePlusPendantCycleEmb]; rfl

private noncomputable def walkProjCycle {n : ℕ} (hn : 1 ≤ n) :
    ∀ {u v : Option (Fin n)},
      (cyclePlusPendant n).Walk u v →
        (cycleGraph n).Walk (u.elim ⟨0, hn⟩ id) (v.elim ⟨0, hn⟩ id)
  | _, _, .nil => .nil
  | u, v, .cons (v := w) hadj q => by
    classical
    have hstep : u.elim ⟨0, hn⟩ id = w.elim ⟨0, hn⟩ id ∨
        (cycleGraph n).Adj (u.elim ⟨0, hn⟩ id) (w.elim ⟨0, hn⟩ id) := by
      rcases u with _ | i <;> rcases w with _ | j
      · exact (cyclePlusPendant_adj_none_none n hadj).elim
      · exact Or.inl (Fin.ext ((cyclePlusPendant_adj_none_some n j).mp hadj).symm)
      · exact Or.inl (Fin.ext ((cyclePlusPendant_adj_some_none n i).mp hadj))
      · exact Or.inr ((cyclePlusPendant_adj_some_some n i j).mp hadj)
    exact if h : u.elim ⟨0, hn⟩ id = w.elim ⟨0, hn⟩ id then
      (walkProjCycle hn q).copy h.symm rfl
    else
      .cons (hstep.resolve_left h) (walkProjCycle hn q)

private lemma length_walkProjCycle_le {n : ℕ} (hn : 1 ≤ n)
    {u v : Option (Fin n)} (p : (cyclePlusPendant n).Walk u v) :
    (walkProjCycle hn p).length ≤ p.length := by
  classical
  induction p with
  | nil => simp [walkProjCycle]
  | @cons u w v hadj q ih =>
    by_cases h : u.elim ⟨0, hn⟩ id = w.elim ⟨0, hn⟩ id
    · simp only [walkProjCycle, h, ↓reduceDIte, Walk.length_copy, Walk.length_cons]
      omega
    · simp only [walkProjCycle, h, ↓reduceDIte, Walk.length_cons]
      omega

/-- The cycle embedding `some : cycleGraph n ↪g cyclePlusPendant n` is isometric. -/
theorem edist_cyclePlusPendant_some_some (n : ℕ) (i j : Fin n) :
    (cyclePlusPendant n).edist (some i) (some j) = (cycleGraph n).edist i j := by
  by_cases hn : 1 ≤ n
  · refine le_antisymm (Hom.edist_le (cyclePlusPendantCycleEmb n).toHom i j) ?_
    rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact (edist_le (walkProjCycle hn w)).trans (Nat.cast_le.mpr (length_walkProjCycle_le hn w))
  · have : n = 0 := by omega
    subst this
    exact i.elim0

/-- Exact distance from the pendant `none` to `some j` in `cyclePlusPendant n` for `1 ≤ n`. -/
theorem edist_cyclePlusPendant_none_some {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (cyclePlusPendant n).edist none (some j) = 1 + (cycleGraph n).edist ⟨0, hn⟩ j := by
  refine le_antisymm ?_ ?_
  · have hadj : (cyclePlusPendant n).Adj none (some ⟨0, hn⟩) := by simp
    calc (cyclePlusPendant n).edist none (some j)
        ≤ (cyclePlusPendant n).edist none (some ⟨0, hn⟩) +
            (cyclePlusPendant n).edist (some ⟨0, hn⟩) (some j) :=
          SimpleGraph.edist_triangle (u := none) (v := (some ⟨0, hn⟩ : Option (Fin n)))
            (w := some j)
      _ = 1 + (cycleGraph n).edist ⟨0, hn⟩ j := by
        rw [edist_eq_one_iff_adj.mpr hadj, edist_cyclePlusPendant_some_some]
  · conv_lhs => rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    cases w with
    | @cons _ v _ hadj q =>
      rcases v with _ | k
      · exact (cyclePlusPendant_adj_none_none n hadj).elim
      · have hk0 : k = ⟨0, hn⟩ := Fin.ext ((cyclePlusPendant_adj_none_some n k).mp hadj)
        subst hk0
        have hle := edist_le q
        rw [edist_cyclePlusPendant_some_some] at hle
        dsimp only
        rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm (q.length : ℕ∞) 1]
        exact add_le_add le_rfl hle

/-- `cyclePlusPendant n` is connected whenever `1 ≤ n`. -/
theorem connected_cyclePlusPendant {n : ℕ} (hn : 1 ≤ n) : (cyclePlusPendant n).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hnone : ∀ x : Fin n, (cyclePlusPendant n).Reachable none (some x) := by
    intro x
    obtain ⟨p⟩ := preconnected_cycleGraph ⟨0, hn⟩ x
    exact ⟨Walk.cons (by simp) (p.map (cyclePlusPendantCycleEmb n).toHom)⟩
  rcases u with _ | i <;> rcases v with _ | j
  · exact Reachable.refl none
  · exact hnone j
  · exact (hnone i).symm
  · exact (hnone i).symm.trans (hnone j)

private lemma fin_ofNat_add {n : ℕ} [NeZero n] (a b : ℕ) :
    Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b :=
  Fin.ext (by simp [Fin.val_add, Nat.add_mod])

private lemma fin_one_add_one {n : ℕ} [NeZero n] : (1 : Fin n) + 1 = 2 :=
  (fin_ofNat_add 1 1).symm

/-- For `4 ≤ n`, `none` is the unique simplicial vertex of `cyclePlusPendant n`. -/
theorem simplicialVerts_cyclePlusPendant {n : ℕ} (hn : 4 ≤ n) :
    (cyclePlusPendant n).simplicialVerts = {none} := by
  have _ : NeZero n := ⟨by omega⟩
  ext u
  rw [mem_simplicialVerts_iff, isSimplicial_iff, Set.mem_singleton_iff]
  rcases u with _ | i
  · simp only [iff_true]
    intro a ha b hb hab
    rw [mem_neighborSet] at ha hb
    rcases a with _ | a; · exact (cyclePlusPendant_adj_none_none n ha).elim
    rcases b with _ | b; · exact (cyclePlusPendant_adj_none_none n hb).elim
    rw [cyclePlusPendant_adj_none_some] at ha hb
    exact (hab (congrArg some (Fin.ext (ha.trans hb.symm)))).elim
  · simp only [Option.some_ne_none, iff_false]
    intro hcl
    have h1 : some (i + 1) ∈ (cyclePlusPendant n).neighborSet (some i) := by
      rw [mem_neighborSet, cyclePlusPendant_adj_some_some]
      simpa using (TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ n) i)
    have h2 : some (i - 1) ∈ (cyclePlusPendant n).neighborSet (some i) := by
      rw [mem_neighborSet, cyclePlusPendant_adj_some_some]
      simpa using (TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ n) (i - 1)).symm
    have hsub_eq : (i + 1) - (i - 1) = (2 : Fin n) := by
      rw [← fin_one_add_one]; abel
    have h2_val : (2 : Fin n).val = 2 := by
      change (Fin.ofNat n 2).val = 2
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hne : some (i + 1) ≠ some (i - 1) := by
      intro h
      have h20 : (2 : Fin n) = 0 := by
        have h' := Option.some.inj h
        calc (2 : Fin n) = (i + 1) - (i - 1) := hsub_eq.symm
          _ = (i - 1) - (i - 1) := by rw [h']
          _ = 0 := sub_self _
      have hval := congrArg Fin.val h20
      rw [Fin.val_zero, h2_val] at hval
      omega
    have hadj := (cyclePlusPendant_adj_some_some n _ _).mp (hcl h1 h2 hne)
    rw [cycleGraph_adj'] at hadj
    have hsub1 : ((i + 1) - (i - 1)).val = 2 := by rw [hsub_eq, h2_val]
    have hsub2 : ((i - 1) - (i + 1)).val = n - 2 := by
      have hneg : (i - 1) - (i + 1) = -(2 : Fin n) := by
        rw [← fin_one_add_one]; abel
      rw [hneg, Fin.val_neg' (2 : Fin n), h2_val]
      exact Nat.mod_eq_of_lt (by omega)
    omega

/-- For `4 ≤ n`, `(cyclePlusPendant n).simplicialNumber = 1`. -/
theorem simplicialNumber_cyclePlusPendant {n : ℕ} (hn : 4 ≤ n) :
    (cyclePlusPendant n).simplicialNumber = 1 := by
  rw [simplicialNumber_def, simplicialVerts_cyclePlusPendant hn, Set.ncard_singleton]

private lemma exists_walk_cycleGraph_add_nat {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    ∀ d : ℕ, ∃ p : (cycleGraph n).Walk a (a + Fin.ofNat n d), p.length = d
  | 0 => ⟨Walk.nil.copy rfl (by rw [show Fin.ofNat n 0 = 0 from rfl, add_zero]), by simp⟩
  | d + 1 => by
    obtain ⟨p, hp⟩ := exists_walk_cycleGraph_add_nat hn a d
    have hadj : (cycleGraph n).Adj (a + Fin.ofNat n d) (a + Fin.ofNat n (d + 1)) := by
      rw [fin_ofNat_add d 1, ← add_assoc]
      exact TauCeti.cycleGraph_adj_add_one hn (a + Fin.ofNat n d)
    exact ⟨p.concat hadj, by simp [hp]⟩

private lemma exists_le_length_eq_add_of_walk_cycleGraph {n : ℕ} [NeZero n] :
    ∀ {u v : Fin n} (p : (cycleGraph n).Walk u v),
      ∃ k : ℕ, k ≤ p.length ∧ (v = u + Fin.ofNat n k ∨ u = v + Fin.ofNat n k)
  | u, _, .nil => ⟨0, le_rfl, Or.inl (by simp)⟩
  | u, v, @Walk.cons _ _ _ w _ hadj q => by
    obtain ⟨k, hk, h⟩ := exists_le_length_eq_add_of_walk_cycleGraph q
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hw | hu
    · rcases h with hvw | hwv
      · refine ⟨k + 1, by simp [Walk.length_cons]; omega, Or.inl ?_⟩
        rw [hvw, hw, fin_ofNat_add k 1, show Fin.ofNat n 1 = 1 from rfl]
        abel
      · rw [hw] at hwv
        rcases k with _ | m
        · refine ⟨1, by simp [Walk.length_cons], Or.inl ?_⟩
          rw [show Fin.ofNat n 0 = 0 from rfl, add_zero] at hwv
          rw [show Fin.ofNat n 1 = 1 from rfl]
          exact hwv.symm
        · have hm : u + 1 = v + Fin.ofNat n m + 1 := by
            calc u + 1 = v + Fin.ofNat n (m + 1) := hwv
              _ = v + Fin.ofNat n m + 1 := by
                rw [fin_ofNat_add m 1, show Fin.ofNat n 1 = 1 from rfl, add_assoc]
          exact ⟨m, by simp [Walk.length_cons]; omega, Or.inr (add_right_cancel hm)⟩
    · rcases h with hvw | hwv
      · rcases k with _ | m
        · refine ⟨1, by simp [Walk.length_cons], Or.inr ?_⟩
          rw [show Fin.ofNat n 0 = 0 from rfl, add_zero] at hvw
          rw [show Fin.ofNat n 1 = 1 from rfl, hu, hvw]
        · refine ⟨m, by simp [Walk.length_cons]; omega, Or.inl ?_⟩
          calc v = w + Fin.ofNat n (m + 1) := hvw
            _ = (w + 1) + Fin.ofNat n m := by
              rw [fin_ofNat_add m 1, show Fin.ofNat n 1 = 1 from rfl]; abel
            _ = u + Fin.ofNat n m := by rw [← hu]
      · refine ⟨k + 1, by simp [Walk.length_cons]; omega, Or.inr ?_⟩
        rw [hu, hwv, fin_ofNat_add k 1, show Fin.ofNat n 1 = 1 from rfl]
        abel

private lemma edist_cycleGraph_add_nat {n : ℕ} [NeZero n] (hn : 3 ≤ n) {d : ℕ} (hd : 2 * d ≤ n)
    (a : Fin n) : (cycleGraph n).edist a (a + Fin.ofNat n d) = d := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_walk_cycleGraph_add_nat hn a d
    calc (cycleGraph n).edist a (a + Fin.ofNat n d) ≤ (p.length : ℕ∞) := edist_le p
      _ = d := by rw [hp]
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    rw [Nat.cast_le]
    by_contra! hlt
    obtain ⟨k, hk, h⟩ := exists_le_length_eq_add_of_walk_cycleGraph p
    have hkd : k < d := lt_of_le_of_lt hk hlt
    rcases h with h | h
    · have hdk : Fin.ofNat n d = Fin.ofNat n k := add_left_cancel h
      have hval := congrArg Fin.val hdk
      rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · have h0 : Fin.ofNat n 0 = Fin.ofNat n (d + k) := add_left_cancel <| by
        calc a + Fin.ofNat n 0 = a := by simp
          _ = a + Fin.ofNat n d + Fin.ofNat n k := h
          _ = a + Fin.ofNat n (d + k) := by rw [fin_ofNat_add d k, add_assoc]
      have hval := congrArg Fin.val h0
      rw [Fin.val_ofNat, Fin.val_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hval
      omega

private lemma edist_add_edist_eq_of_mem_support_shortest {V : Type*} {G : SimpleGraph V}
    {u v x : V} {p : G.Walk u v} (hlen : (p.length : ℕ∞) = G.edist u v) (hx : x ∈ p.support) :
    G.edist u x + G.edist x v = G.edist u v := by
  classical
  refine le_antisymm ?_ (SimpleGraph.edist_triangle (v := x))
  have h1 : G.edist u x ≤ ((p.takeUntil x hx).length : ℕ∞) := edist_le _
  have h2 : G.edist x v ≤ ((p.dropUntil x hx).length : ℕ∞) := edist_le _
  have hlen_split : ((p.takeUntil x hx).length : ℕ∞) + ((p.dropUntil x hx).length : ℕ∞) =
      G.edist u v := by
    rw [← Nat.cast_add, ← Walk.length_append, Walk.take_spec p hx, hlen]
  exact (add_le_add h1 h2).trans hlen_split.le

private lemma walk2_cycleGraph {n : ℕ} [NeZero n] (hn : 4 ≤ n) {a b c : Fin n}
    (hab : b = a + 1) (hbc : c = b + 1) :
    ∃ p : (cycleGraph n).Walk a c, (p.length : ℕ∞) = (cycleGraph n).edist a c ∧ b ∈ p.support := by
  have h1 : (cycleGraph n).Adj a b := hab ▸ TauCeti.cycleGraph_adj_add_one (by omega) a
  have h2 : (cycleGraph n).Adj b c := hbc ▸ TauCeti.cycleGraph_adj_add_one (by omega) b
  have hc : c = a + Fin.ofNat n 2 := by
    rw [hbc, hab, add_assoc, fin_one_add_one]; rfl
  have hed : (cycleGraph n).edist a c = 2 := by
    rw [hc]; exact edist_cycleGraph_add_nat (by omega) (d := 2) (by omega) a
  exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), by simp [hed], by simp⟩

private lemma walk3_cycleGraph {n : ℕ} [NeZero n] (hn : 6 ≤ n) {a b c d : Fin n}
    (hab : b = a + 1) (hbc : c = b + 1) (hcd : d = c + 1) :
    ∃ p : (cycleGraph n).Walk a d,
      (p.length : ℕ∞) = (cycleGraph n).edist a d ∧ b ∈ p.support ∧ c ∈ p.support := by
  have h1 : (cycleGraph n).Adj a b := hab ▸ TauCeti.cycleGraph_adj_add_one (by omega) a
  have h2 : (cycleGraph n).Adj b c := hbc ▸ TauCeti.cycleGraph_adj_add_one (by omega) b
  have h3 : (cycleGraph n).Adj c d := hcd ▸ TauCeti.cycleGraph_adj_add_one (by omega) c
  have hd : d = a + Fin.ofNat n 3 := by
    have h3eq : Fin.ofNat n 3 = 1 + 1 + 1 := by
      change Fin.ofNat n (1 + 1 + 1) = Fin.ofNat n 1 + Fin.ofNat n 1 + Fin.ofNat n 1
      rw [fin_ofNat_add, fin_ofNat_add]
    rw [hcd, hbc, hab, h3eq]
    abel
  have hed : (cycleGraph n).edist a d = 3 := by
    rw [hd]; exact edist_cycleGraph_add_nat (by omega) (d := 3) (by omega) a
  exact ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)), by simp [hed], by simp, by simp⟩

/-- `dualGeneralPositionNumber` of $C_5^+$ (`cyclePlusPendant 5`) equals `3`. -/
theorem dualGeneralPositionNumber_cyclePlusPendant_five :
    (cyclePlusPendant 5).dualGeneralPositionNumber = 3 := by
  refine le_antisymm ?_ ?_
  · classical
    obtain ⟨R, hR, hRcard⟩ := (cyclePlusPendant 5).exists_isDualGeneralPositionSet_ncard_eq
    let S : Set (Fin 5) := some ⁻¹' R
    have hS : (cycleGraph 5).IsDualGeneralPositionSet S :=
      IsDualGeneralPositionSet.preimage_of_edist_eq (cyclePlusPendantCycleEmb 5).toHom
        (Option.some_injective _) (fun i j ↦ (edist_cyclePlusPendant_some_some 5 i j).symm) hR
    have hS2 : S.ncard ≤ 2 := by
      by_contra! hgt
      have hSc_le : Sᶜ.ncard ≤ 2 := by
        have hsum := Set.ncard_add_ncard_compl S
        rw [Nat.card_fin] at hsum
        omega
      have hgp3 : ∀ a : Fin 5, ¬ (a ∈ S ∧ a + 1 ∈ S ∧ a + 2 ∈ S) := by
        rintro a ⟨ha0, ha1, ha2⟩
        obtain ⟨p, hlen, hmem⟩ := walk2_cycleGraph (n := 5) (by omega) (a := a)
          (b := a + 1) (c := a + 2) rfl (by rw [← fin_one_add_one, add_assoc])
        rcases (isPositionable_iff_walk.mp (hS.1 ha0 ha2)) p hlen (a + 1) hmem ha1 with h | h <;>
          exact absurd (congrArg Fin.val h) (by fin_cases a <;> decide)
      have hconv : ∀ a : Fin 5, a ∉ S → a + 2 ∉ S → a + 1 ∈ S → False := by
        intro a ha0 ha2 ha1
        obtain ⟨p, hlen, hmem⟩ := walk2_cycleGraph (n := 5) (by omega) (a := a)
          (b := a + 1) (c := a + 2) rfl (by rw [← fin_one_add_one, add_assoc])
        rcases (isPositionable_iff_walk.mp (hS.2 ha0 ha2)) p hlen (a + 1) hmem ha1 with h | h <;>
          exact absurd (congrArg Fin.val h) (by fin_cases a <;> decide)
      have hnot3 : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
          x ∉ S → y ∉ S → z ∉ S → False := fun x y z hxy hxz hyz hx hy hz ↦ by
        have hsub : ({x, y, z} : Set (Fin 5)) ⊆ Sᶜ := by
          rintro w (rfl | rfl | rfl) <;> assumption
        have hcard : ({x, y, z} : Set (Fin 5)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hyz]
        have := Set.ncard_le_ncard hsub Sᶜ.toFinite
        omega
      by_cases hSc : Sᶜ = ∅
      · have hm : ∀ z : Fin 5, z ∈ S := fun z ↦ by
          by_contra hz
          exact Set.eq_empty_iff_forall_notMem.mp hSc z hz
        exact hgp3 0 ⟨hm 0, hm 1, hm 2⟩
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hSc
      have hadd : ∀ x : Fin 5, x + 2 + 1 = x + 3 ∧ x + 2 + 2 = x + 4 ∧ x + 3 + 1 = x + 4 ∧
          x + 3 + 2 = x ∧ x + 1 + 1 = x + 2 ∧ x + 1 + 2 = x + 3 :=
        fun x ↦ by fin_cases x <;> decide
      have ha2 : a + 2 ∈ S := by
        by_contra ha2n
        exact hnot3 a (a + 1) (a + 2) (by fin_cases a <;> decide) (by fin_cases a <;> decide)
          (by fin_cases a <;> decide) ha (fun h ↦ hconv a ha ha2n h) ha2n
      have ha3 : a + 3 ∈ S := by
        by_contra ha3n
        exact hnot3 a (a + 3) (a + 4) (by fin_cases a <;> decide) (by fin_cases a <;> decide)
          (by fin_cases a <;> decide) ha ha3n
          (fun h ↦ hconv (a + 3) ha3n ((hadd a).2.2.2.1.symm ▸ ha) ((hadd a).2.2.1.symm ▸ h))
      have ha4 : a + 4 ∉ S := fun ha4m ↦
        hgp3 (a + 2) ⟨ha2, (hadd a).1.symm ▸ ha3, (hadd a).2.1.symm ▸ ha4m⟩
      have ha1 : a + 1 ∈ S := by
        by_contra ha1n
        exact hnot3 a (a + 1) (a + 4) (by fin_cases a <;> decide) (by fin_cases a <;> decide)
          (by fin_cases a <;> decide) ha ha1n ha4
      exact hgp3 (a + 1) ⟨ha1, (hadd a).2.2.2.2.1.symm ▸ ha2, (hadd a).2.2.2.2.2.symm ▸ ha3⟩
    have hR_sub : R ⊆ insert none (some '' S) := by
      rintro (_ | i) hi
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, rfl⟩
    calc (cyclePlusPendant 5).dualGeneralPositionNumber
        = R.ncard := hRcard.symm
      _ ≤ (insert none (some '' S)).ncard := Set.ncard_le_ncard hR_sub (Set.toFinite _)
      _ ≤ (some '' S).ncard + 1 := Set.ncard_insert_le _ _
      _ = S.ncard + 1 := by rw [Set.ncard_image_of_injective _ (Option.some_injective _)]
      _ ≤ 3 := by omega
  · let R : Finset (Option (Fin 5)) := {none, some 2, some 3}
    have hRcard : R.card = 3 := by decide
    have hn23 : ∀ k : Fin 5, k = 2 ∨ k = 3 → (cyclePlusPendant 5).edist none (some k) = 3 := by
      rintro k (rfl | rfl)
      · have h02 : (cycleGraph 5).edist 0 2 = 2 := by
          simpa using edist_cycleGraph_add_nat (n := 5) (by omega) (d := 2) (by omega) 0
        rw [edist_cyclePlusPendant_none_some (by omega) 2,
          show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, h02]; rfl
      · have h03 : (cycleGraph 5).edist 0 3 = 2 := by
          rw [SimpleGraph.edist_comm]
          simpa using edist_cycleGraph_add_nat (n := 5) (by omega) (d := 2) (by omega) 3
        rw [edist_cyclePlusPendant_none_some (by omega) 3,
          show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, h03]; rfl
    have hnone_pos : ∀ k : Fin 5, k = 2 ∨ k = 3 →
        (cyclePlusPendant 5).IsPositionable (R : Set (Option (Fin 5))) none (some k) := by
      intro k hk
      rw [isPositionable_iff_walk]
      intro p hlen x hx hxR
      have hsum := edist_add_edist_eq_of_mem_support_shortest hlen hx
      have hx' : x = none ∨ x = some 2 ∨ x = some 3 := by simpa [R] using hxR
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases hk with rfl | rfl
        · exact Or.inr rfl
        · have h23 : (cyclePlusPendant 5).edist (some 2) (some 3) = 1 :=
            edist_eq_one_iff_adj.mpr (by decide)
          rw [hn23 2 (Or.inl rfl), h23, hn23 3 (Or.inr rfl)] at hsum; cases hsum
      · rcases hk with rfl | rfl
        · have h32 : (cyclePlusPendant 5).edist (some 3) (some 2) = 1 :=
            edist_eq_one_iff_adj.mpr (by decide)
          rw [hn23 3 (Or.inr rfl), h32, hn23 2 (Or.inl rfl)] at hsum; cases hsum
        · exact Or.inr rfl
    have hpos_symm : ∀ {u v : Option (Fin 5)},
        (cyclePlusPendant 5).IsPositionable (R : Set (Option (Fin 5))) u v →
        (cyclePlusPendant 5).IsPositionable (R : Set (Option (Fin 5))) v u := by
      intro u v huv
      rw [isPositionable_iff_walk] at huv ⊢
      intro p hlen x hx hxR
      exact (huv p.reverse (by simpa [SimpleGraph.edist_comm] using hlen) x
        (by simpa using hx) hxR).symm
    have hgp : (cyclePlusPendant 5).IsGeneralPositionSet (R : Set (Option (Fin 5))) := by
      intro u v hu hv
      have hu' : u = none ∨ u = some 2 ∨ u = some 3 := by simpa [R] using hu
      have hv' : v = none ∨ v = some 2 ∨ v = some 3 := by simpa [R] using hv
      rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
      · exact isPositionable_self _ _ _
      · exact hnone_pos 2 (Or.inl rfl)
      · exact hnone_pos 3 (Or.inr rfl)
      · exact hpos_symm (hnone_pos 2 (Or.inl rfl))
      · exact isPositionable_self _ _ _
      · exact Adj.isPositionable (by decide) _
      · exact hpos_symm (hnone_pos 3 (Or.inr rfl))
      · exact Adj.isPositionable (by decide) _
      · exact isPositionable_self _ _ _
    have hconv : PaperLib.SimpleGraph.IsConvexSet (cyclePlusPendant 5)
        ((R : Set (Option (Fin 5)))ᶜ) := by
      have hc5 : PaperLib.SimpleGraph.IsConvexSet (cycleGraph 5) ({0, 1, 4} : Set (Fin 5)) := by
        let shift : cycleGraph 5 ≃g cycleGraph 5 :=
          { toFun := fun x ↦ x + 1
            invFun := fun x ↦ x - 1
            left_inv := fun x ↦ by simp
            right_inv := fun x ↦ by simp
            map_rel_iff' := by simp [cycleGraph_adj] }
        have hpre : shift ⁻¹' ({0, 1, 2} : Set (Fin 5)) = ({0, 1, 4} : Set (Fin 5)) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, shift,
            RelIso.coe_fn_mk]
          fin_cases x <;> decide
        rw [← hpre]
        exact (PaperLib.SimpleGraph.Iso.isConvexSet_preimage_iff shift).mpr
          PaperLib.SimpleGraph.isConvexSet_cycleGraph_five_zero_one_two
      rw [PaperLib.SimpleGraph.isConvexSet_iff_edist_add_edist]
      intro u v hu hv _ z hsum
      have hcompl : ∀ w : Option (Fin 5), w ∈ (R : Set (Option (Fin 5)))ᶜ →
          ∃ i ∈ ({0, 1, 4} : Set (Fin 5)), w = some i := by
        rintro (_ | i) hw
        · simp [R] at hw
        · refine ⟨i, ?_, rfl⟩
          simp only [R, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff, Option.some_ne_none, Option.some.injEq,
            false_or, not_or] at hw
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hw.1
          · exact absurd rfl hw.2
          · exact Or.inr (Or.inr rfl)
      obtain ⟨i, hi, rfl⟩ := hcompl u hu
      obtain ⟨j, hj, rfl⟩ := hcompl v hv
      have h0_le : ∀ m ∈ ({0, 1, 4} : Set (Fin 5)), (cycleGraph 5).edist 0 m ≤ 1 := by
        rintro m (rfl | rfl | rfl)
        · simp
        · exact (edist_eq_one_iff_adj.mpr (by decide)).le
        · exact (edist_eq_one_iff_adj.mpr (by decide)).le
      have hij_le : (cyclePlusPendant 5).edist (some i) (some j) ≤ 2 := by
        rw [edist_cyclePlusPendant_some_some]
        calc (cycleGraph 5).edist i j
            ≤ (cycleGraph 5).edist i 0 + (cycleGraph 5).edist 0 j :=
              SimpleGraph.edist_triangle (v := (0 : Fin 5))
          _ = (cycleGraph 5).edist 0 i + (cycleGraph 5).edist 0 j := by rw [SimpleGraph.edist_comm]
          _ ≤ 1 + 1 := add_le_add (h0_le i hi) (h0_le j hj)
          _ = 2 := by decide
      rcases z with _ | k
      · rw [SimpleGraph.edist_comm (u := some i), edist_cyclePlusPendant_none_some (by omega) i,
          edist_cyclePlusPendant_none_some (by omega) j] at hsum
        have hed_le2 : 1 + (cycleGraph 5).edist ⟨0, by omega⟩ i +
            (1 + (cycleGraph 5).edist ⟨0, by omega⟩ j) ≤ 2 := hsum ▸ hij_le
        have hiz : (cycleGraph 5).edist ⟨0, by omega⟩ i = 0 := by
          by_contra hne
          have h1 : 1 ≤ (cycleGraph 5).edist ⟨0, by omega⟩ i :=
            Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
          have h3 : (3 : ℕ∞) ≤ 1 + (cycleGraph 5).edist ⟨0, by omega⟩ i +
              (1 + (cycleGraph 5).edist ⟨0, by omega⟩ j) :=
            calc (3 : ℕ∞) = 1 + 1 + (1 + 0) := by decide
              _ ≤ _ := add_le_add (add_le_add le_rfl h1) (add_le_add le_rfl bot_le)
          exact absurd (h3.trans hed_le2) (by decide)
        have hi0 : i = 0 := (edist_eq_zero_iff.mp hiz).symm
        subst hi0
        have hjz : (cycleGraph 5).edist ⟨0, by omega⟩ j = 0 := by
          by_contra hne
          have h1 : 1 ≤ (cycleGraph 5).edist ⟨0, by omega⟩ j :=
            Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
          have h3 : (3 : ℕ∞) ≤ 1 + (cycleGraph 5).edist ⟨0, by omega⟩ 0 +
              (1 + (cycleGraph 5).edist ⟨0, by omega⟩ j) :=
            calc (3 : ℕ∞) = 1 + 0 + (1 + 1) := by decide
              _ ≤ _ := add_le_add (add_le_add le_rfl bot_le) (add_le_add le_rfl h1)
          exact absurd (h3.trans hed_le2) (by decide)
        have hj0 : j = 0 := (edist_eq_zero_iff.mp hjz).symm
        subst hj0
        simp at hsum
      · rw [edist_cyclePlusPendant_some_some, edist_cyclePlusPendant_some_some,
          edist_cyclePlusPendant_some_some] at hsum
        have hk : k ∈ ({0, 1, 4} : Set (Fin 5)) :=
          (PaperLib.SimpleGraph.isConvexSet_iff_edist_add_edist.mp hc5)
            hi hj (preconnected_cycleGraph i j) k hsum
        simp only [R, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff, Option.some_ne_none, Option.some.injEq,
          false_or, not_or]
        rcases hk with rfl | rfl | rfl <;> decide
    have hdual : (cyclePlusPendant 5).IsDualGeneralPositionSet (R : Set (Option (Fin 5))) :=
      isDualGeneralPositionSet_iff_isGeneralPositionSet_and_isConvexSet_compl.mpr ⟨hgp, hconv⟩
    simpa [hRcard] using hdual.card_le_dualGeneralPositionNumber

/-- Exact evaluation for all `6 ≤ n` (`cyclePlusPendant n`):
`(cyclePlusPendant n).dualGeneralPositionNumber = 1`. -/
theorem dualGeneralPositionNumber_cyclePlusPendant_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    (cyclePlusPendant n).dualGeneralPositionNumber = 1 := by
  have _ : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨R, hR, hRcard⟩ := (cyclePlusPendant n).exists_isDualGeneralPositionSet_ncard_eq
    let S : Set (Fin n) := some ⁻¹' R
    have hS : (cycleGraph n).IsDualGeneralPositionSet S :=
      IsDualGeneralPositionSet.preimage_of_edist_eq (cyclePlusPendantCycleEmb n).toHom
        (Option.some_injective _) (fun i j ↦ (edist_cyclePlusPendant_some_some n i j).symm) hR
    have fin_ne_1 : (1 : Fin n) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      change (Fin.ofNat n 1).val = (Fin.ofNat n 0).val at hv
      rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hv
      omega
    have fin_ne_2 : (2 : Fin n) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      change (Fin.ofNat n 2).val = (Fin.ofNat n 0).val at hv
      rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hv
      omega
    have hstep_ne : ∀ y : Fin n, y ≠ y + 1 ∧ y ≠ y - 1 ∧ y ≠ y + 2 ∧ y ≠ y - 2 := by
      intro y
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; exact fin_ne_1 (by calc (1 : Fin n) = (y + 1) - y := by abel
          _ = y - y := by rw [← h]
          _ = 0 := sub_self _)
      · intro h; exact fin_ne_1 (by calc (1 : Fin n) = y - (y - 1) := by abel
          _ = y - y := by rw [← h]
          _ = 0 := sub_self _)
      · intro h; exact fin_ne_2 (by
          calc (2 : Fin n) = (y + 2) - y := by rw [← fin_one_add_one]; abel
            _ = y - y := by rw [← h]
            _ = 0 := sub_self _)
      · intro h; exact fin_ne_2 (by
          calc (2 : Fin n) = y - (y - 2) := by rw [← fin_one_add_one]; abel
            _ = y - y := by rw [← h]
            _ = 0 := sub_self _)
    have hS_empty : S = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hxS
      have hnb : (x - 1 ∈ S ∧ x + 1 ∉ S) ∨ (x + 1 ∈ S ∧ x - 1 ∉ S) := by
        obtain ⟨p, hlen, hxsup⟩ := walk2_cycleGraph (by omega : 4 ≤ n) (a := x - 1)
          (b := x) (c := x + 1) (by abel) (by abel)
        by_cases hm : x - 1 ∈ S <;> by_cases hp : x + 1 ∈ S
        · rcases (isPositionable_iff_walk.mp (hS.1 hm hp)) p hlen x hxsup hxS with h | h
          · exact False.elim ((hstep_ne x).2.1 h)
          · exact False.elim ((hstep_ne x).1 h)
        · exact Or.inl ⟨hm, hp⟩
        · exact Or.inr ⟨hp, hm⟩
        · rcases (isPositionable_iff_walk.mp (hS.2 hm hp)) p hlen x hxsup hxS with h | h
          · exact False.elim ((hstep_ne x).2.1 h)
          · exact False.elim ((hstep_ne x).1 h)
      rcases hnb with ⟨hm, hp⟩ | ⟨hp, hm⟩
      · have hm2 : x - 2 ∉ S := by
          intro hm2
          obtain ⟨p, hlen, hxsup⟩ := walk2_cycleGraph (by omega : 4 ≤ n) (a := x - 2)
            (b := x - 1) (c := x) (by rw [← fin_one_add_one]; abel) (by abel)
          rcases (isPositionable_iff_walk.mp (hS.1 hm2 hxS)) p hlen (x - 1) hxsup hm with h | h
          · exact (hstep_ne (x - 1)).2.1 (by
              calc x - 1 = x - 2 := h
                _ = (x - 1) - 1 := by rw [← fin_one_add_one]; abel)
          · exact (hstep_ne x).2.1 h.symm
        obtain ⟨p, hlen, _, hxsup⟩ := walk3_cycleGraph hn (a := x - 2) (b := x - 1)
          (c := x) (d := x + 1) (by rw [← fin_one_add_one]; abel) (by abel) (by abel)
        rcases (isPositionable_iff_walk.mp (hS.2 hm2 hp)) p hlen x hxsup hxS with h | h
        · exact (hstep_ne x).2.2.2 h
        · exact (hstep_ne x).1 h
      · have hp2 : x + 2 ∉ S := by
          intro hp2
          obtain ⟨p, hlen, hxsup⟩ := walk2_cycleGraph (by omega : 4 ≤ n) (a := x)
            (b := x + 1) (c := x + 2) rfl (by rw [← fin_one_add_one]; abel)
          rcases (isPositionable_iff_walk.mp (hS.1 hxS hp2)) p hlen (x + 1) hxsup hp with h | h
          · exact (hstep_ne x).1 h.symm
          · exact (hstep_ne (x + 1)).1 (by
              calc x + 1 = x + 2 := h
                _ = (x + 1) + 1 := by rw [← fin_one_add_one]; abel)
        obtain ⟨p, hlen, hxsup, _⟩ := walk3_cycleGraph hn (a := x - 1) (b := x)
          (c := x + 1) (d := x + 2) (by abel) rfl (by rw [← fin_one_add_one]; abel)
        rcases (isPositionable_iff_walk.mp (hS.2 hm hp2)) p hlen x hxsup hxS with h | h
        · exact (hstep_ne x).2.1 h
        · exact (hstep_ne x).2.2.1 h
    have hR_sub : R ⊆ {none} := by
      rintro (_ | i) hi
      · rfl
      · exact False.elim (hS_empty.subset hi)
    rw [← hRcard]
    exact (Set.ncard_le_ncard hR_sub (Set.toFinite _)).trans (by simp)
  · have hsub : ({none} : Set (Option (Fin n))) ⊆ (cyclePlusPendant n).simplicialVerts := by
      rw [simplicialVerts_cyclePlusPendant (by omega)]
    have hdual : (cyclePlusPendant n).IsDualGeneralPositionSet ({none} : Set (Option (Fin n))) :=
      isDualGeneralPositionSet_of_subset_simplicialVerts hsub
    simpa using hdual.ncard_le_dualGeneralPositionNumber

/-- Counterexample to `gp_d(C_{2k+1}^+) = 3` for all `3 ≤ k`: `gp_d(C_{2k+1}^+) = 1 ≠ 3`. -/
theorem dualGeneralPositionNumber_cyclePlusPendant_odd_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (cyclePlusPendant (2 * k + 1)).dualGeneralPositionNumber = 1 ∧
      (cyclePlusPendant (2 * k + 1)).dualGeneralPositionNumber ≠ 3 := by
  have h1 := dualGeneralPositionNumber_cyclePlusPendant_of_six_le (n := 2 * k + 1) (by omega)
  exact ⟨h1, by omega⟩

/-- Concrete counterexample witness $C_7^+$: `gp_d(C_7^+) = 1 ≠ 3`. -/
theorem dualGeneralPositionNumber_cyclePlusPendant_seven :
    (cyclePlusPendant 7).dualGeneralPositionNumber = 1 ∧
      (cyclePlusPendant 7).dualGeneralPositionNumber ≠ 3 :=
  dualGeneralPositionNumber_cyclePlusPendant_odd_of_three_le (k := 3) (le_refl 3)


end CyclePlusPendantAndIncomparability

end Papers.arxiv_2408_15951
