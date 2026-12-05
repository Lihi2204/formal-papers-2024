module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Kaymakov, D. S. Malyshev, "Efficient
   search of a minimum tree on points in a space with the $l_1$-norm", arXiv:2412.08584,
   https://arxiv.org/abs/2412.08584. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08584.DomTreeBase
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Multi-Level Deletions-Only Dominance Tree (`arXiv:2412.08584`)

This module builds the general $(k + 2)$-dimensional deletions-only dominance reporting tree
`DomTree n k` (for all $k \ge 0$, i.e. dimension $d = k + 2 \ge 2$) on top of `DomTree1 n` via
the generic balanced range-tree layer `RangeLayer n Assoc`, supporting Section 3.2
(`main.tex:187–215`) unconditionally under standard Lean axioms.

## Main definitions

* `RangeLayer`: one level of a static-skeleton range tree with arbitrary associated structure.
* `DomTree`: `(k + 2)`-dimensional deletions-only dominance tree over `Fin n`.
* `buildDomTree`, `queryDomTree`, `deleteDomTree`: `TimeM ℕ` build, reporting, and deletion.

## Main results

* `buildDomTree_valid`, `buildDomTree_height`, `buildDomTree_time_le`: build correctness,
  uniform logarithmic height `≤ Nat.clog 2 xs.length`, and $O(m (\log m + 1)^{k+1})$ build time.
* `queryDomTree_spec`, `queryDomTree_time_le`: exact duplicate-free dominance reporting and
  $O((H + 1)^{k+1} + K (H + 1))$ query time.
* `deleteDomTree_valid`, `deleteDomTree_height`, `deleteDomTree_time_le`: exact deletion
  correctness, height preservation, and $O((H + 1)^{k+1})$ worst-case deletion time.
-/

public section

namespace Papers.arxiv_2412_08584

open Cslib.Algorithms.Lean (TimeM)

/-! ### Generic range-tree layer (`RangeLayer`) -/

/-- One level of a static-skeleton range tree ordered by `(x0 p, p.1)`, storing an associated
structure of type `Assoc` at every leaf and internal node. -/
inductive RangeLayer (n : ℕ) (Assoc : Type) : Type
  /-- Empty layer. -/
  | empty
  /-- Single point leaf storing its `x0`-coordinate and 1-point associated structure. -/
  | leaf (elem : Fin n) (x0 : ℝ) (assoc : Assoc)
  /-- Internal node storing `minX0`, `maxKey`, `splitKey`, and associated structure over its full
  canonical subset. -/
  | node (minX0 : ℝ) (maxKey splitKey : ℝ × ℕ) (assoc : Assoc)
      (left right : RangeLayer n Assoc)

namespace RangeLayer

/-- Height of the outer binary tree in a `RangeLayer`. -/
def height {n : ℕ} {Assoc : Type} : RangeLayer n Assoc → ℕ
  | empty => 0
  | leaf _ _ _ => 0
  | node _ _ _ _ l r => max l.height r.height + 1

/-- Minimum `x0`-coordinate stored at the root of a `RangeLayer`. -/
def minX0 {n : ℕ} {Assoc : Type} : RangeLayer n Assoc → ℝ
  | empty => 0
  | leaf _ a _ => a
  | node mn _ _ _ _ _ => mn

/-- Maximum lexicographic key `(x0, idx)` stored at the root of a `RangeLayer`. -/
def maxKey {n : ℕ} {Assoc : Type} : RangeLayer n Assoc → ℝ × ℕ
  | empty => (0, 0)
  | leaf p a _ => (a, p.1)
  | node _ mx _ _ _ _ => mx

/-- Validity invariant of a `RangeLayer` parametrized by an associated-structure invariant
`AssocValid S A a`. -/
def Valid {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ)
    (AssocValid : Finset (Fin n) → Finset (Fin n) → Assoc → Prop) :
    Finset (Fin n) → Finset (Fin n) → RangeLayer n Assoc → Prop
  | S, _, empty => S = ∅
  | S, A, leaf p a assoc =>
      S = {p} ∧ a = x0 p ∧ AssocValid {p} A assoc
  | S, A, node mn mx sk assoc l r =>
      ∃ SL SR : Finset (Fin n),
        S = SL ∪ SR ∧ SL.Nonempty ∧ SR.Nonempty ∧ Disjoint SL SR ∧
        l.Valid x0 AssocValid SL A ∧ r.Valid x0 AssocValid SR A ∧
        AssocValid (SL ∪ SR) A assoc ∧
        mn = l.minX0 ∧ mx = r.maxKey ∧ sk = l.maxKey ∧
        ∀ p ∈ SL, ∀ q ∈ SR, lexLTPair (x0 p, p.1) (x0 q, q.1)

/-- Uniform height bound `H` on every associated structure inside a `RangeLayer`. -/
def AssocHeightLe {n : ℕ} {Assoc : Type} (AssocH : ℕ → Assoc → Prop) (H : ℕ) :
    RangeLayer n Assoc → Prop
  | empty => True
  | leaf _ _ assoc => AssocH H assoc
  | node _ _ _ assoc l r => AssocH H assoc ∧ l.AssocHeightLe AssocH H ∧ r.AssocHeightLe AssocH H

private theorem valid_minX0 {n : ℕ} {Assoc : Type} {x0 : Fin n → ℝ}
    {AV : Finset (Fin n) → Finset (Fin n) → Assoc → Prop}
    {S A : Finset (Fin n)} {t : RangeLayer n Assoc}
    (hv : t.Valid x0 AV S A) (hne : S.Nonempty) :
    (∃ p ∈ S, x0 p = t.minX0) ∧ ∀ p ∈ S, t.minX0 ≤ x0 p := by
  induction t generalizing S with
  | empty =>
    simp only [Valid] at hv
    exact absurd hv hne.ne_empty
  | leaf p a assoc =>
    obtain ⟨rfl, rfl, -⟩ := hv
    exact ⟨⟨p, Finset.mem_singleton_self p, rfl⟩, fun q hq => by
      rw [Finset.mem_singleton.mp hq]; exact le_rfl⟩
  | node mn mx sk assoc l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, -, hvL, hvR, -, rfl, -, -, hord⟩ := hv
    obtain ⟨⟨pL, hpL, hminL⟩, hleL⟩ := ihL hvL hSL
    refine ⟨⟨pL, Finset.mem_union_left SR hpL, hminL⟩, fun q hq => ?_⟩
    rcases Finset.mem_union.mp hq with hqL | hqR
    · exact hleL q hqL
    · exact hminL ▸ lexLTPair_fst_le (hord pL hpL q hqR)

private theorem valid_maxKey {n : ℕ} {Assoc : Type} {x0 : Fin n → ℝ}
    {AV : Finset (Fin n) → Finset (Fin n) → Assoc → Prop}
    {S A : Finset (Fin n)} {t : RangeLayer n Assoc}
    (hv : t.Valid x0 AV S A) (hne : S.Nonempty) :
    (∃ p ∈ S, (x0 p, p.1) = t.maxKey) ∧ ∀ p ∈ S, lexLEPair (x0 p, p.1) t.maxKey := by
  induction t generalizing S with
  | empty =>
    simp only [Valid] at hv
    exact absurd hv hne.ne_empty
  | leaf p a assoc =>
    obtain ⟨rfl, rfl, -⟩ := hv
    exact ⟨⟨p, Finset.mem_singleton_self p, rfl⟩, fun q hq => by
      rw [Finset.mem_singleton.mp hq]; exact lexLEPair_refl _⟩
  | node mn mx sk assoc l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, -, hvL, hvR, -, -, rfl, -, hord⟩ := hv
    obtain ⟨⟨pR, hpR, hmaxR⟩, hleR⟩ := ihR hvR hSR
    refine ⟨⟨pR, Finset.mem_union_right SL hpR, hmaxR⟩, fun q hq => ?_⟩
    rcases Finset.mem_union.mp hq with hqL | hqR
    · have hlt := hord q hqL pR hpR
      rw [hmaxR] at hlt
      exact lexLEPair_of_lexLTPair hlt
    · exact hleR q hqR

/-- Build a `RangeLayer` from a list strictly sorted in `(x0 p, p.1)`. -/
noncomputable def buildSorted {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ)
    (buildAssoc : List (Fin n) → TimeM ℕ Assoc) (xs : List (Fin n)) :
    TimeM ℕ (RangeLayer n Assoc) :=
  match xs with
  | [] => ⟨.empty, 1⟩
  | [p] => do
      TimeM.tick 1
      let a ← buildAssoc [p]
      pure (.leaf p (x0 p) a)
  | a :: b :: rest =>
      let ys := a :: b :: rest
      let half := ys.length / 2
      do
        TimeM.tick (ys.length + 1)
        let assoc ← buildAssoc ys
        let tL ← buildSorted x0 buildAssoc (ys.take half)
        let tR ← buildSorted x0 buildAssoc (ys.drop half)
        pure (.node tL.minX0 tR.maxKey tL.maxKey assoc tL tR)
termination_by xs.length
decreasing_by
  · simp
    omega
  · simp
    omega

/-- Build a `RangeLayer` from an arbitrary list by sorting on `(x0 p, p.1)` first. -/
noncomputable def build {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ)
    (buildAssoc : List (Fin n) → TimeM ℕ Assoc) (xs : List (Fin n)) :
    TimeM ℕ (RangeLayer n Assoc) := do
  let sorted ← mergeSortTime (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1)) xs
  buildSorted x0 buildAssoc sorted

private theorem buildSorted_valid {n : ℕ} {Assoc : Type} {x0 : Fin n → ℝ}
    {AV : Finset (Fin n) → Finset (Fin n) → Assoc → Prop}
    {buildAssoc : List (Fin n) → TimeM ℕ Assoc}
    (hAV_mono : ∀ {S A₁ A₂ a}, AV S A₁ a → (∀ p ∈ S, p ∈ A₁ ↔ p ∈ A₂) → AV S A₂ a)
    (hbuildA : ∀ ys : List (Fin n), ys.Nodup → AV ys.toFinset ys.toFinset (buildAssoc ys).ret)
    (xs : List (Fin n))
    (hord : xs.Pairwise (fun a b => lexLTPair (x0 a, a.1) (x0 b, b.1))) :
    (buildSorted x0 buildAssoc xs).ret.Valid x0 AV xs.toFinset xs.toFinset := by
  have hgen : ∀ (ys : List (Fin n)) (A : Finset (Fin n)),
      ys.Pairwise (fun a b => lexLTPair (x0 a, a.1) (x0 b, b.1)) →
      ys.toFinset ⊆ A →
      (buildSorted x0 buildAssoc ys).ret.Valid x0 AV ys.toFinset A := by
    intro ys
    fun_induction buildSorted x0 buildAssoc ys with
    | case1 =>
      intro A _ _
      simp [Valid]
    | case2 p =>
      intro A _ hsub
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq] at hsub ⊢
      have hA1 := hbuildA [p] (List.nodup_singleton p)
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hA1
      refine ⟨rfl, rfl, hAV_mono hA1 fun z hz => ?_⟩
      rw [Finset.mem_singleton.mp hz]
      exact ⟨fun _ => hsub (Finset.mem_singleton_self p), fun _ => Finset.mem_singleton_self p⟩
    | case3 a b rest ys half ihL ihR =>
      intro A hpw hsub
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      change ys.Pairwise (fun a b => lexLTPair (x0 a, a.1) (x0 b, b.1)) at hpw
      change ys.toFinset ⊆ A at hsub
      change (node _ _ _ _ _ _).Valid x0 AV ys.toFinset A
      have hnod : ys.Nodup :=
        List.Pairwise.imp (fun {u v} hlt => fun (heq : u = v) =>
          lexLTPair_not_le hlt (heq ▸ lexLEPair_refl _)) hpw
      have hsplit : ys = ys.take half ++ ys.drop half := (List.take_append_drop half ys).symm
      rw [hsplit, List.pairwise_append] at hpw
      have hsubL : (ys.take half).toFinset ⊆ A := fun p hp =>
        hsub (List.mem_toFinset.mpr (hsplit ▸ List.mem_append_left _ (List.mem_toFinset.mp hp)))
      have hsubR : (ys.drop half).toFinset ⊆ A := fun p hp =>
        hsub (List.mem_toFinset.mpr (hsplit ▸ List.mem_append_right _ (List.mem_toFinset.mp hp)))
      have hlenL : 0 < (ys.take half).length := by simp [ys, half]
      have hlenR : 0 < (ys.drop half).length := by simp [ys, half]; omega
      have hneL : (ys.take half).toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hlenL
        exact ⟨x, List.mem_toFinset.mpr hx⟩
      have hneR : (ys.drop half).toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hlenR
        exact ⟨x, List.mem_toFinset.mpr hx⟩
      have hdisj : Disjoint (ys.take half).toFinset (ys.drop half).toFinset := by
        rw [Finset.disjoint_left]
        intro p hpL hpR
        exact lexLTPair_not_le
          (hpw.2.2 p (List.mem_toFinset.mp hpL) p (List.mem_toFinset.mp hpR)) (lexLEPair_refl _)
      have hunion : ys.toFinset = (ys.take half).toFinset ∪ (ys.drop half).toFinset := by
        conv_lhs => rw [hsplit]
        exact List.toFinset_append
      have hassoc : AV ys.toFinset A (buildAssoc ys).ret :=
        hAV_mono (hbuildA ys hnod) fun z hz => ⟨fun _ => hsub hz, fun _ => hz⟩
      rw [hunion] at hassoc
      exact ⟨(ys.take half).toFinset, (ys.drop half).toFinset, hunion, hneL, hneR, hdisj,
        ihL A hpw.1 hsubL, ihR A hpw.2.1 hsubR, hassoc, rfl, rfl, rfl, fun p hp q hq =>
          hpw.2.2 p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq)⟩
  exact hgen xs xs.toFinset hord Finset.Subset.rfl

private theorem buildSorted_height {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ)
    (buildAssoc : List (Fin n) → TimeM ℕ Assoc) (xs : List (Fin n)) :
    (buildSorted x0 buildAssoc xs).ret.height ≤ Nat.clog 2 xs.length := by
  fun_induction buildSorted x0 buildAssoc xs with
  | case1 => simp [height]
  | case2 p => simp [TimeM.ret_bind, height]
  | case3 a b rest ys half ihL ihR =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, height]
    change max _ _ + 1 ≤ Nat.clog 2 ys.length
    set m := ys.length
    have hm : 2 ≤ m := by simp [m, ys]
    have hlenL : (ys.take half).length = m / 2 := by simp [m, half]; omega
    have hlenR : (ys.drop half).length = (m + 1) / 2 := by simp [m, half]; omega
    rw [hlenL] at ihL
    rw [hlenR] at ihR
    have h1 := clog2_floor_half_le hm
    have h2 := clog2_ceil_half_le hm
    omega

private theorem buildSorted_assocHeightLe {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ)
    {AssocH : ℕ → Assoc → Prop} (hMono : ∀ {h₁ h₂ a}, h₁ ≤ h₂ → AssocH h₁ a → AssocH h₂ a)
    {buildAssoc : List (Fin n) → TimeM ℕ Assoc}
    (hbuildH : ∀ ys : List (Fin n), AssocH (Nat.clog 2 ys.length) (buildAssoc ys).ret)
    (xs : List (Fin n)) {H : ℕ} (hH : Nat.clog 2 xs.length ≤ H) :
    (buildSorted x0 buildAssoc xs).ret.AssocHeightLe AssocH H := by
  fun_induction buildSorted x0 buildAssoc xs generalizing H with
  | case1 => trivial
  | case2 p =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, AssocHeightLe]
    exact hMono hH (hbuildH [p])
  | case3 a b rest ys half ihL ihR =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, AssocHeightLe]
    change Nat.clog 2 ys.length ≤ H at hH
    have hL : Nat.clog 2 (ys.take half).length ≤ H :=
      (Nat.clog_mono_right 2 (by simp [ys, half])).trans hH
    have hR : Nat.clog 2 (ys.drop half).length ≤ H :=
      (Nat.clog_mono_right 2 (by simp [ys, half])).trans hH
    exact ⟨hMono hH (hbuildH ys), ihL hL, ihR hR⟩

private theorem buildSorted_time_le {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ)
    {buildAssoc : List (Fin n) → TimeM ℕ Assoc} {r C : ℕ}
    (hbuildT : ∀ ys : List (Fin n),
      (buildAssoc ys).time ≤ C * ys.length * (Nat.clog 2 ys.length + 1) ^ r + C)
    (xs : List (Fin n)) :
    (buildSorted x0 buildAssoc xs).time ≤
      (2 * C + 2) * xs.length * (Nat.clog 2 xs.length + 1) ^ (r + 1) + 1 := by
  have haux : ∀ ys : List (Fin n), 1 ≤ ys.length →
      (buildSorted x0 buildAssoc ys).time ≤
        (2 * C + 2) * ys.length * (Nat.clog 2 ys.length + 1) ^ (r + 1) := by
    intro ys
    fun_induction buildSorted x0 buildAssoc ys with
    | case1 => intro h; simp at h
    | case2 p =>
      intro _
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_singleton,
        Nat.clog_one_right, zero_add, one_pow, mul_one]
      have h1 := hbuildT [p]
      simp only [List.length_singleton, Nat.clog_one_right, zero_add, one_pow, mul_one] at h1
      omega
    | case3 a b rest ys half ihL ihR =>
      intro _
      change _ ≤ (2 * C + 2) * ys.length * (Nat.clog 2 ys.length + 1) ^ (r + 1)
      set m := ys.length
      have hm : 2 ≤ m := by simp [m, ys]
      set mL := m / 2
      set mR := m - m / 2
      have hlenL : (ys.take half).length = mL := by simp [m, mL, half]; omega
      have hlenR : (ys.drop half).length = mR := by simp [m, mR, half]
      have hsum : mL + mR = m := by omega
      have hL := ihL (by rw [hlenL]; omega)
      have hR := ihR (by rw [hlenR]; omega)
      rw [hlenL] at hL
      rw [hlenR] at hR
      set h := Nat.clog 2 m
      have hclogL : Nat.clog 2 mL + 1 ≤ h := clog2_floor_half_le hm
      have hclogR : Nat.clog 2 mR + 1 ≤ h := by
        have hmr : mR = (m + 1) / 2 := by omega
        rw [hmr]
        exact le_of_eq (clog2_ceil_half_le hm)
      have hL' : (buildSorted x0 buildAssoc (ys.take half)).time ≤
          (2 * C + 2) * mL * h ^ (r + 1) :=
        hL.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hclogL (r + 1)))
      have hR' : (buildSorted x0 buildAssoc (ys.drop half)).time ≤
          (2 * C + 2) * mR * h ^ (r + 1) :=
        hR.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hclogR (r + 1)))
      have hA : (buildAssoc ys).time ≤ C * m * (h + 1) ^ r + C := hbuildT ys
      have hpow_pos : 1 ≤ (h + 1) ^ r := Nat.one_le_pow r (h + 1) (by omega)
      have hA' : m + 1 + (buildAssoc ys).time ≤ (2 * C + 2) * m * (h + 1) ^ r := by
        have h1 : C ≤ C * m * (h + 1) ^ r := by
          have : 1 ≤ m * (h + 1) ^ r := Nat.mul_pos (by omega) hpow_pos
          calc C = C * 1 := (Nat.mul_one C).symm
            _ ≤ C * (m * (h + 1) ^ r) := Nat.mul_le_mul_left C this
            _ = C * m * (h + 1) ^ r := by ring
        have h2 : m + 1 ≤ 2 * m * (h + 1) ^ r := by
          have : 2 * m ≤ 2 * m * (h + 1) ^ r :=
            Nat.le_mul_of_pos_right (2 * m) hpow_pos
          omega
        have h3 : (2 * C + 2) * m * (h + 1) ^ r =
            C * m * (h + 1) ^ r + C * m * (h + 1) ^ r + 2 * m * (h + 1) ^ r := by ring
        omega
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have hcomb : (2 * C + 2) * mL * h ^ (r + 1) + (2 * C + 2) * mR * h ^ (r + 1) =
          (2 * C + 2) * m * h ^ (r + 1) := by
        calc
          (2 * C + 2) * mL * h ^ (r + 1) + (2 * C + 2) * mR * h ^ (r + 1)
              = (2 * C + 2) * (mL + mR) * h ^ (r + 1) := by ring
          _ = (2 * C + 2) * m * h ^ (r + 1) := by rw [hsum]
      have hkey := pow_add_succ_pow_le h r
      have hfin : (2 * C + 2) * m * h ^ (r + 1) + (2 * C + 2) * m * (h + 1) ^ r ≤
          (2 * C + 2) * m * (h + 1) ^ (r + 1) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ hkey
      omega
  cases xs with
  | nil => simp [buildSorted]
  | cons p ps =>
    have h := haux (p :: ps) (by simp)
    omega

/-- Query a `RangeLayer` for points with `q0 ≤ x0 p`, delegating canonical subtrees to
`queryAssoc`. -/
noncomputable def query {n : ℕ} {Assoc : Type} (q0 : ℝ)
    (queryAssoc : Assoc → List (Fin n) → TimeM ℕ (List (Fin n))) :
    RangeLayer n Assoc → List (Fin n) → TimeM ℕ (List (Fin n))
  | empty, acc => ⟨acc, 1⟩
  | leaf _ a assoc, acc =>
      if realLeBool q0 a then
        do
          TimeM.tick 1
          queryAssoc assoc acc
      else
        ⟨acc, 1⟩
  | node mn mx _ assoc l r, acc =>
      if !realLeBool q0 mx.1 then
        ⟨acc, 1⟩
      else if realLeBool q0 mn then
        do
          TimeM.tick 1
          queryAssoc assoc acc
      else
        do
          TimeM.tick 1
          let acc1 ← query q0 queryAssoc r acc
          query q0 queryAssoc l acc1

/-- Exact reporting specification of `RangeLayer.query`. -/
theorem query_spec {n : ℕ} {Assoc : Type} {x0 : Fin n → ℝ}
    {AV : Finset (Fin n) → Finset (Fin n) → Assoc → Prop}
    {P_tail : Fin n → Prop}
    {queryAssoc : Assoc → List (Fin n) → TimeM ℕ (List (Fin n))}
    (hqA : ∀ {S A a} (_ : AV S A a) (acc : List (Fin n)),
      ∃ res : List (Fin n),
        (queryAssoc a acc).ret = res ++ acc ∧
        res.Nodup ∧
        ∀ p : Fin n, p ∈ res ↔ p ∈ S ∧ p ∈ A ∧ P_tail p)
    {S A : Finset (Fin n)} {t : RangeLayer n Assoc}
    (hv : t.Valid x0 AV S A) (q0 : ℝ) (acc : List (Fin n)) :
    ∃ res : List (Fin n),
      (query q0 queryAssoc t acc).ret = res ++ acc ∧
      res.Nodup ∧
      ∀ p : Fin n, p ∈ res ↔ p ∈ S ∧ p ∈ A ∧ q0 ≤ x0 p ∧ P_tail p := by
  induction t generalizing S acc with
  | empty =>
    simp only [Valid] at hv
    subst hv
    exact ⟨[], by simp [query], List.nodup_nil, fun p => by simp⟩
  | leaf p a assoc =>
    obtain ⟨rfl, rfl, hAV⟩ := hv
    by_cases h0 : q0 ≤ x0 p
    · have hb : realLeBool q0 (x0 p) = true := (realLeBool_eq_true _ _).mpr h0
      obtain ⟨res, hret, hnod, hmem⟩ := hqA hAV acc
      refine ⟨res, by simp [query, hb, TimeM.ret_bind, hret], hnod, fun z => ?_⟩
      rw [hmem]
      simp only [Finset.mem_singleton]
      exact ⟨fun ⟨hz, hA, hP⟩ => ⟨hz, hA, hz ▸ h0, hP⟩, fun ⟨hz, hA, _, hP⟩ => ⟨hz, hA, hP⟩⟩
    · have hb : realLeBool q0 (x0 p) = false := (realLeBool_eq_false _ _).mpr (lt_of_not_ge h0)
      refine ⟨[], by simp [query, hb], List.nodup_nil, fun z => ?_⟩
      simp only [List.not_mem_nil, Finset.mem_singleton, false_iff, not_and]
      rintro rfl _ hle _
      exact h0 hle
  | node mn mx sk assoc l r ihL ihR =>
    have hmn_all := valid_minX0 hv
    have hmx_all := valid_maxKey hv
    obtain ⟨SL, SR, rfl, hSL, hSR, hdisj, hvL, hvR, hAV, rfl, rfl, rfl, -⟩ := hv
    have hne : (SL ∪ SR).Nonempty := hSL.mono Finset.subset_union_left
    have hmn_node := hmn_all hne
    have hmx_node := hmx_all hne
    change (∃ p ∈ SL ∪ SR, x0 p = l.minX0) ∧ ∀ p ∈ SL ∪ SR, l.minX0 ≤ x0 p at hmn_node
    change (∃ p ∈ SL ∪ SR, (x0 p, p.1) = r.maxKey) ∧
      ∀ p ∈ SL ∪ SR, lexLEPair (x0 p, p.1) r.maxKey at hmx_node
    by_cases hmax : q0 ≤ r.maxKey.1
    · have hbmax : realLeBool q0 r.maxKey.1 = true := (realLeBool_eq_true _ _).mpr hmax
      by_cases hmin : q0 ≤ l.minX0
      · have hbmin : realLeBool q0 l.minX0 = true := (realLeBool_eq_true _ _).mpr hmin
        obtain ⟨res, hret, hnod, hmem⟩ := hqA hAV acc
        refine ⟨res, by simp [query, hbmax, hbmin, TimeM.ret_bind, hret], hnod, fun z => ?_⟩
        rw [hmem]
        exact ⟨fun ⟨hzS, hzA, hzP⟩ => ⟨hzS, hzA, hmin.trans (hmn_node.2 z hzS), hzP⟩,
          fun ⟨hzS, hzA, _, hzP⟩ => ⟨hzS, hzA, hzP⟩⟩
      · have hbmin : realLeBool q0 l.minX0 = false :=
          (realLeBool_eq_false _ _).mpr (lt_of_not_ge hmin)
        obtain ⟨resR, hretR, hnodR, hmemR⟩ := ihR hvR acc
        obtain ⟨resL, hretL, hnodL, hmemL⟩ := ihL hvL (resR ++ acc)
        refine ⟨resL ++ resR, ?_, ?_, fun z => ?_⟩
        · simp [query, hbmax, hbmin, TimeM.ret_bind, hretR, hretL, List.append_assoc]
        · rw [List.nodup_append]
          refine ⟨hnodL, hnodR, fun p hpL q hpR hpq => ?_⟩
          subst hpq
          exact Finset.disjoint_left.mp hdisj ((hmemL p).mp hpL).1 ((hmemR p).mp hpR).1
        · rw [List.mem_append, hmemL, hmemR, Finset.mem_union]
          tauto
    · have hbmax : realLeBool q0 r.maxKey.1 = false :=
        (realLeBool_eq_false _ _).mpr (lt_of_not_ge hmax)
      refine ⟨[], by simp [query, hbmax], List.nodup_nil, fun z => ?_⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hzS _ h0 _
      have hle := lexLEPair_fst_le (hmx_node.2 z hzS)
      exact hmax (h0.trans hle)

/-- Time bound for `RangeLayer.query`: if each canonical `queryAssoc` costs at most
`Q_base + Q_out * K`, then `RangeLayer.query` on height `h` costs at most
`(Q_base + 2) * (h + 1) + Q_out * K`. -/
theorem query_time_le {n : ℕ} {Assoc : Type} {x0 : Fin n → ℝ}
    {AV : Finset (Fin n) → Finset (Fin n) → Assoc → Prop}
    {AssocH : ℕ → Assoc → Prop} {H Q_base Q_out : ℕ}
    {queryAssoc : Assoc → List (Fin n) → TimeM ℕ (List (Fin n))}
    (hqT : ∀ {S A a} (_ : AV S A a) (_ : AssocH H a) (acc : List (Fin n)),
      (queryAssoc a acc).time ≤
        Q_base + Q_out * ((queryAssoc a acc).ret.length - acc.length))
    (hqLen : ∀ {S A a} (_ : AV S A a) (acc : List (Fin n)),
      acc.length ≤ (queryAssoc a acc).ret.length)
    {S A : Finset (Fin n)} {t : RangeLayer n Assoc}
    (hv : t.Valid x0 AV S A) (hh : t.AssocHeightLe AssocH H) (q0 : ℝ) (acc : List (Fin n)) :
    (query q0 queryAssoc t acc).time ≤
      (Q_base + 2) * (t.height + 1) +
        Q_out * ((query q0 queryAssoc t acc).ret.length - acc.length) ∧
      acc.length ≤ (query q0 queryAssoc t acc).ret.length := by
  induction t generalizing S acc with
  | empty =>
    simp [query, height]
  | leaf p a assoc =>
    obtain ⟨rfl, rfl, hAV⟩ := hv
    by_cases h0 : q0 ≤ x0 p
    · have hb : realLeBool q0 (x0 p) = true := (realLeBool_eq_true _ _).mpr h0
      have h1 := hqT hAV hh acc
      have h2 := hqLen hAV acc
      simp only [query, hb, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, height]
      omega
    · have hb : realLeBool q0 (x0 p) = false := (realLeBool_eq_false _ _).mpr (lt_of_not_ge h0)
      simp [query, hb, height]
  | node mn mx sk assoc l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, -, hvL, hvR, hAV, rfl, rfl, rfl, hord⟩ := hv
    obtain ⟨hhA, hhL, hhR⟩ := hh
    set h := max l.height r.height
    have hLh : l.height ≤ h := le_max_left _ _
    have hRh : r.height ≤ h := le_max_right _ _
    by_cases hmax : q0 ≤ r.maxKey.1
    · have hbmax : realLeBool q0 r.maxKey.1 = true := (realLeBool_eq_true _ _).mpr hmax
      by_cases hmin : q0 ≤ l.minX0
      · have hbmin : realLeBool q0 l.minX0 = true := (realLeBool_eq_true _ _).mpr hmin
        have h1 := hqT hAV hhA acc
        have h2 := hqLen hAV acc
        simp only [query, hbmax, hbmin, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, height]
        have hmul : Q_base + 2 ≤ (Q_base + 2) * (h + 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
        change 1 + (queryAssoc assoc acc).time ≤
          (Q_base + 2) * (h + 2) + Q_out * ((queryAssoc assoc acc).ret.length - acc.length) ∧ _
        omega
      · have hbmin : realLeBool q0 l.minX0 = false :=
          (realLeBool_eq_false _ _).mpr (lt_of_not_ge hmin)
        simp only [query, hbmax, hbmin, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, height]
        set acc1 := (query q0 queryAssoc r acc).ret
        set acc2 := (query q0 queryAssoc l acc1).ret
        have ⟨htL, hlenL⟩ := ihL hvL hhL acc1
        have ⟨htR, hlenR⟩ := ihR hvR hhR acc
        change acc1.length ≤ acc2.length at hlenL
        change acc.length ≤ acc1.length at hlenR
        change (query q0 queryAssoc l acc1).time ≤
          (Q_base + 2) * (l.height + 1) + Q_out * (acc2.length - acc1.length) at htL
        change (query q0 queryAssoc r acc).time ≤
          (Q_base + 2) * (r.height + 1) + Q_out * (acc1.length - acc.length) at htR
        have hK_split :
            (acc2.length - acc1.length) + (acc1.length - acc.length) = acc2.length - acc.length :=
          by omega
        have hQ_split :
            Q_out * (acc2.length - acc1.length) + Q_out * (acc1.length - acc.length) =
              Q_out * (acc2.length - acc.length) := by
          rw [← Nat.mul_add, hK_split]
        refine ⟨?_, le_trans hlenR hlenL⟩
        change 1 + ((query q0 queryAssoc r acc).time + (query q0 queryAssoc l acc1).time) ≤
          (Q_base + 2) * (h + 2) + Q_out * (acc2.length - acc.length)
        by_cases hqL : q0 ≤ l.maxKey.1
        · have hminR : q0 ≤ r.minX0 := by
            obtain ⟨pL, hpL, hmaxL⟩ := (valid_maxKey hvL hSL).1
            obtain ⟨pR, hpR, hminR⟩ := (valid_minX0 hvR hSR).1
            have h1 : x0 pL = l.maxKey.1 := congrArg Prod.fst hmaxL
            have h2 : x0 pL ≤ x0 pR := lexLTPair_fst_le (hord pL hpL pR hpR)
            linarith
          have htR_fast : (query q0 queryAssoc r acc).time ≤
              1 + Q_base + Q_out * (acc1.length - acc.length) := by
            cases r with
            | empty =>
              simp only [Valid] at hvR
              exact absurd hvR hSR.ne_empty
            | leaf p a assocR =>
              obtain ⟨rfl, rfl, hAVR⟩ := hvR
              have hbR : realLeBool q0 (x0 p) = true := (realLeBool_eq_true _ _).mpr hminR
              have h1 := hqT hAVR hhR acc
              simp only [query, hbR, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
                TimeM.ret_bind, acc1] at h1 ⊢
              omega
            | node mnR mxR skR assocR lR rR =>
              have hbmaxR : realLeBool q0 mxR.1 = true := (realLeBool_eq_true _ _).mpr hmax
              have hbminR : realLeBool q0 mnR = true := (realLeBool_eq_true _ _).mpr hminR
              obtain ⟨_, _, _, _, _, _, _, _, hAVR, _, _, _, _⟩ := hvR
              have h1 := hqT hAVR hhR.1 acc
              simp only [query, hbmaxR, hbminR, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
                TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, acc1] at h1 ⊢
              omega
          have htL' : (query q0 queryAssoc l acc1).time ≤
              (Q_base + 2) * (h + 1) + Q_out * (acc2.length - acc1.length) := by
            have := Nat.mul_le_mul_left (Q_base + 2) (Nat.add_le_add_right hLh 1)
            omega
          have hstep : (Q_base + 2) * (h + 2) = (Q_base + 2) * (h + 1) + (Q_base + 2) := by ring
          omega
        · have hl_lt : l.maxKey.1 < q0 := lt_of_not_ge hqL
          have htL_fast : (query q0 queryAssoc l acc1).time ≤ 1 := by
            cases l with
            | empty => simp [query]
            | leaf p a assocL =>
              have hfalse : realLeBool q0 a = false := (realLeBool_eq_false _ _).mpr hl_lt
              simp [query, hfalse]
            | node mnL mxL skL assocL lL rL =>
              have hfalse : realLeBool q0 mxL.1 = false := (realLeBool_eq_false _ _).mpr hl_lt
              simp [query, hfalse]
          have htR' : (query q0 queryAssoc r acc).time ≤
              (Q_base + 2) * (h + 1) + Q_out * (acc1.length - acc.length) := by
            have := Nat.mul_le_mul_left (Q_base + 2) (Nat.add_le_add_right hRh 1)
            omega
          have hK_le : Q_out * (acc1.length - acc.length) ≤ Q_out * (acc2.length - acc.length) :=
            Nat.mul_le_mul_left Q_out (by omega)
          have hstep : (Q_base + 2) * (h + 2) = (Q_base + 2) * (h + 1) + (Q_base + 2) := by ring
          omega
    · have hbmax : realLeBool q0 r.maxKey.1 = false :=
        (realLeBool_eq_false _ _).mpr (lt_of_not_ge hmax)
      simp only [query, hbmax, Bool.not_false, ↓reduceIte, Nat.sub_self, Nat.mul_zero, add_zero,
        height]
      exact ⟨Nat.mul_pos (by omega) (by omega), le_rfl⟩

/-- Delete a single point `p` from a `RangeLayer`, updating the associated structure at every node
along the root-to-leaf path for `(x0 p, p.1)`. -/
noncomputable def delete {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ) (p : Fin n)
    (deleteAssoc : Assoc → TimeM ℕ Assoc) :
    RangeLayer n Assoc → TimeM ℕ (RangeLayer n Assoc)
  | empty => ⟨.empty, 1⟩
  | leaf e a assoc =>
      if e == p then
        do
          TimeM.tick 1
          let assoc' ← deleteAssoc assoc
          pure (.leaf e a assoc')
      else
        ⟨.leaf e a assoc, 1⟩
  | node mn mx sk assoc l r =>
      do
        TimeM.tick 1
        let assoc' ← deleteAssoc assoc
        if lexLePairBool (x0 p, p.1) sk then
          do
            let l' ← delete x0 p deleteAssoc l
            pure (.node mn mx sk assoc' l' r)
        else
          do
            let r' ← delete x0 p deleteAssoc r
            pure (.node mn mx sk assoc' l r')

private theorem delete_minX0 {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ) (p : Fin n)
    (deleteAssoc : Assoc → TimeM ℕ Assoc) (t : RangeLayer n Assoc) :
    (delete x0 p deleteAssoc t).ret.minX0 = t.minX0 := by
  cases t with
  | empty => rfl
  | leaf e a assoc =>
    simp only [delete]
    split_ifs <;> simp [TimeM.ret_bind, minX0]
  | node mn mx sk assoc l r =>
    simp only [delete, TimeM.ret_bind]
    split_ifs <;> simp [minX0]

private theorem delete_maxKey {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ) (p : Fin n)
    (deleteAssoc : Assoc → TimeM ℕ Assoc) (t : RangeLayer n Assoc) :
    (delete x0 p deleteAssoc t).ret.maxKey = t.maxKey := by
  cases t with
  | empty => rfl
  | leaf e a assoc =>
    simp only [delete]
    split_ifs <;> simp [TimeM.ret_bind, maxKey]
  | node mn mx sk assoc l r =>
    simp only [delete, TimeM.ret_bind]
    split_ifs <;> simp [maxKey]

private theorem valid_erase_of_notMem {n : ℕ} {Assoc : Type} {x0 : Fin n → ℝ}
    {AV : Finset (Fin n) → Finset (Fin n) → Assoc → Prop}
    (hAV_erase : ∀ {S A a p}, AV S A a → p ∉ S → AV S (A.erase p) a)
    {S A : Finset (Fin n)} {t : RangeLayer n Assoc} (hv : t.Valid x0 AV S A)
    {p : Fin n} (hp : p ∉ S) :
    t.Valid x0 AV S (A.erase p) := by
  induction t generalizing S with
  | empty => exact hv
  | leaf e a assoc =>
    obtain ⟨rfl, rfl, hAV⟩ := hv
    exact ⟨rfl, rfl, hAV_erase hAV hp⟩
  | node mn mx sk assoc l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, hdisj, hvL, hvR, hAV, hmn, hmx, hsk, hord⟩ := hv
    have hpL : p ∉ SL := fun h => hp (Finset.mem_union_left SR h)
    have hpR : p ∉ SR := fun h => hp (Finset.mem_union_right SL h)
    exact ⟨SL, SR, rfl, hSL, hSR, hdisj, ihL hvL hpL, ihR hvR hpR,
      hAV_erase hAV hp, hmn, hmx, hsk, hord⟩

/-- `RangeLayer.delete` preserves validity with active set `A.erase p`. -/
theorem delete_valid {n : ℕ} {Assoc : Type} {x0 : Fin n → ℝ} {p : Fin n}
    {AV : Finset (Fin n) → Finset (Fin n) → Assoc → Prop}
    {deleteAssoc : Assoc → TimeM ℕ Assoc}
    (hAV_erase : ∀ {S A a q}, AV S A a → q ∉ S → AV S (A.erase q) a)
    (hdelA : ∀ {S A a}, AV S A a → AV S (A.erase p) (deleteAssoc a).ret)
    {S A : Finset (Fin n)} {t : RangeLayer n Assoc} (hv : t.Valid x0 AV S A) :
    (delete x0 p deleteAssoc t).ret.Valid x0 AV S (A.erase p) := by
  induction t generalizing S with
  | empty => exact hv
  | leaf e a assoc =>
    obtain ⟨rfl, rfl, hAV⟩ := hv
    by_cases hep : e = p
    · subst hep
      simp only [delete, beq_self_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨rfl, rfl, hdelA hAV⟩
    · have hbeq : (e == p) = false := beq_false_of_ne hep
      simp only [delete, hbeq, Bool.false_eq_true, ↓reduceIte]
      have hp : p ∉ ({e} : Finset (Fin n)) := by simp [Ne.symm hep]
      exact ⟨rfl, rfl, hAV_erase hAV hp⟩
  | node mn mx sk assoc l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, hdisj, hvL, hvR, hAV, rfl, rfl, rfl, hord⟩ := hv
    by_cases hle : lexLePairBool (x0 p, p.1) l.maxKey
    · simp only [delete, TimeM.ret_bind, hle, ↓reduceIte, TimeM.ret_pure]
      have hpR : p ∉ SR := by
        intro hpR
        obtain ⟨qL, hqL, hmaxL⟩ := (valid_maxKey hvL hSL).1
        have hlt := hord qL hqL p hpR
        rw [hmaxL] at hlt
        exact lexLTPair_not_le hlt ((lexLePairBool_eq_true _ _).mp hle)
      refine ⟨SL, SR, rfl, hSL, hSR, hdisj, ihL hvL, valid_erase_of_notMem hAV_erase hvR hpR,
        hdelA hAV, (delete_minX0 x0 p deleteAssoc l).symm, rfl,
        (delete_maxKey x0 p deleteAssoc l).symm, hord⟩
    · have hle_f : lexLePairBool (x0 p, p.1) l.maxKey = false := Bool.eq_false_iff.mpr hle
      simp only [delete, TimeM.ret_bind, hle_f, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
      have hpL : p ∉ SL := by
        intro hpL
        exact lexLTPair_not_le ((lexLePairBool_eq_false _ _).mp hle_f)
          ((valid_maxKey hvL hSL).2 p hpL)
      refine ⟨SL, SR, rfl, hSL, hSR, hdisj, valid_erase_of_notMem hAV_erase hvL hpL, ihR hvR,
        hdelA hAV, rfl, (delete_maxKey x0 p deleteAssoc r).symm, rfl, hord⟩

/-- `RangeLayer.delete` preserves outer tree height. -/
theorem delete_height {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ) (p : Fin n)
    (deleteAssoc : Assoc → TimeM ℕ Assoc) (t : RangeLayer n Assoc) :
    (delete x0 p deleteAssoc t).ret.height = t.height := by
  induction t with
  | empty => rfl
  | leaf e a assoc =>
    simp only [delete]
    split_ifs <;> simp [height]
  | node mn mx sk assoc l r ihL ihR =>
    simp only [delete, TimeM.ret_bind]
    split_ifs <;> simp [height, ihL, ihR]

/-- `RangeLayer.delete` preserves uniform associated-structure height bounds. -/
theorem delete_assocHeightLe {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ) (p : Fin n)
    {AssocH : ℕ → Assoc → Prop} {H : ℕ} {deleteAssoc : Assoc → TimeM ℕ Assoc}
    (hdelH : ∀ {a}, AssocH H a → AssocH H (deleteAssoc a).ret)
    {t : RangeLayer n Assoc} (hh : t.AssocHeightLe AssocH H) :
    (delete x0 p deleteAssoc t).ret.AssocHeightLe AssocH H := by
  induction t with
  | empty => trivial
  | leaf e a assoc =>
    simp only [delete]
    split_ifs
    · simp only [TimeM.ret_bind, TimeM.ret_pure, AssocHeightLe]
      exact hdelH hh
    · exact hh
  | node mn mx sk assoc l r ihL ihR =>
    obtain ⟨hhA, hhL, hhR⟩ := hh
    simp only [delete, TimeM.ret_bind]
    split_ifs
    · simp only [TimeM.ret_bind, TimeM.ret_pure, AssocHeightLe]
      exact ⟨hdelH hhA, ihL hhL, hhR⟩
    · simp only [TimeM.ret_bind, TimeM.ret_pure, AssocHeightLe]
      exact ⟨hdelH hhA, hhL, ihR hhR⟩

/-- `RangeLayer.delete` runs in time at most `(D_assoc + 1) * (t.height + 1)`. -/
theorem delete_time_le {n : ℕ} {Assoc : Type} (x0 : Fin n → ℝ) (p : Fin n)
    {AssocH : ℕ → Assoc → Prop} {H D_assoc : ℕ}
    {deleteAssoc : Assoc → TimeM ℕ Assoc}
    (hdelT : ∀ {a}, AssocH H a → (deleteAssoc a).time ≤ D_assoc)
    {t : RangeLayer n Assoc} (hh : t.AssocHeightLe AssocH H) :
    (delete x0 p deleteAssoc t).time ≤ (D_assoc + 1) * (t.height + 1) := by
  induction t with
  | empty => simp [delete, height]
  | leaf e a assoc =>
    simp only [delete, height]
    split_ifs
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have := hdelT hh
      omega
    · dsimp only
      omega
  | node mn mx sk assoc l r ihL ihR =>
    obtain ⟨hhA, hhL, hhR⟩ := hh
    have hA := hdelT hhA
    have hL := ihL hhL
    have hR := ihR hhR
    set h := max l.height r.height
    have hLh : l.height ≤ h := le_max_left _ _
    have hRh : r.height ≤ h := le_max_right _ _
    simp only [delete, TimeM.time_bind, TimeM.time_tick, height]
    change 1 + ((deleteAssoc assoc).time + _) ≤ (D_assoc + 1) * (h + 2)
    split_ifs
    · simp only [TimeM.time_bind, TimeM.time_pure]
      have h1 : (D_assoc + 1) * (l.height + 1) ≤ (D_assoc + 1) * (h + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hLh 1)
      have h2 : (D_assoc + 1) * (h + 2) = (D_assoc + 1) * (h + 1) + (D_assoc + 1) := by ring
      omega
    · simp only [TimeM.time_bind, TimeM.time_pure]
      have h1 : (D_assoc + 1) * (r.height + 1) ≤ (D_assoc + 1) * (h + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hRh 1)
      have h2 : (D_assoc + 1) * (h + 2) = (D_assoc + 1) * (h + 1) + (D_assoc + 1) := by ring
      omega

private theorem assocHeightLe_mono {n : ℕ} {Assoc : Type}
    {AssocH : ℕ → Assoc → Prop} {h₁ h₂ : ℕ}
    (hMono : ∀ a, AssocH h₁ a → AssocH h₂ a)
    {t : RangeLayer n Assoc} (hh : t.AssocHeightLe AssocH h₁) :
    t.AssocHeightLe AssocH h₂ := by
  induction t with
  | empty => trivial
  | leaf _ _ assoc => exact hMono assoc hh
  | node _ _ _ assoc l r ihL ihR => exact ⟨hMono assoc hh.1, ihL hh.2.1, ihR hh.2.2⟩

private theorem valid_congr_active {n : ℕ} {Assoc : Type} {x0 : Fin n → ℝ}
    {AV : Finset (Fin n) → Finset (Fin n) → Assoc → Prop}
    (hAV : ∀ {S' A₁ A₂ a}, AV S' A₁ a → (∀ p ∈ S', p ∈ A₁ ↔ p ∈ A₂) → AV S' A₂ a)
    {S A₁ A₂ : Finset (Fin n)} {t : RangeLayer n Assoc}
    (hv : t.Valid x0 AV S A₁) (heq : ∀ p ∈ S, p ∈ A₁ ↔ p ∈ A₂) :
    t.Valid x0 AV S A₂ := by
  induction t generalizing S with
  | empty => exact hv
  | leaf p a assoc =>
    obtain ⟨rfl, rfl, hA⟩ := hv
    exact ⟨rfl, rfl, hAV hA heq⟩
  | node mn mx sk assoc l r ihL ihR =>
    obtain ⟨SL, SR, rfl, hSL, hSR, hdisj, hvL, hvR, hA, hmn, hmx, hsk, hord⟩ := hv
    exact ⟨SL, SR, rfl, hSL, hSR, hdisj,
      ihL hvL fun p hp => heq p (Finset.mem_union_left SR hp),
      ihR hvR fun p hp => heq p (Finset.mem_union_right SL hp),
      hAV hA heq, hmn, hmx, hsk, hord⟩

end RangeLayer

/-! ### General `(k + 2)`-Dimensional Dominance Tree (`DomTree n k`) -/

/-- Deletions-only `(k + 2)`-dimensional dominance reporting tree over `Fin n`. -/
def DomTree (n : ℕ) : ℕ → Type
  | 0 => DomTree1 n
  | k + 1 => RangeLayer n (DomTree n k)

/-- Tail coordinates `Fin (k + 2) → ℝ` obtained by dropping coordinate `0`. -/
@[expose] def tailCoords {n k : ℕ} (coords : Fin n → Fin (k + 3) → ℝ) :
    Fin n → Fin (k + 2) → ℝ :=
  fun p j => coords p j.succ

/-- Tail query vector obtained by dropping coordinate `0`. -/
@[expose] def tailQuery {k : ℕ} (q : Fin (k + 3) → ℝ) : Fin (k + 2) → ℝ :=
  fun j => q j.succ

/-- Structural validity invariant for `DomTree n k`. -/
def DomTree.Valid {n : ℕ} :
    ∀ k : ℕ, (Fin n → Fin (k + 2) → ℝ) → Finset (Fin n) → Finset (Fin n) → DomTree n k → Prop
  | 0, coords, S, A, t =>
      DomTree1.Valid (fun p => coords p 0) (fun p => coords p 1) S A t
  | k + 1, coords, S, A, t =>
      RangeLayer.Valid (fun p => coords p 0) (DomTree.Valid k (tailCoords coords)) S A t

/-- Uniform height bound `H` across the outer tree and every nested associated tree of
`DomTree n k`. -/
def DomTree.HeightLe {n : ℕ} : ∀ k : ℕ, ℕ → DomTree n k → Prop
  | 0, H, t => t.height ≤ H
  | k + 1, H, t => t.height ≤ H ∧ t.AssocHeightLe (DomTree.HeightLe k) H

private theorem DomTree.heightLe_mono {n : ℕ} :
    ∀ (k : ℕ) {h₁ h₂ : ℕ} {t : DomTree n k}, h₁ ≤ h₂ →
      DomTree.HeightLe k h₁ t → DomTree.HeightLe k h₂ t
  | 0, _, _, _, hle, hh => le_trans hh hle
  | k + 1, _, _, _, hle, ⟨hh0, hhA⟩ =>
      ⟨le_trans hh0 hle, RangeLayer.assocHeightLe_mono
        (fun _ ha => DomTree.heightLe_mono k hle ha) hhA⟩

private theorem DomTree.valid_congr_active {n : ℕ} :
    ∀ (k : ℕ) {coords : Fin n → Fin (k + 2) → ℝ} {S A₁ A₂ : Finset (Fin n)} {t : DomTree n k},
      DomTree.Valid k coords S A₁ t →
      (∀ p ∈ S, p ∈ A₁ ↔ p ∈ A₂) →
      DomTree.Valid k coords S A₂ t
  | 0, _, _, _, _, _, hv, heq => DomTree1.valid_congr_active hv heq
  | k + 1, coords, _, _, _, _, hv, heq =>
      RangeLayer.valid_congr_active (AV := DomTree.Valid k (tailCoords coords))
        (fun hA h => DomTree.valid_congr_active k hA h) hv heq

private theorem DomTree.valid_erase_of_notMem {n : ℕ} {k : ℕ}
    {coords : Fin n → Fin (k + 2) → ℝ} {S A : Finset (Fin n)} {t : DomTree n k}
    (hv : DomTree.Valid k coords S A t) {p : Fin n} (hp : p ∉ S) :
    DomTree.Valid k coords S (A.erase p) t :=
  DomTree.valid_congr_active k hv fun z hz => by
    have hne : z ≠ p := fun h => hp (h ▸ hz)
    simp [hne]

/-- Build constant `buildDomTreeConst k` for `buildDomTree` on `(k + 2)` dimensions. -/
def buildDomTreeConst : ℕ → ℕ
  | 0 => 6
  | k + 1 => 2 * buildDomTreeConst k + 6

/-- Build a deletions-only `(k + 2)`-dimensional dominance tree in `TimeM ℕ`. -/
noncomputable def buildDomTree {n : ℕ} :
    ∀ k : ℕ, (Fin n → Fin (k + 2) → ℝ) → List (Fin n) → TimeM ℕ (DomTree n k)
  | 0, coords, xs =>
      DomTree1.build (fun p => coords p 0) (fun p => coords p 1) xs
  | k + 1, coords, xs =>
      RangeLayer.build (fun p => coords p 0) (buildDomTree k (tailCoords coords)) xs

/-- Build correctness: `buildDomTree` produces a valid `DomTree n k` with active set `xs.toFinset`
whenever `xs.Nodup`. -/
theorem buildDomTree_valid {n : ℕ} :
    ∀ (k : ℕ) (coords : Fin n → Fin (k + 2) → ℝ) {xs : List (Fin n)}, xs.Nodup →
      DomTree.Valid k coords xs.toFinset xs.toFinset (buildDomTree k coords xs).ret
  | 0, coords, _, hnod => DomTree1.build_valid _ _ hnod
  | k + 1, coords, xs, hnod => by
      simp only [buildDomTree, RangeLayer.build, TimeM.ret_bind]
      set x0 : Fin n → ℝ := fun p => coords p 0
      set sorted := (mergeSortTime (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1)) xs).ret
      have hperm : sorted.Perm xs := mergeSortTime_perm _ xs
      have hsorted := mergeSortTime_sorted (lexKey_comp_trans x0) (lexKey_comp_total x0) xs
      have hnod' : sorted.Nodup := hperm.nodup_iff.mpr hnod
      have hstrict : sorted.Pairwise (fun a b => lexLTPair (x0 a, a.1) (x0 b, b.1)) :=
        (hsorted.and hnod').imp fun {a b} ⟨hle, hne⟩ =>
          lexLTPair_of_le_of_ne_snd ((lexLePairBool_eq_true _ _).mp hle) (Fin.val_ne_of_ne hne)
      rw [← list_perm_toFinset_eq hperm]
      exact RangeLayer.buildSorted_valid (AV := DomTree.Valid k (tailCoords coords))
        (buildAssoc := buildDomTree k (tailCoords coords))
        (fun hv heq => DomTree.valid_congr_active k hv heq)
        (fun ys hys => buildDomTree_valid k (tailCoords coords) hys)
        sorted hstrict

/-- Height bound: every tree and nested associated tree built by `buildDomTree` has height at most
`Nat.clog 2 xs.length`. -/
theorem buildDomTree_height {n : ℕ} :
    ∀ (k : ℕ) (coords : Fin n → Fin (k + 2) → ℝ) (xs : List (Fin n)),
      DomTree.HeightLe k (Nat.clog 2 xs.length) (buildDomTree k coords xs).ret
  | 0, coords, xs => DomTree1.build_height _ _ xs
  | k + 1, coords, xs => by
      simp only [buildDomTree, RangeLayer.build, TimeM.ret_bind, DomTree.HeightLe]
      set x0 : Fin n → ℝ := fun p => coords p 0
      set sorted := (mergeSortTime (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1)) xs).ret
      have hlen : sorted.length = xs.length := mergeSortTime_length _ xs
      refine ⟨?_, ?_⟩
      · have h := RangeLayer.buildSorted_height x0 (buildDomTree k (tailCoords coords)) sorted
        rwa [hlen] at h
      · exact RangeLayer.buildSorted_assocHeightLe x0 (AssocH := DomTree.HeightLe k)
          (buildAssoc := buildDomTree k (tailCoords coords))
          (fun hle hh => DomTree.heightLe_mono k hle hh)
          (fun ys => buildDomTree_height k (tailCoords coords) ys)
          sorted (by rw [hlen])

/-- Build time bound: `buildDomTree` runs in time
`≤ buildDomTreeConst k * xs.length * (Nat.clog 2 xs.length + 1) ^ (k + 1) + buildDomTreeConst k`. -/
theorem buildDomTree_time_le {n : ℕ} :
    ∀ (k : ℕ) (coords : Fin n → Fin (k + 2) → ℝ) (xs : List (Fin n)),
      (buildDomTree k coords xs).time ≤
        buildDomTreeConst k * xs.length * (Nat.clog 2 xs.length + 1) ^ (k + 1) +
          buildDomTreeConst k
  | 0, coords, xs => by
      have h := DomTree1.build_time_le (fun p => coords p 0) (fun p => coords p 1) xs
      simp only [buildDomTree, buildDomTreeConst, zero_add, pow_one]
      omega
  | k + 1, coords, xs => by
      simp only [buildDomTree, RangeLayer.build, TimeM.time_bind]
      set x0 : Fin n → ℝ := fun p => coords p 0
      set sorted := (mergeSortTime (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1)) xs).ret
      have hsort : (mergeSortTime (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1)) xs).time ≤
          4 * xs.length * (Nat.clog 2 xs.length + 1) + 1 :=
        mergeSortTime_time_le _ xs
      have hlen : sorted.length = xs.length := mergeSortTime_length _ xs
      have hlayer := RangeLayer.buildSorted_time_le x0
        (fun ys => buildDomTree_time_le k (tailCoords coords) ys) sorted
      rw [hlen] at hlayer
      set m := xs.length
      set h := Nat.clog 2 m
      have hpow : h + 1 ≤ (h + 1) ^ (k + 2) := Nat.le_self_pow (by omega) (h + 1)
      have hsort' : 4 * m * (h + 1) ≤ 4 * m * (h + 1) ^ (k + 2) :=
        Nat.mul_le_mul_left (4 * m) hpow
      have hexp : (2 * buildDomTreeConst k + 6) * m * (h + 1) ^ (k + 2) =
          (2 * buildDomTreeConst k + 2) * m * (h + 1) ^ (k + 2) + 4 * m * (h + 1) ^ (k + 2) := by
        ring
      change (mergeSortTime (fun a b => lexLePairBool (x0 a, a.1) (x0 b, b.1)) xs).time +
          (RangeLayer.buildSorted x0 (buildDomTree k (tailCoords coords)) sorted).time ≤
          (2 * buildDomTreeConst k + 6) * m * (h + 1) ^ (k + 2) + (2 * buildDomTreeConst k + 6)
      change (RangeLayer.buildSorted x0 (buildDomTree k (tailCoords coords)) sorted).time ≤
        (2 * buildDomTreeConst k + 2) * m * (h + 1) ^ (k + 2) + 1 at hlayer
      omega

/-- Dominance query on `DomTree n k`: reports all active points `p` with
`∀ j : Fin (k + 2), q j ≤ coords p j`, prepending to `acc`. -/
noncomputable def queryDomTree {n : ℕ} :
    ∀ k : ℕ, (Fin (k + 2) → ℝ) → DomTree n k → List (Fin n) → TimeM ℕ (List (Fin n))
  | 0, q, t, acc => DomTree1.query (q 0) (q 1) t acc
  | k + 1, q, t, acc =>
      RangeLayer.query (q 0) (fun a acc' => queryDomTree k (tailQuery q) a acc') t acc

/-- Exact duplicate-free reporting specification for `queryDomTree`. -/
theorem queryDomTree_spec {n : ℕ} :
    ∀ (k : ℕ) {coords : Fin n → Fin (k + 2) → ℝ} {S A : Finset (Fin n)} {t : DomTree n k},
      DomTree.Valid k coords S A t →
      ∀ (q : Fin (k + 2) → ℝ) (acc : List (Fin n)),
        ∃ res : List (Fin n),
          (queryDomTree k q t acc).ret = res ++ acc ∧
          res.Nodup ∧
          ∀ p : Fin n, p ∈ res ↔ p ∈ S ∧ p ∈ A ∧ ∀ j : Fin (k + 2), q j ≤ coords p j
  | 0, coords, S, A, t, hv, q, acc => by
      obtain ⟨res, hret, hnod, hmem⟩ := DomTree1.query_spec hv (q 0) (q 1) acc
      refine ⟨res, hret, hnod, fun p => (hmem p).trans ?_⟩
      constructor
      · rintro ⟨hpS, hpA, h0, h1⟩
        refine ⟨hpS, hpA, fun j => ?_⟩
        fin_cases j
        · exact h0
        · exact h1
      · rintro ⟨hpS, hpA, hall⟩
        exact ⟨hpS, hpA, hall 0, hall 1⟩
  | k + 1, coords, S, A, t, hv, q, acc => by
      obtain ⟨res, hret, hnod, hmem⟩ := RangeLayer.query_spec
        (P_tail := fun p => ∀ j : Fin (k + 2), tailQuery q j ≤ tailCoords coords p j)
        (fun hvA acc' => queryDomTree_spec k hvA (tailQuery q) acc') hv (q 0) acc
      refine ⟨res, hret, hnod, fun p => (hmem p).trans ?_⟩
      constructor
      · rintro ⟨hpS, hpA, h0, htail⟩
        refine ⟨hpS, hpA, fun j => ?_⟩
        refine Fin.cases h0 (fun j' => htail j') j
      · rintro ⟨hpS, hpA, hall⟩
        exact ⟨hpS, hpA, hall 0, fun j' => hall j'.succ⟩

/-- Query time bound for `queryDomTree`:
`(queryDomTree k q t acc).time ≤ (3 + 2 * k) * (H + 1) ^ (k + 1) + 3 * K * (H + 1)`
where `H` bounds all tree heights and `K` is the number of reported points. -/
theorem queryDomTree_time_le {n : ℕ} :
    ∀ (k : ℕ) {coords : Fin n → Fin (k + 2) → ℝ} {S A : Finset (Fin n)} {t : DomTree n k} {H : ℕ},
      DomTree.Valid k coords S A t →
      DomTree.HeightLe k H t →
      ∀ (q : Fin (k + 2) → ℝ) (acc : List (Fin n)),
        (queryDomTree k q t acc).time ≤
          (3 + 2 * k) * (H + 1) ^ (k + 1) +
            3 * ((queryDomTree k q t acc).ret.length - acc.length) * (H + 1) ∧
        acc.length ≤ (queryDomTree k q t acc).ret.length
  | 0, coords, S, A, t, H, hv, hh, q, acc => by
      have ht := DomTree1.query_time_le hv (q 0) (q 1) acc
      obtain ⟨res, hret, -, -⟩ := DomTree1.query_spec hv (q 0) (q 1) acc
      have hlen : acc.length ≤ (DomTree1.query (q 0) (q 1) t acc).ret.length := by
        rw [hret, List.length_append]
        omega
      refine ⟨?_, hlen⟩
      change t.height ≤ H at hh
      simp only [queryDomTree, Nat.mul_zero, add_zero, zero_add, pow_one]
      have h1 : 3 * (t.height + 1) ≤ 3 * (H + 1) := by omega
      have h2 : 3 * ((DomTree1.query (q 0) (q 1) t acc).ret.length - acc.length) * (t.height + 1) ≤
          3 * ((DomTree1.query (q 0) (q 1) t acc).ret.length - acc.length) * (H + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hh 1)
      omega
  | k + 1, coords, S, A, t, H, hv, ⟨hh0, hhA⟩, q, acc => by
      have hlayer := RangeLayer.query_time_le
        (AV := DomTree.Valid k (tailCoords coords))
        (AssocH := DomTree.HeightLe k)
        (Q_base := (3 + 2 * k) * (H + 1) ^ (k + 1))
        (Q_out := 3 * (H + 1))
        (queryAssoc := fun a acc' => queryDomTree k (tailQuery q) a acc')
        (fun {_ _ a} hvA hhSub acc' => by
          have h := (queryDomTree_time_le k hvA hhSub (tailQuery q) acc').1
          have hcomm : 3 * ((queryDomTree k (tailQuery q) a acc').ret.length - acc'.length) *
              (H + 1) =
              3 * (H + 1) * ((queryDomTree k (tailQuery q) a acc').ret.length - acc'.length) := by
            ring
          omega)
        (fun hvA acc' => by
          obtain ⟨res, hret, -, -⟩ := queryDomTree_spec k hvA (tailQuery q) acc'
          rw [hret, List.length_append]
          omega)
        hv hhA (q 0) acc
      refine ⟨?_, hlayer.2⟩
      simp only [queryDomTree]
      have hpow_ge1 : 1 ≤ (H + 1) ^ (k + 1) := Nat.one_le_pow (k + 1) (H + 1) (by omega)
      have hbase : (3 + 2 * k) * (H + 1) ^ (k + 1) + 2 ≤
          (3 + 2 * (k + 1)) * (H + 1) ^ (k + 1) := by
        have : (3 + 2 * (k + 1)) * (H + 1) ^ (k + 1) =
            (3 + 2 * k) * (H + 1) ^ (k + 1) + 2 * (H + 1) ^ (k + 1) := by ring
        omega
      have hmul : ((3 + 2 * k) * (H + 1) ^ (k + 1) + 2) * (t.height + 1) ≤
          (3 + 2 * (k + 1)) * (H + 1) ^ (k + 2) := by
        calc
          ((3 + 2 * k) * (H + 1) ^ (k + 1) + 2) * (t.height + 1)
              ≤ ((3 + 2 * (k + 1)) * (H + 1) ^ (k + 1)) * (H + 1) :=
                Nat.mul_le_mul hbase (Nat.add_le_add_right hh0 1)
          _ = (3 + 2 * (k + 1)) * (H + 1) ^ (k + 2) := by ring
      have hcomm :
          3 * (H + 1) * ((RangeLayer.query (q 0)
            (fun a acc' => queryDomTree k (tailQuery q) a acc') t acc).ret.length - acc.length) =
          3 * ((RangeLayer.query (q 0)
            (fun a acc' => queryDomTree k (tailQuery q) a acc') t acc).ret.length - acc.length) *
            (H + 1) := by ring
      change (RangeLayer.query (q 0)
        (fun a acc' => queryDomTree k (tailQuery q) a acc') t acc).time ≤
        (3 + 2 * (k + 1)) * (H + 1) ^ (k + 2) +
          3 * ((RangeLayer.query (q 0)
            (fun a acc' => queryDomTree k (tailQuery q) a acc') t acc).ret.length - acc.length) *
            (H + 1)
      omega

/-- Delete a single point `p` from `DomTree n k` in `TimeM ℕ`. -/
noncomputable def deleteDomTree {n : ℕ} :
    ∀ k : ℕ, (Fin n → Fin (k + 2) → ℝ) → Fin n → DomTree n k → TimeM ℕ (DomTree n k)
  | 0, coords, p, t => DomTree1.delete (fun z => coords z 0) p t
  | k + 1, coords, p, t =>
      RangeLayer.delete (fun z => coords z 0) p (deleteDomTree k (tailCoords coords) p) t

/-- `deleteDomTree` preserves validity with active set `A.erase p`. -/
theorem deleteDomTree_valid {n : ℕ} :
    ∀ (k : ℕ) {coords : Fin n → Fin (k + 2) → ℝ} {S A : Finset (Fin n)} {t : DomTree n k},
      DomTree.Valid k coords S A t →
      ∀ p : Fin n, DomTree.Valid k coords S (A.erase p) (deleteDomTree k coords p t).ret
  | 0, _, _, _, _, hv, p => DomTree1.delete_valid hv p
  | k + 1, coords, _, _, _, hv, p =>
      RangeLayer.delete_valid (p := p) (AV := DomTree.Valid k (tailCoords coords))
        (deleteAssoc := deleteDomTree k (tailCoords coords) p)
        (fun hvA hp => DomTree.valid_erase_of_notMem hvA hp)
        (fun hvA => deleteDomTree_valid k hvA p)
        hv

/-- `deleteDomTree` preserves uniform height bounds. -/
theorem deleteDomTree_height {n : ℕ} :
    ∀ (k : ℕ) (coords : Fin n → Fin (k + 2) → ℝ) (p : Fin n) {H : ℕ} {t : DomTree n k},
      DomTree.HeightLe k H t →
      DomTree.HeightLe k H (deleteDomTree k coords p t).ret
  | 0, coords, p, H, t, hh => by
      have heq : (DomTree1.delete (fun z => coords z 0) p t).ret.height = t.height :=
        DomTree1.delete_height (fun z => coords z 0) p t
      exact heq.le.trans hh
  | k + 1, coords, p, H, t, ⟨hh0, hhA⟩ => by
      have heq : (RangeLayer.delete (fun z => coords z 0) p
          (deleteDomTree k (tailCoords coords) p) t).ret.height = t.height :=
        RangeLayer.delete_height (fun z => coords z 0) p (deleteDomTree k (tailCoords coords) p) t
      exact ⟨heq.le.trans hh0,
        RangeLayer.delete_assocHeightLe _ p (fun h => deleteDomTree_height k _ p h) hhA⟩

/-- Worst-case deletion time bound:
`(deleteDomTree k coords p t).time ≤ (k + 1) * (H + 1) ^ (k + 1)`. -/
theorem deleteDomTree_time_le {n : ℕ} :
    ∀ (k : ℕ) (coords : Fin n → Fin (k + 2) → ℝ) (p : Fin n) {H : ℕ} {t : DomTree n k},
      DomTree.HeightLe k H t →
      (deleteDomTree k coords p t).time ≤ (k + 1) * (H + 1) ^ (k + 1)
  | 0, coords, p, H, t, hh => by
      change t.height ≤ H at hh
      have h := DomTree1.delete_time_le (fun z => coords z 0) p t
      simp only [deleteDomTree, zero_add, one_mul, pow_one]
      omega
  | k + 1, coords, p, H, t, ⟨hh0, hhA⟩ => by
      have h := RangeLayer.delete_time_le (fun z => coords z 0) p
        (D_assoc := (k + 1) * (H + 1) ^ (k + 1))
        (fun hhSub => deleteDomTree_time_le k (tailCoords coords) p hhSub)
        hhA
      have hpow_ge1 : 1 ≤ (H + 1) ^ (k + 1) := Nat.one_le_pow (k + 1) (H + 1) (by omega)
      have hbase : (k + 1) * (H + 1) ^ (k + 1) + 1 ≤ (k + 2) * (H + 1) ^ (k + 1) := by
        have : (k + 2) * (H + 1) ^ (k + 1) =
            (k + 1) * (H + 1) ^ (k + 1) + (H + 1) ^ (k + 1) := by ring
        omega
      calc
        (deleteDomTree (k + 1) coords p t).time
            ≤ ((k + 1) * (H + 1) ^ (k + 1) + 1) * (t.height + 1) := h
        _ ≤ ((k + 2) * (H + 1) ^ (k + 1)) * (H + 1) :=
              Nat.mul_le_mul hbase (Nat.add_le_add_right hh0 1)
        _ = (k + 2) * (H + 1) ^ (k + 2) := by ring

end Papers.arxiv_2412_08584
