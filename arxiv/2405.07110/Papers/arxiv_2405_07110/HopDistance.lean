module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Chauve, Caroline Colijn, Louxin
   Zhang, "A Vector Representation for Phylogenetic Trees", arXiv:2405.07110 (v1),
   https://arxiv.org/abs/2405.07110. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2405_07110.PhylogeneticTree
public import Papers.arxiv_2405_07110.TreeRepresentation

/-!
# HOP Rearrangement Distance, Similarity, and Tree Space Properties

This module formalizes Section 3.3 of Chauve, Colijn, and Zhang,
*A Vector Representation for Phylogenetic Trees* (`arXiv:2405.07110v1`):
- **Definition 4**: `HopStep`, `IsHopChain`, and `hopDist u v`.
- **Definition 5**: `segment v i`, `lcsLen`, and `hopSim u v`.
- **Theorem 2**: `hopDist_eq_sub_hopSim`
  (`hopDist u v = n - hopSim u v`).
- **Proposition 2**: `lcsVector`, `IsSegmentAncestor`, common forest
  preservation (`prop_HOP_forest`), and Figure 2 verification (`fig2U`, `fig2V`).
- **Proposition 3**:
  1. `lcsLen_eq_lisLen_positionSeq` (`|LCS(a, b)| = |LIS(π(a, b))|`) and `patienceSteps_le`;
  2. sharp diameter `n - 2` for `2 ≤ n` (`hopDist_le_sub_two`, realized by `diamLeft n` and
     `diamRight n`) and `hopDist_lt_of_pos` (`hopDist u v < n` for `1 ≤ n`);
  3. `instMetricSpaceTreeRepresentation : MetricSpace (TreeRepresentation n)`.
- **Definition 6**: `mHOPDist n T₁ T₂` over `Equiv.Perm (Fin n)`.

## Formalization Notes

In `results.tex` lines 175 and 306 (`\label{prop:HOP_properties2}`(2)), the HOP tree space
diameter on `n` taxa is stated as `n`. Because `v₁ = 1` and the first occurrence of `2` precedes
the second occurrence of `1` for every `2 ≤ n`, `[1, 2]` is a common sublist of `segment u 1`
and `segment v 1`, forcing `hopSim u v ≥ 2` and `hopDist u v ≤ n - 2 < n` for all `1 ≤ n`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2405_07110

/-! ### 1. HOP Rearrangement Moves and HOP Distance (Definition 4) -/

section HopMoveDef

/-- A single valid HOP rearrangement (`results.tex` line 180) transforming `u` into `v`: for some
taxon `2 ≤ x ≤ n`, moving the first occurrence of `x` in `u` to a 0-based position `1 ≤ p`
strictly preceding the second occurrence of `x - 1` in `u`. -/
def HopStep {n : ℕ} (u v : TreeRepresentation n) : Prop :=
  ∃ x : ℕ, 2 ≤ x ∧ x ≤ n ∧ ∃ p : ℕ, 1 ≤ p ∧ p < secondIdx u.1 (x - 1) ∧
    v.1 = (u.1.erase x).insertIdx p x

/-- Inductive witness that `u` transforms into `v` in `k` valid HOP rearrangements. -/
inductive IsHopChain {n : ℕ} : ℕ → TreeRepresentation n → TreeRepresentation n → Prop
  | refl (u : TreeRepresentation n) : IsHopChain 0 u u
  | step {k : ℕ} {u w v : TreeRepresentation n} :
      HopStep u w → IsHopChain k w v → IsHopChain (k + 1) u v

/-- HOP distance `d_HOP(u, v)` (`Definition 4`). -/
noncomputable def hopDist {n : ℕ} (u v : TreeRepresentation n) : ℕ :=
  sInf {k : ℕ | IsHopChain k u v}

theorem IsHopChain.trans {n : ℕ} {k₁ k₂ : ℕ} {u w v : TreeRepresentation n}
    (h1 : IsHopChain k₁ u w) (h2 : IsHopChain k₂ w v) : IsHopChain (k₁ + k₂) u v := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih => have h := IsHopChain.step hs (ih h2); rwa [Nat.add_right_comm] at h

/-- Index transport map when moving the element at `f` to position `p` in the erased list. -/
def hopPosMap (f p q : ℕ) : ℕ :=
  if q < f then (if q < p then q else q + 1) else (if q ≤ p then q - 1 else q)

theorem hopPosMap_strictMono (f p : ℕ) {q₁ q₂ : ℕ} (hq₁ : q₁ ≠ f) (hq₂ : q₂ ≠ f) (hlt : q₁ < q₂) :
    hopPosMap f p q₁ < hopPosMap f p q₂ := by dsimp [hopPosMap]; split_ifs <;> omega

private theorem hopPosMap_lt_iff (fx q fz : ℕ) (hne : fz ≠ fx) :
    let p := if fx < q then q - 1 else q
    (fz < q ↔ hopPosMap fx p fz < p) ∧ (q ≤ fz ↔ p < hopPosMap fx p fz) := by
  dsimp [hopPosMap]; split_ifs <;> omega

private theorem secondIdx_le_of_getElem_eq {v : List ℕ} {i j : ℕ} (hij : i < j)
    (hj : j < v.length) (heq : v[i] = v[j]) : secondIdx v v[j] ≤ j := by
  have h1 : firstIdx v v[j] ≤ i := by
    have := firstIdx_le_of_getElem (v := v) (j := i) (by omega); rwa [heq] at this
  have hd_lt : j - (firstIdx v v[j] + 1) < (v.drop (firstIdx v v[j] + 1)).length := by
    rw [List.length_drop]; omega
  have hd_get : (v.drop (firstIdx v v[j] + 1))[j - (firstIdx v v[j] + 1)]'hd_lt = v[j] := by
    rw [List.getElem_drop]; congr 1; omega
  have h2 := firstIdx_le_of_getElem (v := v.drop (firstIdx v v[j] + 1)) hd_lt
  rw [hd_get, firstIdx_def] at h2; dsimp only [secondIdx_def]; omega
private theorem erase_eq_take_append_drop {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    l.erase x = l.take (firstIdx l x) ++ l.drop (firstIdx l x + 1) := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.erase_cons, firstIdx_def, List.idxOf_cons]; by_cases hax : a == x
    · have heq : a = x := eq_of_beq hax; subst heq; simp
    · have hne : a ≠ x := fun h ↦ hax (beq_iff_eq.mpr h)
      simp only [hax, List.drop_succ_cons]
      rw [ih ((List.mem_cons.mp hx).resolve_left hne.symm)]; rfl
private theorem insertIdx_eq_take_append_drop {l : List ℕ} {p x : ℕ} (hp : p ≤ l.length) :
    l.insertIdx p x = l.take p ++ x :: l.drop p := by
  induction l generalizing p with
  | nil => cases p with | zero => rfl | succ _ => simp at hp
  | cons a t ih => cases p with
    | zero => rfl
    | succ p' =>
      simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      congr 1; exact ih (by simp at hp; omega)
private theorem length_hopMove {l : List ℕ} {x p : ℕ} (hx : x ∈ l) (hp : p < l.length) :
    ((l.erase x).insertIdx p x).length = l.length := by
  have hel : (l.erase x).length = l.length - 1 := List.length_erase_of_mem hx
  rw [List.length_insertIdx]; split_ifs <;> omega
private theorem getElem_hopMove {l : List ℕ} {x p q : ℕ} (hx : x ∈ l) (hp : p < l.length)
    (hq : q < l.length) (hqf : q ≠ firstIdx l x)
    (hlt : hopPosMap (firstIdx l x) p q < ((l.erase x).insertIdx p x).length) :
    ((l.erase x).insertIdx p x)[hopPosMap (firstIdx l x) p q]'hlt = l[q]'hq := by
  have hlen_er : (l.erase x).length = l.length - 1 := List.length_erase_of_mem hx
  have hplen : p ≤ (l.erase x).length := by omega
  have hf_lt : firstIdx l x < l.length := firstIdx_lt_length hx
  have her : ∀ r (hr : r < (l.erase x).length),
      (l.erase x)[r]'hr = l[if r < firstIdx l x then r else r + 1]'(by split_ifs <;> omega) := by
    intro r hr; simp only [erase_eq_take_append_drop hx]; split_ifs with hrf
    · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
    · rw [List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_drop]
      congr 1; rw [List.length_take]; omega
  simp only [insertIdx_eq_take_append_drop hplen]; dsimp [hopPosMap]; split_ifs with hqf' hqp hqp'
  · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take, her]
    simp [hqf']
  · rw [List.getElem_append_right (by rw [List.length_take]; omega)]
    have hidx : q + 1 - (List.take p (l.erase x)).length = (q - p) + 1 := by
      rw [List.length_take_of_le hplen]; omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_drop, her]; congr 1; split_ifs <;> omega
  · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take, her]
    congr 1; split_ifs <;> omega
  · rw [List.getElem_append_right (by rw [List.length_take]; omega)]
    have hidx : q - (List.take p (l.erase x)).length = (q - 1 - p) + 1 := by
      rw [List.length_take_of_le hplen]; omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_drop, her]; congr 1; split_ifs <;> omega
private theorem idx_eq_of_two_occ {v : List ℕ} {i f s : ℕ} (hcnt : v.count i = 2)
    (hfs : f < s) (hs : s < v.length) (hgf : v[f]'(by omega) = i) (hgs : v[s]'hs = i) :
    firstIdx v i = f ∧ secondIdx v i = s := by
  have hf_mem : i ∈ v := hgs ▸ List.getElem_mem hs
  have hf_le : firstIdx v i ≤ f := by
    have := firstIdx_le_of_getElem (v := v) (Nat.lt_trans hfs hs); rwa [hgf] at this
  have hs_le : secondIdx v i ≤ s := by
    have := secondIdx_le_of_getElem_eq hfs hs (hgf.trans hgs.symm); rwa [hgs] at this
  refine ⟨?_, ?_⟩
  · by_contra hne
    have h3 := three_le_count_of_getElem_eq (Nat.lt_of_le_of_ne hf_le hne) hfs hs
      ((getElem_firstIdx hf_mem).trans hgs.symm) (hgf.trans hgs.symm)
    rw [hgs, hcnt] at h3; omega
  · by_contra hne
    have h3 := three_le_count_of_getElem_eq (firstIdx_lt_secondIdx v i)
      (Nat.lt_of_le_of_ne hs_le hne) hs ((getElem_firstIdx hf_mem).trans hgs.symm)
      ((getElem_secondIdx (by rw [hcnt])).trans hgs.symm)
    rw [hgs, hcnt] at h3; omega
theorem isTreeRepresentation_of_idx {n : ℕ} (v : List ℕ) (f s : ℕ → ℕ)
    (hlen : v.length = 2 * n) (hcnt : ∀ i, 1 ≤ i → i ≤ n → v.count i = 2)
    (hhead : v[0]? = some 1)
    (hfs : ∀ i, 1 ≤ i → i ≤ n → ∃ (hfi : f i < v.length) (hsi : s i < v.length),
      f i < s i ∧ v[f i]'hfi = i ∧ v[s i]'hsi = i)
    (h1 : ∀ i, 2 ≤ i → i ≤ n → f i < s (i - 1))
    (h2 : ∀ i, 2 ≤ i → i ≤ n → s (i - 1) < s i) :
    IsTreeRepresentation n v ∧
      (∀ i, 1 ≤ i → i ≤ n → firstIdx v i = f i ∧ secondIdx v i = s i) := by
  have hidx : ∀ i, 1 ≤ i → i ≤ n → firstIdx v i = f i ∧ secondIdx v i = s i := fun i hi1 hin ↦ by
    obtain ⟨_, hsi, hlt, hgf, hgs⟩ := hfs i hi1 hin
    exact idx_eq_of_two_occ (hcnt i hi1 hin) hlt hsi hgf hgs
  refine ⟨⟨hlen, hcnt, hhead, fun i hi2 hin ↦ ?_, fun i hi2 hin ↦ ?_⟩, hidx⟩
  · rw [(hidx i (by omega) hin).1, (hidx (i - 1) (by omega) (by omega)).2]; exact h1 i hi2 hin
  · rw [(hidx (i - 1) (by omega) (by omega)).2, (hidx i (by omega) hin).2]; exact h2 i hi2 hin
private theorem hopMove_spec {n : ℕ} (u : TreeRepresentation n) {x p : ℕ}
    (hx2 : 2 ≤ x) (hxn : x ≤ n) (hp1 : 1 ≤ p) (hp2 : p < secondIdx u.1 (x - 1)) :
    IsTreeRepresentation n ((u.1.erase x).insertIdx p x) ∧
      (∀ i, 1 ≤ i → i ≤ n →
        firstIdx ((u.1.erase x).insertIdx p x) i =
          (if i = x then p else hopPosMap (firstIdx u.1 x) p (firstIdx u.1 i)) ∧
        secondIdx ((u.1.erase x).insertIdx p x) i =
          hopPosMap (firstIdx u.1 x) p (secondIdx u.1 i)) := by
  set w := (u.1.erase x).insertIdx p x; set f := firstIdx u.1 x
  have hmem_x : x ∈ u.1 := (u.mem_iff).mpr ⟨by omega, hxn⟩
  have hsx1_lt : secondIdx u.1 (x - 1) < 2 * n := u.secondIdx_lt_length' (by omega) (by omega)
  have hp_lt : p < u.1.length := by rw [u.length_eq]; omega
  have hw_len : w.length = 2 * n := (length_hopMove hmem_x hp_lt).trans u.length_eq
  have hplen : p ≤ (u.1.erase x).length := by
    rw [List.length_erase_of_mem hmem_x, u.length_eq]; omega
  have hw_perm : w.Perm u.1 :=
    (List.perm_insertIdx x (u.1.erase x) hplen).trans (List.perm_cons_erase hmem_x).symm
  have hw_head : w[0]? = some 1 := by
    have hf_pos : 0 < f := by
      by_contra h0; have hf0 : f = 0 := by omega
      have hg := getElem_firstIdx hmem_x; simp only [f, hf0, u.getElem_zero] at hg; omega
    dsimp [w]; rw [insertIdx_eq_take_append_drop hplen,
      List.getElem?_append_left (by rw [List.length_take]; omega),
      List.getElem?_take_of_lt (by omega), erase_eq_take_append_drop hmem_x,
      List.getElem?_append_left (by rw [List.length_take]; omega),
      List.getElem?_take_of_lt hf_pos]
    exact u.head?_eq_some_one
  have hf_lt_sx1 := u.firstIdx_lt_secondIdx_pred hx2 hxn
  have hsx1_lt_sx := u.secondIdx_pred_lt_secondIdx hx2 hxn
  have hne_s : ∀ j, 1 ≤ j → j ≤ n → secondIdx u.1 j ≠ f := fun j hj1 hjn ↦
    Ne.symm (u.firstIdx_ne_secondIdx (i := x) (j := j) (by omega) hxn hj1 hjn)
  have hne_f : ∀ i, 1 ≤ i → i ≤ n → i ≠ x → firstIdx u.1 i ≠ f := fun i hi1 hin hix h ↦ hix (by
    have hg := getElem_firstIdx ((u.mem_iff).mpr ⟨hi1, hin⟩)
    simp only [h] at hg; exact hg.symm.trans (getElem_firstIdx hmem_x))
  refine isTreeRepresentation_of_idx w
    (fun i ↦ if i = x then p else hopPosMap f p (firstIdx u.1 i))
    (fun i ↦ hopPosMap f p (secondIdx u.1 i)) hw_len
    (fun i hi1 hin ↦ by rw [hw_perm.count_eq]; exact u.count_eq_two hi1 hin) hw_head ?_ ?_ ?_
  · intro i hi1 hin
    have hsi_lt : secondIdx u.1 i < u.1.length := by
      rw [u.length_eq]; exact u.secondIdx_lt_length' hi1 hin
    have hq2_lt : hopPosMap f p (secondIdx u.1 i) < w.length := by
      rw [hw_len, u.length_eq] at *; dsimp [hopPosMap]; split_ifs <;> omega
    have hg2 : w[hopPosMap f p (secondIdx u.1 i)]'hq2_lt = i := by
      dsimp [w]; rw [getElem_hopMove hmem_x hp_lt hsi_lt (hne_s i hi1 hin)]
      exact getElem_secondIdx (by rw [u.count_eq_two hi1 hin])
    by_cases hix : i = x
    · subst i; simp only [↓reduceIte] at hq2_lt ⊢
      have hmap_sx : hopPosMap f p (secondIdx u.1 x) = secondIdx u.1 x := by
        dsimp [hopPosMap]; split_ifs <;> omega
      have hwp_eq : (u.1.erase x).insertIdx p x =
          (u.1.erase x).take p ++ x :: (u.1.erase x).drop p :=
        insertIdx_eq_take_append_drop hplen
      have hwp : ((u.1.erase x).insertIdx p x)[p]'(by
          rw [List.length_insertIdx, ite_eq_left_iff.mpr (fun h ↦ absurd hplen h)]; omega) = x := by
        simp only [hwp_eq, List.getElem_append_right (by rw [List.length_take_of_le hplen]),
          List.length_take_of_le hplen, Nat.sub_self, List.getElem_cons_zero]
      have hp_w : p < w.length := by rw [hw_len]; omega
      exact ⟨hp_w, hq2_lt, by omega, hwp, hg2⟩
    · simp only [hix, ↓reduceIte] at hq2_lt ⊢
      have hfi_lt : firstIdx u.1 i < u.1.length := by
        rw [u.length_eq]; exact u.firstIdx_lt_length' hi1 hin
      have hq1_lt : hopPosMap f p (firstIdx u.1 i) < w.length := by
        rw [hw_len, u.length_eq] at *; dsimp [hopPosMap]; split_ifs <;> omega
      have hg1 : w[hopPosMap f p (firstIdx u.1 i)]'hq1_lt = i := by
        dsimp [w]; rw [getElem_hopMove hmem_x hp_lt hfi_lt (hne_f i hi1 hin hix)]
        exact getElem_firstIdx ((u.mem_iff).mpr ⟨hi1, hin⟩)
      exact ⟨hq1_lt, hq2_lt, hopPosMap_strictMono f p (hne_f i hi1 hin hix) (hne_s i hi1 hin)
        (firstIdx_lt_secondIdx u.1 i), hg1, hg2⟩
  · intro i hi2 hin; split_ifs with hix
    · subst i; dsimp [hopPosMap]; split_ifs <;> omega
    · exact hopPosMap_strictMono f p (hne_f i (by omega) hin hix)
        (hne_s (i - 1) (by omega) (by omega)) (u.firstIdx_lt_secondIdx_pred hi2 hin)
  · intro i hi2 hin
    exact hopPosMap_strictMono f p (hne_s (i - 1) (by omega) (by omega))
      (hne_s i (by omega) hin) (u.secondIdx_pred_lt_secondIdx hi2 hin)

private theorem isTreeRepresentation_hopMove {n : ℕ} (u : TreeRepresentation n) {x p : ℕ}
    (hx2 : 2 ≤ x) (hxn : x ≤ n) (hp1 : 1 ≤ p) (hp2 : p < secondIdx u.1 (x - 1)) :
    IsTreeRepresentation n ((u.1.erase x).insertIdx p x) :=
  (hopMove_spec u hx2 hxn hp1 hp2).1

end HopMoveDef

/-! ### 2. Segment Decomposition and HOP Similarity (Definition 5) -/

section SegmentAndSim

/-- Longest common sublist length `|LCS(a, b)|` of two lists `a, b : List ℕ`. -/
def lcsLen : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    if x = y then 1 + lcsLen xs ys else max (lcsLen xs (y :: ys)) (lcsLen (x :: xs) ys)

@[simp]
theorem lcsLen_nil_left (b : List ℕ) : lcsLen [] b = 0 := by
  simp [lcsLen]

@[simp]
theorem lcsLen_nil_right (a : List ℕ) : lcsLen a [] = 0 := by
  cases a <;> simp [lcsLen]

theorem lcsLen_cons_cons (x : ℕ) (xs : List ℕ) (y : ℕ) (ys : List ℕ) :
    lcsLen (x :: xs) (y :: ys) =
      if x = y then 1 + lcsLen xs ys else max (lcsLen xs (y :: ys)) (lcsLen (x :: xs) ys) := by
  simp [lcsLen]
theorem lcsLen_comm (a b : List ℕ) : lcsLen a b = lcsLen b a := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x xs ih => induction b with
    | nil => simp
    | cons y ys ihy =>
      simp only [lcsLen]; by_cases hxy : x = y
      · subst hxy; simp [ih]
      · simp only [hxy, Ne.symm hxy, ↓reduceIte, ih (y :: ys), ihy, Nat.max_comm]
theorem lcsLen_self (a : List ℕ) : lcsLen a a = a.length := by
  induction a with | nil => simp | cons x xs ih => simp [lcsLen, ih, Nat.add_comm]
theorem exists_sublist_lcsLen (a b : List ℕ) :
    ∃ c : List ℕ, List.Sublist c a ∧ List.Sublist c b ∧ c.length = lcsLen a b := by
  induction a generalizing b with
  | nil => exact ⟨[], List.nil_sublist _, List.nil_sublist _, by simp⟩
  | cons x xs ih => induction b with
    | nil => exact ⟨[], List.nil_sublist _, List.nil_sublist _, by simp⟩
    | cons y ys ihy =>
      simp only [lcsLen]; split_ifs with hxy
      · subst hxy; obtain ⟨c, hca, hcb, hlen⟩ := ih ys
        exact ⟨x :: c, hca.cons_cons x, hcb.cons_cons x, by simp [hlen, Nat.add_comm]⟩
      · obtain ⟨c₁, hc₁a, hc₁b, hl₁⟩ := ih (y :: ys); obtain ⟨c₂, hc₂a, hc₂b, hl₂⟩ := ihy
        by_cases hle : lcsLen xs (y :: ys) ≤ lcsLen (x :: xs) ys
        · rw [Nat.max_eq_right hle]; exact ⟨c₂, hc₂a, List.sublist_cons_of_sublist y hc₂b, hl₂⟩
        · rw [Nat.max_eq_left (by omega)]
          exact ⟨c₁, List.sublist_cons_of_sublist x hc₁a, hc₁b, hl₁⟩
theorem le_lcsLen_of_sublist {c a b : List ℕ} (ha : List.Sublist c a) (hb : List.Sublist c b) :
    c.length ≤ lcsLen a b := by
  induction a generalizing b c with
  | nil => cases ha; simp
  | cons x xs ih => induction b generalizing c with
    | nil => cases hb; simp
    | cons y ys ihy =>
      simp only [lcsLen]; split_ifs with hxy
      · subst hxy; cases ha with
        | cons _ ha' => cases hb with
          | cons _ hb' => exact Nat.le_trans (ih ha' hb') (Nat.le_add_left _ 1)
          | cons_cons _ hb' =>
            simp only [List.length_cons]; have := ih (List.sublist_of_cons_sublist ha') hb'; omega
        | cons_cons _ ha' => cases hb with
          | cons _ hb' =>
            simp only [List.length_cons]; have := ih ha' (List.sublist_of_cons_sublist hb'); omega
          | cons_cons _ hb' => simp only [List.length_cons]; have := ih ha' hb'; omega
      · cases ha with
        | cons _ ha' => exact Nat.le_trans (ih ha' hb) (Nat.le_max_left _ _)
        | cons_cons _ ha' => cases hb with
          | cons _ hb' => exact Nat.le_trans (ihy (ha'.cons_cons x) hb') (Nat.le_max_right _ _)
          | cons_cons _ _ => exact absurd rfl hxy
theorem lcsLen_le_left (a b : List ℕ) : lcsLen a b ≤ a.length := by
  obtain ⟨c, ha, _, hlen⟩ := exists_sublist_lcsLen a b; rw [← hlen]; exact ha.length_le
theorem lcsLen_le_right (a b : List ℕ) : lcsLen a b ≤ b.length := by
  rw [lcsLen_comm]; exact lcsLen_le_left b a

/-- The `i`-th segment `v_i` (`1 ≤ i ≤ n - 1`) of a vector `v : List ℕ` lying strictly before
`\underline{1}` (when `i = 1`) or strictly between `\underline{i - 1}` and `\underline{i}`
(when `2 ≤ i`). -/
def segmentList (v : List ℕ) (i : ℕ) : List ℕ :=
  let lo := if i ≤ 1 then 0 else secondIdx v (i - 1) + 1
  (v.drop lo).take (secondIdx v i - lo)

/-- The `i`-th segment `v_i` of `v : TreeRepresentation n` (`Definition 5`). -/
def segment {n : ℕ} (v : TreeRepresentation n) (i : ℕ) : List ℕ := segmentList v.1 i

/-- HOP similarity `Sim_HOP(u, v)` (`Definition 5`). -/
def hopSimList (n : ℕ) (u v : List ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (max 1 (n - 1)), lcsLen (segmentList u i) (segmentList v i)

/-- HOP similarity `Sim_HOP(u, v)` on `TreeRepresentation n`. -/
def hopSim {n : ℕ} (u v : TreeRepresentation n) : ℕ := hopSimList n u.1 v.1
theorem hopSim_of_two_le {n : ℕ} (hn : 2 ≤ n) (u v : TreeRepresentation n) :
    hopSim u v = ∑ i ∈ Finset.Icc 1 (n - 1), lcsLen (segment u i) (segment v i) := by
  have hmax : max 1 (n - 1) = n - 1 := by omega
  simp only [hopSim, hopSimList, segment, hmax]
theorem secondIdx_penultimate {n : ℕ} (hn : 2 ≤ n) (v : TreeRepresentation n) :
    secondIdx v.1 (n - 1) = 2 * n - 2 := by
  have hlt : secondIdx v.1 (n - 1) < secondIdx v.1 n := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      v.secondIdx_pred_lt_secondIdx (i := n) hn le_rfl
  rw [v.secondIdx_last] at hlt
  have hge := v.two_mul_le_secondIdx (k := n - 1) (by omega) (by omega); omega
theorem segment_length_eq {n : ℕ} (v : TreeRepresentation n) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ max 1 (n - 1)) :
    (segment v i).length =
      secondIdx v.1 i - (if i ≤ 1 then 0 else secondIdx v.1 (i - 1) + 1) := by
  have hn := v.pos_of_nonempty
  have hsi_lt : secondIdx v.1 i < v.1.length := by
    rw [v.length_eq]; exact v.secondIdx_lt_length' hi1 (by omega)
  dsimp [segment, segmentList]; rw [List.length_take, List.length_drop]; omega
theorem sum_segment_length_eq {n : ℕ} (v : TreeRepresentation n) :
    ∑ i ∈ Finset.Icc 1 (max 1 (n - 1)), (segment v i).length = n := by
  have hn := v.pos_of_nonempty; by_cases hn1 : n = 1
  · subst hn1; simp [segment, segmentList, v.secondIdx_last, v.length_eq]
  · have hn2 : 2 ≤ n := by omega
    have hmax : max 1 (n - 1) = n - 1 := by omega
    rw [hmax]
    have htel : ∀ m, 1 ≤ m → m ≤ n - 1 →
        ∑ i ∈ Finset.Icc 1 m, ((segment v i).length + 1) = secondIdx v.1 m + 1 := by
      intro m hm1 hmn; induction m, hm1 using Nat.le_induction with
      | base => simp [segment_length_eq v le_rfl (le_max_left 1 _)]
      | succ k hk ih =>
        have hsum_split : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsum_split, Finset.sum_insert (by simp), ih (by omega),
          segment_length_eq v (by omega) (by omega)]
        have hsk_lt := v.secondIdx_pred_lt_secondIdx (i := k + 1) (by omega) (by omega)
        have hnot1 : ¬(k + 1 ≤ 1) := by omega
        simp only [Nat.add_sub_cancel, hnot1, ↓reduceIte] at hsk_lt ⊢; omega
    have hfull := htel (n - 1) (by omega) le_rfl
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
      secondIdx_penultimate hn2 v] at hfull
    set S := ∑ i ∈ Finset.Icc 1 (n - 1), (segment v i).length; omega
theorem getElem_segment {n : ℕ} (v : TreeRepresentation n) {i a : ℕ}
    (ha : a < (segment v i).length) :
    (segment v i)[a]'ha =
      v.1[(if i ≤ 1 then 0 else secondIdx v.1 (i - 1) + 1) + a]'(by
        dsimp [segment, segmentList] at ha
        rw [List.length_take, List.length_drop] at ha; omega) := by
  simp only [segment, segmentList, List.getElem_take, List.getElem_drop]
private theorem secondIdx_le_of_le {n : ℕ} (v : TreeRepresentation n) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) : secondIdx v.1 a ≤ secondIdx v.1 b := by
  by_cases he : a = b
  · rw [he]
  · exact Nat.le_of_lt (v.secondIdx_mono ha (by omega) hb)
private theorem not_secondIdx_in_segment {n : ℕ} (v : TreeRepresentation n) {i q : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ max 1 (n - 1))
    (hlo : (if i ≤ 1 then 0 else secondIdx v.1 (i - 1) + 1) ≤ q)
    (hhi : q < secondIdx v.1 i) (hq : q < v.1.length) :
    q ≠ secondIdx v.1 (v.1[q]'hq) := by
  have hn := v.pos_of_nonempty
  intro hqs; set x := v.1[q]'hq; change q = secondIdx v.1 x at hqs
  obtain ⟨hx1, hxn⟩ : 1 ≤ x ∧ x ≤ n := (v.mem_iff).mp (List.getElem_mem hq)
  have hx_lt_i : x < i := by
    by_contra hge; by_cases hxi : x = i
    · rw [hxi] at hqs; omega
    · have := v.secondIdx_mono hi1 (by omega : i < x) hxn; omega
  split_ifs at hlo with hi
  · omega
  · have := secondIdx_le_of_le v hx1 (by omega : x ≤ i - 1) (by omega : i - 1 ≤ n); omega
theorem segment_nodup {n : ℕ} (v : TreeRepresentation n) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ max 1 (n - 1)) :
    (segment v i).Nodup := by
  have hn := v.pos_of_nonempty
  have hsi_lt : secondIdx v.1 i < v.1.length := by
    rw [v.length_eq]; exact v.secondIdx_lt_length' hi1 (by omega)
  set lo := if i ≤ 1 then 0 else secondIdx v.1 (i - 1) + 1
  have hseg_len := segment_length_eq v hi1 hi2
  rw [List.nodup_iff_injective_getElem]; intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  dsimp only at heq; rw [getElem_segment v ha, getElem_segment v hb] at heq
  suffices h : a = b by exact Fin.ext h
  by_contra hab; wlog hlt : a < b generalizing a b with H
  · exact H b hb a ha heq.symm (Ne.symm hab) (by omega)
  have hsx_le := secondIdx_le_of_getElem_eq (i := lo + a) (j := lo + b) (by omega) (by omega) heq
  have hne_s := not_secondIdx_in_segment v hi1 hi2 (q := lo + b)
    (by dsimp [lo]; omega) (by omega) (by omega)
  have hx_mem : v.1[lo + b]'(by omega) ∈ v.1 := List.getElem_mem _
  obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp hx_mem
  have h3 := three_le_count_of_getElem_eq (firstIdx_lt_secondIdx v.1 _)
    (Nat.lt_of_le_of_ne hsx_le hne_s.symm) (by omega)
    (getElem_firstIdx hx_mem) (getElem_secondIdx (by rw [v.count_eq_two hx1 hxn]))
  rw [v.count_eq_two hx1 hxn] at h3; omega

end SegmentAndSim

/-! ### 3. HOP Distance Formula (Theorem 2) -/

section HopDistanceTheorem

private theorem idxOf_cons_of_ne {z x : ℕ} {l : List ℕ} (hne : z ≠ x) :
    (z :: l).idxOf x = l.idxOf x + 1 := by
  simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr hne]
theorem sublist_of_nodup_mem_of_idxOf_lt {l₁ l₂ : List ℕ} (hn₁ : l₁.Nodup)
    (hmem : ∀ x ∈ l₁, x ∈ l₂)
    (hord : ∀ x y, x ∈ l₁ → y ∈ l₁ → l₁.idxOf x < l₁.idxOf y → l₂.idxOf x < l₂.idxOf y) :
    List.Sublist l₁ l₂ := by
  induction l₂ generalizing l₁ with
  | nil => cases l₁ with
    | nil => exact List.Sublist.slnil
    | cons a _ => exact absurd (hmem a (List.mem_cons_self ..)) List.not_mem_nil
  | cons z zs ih => cases l₁ with
    | nil => exact List.nil_sublist _
    | cons a t =>
      by_cases haz : a = z
      · subst a; have hnot_t : z ∉ t := (List.nodup_cons.mp hn₁).1
        refine (ih (List.nodup_cons.mp hn₁).2
          (fun x hxt ↦ (List.mem_cons.mp (hmem x (List.mem_cons_of_mem z hxt))).resolve_left
            (fun h ↦ hnot_t (h ▸ hxt))) (fun x y hxt hyt hlt ↦ ?_)).cons_cons z
        have hxz : z ≠ x := fun h ↦ hnot_t (h.symm ▸ hxt)
        have hyz : z ≠ y := fun h ↦ hnot_t (h.symm ▸ hyt)
        have h1 := hord x y (List.mem_cons_of_mem z hxt) (List.mem_cons_of_mem z hyt)
          (by rw [idxOf_cons_of_ne hxz, idxOf_cons_of_ne hyz]; omega)
        rw [idxOf_cons_of_ne hxz, idxOf_cons_of_ne hyz] at h1; omega
      · have hnotz : ∀ x ∈ a :: t, z ≠ x := fun x hx hzx ↦ by
          subst x; have h1 := hord a z (List.mem_cons_self ..) hx
            (by rw [idxOf_cons_of_ne haz]; simp); simp [List.idxOf_cons] at h1
        refine List.sublist_cons_of_sublist z (ih hn₁
          (fun x hx ↦ (List.mem_cons.mp (hmem x hx)).resolve_left (Ne.symm (hnotz x hx)))
          (fun x y hx hy hlt ↦ ?_))
        have h1 := hord x y hx hy hlt
        rw [idxOf_cons_of_ne (hnotz x hx), idxOf_cons_of_ne (hnotz y hy)] at h1; omega
theorem sublist_idxOf_lt {l₁ l₂ : List ℕ} (hsub : List.Sublist l₁ l₂) (hn₂ : l₂.Nodup)
    {a b : ℕ} (ha : a ∈ l₁) (hb : b ∈ l₁) (hlt : l₁.idxOf a < l₁.idxOf b) :
    l₂.idxOf a < l₂.idxOf b := by
  induction hsub with
  | slnil => simp at ha
  | @cons l₁' l₂' z h ih =>
    have hnot : z ∉ l₂' := (List.nodup_cons.mp hn₂).1
    rw [idxOf_cons_of_ne (fun he ↦ hnot (by rw [he]; exact h.subset ha)),
      idxOf_cons_of_ne (fun he ↦ hnot (by rw [he]; exact h.subset hb))]
    have := ih (List.nodup_cons.mp hn₂).2 ha hb hlt; omega
  | @cons_cons l₁' l₂' z h ih =>
    have hnot : z ∉ l₂' := (List.nodup_cons.mp hn₂).1
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · omega
    · rw [List.idxOf_cons_self,
        idxOf_cons_of_ne (by rintro rfl; exact hnot (h.subset hb'))]; omega
    · rw [idxOf_cons_of_ne (fun he ↦ hnot (by rw [he]; exact h.subset ha'))] at hlt; simp at hlt
    · rw [idxOf_cons_of_ne (fun he ↦ hnot (by rw [he]; exact h.subset ha')),
        idxOf_cons_of_ne (fun he ↦ hnot (by rw [he]; exact h.subset hb'))] at hlt ⊢
      have := ih (List.nodup_cons.mp hn₂).2 ha' hb' (by omega); omega
private theorem hopStep_idx_positions {n : ℕ} {u w : TreeRepresentation n} {x p : ℕ}
    (hx2 : 2 ≤ x) (hxn : x ≤ n) (hp1 : 1 ≤ p) (hp2 : p < secondIdx u.1 (x - 1))
    (hw : w.1 = (u.1.erase x).insertIdx p x) :
    firstIdx w.1 x = p ∧
    (∀ y, 1 ≤ y → y ≤ n → y ≠ x →
      firstIdx w.1 y = hopPosMap (firstIdx u.1 x) p (firstIdx u.1 y)) ∧
    (∀ y, 1 ≤ y → y ≤ n →
      secondIdx w.1 y = hopPosMap (firstIdx u.1 x) p (secondIdx u.1 y)) := by
  have hspec := (hopMove_spec u hx2 hxn hp1 hp2).2; rw [← hw] at hspec
  refine ⟨by simpa using (hspec x (by omega) hxn).1,
    fun y hy1 hyn hyx ↦ by simpa [hyx] using (hspec y hy1 hyn).1,
    fun y hy1 hyn ↦ (hspec y hy1 hyn).2⟩
theorem mem_segment_iff {n : ℕ} (v : TreeRepresentation n) {i x : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ max 1 (n - 1)) :
    x ∈ segment v i ↔
      1 ≤ x ∧ x ≤ n ∧
      (if i ≤ 1 then 0 else secondIdx v.1 (i - 1) + 1) ≤ firstIdx v.1 x ∧
      firstIdx v.1 x < secondIdx v.1 i := by
  have hn := v.pos_of_nonempty
  have hsi_lt : secondIdx v.1 i < v.1.length := by
    rw [v.length_eq]; exact v.secondIdx_lt_length' hi1 (by omega)
  set lo := if i ≤ 1 then 0 else secondIdx v.1 (i - 1) + 1
  have hseg_len := segment_length_eq v hi1 hi2; constructor
  · intro hx; rw [List.mem_iff_getElem] at hx; obtain ⟨a, ha, hget⟩ := hx
    rw [getElem_segment v ha] at hget; set q := lo + a; have hq_lt : q < v.1.length := by omega
    obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (hget ▸ List.getElem_mem hq_lt)
    have hq_ne_s := not_secondIdx_in_segment v hi1 hi2 (q := q)
      (by dsimp [lo, q]; omega) (by omega) hq_lt
    rw [hget] at hq_ne_s
    have hq_or := v.eq_firstIdx_or_eq_secondIdx (j := q) (by rw [← v.length_eq]; exact hq_lt)
    dsimp only at hq_or; rw [hget] at hq_or
    have hq_eq_f := hq_or.resolve_right hq_ne_s; refine ⟨hx1, hxn, ?_, ?_⟩ <;> omega
  · rintro ⟨hx1, hxn, hlo_f, hf_si⟩
    have ha : firstIdx v.1 x - lo < (segment v i).length := by omega
    rw [List.mem_iff_getElem]; refine ⟨firstIdx v.1 x - lo, ha, ?_⟩; rw [getElem_segment v ha]
    convert getElem_firstIdx ((v.mem_iff).mpr ⟨hx1, hxn⟩) using 2; omega
theorem one_mem_segment_one {n : ℕ} (v : TreeRepresentation n) : 1 ∈ segment v 1 := by
  rw [mem_segment_iff v le_rfl (le_max_left 1 _)]
  exact ⟨le_rfl, v.pos_of_nonempty, by simp, by
    rw [v.firstIdx_one]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (firstIdx_lt_secondIdx v.1 1)⟩
theorem two_mem_segment_one {n : ℕ} (hn : 2 ≤ n) (v : TreeRepresentation n) :
    2 ∈ segment v 1 := by
  rw [mem_segment_iff v le_rfl (le_max_left 1 _)]
  exact ⟨by omega, hn, by simp, by simpa using v.firstIdx_lt_secondIdx_pred (i := 2) le_rfl hn⟩
theorem one_two_sublist_segment_one {n : ℕ} (hn : 2 ≤ n) (v : TreeRepresentation n) :
    List.Sublist [1, 2] (segment v 1) := by
  have h1_lt : 0 < (segment v 1).length := List.length_pos_of_mem (one_mem_segment_one v)
  have h0 : (segment v 1)[0]'h1_lt = 1 := by
    rw [getElem_segment v h1_lt]; simpa using v.getElem_zero
  have hcons : segment v 1 = 1 :: (segment v 1).tail := by
    cases hs : segment v 1 with
    | nil => simp [hs] at h1_lt
    | cons a t => simp only [hs, List.getElem_cons_zero] at h0; subst h0; rfl
  have h2_mem : 2 ∈ (segment v 1).tail := by
    have h2 := two_mem_segment_one hn v; rw [hcons, List.mem_cons] at h2
    exact h2.resolve_left (by omega)
  rw [hcons]; exact (List.singleton_sublist.mpr h2_mem).cons_cons 1
theorem i_le_sub_one_of_mem_segment {n : ℕ} (v : TreeRepresentation n) {i x : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ max 1 (n - 1)) (hx2 : 2 ≤ x) (hx : x ∈ segment v i) :
    i ≤ x - 1 := by
  rw [mem_segment_iff v hi1 hi2] at hx; obtain ⟨_, hxn, hlo, _⟩ := hx
  by_contra hlt; have hxi : x ≤ i := by omega
  by_cases heq : x = i
  · subst heq; have := v.firstIdx_lt_secondIdx_pred hx2 hxn; split_ifs at hlo with hi <;> omega
  · have hi2' : ¬(i ≤ 1) := by omega
    have hi_le : i ≤ n - 1 := by omega
    simp only [hi2', ↓reduceIte] at hlo
    have := secondIdx_le_of_le v (a := x) (b := i - 1) (by omega) (by omega) (by omega)
    have := firstIdx_lt_secondIdx v.1 x; omega
private theorem segment_idxOf_eq {n : ℕ} (v : TreeRepresentation n) {i a : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ max 1 (n - 1)) (ha : a ∈ segment v i) :
    (segment v i).idxOf a =
      firstIdx v.1 a - (if i ≤ 1 then 0 else secondIdx v.1 (i - 1) + 1) := by
  have ha_seg := (mem_segment_iff v hi1 hi2).mp ha
  set idx := firstIdx v.1 a - (if i ≤ 1 then 0 else secondIdx v.1 (i - 1) + 1)
  have hp : idx < (segment v i).length := by rw [segment_length_eq v hi1 hi2]; dsimp [idx]; omega
  have hget : (segment v i)[idx]'hp = a := by
    rw [getElem_segment v hp]
    convert getElem_firstIdx ((v.mem_iff).mpr ⟨ha_seg.1, ha_seg.2.1⟩) using 2; dsimp [idx]; omega
  have hi_idx : (segment v i).idxOf ((segment v i)[idx]'hp) = idx :=
    (segment_nodup v hi1 hi2).idxOf_getElem (i := idx) (h := hp)
  rwa [hget] at hi_idx
private theorem erase_idxOf_lt_iff {l : List ℕ} (hl : l.Nodup) {x a b : ℕ}
    (ha : a ∈ l.erase x) (hb : b ∈ l.erase x) :
    (l.erase x).idxOf a < (l.erase x).idxOf b ↔ l.idxOf a < l.idxOf b := by
  refine ⟨sublist_idxOf_lt List.erase_sublist hl ha hb, fun hlt ↦ ?_⟩; by_contra hge
  rcases eq_or_ne ((l.erase x).idxOf a) ((l.erase x).idxOf b) with heq | hne
  · have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
    simp only [heq] at h1; have hab := h1.symm.trans h2; subst a; omega
  · have := sublist_idxOf_lt List.erase_sublist hl hb ha (by omega); omega
private theorem erase_segment_hopStep {n : ℕ} {u w : TreeRepresentation n} {x p : ℕ}
    (hx2 : 2 ≤ x) (hxn : x ≤ n) (hp1 : 1 ≤ p) (hp2 : p < secondIdx u.1 (x - 1))
    (hw : w.1 = (u.1.erase x).insertIdx p x) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ max 1 (n - 1)) :
    (segment w i).erase x = (segment u i).erase x := by
  have hn := u.pos_of_nonempty; have hi_n : i ≤ n := by omega
  set f := firstIdx u.1 x; have hmem_x : x ∈ u.1 := (u.mem_iff).mpr ⟨by omega, hxn⟩
  obtain ⟨_, hfy_pos, hsy_pos⟩ := hopStep_idx_positions hx2 hxn hp1 hp2 hw
  have hne_f : ∀ y, 1 ≤ y → y ≤ n → y ≠ x → firstIdx u.1 y ≠ f := fun y hy1 hyn hyx h ↦ hyx (by
    have hg := getElem_firstIdx ((u.mem_iff).mpr ⟨hy1, hyn⟩)
    simp only [h] at hg; exact hg.symm.trans (getElem_firstIdx hmem_x))
  have hne_s : ∀ j, 1 ≤ j → j ≤ n → secondIdx u.1 j ≠ f := fun j hj1 hjn ↦
    Ne.symm (u.firstIdx_ne_secondIdx (i := x) (j := j) (by omega) hxn hj1 hjn)
  have hmap_lt : ∀ q₁ q₂, q₁ ≠ f → q₂ ≠ f → (hopPosMap f p q₁ < hopPosMap f p q₂ ↔ q₁ < q₂) :=
    fun q₁ q₂ h1 h2 ↦ ⟨fun hlt ↦ by
      by_contra hge; rcases eq_or_ne q₁ q₂ with rfl | hne
      · omega
      · have := hopPosMap_strictMono f p h2 h1 (by omega); omega, hopPosMap_strictMono f p h1 h2⟩
  have hmem_iff : ∀ y, y ∈ (segment w i).erase x ↔ y ∈ (segment u i).erase x := by
    intro y; rw [(segment_nodup w hi1 hi2).mem_erase_iff, (segment_nodup u hi1 hi2).mem_erase_iff]
    refine and_congr_right fun hyx ↦ ?_; rw [mem_segment_iff w hi1 hi2, mem_segment_iff u hi1 hi2]
    refine and_congr_right fun hy1 ↦ and_congr_right fun hyn ↦ ?_
    have hfy_ne := hne_f y hy1 hyn hyx
    have hhi_iff : firstIdx w.1 y < secondIdx w.1 i ↔ firstIdx u.1 y < secondIdx u.1 i := by
      rw [hfy_pos y hy1 hyn hyx, hsy_pos i hi1 hi_n]; exact hmap_lt _ _ hfy_ne (hne_s i hi1 hi_n)
    refine and_congr ?_ hhi_iff; split_ifs with hi
    · exact iff_of_true (Nat.zero_le _) (Nat.zero_le _)
    · rw [hsy_pos (i - 1) (by omega) (by omega), hfy_pos y hy1 hyn hyx]
      have hne_ys1 : firstIdx u.1 y ≠ secondIdx u.1 (i - 1) :=
        u.firstIdx_ne_secondIdx (i := y) (j := i - 1) hy1 hyn (by omega) (by omega)
      have hlt_iff := hmap_lt _ _ hfy_ne (hne_s (i - 1) (by omega) (by omega))
      dsimp only [f] at hlt_iff ⊢
      have hne_map : hopPosMap (firstIdx u.1 x) p (firstIdx u.1 y) ≠
          hopPosMap (firstIdx u.1 x) p (secondIdx u.1 (i - 1)) := by
        rcases Nat.lt_or_gt_of_ne hne_ys1 with hlt | hgt
        · exact Nat.ne_of_lt
            (hopPosMap_strictMono _ _ hfy_ne (hne_s (i - 1) (by omega) (by omega)) hlt)
        · exact Nat.ne_of_gt
            (hopPosMap_strictMono _ _ (hne_s (i - 1) (by omega) (by omega)) hfy_ne hgt)
      constructor <;> intro h
      · have : ¬(hopPosMap (firstIdx u.1 x) p (firstIdx u.1 y) <
            hopPosMap (firstIdx u.1 x) p (secondIdx u.1 (i - 1))) := by omega
        have := mt hlt_iff.mpr this; omega
      · have : ¬(firstIdx u.1 y < secondIdx u.1 (i - 1)) := by omega
        have := mt hlt_iff.mp this; omega
  have hord_iff : ∀ a b, a ∈ (segment u i).erase x → b ∈ (segment u i).erase x →
      (((segment u i).erase x).idxOf a < ((segment u i).erase x).idxOf b ↔
        ((segment w i).erase x).idxOf a < ((segment w i).erase x).idxOf b) := by
    intro a b ha hb
    have ha' := ((segment_nodup u hi1 hi2).mem_erase_iff).mp ha
    have hb' := ((segment_nodup u hi1 hi2).mem_erase_iff).mp hb
    have ha_seg := (mem_segment_iff u hi1 hi2).mp ha'.2
    have hb_seg := (mem_segment_iff u hi1 hi2).mp hb'.2
    have ha_w := (hmem_iff a).mpr ha; have hb_w := (hmem_iff b).mpr hb
    have ha_w' := ((segment_nodup w hi1 hi2).mem_erase_iff).mp ha_w
    have hb_w' := ((segment_nodup w hi1 hi2).mem_erase_iff).mp hb_w
    have hlo_aw := ((mem_segment_iff w hi1 hi2).mp ha_w'.2).2.2.1
    rw [erase_idxOf_lt_iff (segment_nodup u hi1 hi2) ha hb,
      erase_idxOf_lt_iff (segment_nodup w hi1 hi2) ha_w hb_w,
      segment_idxOf_eq u hi1 hi2 ha'.2, segment_idxOf_eq u hi1 hi2 hb'.2,
      segment_idxOf_eq w hi1 hi2 ha_w'.2, segment_idxOf_eq w hi1 hi2 hb_w'.2]
    suffices h12 : firstIdx u.1 a < firstIdx u.1 b ↔ firstIdx w.1 a < firstIdx w.1 b by omega
    rw [hfy_pos a ha_seg.1 ha_seg.2.1 ha'.1, hfy_pos b hb_seg.1 hb_seg.2.1 hb'.1]
    exact (hmap_lt _ _ (hne_f a ha_seg.1 ha_seg.2.1 ha'.1)
      (hne_f b hb_seg.1 hb_seg.2.1 hb'.1)).symm
  have hsub1 := sublist_of_nodup_mem_of_idxOf_lt ((segment_nodup u hi1 hi2).erase x)
    (fun y hy ↦ (hmem_iff y).mpr hy) (fun a b ha hb ↦ (hord_iff a b ha hb).mp)
  have hsub2 := sublist_of_nodup_mem_of_idxOf_lt ((segment_nodup w hi1 hi2).erase x)
    (fun y hy ↦ (hmem_iff y).mp hy) (fun a b ha hb ↦
      (hord_iff a b ((hmem_iff a).mp ha) ((hmem_iff b).mp hb)).mpr)
  exact List.Sublist.eq_of_length hsub2 (Nat.le_antisymm hsub2.length_le hsub1.length_le)
private theorem lcsLen_le_erase_add_one (s t : List ℕ) (x : ℕ) :
    lcsLen s t ≤ lcsLen (s.erase x) t + 1 := by
  obtain ⟨c, hcs, hct, _⟩ := exists_sublist_lcsLen s t
  have hle := le_lcsLen_of_sublist (hcs.erase x) (List.Sublist.trans List.erase_sublist hct)
  by_cases hx : x ∈ c
  · rw [List.length_erase_of_mem hx] at hle; omega
  · rw [List.erase_of_not_mem hx] at hle; omega
private theorem segment_disjoint {n : ℕ} (v : TreeRepresentation n) {a b x : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ max 1 (n - 1)) (hb1 : 1 ≤ b) (hb2 : b ≤ max 1 (n - 1))
    (hxa : x ∈ segment v a) (hxb : x ∈ segment v b) : a = b := by
  have hxa' := (mem_segment_iff v ha1 ha2).mp hxa; have hxb' := (mem_segment_iff v hb1 hb2).mp hxb
  by_contra hab; rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · have hnb : ¬(b ≤ 1) := by omega
    have hb_le : b ≤ n - 1 := by omega
    have := secondIdx_le_of_le v (a := a) (b := b - 1) ha1 (by omega) (by omega)
    simp only [hnb, ↓reduceIte] at hxb'; omega
  · have hna : ¬(a ≤ 1) := by omega
    have ha_le : a ≤ n - 1 := by omega
    have := secondIdx_le_of_le v (a := b) (b := a - 1) hb1 (by omega) (by omega)
    simp only [hna, ↓reduceIte] at hxa'; omega

/-- A single HOP move increases HOP similarity with any target vector `v` by at most `1`
(`results.tex` line 276). -/
theorem hopSim_step_le {n : ℕ} {u w : TreeRepresentation n} (hstep : HopStep u w)
    (v : TreeRepresentation n) :
    hopSim w v ≤ hopSim u v + 1 := by
  obtain ⟨x, hx2, hxn, p, hp1, hp2, hw⟩ := hstep
  dsimp [hopSim, hopSimList, segment]; set I := Finset.Icc 1 (max 1 (n - 1))
  have hterm : ∀ i ∈ I, lcsLen (segmentList w.1 i) (segmentList v.1 i) ≤
      lcsLen (segmentList u.1 i) (segmentList v.1 i) +
        (if x ∈ segmentList w.1 i then 1 else 0) := by
    intro i hi; simp only [I, Finset.mem_Icc] at hi
    have her := erase_segment_hopStep hx2 hxn hp1 hp2 hw hi.1 hi.2; dsimp [segment] at her
    have her_le : lcsLen ((segmentList u.1 i).erase x) (segmentList v.1 i) ≤
        lcsLen (segmentList u.1 i) (segmentList v.1 i) := by
      obtain ⟨c, hca, hcb, hlen⟩ :=
        exists_sublist_lcsLen ((segmentList u.1 i).erase x) (segmentList v.1 i)
      rw [← hlen]; exact le_lcsLen_of_sublist (List.Sublist.trans hca List.erase_sublist) hcb
    split_ifs with hxw
    · have h1 := lcsLen_le_erase_add_one (segmentList w.1 i) (segmentList v.1 i) x
      rw [her] at h1; omega
    · rw [← List.erase_of_not_mem hxw, her]; exact Nat.le_add_right_of_le her_le
  have hsum := Finset.sum_le_sum hterm; rw [Finset.sum_add_distrib] at hsum
  suffices hcnt : ∑ i ∈ I, (if x ∈ segmentList w.1 i then 1 else 0) ≤ 1 by omega
  by_cases hex : ∃ i0 ∈ I, x ∈ segmentList w.1 i0
  · obtain ⟨i0, hi0, hxi0⟩ := hex; have hi0' := Finset.mem_Icc.mp hi0
    rw [Finset.sum_eq_single i0]
    · simp [hxi0]
    · intro b hb hbi0; have hb' := Finset.mem_Icc.mp hb
      have hnb : x ∉ segmentList w.1 b := fun hxb ↦
        hbi0 (segment_disjoint w hb'.1 hb'.2 hi0'.1 hi0'.2 hxb hxi0)
      simp [hnb]
    · intro hi0n; exact absurd hi0 hi0n
  · push Not at hex; rw [Finset.sum_eq_zero (fun i hi ↦ by simp [hex i hi])]; exact Nat.zero_le _
private theorem exists_sublist_insert_of_lt {c s : List ℕ} (hsub : List.Sublist c s)
    (hlt : c.length < s.length) :
    ∃ (pref suff : List ℕ) (x : ℕ), c = pref ++ suff ∧ List.Sublist (pref ++ x :: suff) s := by
  induction hsub with
  | slnil => simp at hlt
  | @cons l₁ l₂ a h _ => exact ⟨[], l₁, a, rfl, h.cons_cons a⟩
  | @cons_cons l₁ l₂ a h ih =>
    simp only [List.length_cons] at hlt
    obtain ⟨pref, suff, x, rfl, hsub'⟩ := ih (by omega)
    exact ⟨a :: pref, suff, x, rfl, hsub'.cons_cons a⟩
private theorem sublist_insert_of_erase_sublist {L pref suff : List ℕ} {x : ℕ}
    (hxL : x ∈ L) (hL : L.Nodup) (her : List.Sublist (pref ++ suff) (L.erase x))
    (hbefore : ∀ z ∈ pref, L.idxOf z < L.idxOf x)
    (hafter : ∀ z ∈ suff, L.idxOf x < L.idxOf z) :
    List.Sublist (pref ++ x :: suff) L := by
  have hL_eq : L = L.take (L.idxOf x) ++ x :: L.drop (L.idxOf x + 1) := by
    have h1 := (List.take_append_drop (L.idxOf x) L).symm
    have hd : L.drop (L.idxOf x) = x :: L.drop (L.idxOf x + 1) := by
      rw [List.drop_eq_getElem_cons (List.idxOf_lt_length_of_mem hxL), List.getElem_idxOf]
    rwa [hd] at h1
  have her_eq : L.erase x = L.take (L.idxOf x) ++ L.drop (L.idxOf x + 1) :=
    erase_eq_take_append_drop hxL
  rw [her_eq] at her
  have hmem_take : ∀ z ∈ pref, z ∈ L.take (L.idxOf x) := fun z hzp ↦ by
    rcases List.mem_append.mp (her.subset (List.mem_append_left suff hzp)) with ht | hd
    · exact ht
    · exfalso; rw [List.mem_iff_getElem] at hd; obtain ⟨k, _, hgk⟩ := hd
      rw [List.getElem_drop] at hgk
      have hidx_z : L.idxOf z = L.idxOf x + 1 + k := by rw [← hgk]; exact hL.idxOf_getElem _ _
      have := hbefore z hzp; omega
  have hmem_drop : ∀ z ∈ suff, z ∈ L.drop (L.idxOf x + 1) := fun z hzs ↦ by
    rcases List.mem_append.mp (her.subset (List.mem_append_right pref hzs)) with ht | hd
    · exfalso; rw [List.mem_iff_getElem] at ht; obtain ⟨k, hk, hgk⟩ := ht
      rw [List.getElem_take] at hgk; rw [List.length_take] at hk
      have hidx_z : L.idxOf z = k := by rw [← hgk]; exact hL.idxOf_getElem k _
      have := hafter z hzs; omega
    · exact hd
  have hdisj := List.nodup_append.mp (her_eq ▸ hL.erase x)
  have hsplit : ∀ (a b L₁ L₂ : List ℕ), List.Sublist (a ++ b) (L₁ ++ L₂) →
      (∀ z ∈ a, z ∉ L₂) → (∀ z ∈ b, z ∉ L₁) → List.Sublist a L₁ ∧ List.Sublist b L₂ := by
    intro a b L₁; induction L₁ generalizing a b with
    | nil => intro L₂ hs ha _; cases a with
      | nil => exact ⟨List.Sublist.slnil, hs⟩
      | cons z _ =>
        exact absurd (hs.subset (List.mem_cons_self ..)) (ha z (List.mem_cons_self ..))
    | cons h t ih => intro L₂ hs ha hb; cases a with
      | nil => cases hs with
        | cons _ hs' =>
          exact ⟨List.nil_sublist _,
            (ih [] b L₂ hs' (by simp) (fun z hz hzt ↦ hb z hz (List.mem_cons_of_mem h hzt))).2⟩
        | cons_cons _ _ => exact absurd (List.mem_cons_self ..) (hb h (List.mem_cons_self ..))
      | cons z zs => cases hs with
        | cons _ hs' =>
          obtain ⟨h1, h2⟩ := ih (z :: zs) b L₂ hs' ha
            (fun w hw hwt ↦ hb w hw (List.mem_cons_of_mem h hwt))
          exact ⟨List.sublist_cons_of_sublist h h1, h2⟩
        | cons_cons _ hs' =>
          obtain ⟨h1, h2⟩ := ih zs b L₂ hs' (fun w hw ↦ ha w (List.mem_cons_of_mem h hw))
            (fun w hw hwt ↦ hb w hw (List.mem_cons_of_mem h hwt))
          exact ⟨h1.cons_cons h, h2⟩
  obtain ⟨htake_sub, hdrop_sub⟩ := hsplit pref suff (L.take (L.idxOf x)) (L.drop (L.idxOf x + 1))
    her (fun z hzp hzd ↦ hdisj.2.2 z (hmem_take z hzp) z hzd rfl)
    (fun z hzs hzt ↦ hdisj.2.2 z hzt z (hmem_drop z hzs) rfl)
  rw [hL_eq]; exact htake_sub.append (hdrop_sub.cons_cons x)
private theorem eq_of_segment_eq {n : ℕ} {u v : TreeRepresentation n}
    (hseg : ∀ i, 1 ≤ i → i ≤ max 1 (n - 1) → segment u i = segment v i) : u = v := by
  have hn := u.pos_of_nonempty
  have hs_eq : ∀ i, 1 ≤ i → i ≤ max 1 (n - 1) → secondIdx u.1 i = secondIdx v.1 i := by
    intro i hi1 hi2; induction i, hi1 using Nat.le_induction with
    | base =>
      have hl := congrArg List.length (hseg 1 le_rfl hi2)
      rw [segment_length_eq u le_rfl hi2, segment_length_eq v le_rfl hi2] at hl; simpa using hl
    | succ k hk ih =>
      have hl := congrArg List.length (hseg (k + 1) (by omega) hi2)
      rw [segment_length_eq u (by omega) hi2, segment_length_eq v (by omega) hi2] at hl
      have hnot1 : ¬(k + 1 ≤ 1) := by omega
      simp only [hnot1, ↓reduceIte, Nat.add_sub_cancel] at hl
      have hsk_u := u.secondIdx_pred_lt_secondIdx (i := k + 1) (by omega) (by omega)
      have hsk_v := v.secondIdx_pred_lt_secondIdx (i := k + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hsk_u hsk_v; have hih := ih (by omega); omega
  have hs_all : ∀ i, 1 ≤ i → i ≤ n → secondIdx u.1 i = secondIdx v.1 i := fun i hi1 hin ↦ by
    by_cases hin' : i = n
    · subst i; rw [u.secondIdx_last, v.secondIdx_last]
    · exact hs_eq i hi1 (by omega)
  ext1; refine List.ext_getElem (by rw [u.length_eq, v.length_eq]) (fun j hju hjv ↦ ?_)
  have hj2 : j < 2 * n := by rw [← u.length_eq]; exact hju
  set x := u.1[j]'hju; obtain ⟨hx1, hxn⟩ := (u.mem_iff).mp (List.getElem_mem hju)
  change 1 ≤ x at hx1; change x ≤ n at hxn
  rcases u.eq_firstIdx_or_eq_secondIdx hj2 with hfj | hsj
  · change j = firstIdx u.1 x at hfj; by_cases hx1' : x = 1
    · rw [hx1'] at hfj; have hj0 : j = 0 := by rw [hfj, u.firstIdx_one]
      have hu0 : x = u.1[0] := by dsimp [x]; simp only [hj0]
      have hv0 : v.1[j]'hjv = v.1[0] := by simp only [hj0]
      exact hu0.trans (u.getElem_zero.trans (v.getElem_zero.symm.trans hv0.symm))
    · have hfx_lt := u.firstIdx_lt_secondIdx_pred (i := x) (by omega) hxn
      have hsx1_le :=
        secondIdx_le_of_le u (a := x - 1) (b := max 1 (n - 1)) (by omega) (by omega) (by omega)
      have hex : ∃ m, 1 ≤ m ∧ m ≤ max 1 (n - 1) ∧ firstIdx u.1 x < secondIdx u.1 m :=
        ⟨max 1 (n - 1), le_max_left 1 _, le_rfl, Nat.lt_of_lt_of_le hfx_lt hsx1_le⟩
      have hm := Nat.find_spec hex
      have hxi : x ∈ segment u (Nat.find hex) :=
        (mem_segment_iff u hm.1 hm.2.1).mpr ⟨hx1, hxn, by
          split_ifs with hm1
          · omega
          · by_contra hlt_m
            exact Nat.find_min hex (m := Nat.find hex - 1) (Nat.sub_lt hm.1 Nat.one_pos)
              ⟨by omega, by omega, Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt_m)
                (u.firstIdx_ne_secondIdx hx1 hxn (by omega) (by omega))⟩, hm.2.2⟩
      have hxiv : x ∈ segment v (Nat.find hex) := hseg _ hm.1 hm.2.1 ▸ hxi
      have hid := congrArg (fun l ↦ l.idxOf x) (hseg _ hm.1 hm.2.1)
      rw [segment_idxOf_eq u hm.1 hm.2.1 hxi, segment_idxOf_eq v hm.1 hm.2.1 hxiv] at hid
      have hlo_eq : (if Nat.find hex ≤ 1 then 0 else secondIdx u.1 (Nat.find hex - 1) + 1) =
          (if Nat.find hex ≤ 1 then 0 else secondIdx v.1 (Nat.find hex - 1) + 1) := by
        split_ifs with hi
        · rfl
        · rw [hs_eq (Nat.find hex - 1) (by omega) (by omega)]
      have h1 := ((mem_segment_iff u hm.1 hm.2.1).mp hxi).2.2.1
      have h2 := ((mem_segment_iff v hm.1 hm.2.1).mp hxiv).2.2.1
      have hj_eq : j = firstIdx v.1 x := by omega
      convert (getElem_firstIdx ((v.mem_iff).mpr ⟨hx1, hxn⟩)).symm using 2
  · change j = secondIdx u.1 x at hsj
    have hj_eq : j = secondIdx v.1 x := hsj.trans (hs_all x hx1 hxn)
    convert (getElem_secondIdx (by rw [v.count_eq_two hx1 hxn])).symm using 2
theorem hopSim_le_numTaxa {n : ℕ} (u v : TreeRepresentation n) : hopSim u v ≤ n :=
  (Finset.sum_le_sum (fun _ _ ↦ lcsLen_le_right _ _)).trans_eq (sum_segment_length_eq v)
theorem eq_of_hopSim_eq_numTaxa {n : ℕ} {u v : TreeRepresentation n}
    (hsim : hopSim u v = n) : u = v := by
  let I := Finset.Icc 1 (max 1 (n - 1))
  have hlen_eq : ∀ j ∈ I, lcsLen (segment u j) (segment v j) = (segment v j).length := by
    rw [← Finset.sum_eq_sum_iff_of_le (fun j _ ↦ lcsLen_le_right _ _)]
    exact hsim.trans (sum_segment_length_eq v).symm
  have hlen_u : ∀ j ∈ I, (segment v j).length = (segment u j).length := by
    rw [← Finset.sum_eq_sum_iff_of_le (fun j hj ↦ by
      obtain ⟨c', hcu', _, hcl'⟩ := exists_sublist_lcsLen (segment u j) (segment v j)
      rw [hlen_eq j hj] at hcl'; rw [← hcl']; exact hcu'.length_le)]
    exact (sum_segment_length_eq v).trans (sum_segment_length_eq u).symm
  refine eq_of_segment_eq (fun i hi1 hi2 ↦ ?_)
  have hi_mem : i ∈ I := Finset.mem_Icc.mpr ⟨hi1, hi2⟩
  obtain ⟨c, hcu, hcv, hcl⟩ := exists_sublist_lcsLen (segment u i) (segment v i)
  rw [hlen_eq i hi_mem] at hcl; have hcv_eq := hcv.eq_of_length hcl
  rw [hcv_eq] at hcu; exact (hcu.eq_of_length (hlen_u i hi_mem)).symm
private theorem seg_one_cons_tail {n : ℕ} (v : TreeRepresentation n) :
    ∃ tv, segment v 1 = 1 :: tv ∧ 1 ∉ tv := by
  have h1 : (segment v 1)[0]'(List.length_pos_of_mem (one_mem_segment_one v)) = 1 := by
    rw [getElem_segment v _]; simpa using v.getElem_zero
  cases hs : segment v 1 with
  | nil => have := one_mem_segment_one v; simp [hs] at this
  | cons a tv =>
    simp only [hs, List.getElem_cons_zero] at h1; subst a
    exact ⟨tv, rfl, (List.nodup_cons.mp (hs ▸ segment_nodup v le_rfl (le_max_left 1 _))).1⟩
private theorem seg_one_pref_ne_nil {n : ℕ} (u v : TreeRepresentation n) {pref suff : List ℕ}
    {x : ℕ} (hcu1 : List.Sublist (pref ++ suff) (segment u 1))
    (hcv1 : List.Sublist (pref ++ x :: suff) (segment v 1))
    (hcl1 : (pref ++ suff).length = lcsLen (segment u 1) (segment v 1)) :
    pref ≠ [] := by
  intro hnil; subst hnil; simp only [List.nil_append] at hcu1 hcv1 hcl1
  obtain ⟨tu, hsu, _⟩ := seg_one_cons_tail u; obtain ⟨tv, hsv, h1_not_tv⟩ := seg_one_cons_tail v
  have hsub_u : List.Sublist suff (1 :: tu) := hsu ▸ hcu1
  have hsub_v : List.Sublist (x :: suff) (1 :: tv) := hsv ▸ hcv1
  have h1_lcs : lcsLen (1 :: tu) (1 :: tv) = 1 + lcsLen tu tv := by simp [lcsLen]
  cases hsub_u with
  | cons _ h1 => cases hsub_v with
    | cons _ h2 =>
      have := le_lcsLen_of_sublist h1 (List.Sublist.trans (List.sublist_cons_self x suff) h2)
      rw [hsu, hsv, h1_lcs] at hcl1; omega
    | cons_cons _ h2 => have := le_lcsLen_of_sublist h1 h2; rw [hsu, hsv, h1_lcs] at hcl1; omega
  | cons_cons _ _ => cases hsub_v with
    | cons _ h2 => exact absurd (h2.subset (by simp)) h1_not_tv
    | cons_cons _ h2 => exact absurd (h2.subset (List.mem_cons_self ..)) h1_not_tv

/-- Constructive upper bound of Theorem 2 (`results.tex` lines 278–282): `u` transforms into `v`
in `n - hopSim u v` valid HOP moves. -/
theorem isHopChain_sub_hopSim {n : ℕ} (u v : TreeRepresentation n) :
    IsHopChain (n - hopSim u v) u v := by
  have hn := u.pos_of_nonempty; generalize hd_eq : n - hopSim u v = d
  induction d generalizing u with
  | zero =>
    have huv := eq_of_hopSim_eq_numTaxa (Nat.le_antisymm (hopSim_le_numTaxa u v) (by omega))
    subst u; exact IsHopChain.refl v
  | succ k ih =>
    have hn2 : 2 ≤ n := by
      by_contra hlt1; have hn1 : n = 1 := by omega
      have h1_mem : 1 ∈ Finset.Icc 1 (max 1 (n - 1)) :=
        Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 _⟩
      have hle1 : 1 ≤ lcsLen (segment u 1) (segment v 1) :=
        le_lcsLen_of_sublist (List.singleton_sublist.mpr (one_mem_segment_one u))
          (List.singleton_sublist.mpr (one_mem_segment_one v))
      have hle2 := Finset.single_le_sum (f := fun i ↦ lcsLen (segment u i) (segment v i))
        (fun _ _ ↦ Nat.zero_le _) h1_mem
      change lcsLen (segment u 1) (segment v 1) ≤ hopSim u v at hle2; omega
    have hmax : max 1 (n - 1) = n - 1 := by omega
    set I := Finset.Icc 1 (n - 1)
    have hlt_sum : ∑ i ∈ I, lcsLen (segment u i) (segment v i) <
        ∑ i ∈ I, (segment v i).length := by
      have hs2 : ∑ i ∈ Finset.Icc 1 (n - 1), (segment v i).length = n := by
        have := sum_segment_length_eq v; rwa [hmax] at this
      dsimp [I]; rw [← hopSim_of_two_le hn2 u v, hs2]; omega
    obtain ⟨i, hi_mem, hi_lt⟩ :
        ∃ i ∈ I, lcsLen (segment u i) (segment v i) < (segment v i).length := by
      by_contra hall; push Not at hall; have := Finset.sum_le_sum hall; omega
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_mem).1
    have hi2 : i ≤ max 1 (n - 1) := by rw [hmax]; exact (Finset.mem_Icc.mp hi_mem).2
    obtain ⟨c, hcu, hcv, hcl⟩ := exists_sublist_lcsLen (segment u i) (segment v i)
    rw [← hcl] at hi_lt
    obtain ⟨pref, suff, x, rfl, hcv'⟩ := exists_sublist_insert_of_lt hcv hi_lt
    have hx_segv : x ∈ segment v i := hcv'.subset (by simp)
    have hx_bounds := (mem_segment_iff v hi1 hi2).mp hx_segv
    have hx2 : 2 ≤ x := by
      by_contra hlt2
      have hx1 : x = 1 := by omega
      by_cases hi_one : i = 1
      · have hpref_ne := seg_one_pref_ne_nil u v (hi_one ▸ hcu) (hi_one ▸ hcv') (hi_one ▸ hcl)
        obtain ⟨tv, hsv, h1_not_tv⟩ := seg_one_cons_tail v
        have hsub_v : List.Sublist (pref ++ 1 :: suff) (1 :: tv) := by
          subst hi_one; simpa [hx1, hsv] using hcv'
        cases pref with
        | nil => exact absurd rfl hpref_ne
        | cons _ ps => simp only [List.cons_append] at hsub_v; cases hsub_v with
          | cons _ h2 => exact absurd (h2.subset (by simp)) h1_not_tv
          | cons_cons _ h2 =>
            exact absurd (h2.subset (List.mem_append_right ps (List.mem_cons_self ..))) h1_not_tv
      · have hnot1 : ¬(i ≤ 1) := by omega
        have hlo1 := hx_bounds.2.2.1; simp only [hnot1, ↓reduceIte, hx1] at hlo1
        rw [v.firstIdx_one] at hlo1; omega
    have hi_le_x1 : i ≤ x - 1 := i_le_sub_one_of_mem_segment v hi1 hi2 hx2 hx_segv
    have hs_le_sx1 := secondIdx_le_of_le u hi1 (by omega) (by omega)
    set lo_u := if i ≤ 1 then 0 else secondIdx u.1 (i - 1) + 1
    have hlo_le_si : lo_u ≤ secondIdx u.1 i := by
      dsimp [lo_u]; split_ifs with hi
      · omega
      · have := u.secondIdx_pred_lt_secondIdx (i := i) (by omega) (by omega); omega
    have hpref_sub : List.Sublist pref (segment u i) :=
      List.Sublist.trans (List.sublist_append_left pref suff) hcu
    let k_idx : ℕ := match pref.getLast? with
      | none => 0 | some last => (segment u i).idxOf last + 1
    have hk_le_len : k_idx ≤ (segment u i).length := by
      dsimp [k_idx]; cases hgl : pref.getLast? with
      | none => exact Nat.zero_le _
      | some last =>
        exact List.idxOf_lt_length_of_mem (hpref_sub.subset (List.mem_of_getLast? hgl))
    have hk_pos_of_i1 : i ≤ 1 → 1 ≤ k_idx := fun hi_le1 ↦ by
      have hi1' : i = 1 := by omega
      have hpref_ne := seg_one_pref_ne_nil u v (hi1' ▸ hcu) (hi1' ▸ hcv') (hi1' ▸ hcl)
      dsimp [k_idx]; rw [List.getLast?_eq_some_getLast hpref_ne]; dsimp only; omega
    set q_ins := lo_u + k_idx
    have hq_bounds : lo_u ≤ q_ins ∧ q_ins ≤ secondIdx u.1 i := by
      have hsl := segment_length_eq u hi1 hi2; dsimp [q_ins, lo_u] at hsl ⊢; omega
    set p := if firstIdx u.1 x < q_ins then q_ins - 1 else q_ins
    have hp1 : 1 ≤ p := by
      dsimp [p]; split_ifs with hfxq
      · have hf_pos : 0 < firstIdx u.1 x := by
          by_contra h0; have hf0 : firstIdx u.1 x = 0 := by omega
          have hg := getElem_firstIdx ((u.mem_iff).mpr ⟨by omega, hx_bounds.2.1⟩)
          simp only [hf0, u.getElem_zero] at hg; omega
        omega
      · by_cases hi_le1 : i ≤ 1
        · have := hk_pos_of_i1 hi_le1; omega
        · dsimp [lo_u] at hq_bounds; simp only [hi_le1, ↓reduceIte] at hq_bounds; omega
    have hp2 : p < secondIdx u.1 (x - 1) := by
      have hf_pred := u.firstIdx_lt_secondIdx_pred hx2 hx_bounds.2.1
      dsimp [p]; split_ifs with hfxq <;> omega
    let w : TreeRepresentation n :=
      ⟨(u.1.erase x).insertIdx p x, isTreeRepresentation_hopMove u hx2 hx_bounds.2.1 hp1 hp2⟩
    have hstep : HopStep u w := ⟨x, hx2, hx_bounds.2.1, p, hp1, hp2, rfl⟩
    obtain ⟨hfx_w, hfy_w, hsy_w⟩ := hopStep_idx_positions (w := w) hx2 hx_bounds.2.1 hp1 hp2 rfl
    have hne_f : ∀ z, 1 ≤ z → z ≤ n → z ≠ x → firstIdx u.1 z ≠ firstIdx u.1 x :=
      fun z hz1 hzn hzx h ↦ hzx (by
        have hg := getElem_firstIdx ((u.mem_iff).mpr ⟨hz1, hzn⟩); simp only [h] at hg
        exact hg.symm.trans (getElem_firstIdx ((u.mem_iff).mpr ⟨by omega, hx_bounds.2.1⟩)))
    have hsim_inc : hopSim u v + 1 ≤ hopSim w v := by
      rw [hopSim_of_two_le hn2 u v, hopSim_of_two_le hn2 w v]
      have hterm_ge : ∀ j ∈ I, lcsLen (segment u j) (segment v j) + (if j = i then 1 else 0) ≤
          lcsLen (segment w j) (segment v j) := by
        intro j hj; have hj' := Finset.mem_Icc.mp hj
        have hj2 : j ≤ max 1 (n - 1) := by rw [hmax]; exact hj'.2
        split_ifs with hji
        · subst j
          suffices hsub_w : List.Sublist (pref ++ x :: suff) (segment w i) by
            have hle := le_lcsLen_of_sublist hsub_w hcv'
            simp only [List.length_append, List.length_cons] at hle hcl; omega
          have hnodup_pxs : (pref ++ x :: suff).Nodup := hcv'.nodup (segment_nodup v hi1 hi2)
          have hne_pxs : ∀ z ∈ pref ++ suff, z ≠ x := fun z hz hzx ↦ by
            subst z; rcases List.mem_append.mp hz with hzp | hzs
            · exact (List.nodup_append.mp hnodup_pxs).2.2 x hzp x (by simp) rfl
            · exact (List.nodup_cons.mp (List.nodup_append.mp hnodup_pxs).2.1).1 hzs
          have hxw_seg : x ∈ segment w i := by
            refine (mem_segment_iff w hi1 hi2).mpr ⟨by omega, hx_bounds.2.1, ?_, ?_⟩
            · rw [hfx_w]; split_ifs with hj1
              · omega
              · rw [hsy_w (i - 1) (by omega) (by omega)]
                have := Ne.symm (u.firstIdx_ne_secondIdx (i := x) (j := i - 1)
                  (by omega) hx_bounds.2.1 (by omega) (by omega))
                dsimp [lo_u, q_ins, p, hopPosMap] at hq_bounds ⊢
                simp only [hj1, ↓reduceIte] at hq_bounds ⊢; split_ifs <;> omega
            · rw [hfx_w, hsy_w i hi1 (by omega)]
              have := Ne.symm (u.firstIdx_ne_secondIdx (i := x) (j := i)
                (by omega) hx_bounds.2.1 hi1 (by omega))
              dsimp [q_ins, p, hopPosMap] at hq_bounds ⊢; split_ifs <;> omega
          have her_w : List.Sublist (pref ++ suff) ((segment w i).erase x) := by
            rw [erase_segment_hopStep (w := w) hx2 hx_bounds.2.1 hp1 hp2 rfl hi1 hi2,
              ← List.erase_of_not_mem (fun h ↦ hne_pxs x h rfl)]; exact hcu.erase x
          have hidx_rel : ∀ z, z ∈ segment u i → z ∈ segment w i → z ≠ x →
              (firstIdx u.1 z - lo_u < k_idx → (segment w i).idxOf z < (segment w i).idxOf x) ∧
              (k_idx ≤ firstIdx u.1 z - lo_u →
                (segment w i).idxOf x < (segment w i).idxOf z) := by
            intro z hzu hzw hzx; have hzu' := (mem_segment_iff u hi1 hi2).mp hzu
            have hlo_z : lo_u ≤ firstIdx u.1 z := hzu'.2.2.1
            have hlo_zw := ((mem_segment_iff w hi1 hi2).mp hzw).2.2.1
            have hlo_xw := ((mem_segment_iff w hi1 hi2).mp hxw_seg).2.2.1
            have hfz_ne := hne_f z hzu'.1 hzu'.2.1 hzx
            have hlt_p := hopPosMap_lt_iff (firstIdx u.1 x) q_ins (firstIdx u.1 z) hfz_ne
            change (firstIdx u.1 z < q_ins ↔
              hopPosMap (firstIdx u.1 x) p (firstIdx u.1 z) < p) ∧
              (q_ins ≤ firstIdx u.1 z ↔
              p < hopPosMap (firstIdx u.1 x) p (firstIdx u.1 z)) at hlt_p
            rw [segment_idxOf_eq w hi1 hi2 hzw, segment_idxOf_eq w hi1 hi2 hxw_seg,
              hfx_w, hfy_w z hzu'.1 hzu'.2.1 hzx]
            by_cases hi_le1 : i ≤ 1
            · simp only [hi_le1, ↓reduceIte] at lo_u q_ins hlo_zw hlo_xw ⊢
              dsimp only [q_ins, lo_u] at hlo_zw hlo_xw ⊢
              exact ⟨fun h1 ↦ hlt_p.1.mp (by omega), fun h1 ↦ hlt_p.2.mp (by omega)⟩
            · have hlo_u_eq : lo_u = secondIdx u.1 (i - 1) + 1 := ite_eq_right hi_le1
              have hq_eq : q_ins = secondIdx u.1 (i - 1) + 1 + k_idx := by
                dsimp only [q_ins]; rw [hlo_u_eq]
              simp only [hi_le1, ↓reduceIte] at hlo_z hlo_zw hlo_xw ⊢
              rw [hlo_u_eq] at hlo_z
              rw [hq_eq] at hlt_p
              have hfz_sum : firstIdx u.1 z =
                  (secondIdx u.1 (i - 1) + 1) +
                    (firstIdx u.1 z - (secondIdx u.1 (i - 1) + 1)) :=
                (Nat.add_sub_of_le hlo_z).symm
              rw [hfy_w z hzu'.1 hzu'.2.1 hzx] at hlo_zw
              rw [hfx_w] at hlo_xw
              exact ⟨fun h1 ↦ by
                  rw [hlo_u_eq] at h1
                  have hfz_lt : firstIdx u.1 z < secondIdx u.1 (i - 1) + 1 + k_idx := by
                    rw [hfz_sum]; exact Nat.add_lt_add_left h1 _
                  exact Nat.sub_lt_sub_right hlo_zw (hlt_p.1.mp hfz_lt),
                fun h1 ↦ by
                  rw [hlo_u_eq] at h1
                  have hfz_ge : secondIdx u.1 (i - 1) + 1 + k_idx ≤ firstIdx u.1 z := by
                    rw [hfz_sum]; exact Nat.add_le_add_left h1 _
                  exact Nat.sub_lt_sub_right hlo_xw (hlt_p.2.mp hfz_ge)⟩
          refine sublist_insert_of_erase_sublist hxw_seg (segment_nodup w hi1 hi2) her_w ?_ ?_
          · intro z hzp; have hzu := hpref_sub.subset hzp
            have hzw := ((segment_nodup w hi1 hi2).mem_erase_iff.mp
              (her_w.subset (List.mem_append_left suff hzp))).2
            refine (hidx_rel z hzu hzw (hne_pxs z (List.mem_append_left suff hzp))).1 ?_
            rw [← segment_idxOf_eq u hi1 hi2 hzu]
            have hne_nil : pref ≠ [] := List.ne_nil_of_mem hzp
            dsimp [k_idx]; rw [List.getLast?_eq_some_getLast hne_nil]
            set last := pref.getLast hne_nil; have hlast_mem := List.getLast_mem hne_nil
            by_cases hzl : z = last
            · rw [hzl]; dsimp only; omega
            · have hidx_last : pref.idxOf last = pref.length - 1 := by
                have hidx := (List.nodup_append.mp hnodup_pxs).1.idxOf_getElem
                  (i := pref.length - 1)
                  (h := Nat.sub_lt (List.length_pos_of_mem hzp) Nat.one_pos)
                dsimp [last]; rw [List.getLast_eq_getElem hne_nil]; exact hidx
              have hp_lt : pref.idxOf z < pref.idxOf last := by
                have := List.idxOf_lt_length_of_mem hzp
                have hne_i : pref.idxOf z ≠ pref.idxOf last := fun h ↦ hzl (by
                  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hzp)
                  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hlast_mem)
                  simp only [h] at h1; exact h1.symm.trans h2)
                omega
              have hseg_lt :=
                sublist_idxOf_lt hpref_sub (segment_nodup u hi1 hi2) hzp hlast_mem hp_lt
              change (segment u i).idxOf z < (segment u i).idxOf last at hseg_lt
              dsimp only; omega
          · intro z hzs
            have hzu := (List.Sublist.trans (List.sublist_append_right pref suff) hcu).subset hzs
            have hzw := ((segment_nodup w hi1 hi2).mem_erase_iff.mp
              (her_w.subset (List.mem_append_right pref hzs))).2
            refine (hidx_rel z hzu hzw (hne_pxs z (List.mem_append_right pref hzs))).2 ?_
            rw [← segment_idxOf_eq u hi1 hi2 hzu]; dsimp [k_idx]; cases hgl : pref.getLast? with
            | none => exact Nat.zero_le _
            | some last =>
              have hlast_mem : last ∈ pref := List.mem_of_getLast? hgl
              have hz_not_p : z ∉ pref := fun h ↦
                (List.nodup_append.mp (hcu.nodup (segment_nodup u hi1 hi2))).2.2 z h z hzs rfl
              have hcu_lt : (pref ++ suff).idxOf last < (pref ++ suff).idxOf z := by
                rw [List.idxOf_append, List.idxOf_append]; simp [hlast_mem, hz_not_p]
                have := List.idxOf_lt_length_of_mem hlast_mem; omega
              have := sublist_idxOf_lt hcu (segment_nodup u hi1 hi2)
                (List.mem_append_left suff hlast_mem) (List.mem_append_right pref hzs) hcu_lt
              dsimp only; omega
        · obtain ⟨cj, hcju, hcjv, _⟩ := exists_sublist_lcsLen (segment u j) (segment v j)
          have hxj_v : x ∉ segment v j := fun hxv ↦
            hji (segment_disjoint v hj'.1 hj2 hi1 hi2 hxv hx_segv)
          have hcj_er : List.Sublist cj ((segment u j).erase x) := by
            rw [← List.erase_of_not_mem (fun h ↦ hxj_v (hcjv.subset h))]; exact hcju.erase x
          rw [← erase_segment_hopStep (w := w) hx2 hx_bounds.2.1 hp1 hp2 rfl hj'.1 hj2] at hcj_er
          have hle := le_lcsLen_of_sublist (List.Sublist.trans hcj_er List.erase_sublist) hcjv
          omega
      have hsum := Finset.sum_le_sum hterm_ge; rw [Finset.sum_add_distrib] at hsum
      have hone : ∑ j ∈ I, (if j = i then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single i] <;> simp_all
      rw [hone] at hsum; exact hsum
    have hstep_le := hopSim_step_le hstep v
    exact IsHopChain.step hstep (ih w (by have := hopSim_le_numTaxa w v; omega))

/-- **Theorem 2 (`\label{thm:HOP_dist}`, `results.tex` lines 267–271)**: for any two tree
representation vectors `u, v : TreeRepresentation n`, `d_HOP(u, v) = n - Sim_HOP(u, v)`. -/
theorem hopDist_eq_sub_hopSim {n : ℕ} (u v : TreeRepresentation n) :
    hopDist u v = n - hopSim u v := by
  refine Nat.le_antisymm (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ (isHopChain_sub_hopSim u v)) ?_
  refine le_csInf ⟨n - hopSim u v, isHopChain_sub_hopSim u v⟩ (fun k hk ↦ ?_)
  induction hk with
  | refl w =>
    have hself : hopSim w w = n := by
      dsimp [hopSim, hopSimList]; simp only [lcsLen_self]; exact sum_segment_length_eq w
    omega
  | @step m u' w' v' hs _ ih => have hstep := hopSim_step_le hs v'; omega

end HopDistanceTheorem

theorem hopStep_def {n : ℕ} (u v : TreeRepresentation n) :
    HopStep u v ↔
      ∃ x : ℕ, 2 ≤ x ∧ x ≤ n ∧ ∃ p : ℕ, 1 ≤ p ∧ p < secondIdx u.1 (x - 1) ∧
        v.1 = (u.1.erase x).insertIdx p x :=
  Iff.rfl

theorem hopDist_def {n : ℕ} (u v : TreeRepresentation n) :
    hopDist u v = sInf {k : ℕ | IsHopChain k u v} := rfl

theorem segmentList_def (v : List ℕ) (i : ℕ) :
    segmentList v i =
      let lo := if i ≤ 1 then 0 else secondIdx v (i - 1) + 1
      (v.drop lo).take (secondIdx v i - lo) := rfl

theorem segment_def {n : ℕ} (v : TreeRepresentation n) (i : ℕ) :
    segment v i = segmentList v.1 i := rfl

theorem hopSimList_def (n : ℕ) (u v : List ℕ) :
    hopSimList n u v =
      ∑ i ∈ Finset.Icc 1 (max 1 (n - 1)), lcsLen (segmentList u i) (segmentList v i) :=
  rfl

theorem hopSim_def {n : ℕ} (u v : TreeRepresentation n) :
    hopSim u v = hopSimList n u.1 v.1 := rfl

end Papers.arxiv_2405_07110
