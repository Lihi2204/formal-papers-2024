module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07897.PauliStabilizer
public import Papers.arxiv_2410_07897.Trellis
public import Papers.arxiv_2410_07897.ShannonProduct
public import Papers.arxiv_2410_07897.MultiGoalTrellis
public import Papers.arxiv_2410_07897.ExtendedJointGenerator

import Mathlib.Tactic

/-!
# Restricted TOF and Shannon Product of Multi-Goal Atomic Trellises

Formalizes Sections 5.2–5.3 (`def:restof`, `def:ma`, Corollary on restricted TOF, and
Example `eq:gen_joint1` for `[[4, 2, 2]]`) of Stylianou, Sidorenko, Deppe, and Boche
(`arXiv:2410.07897v1`):
- `IsRestrictedTOF`, `extendPauliGenerator_isTOF_of_isRestrictedTOF`: restricted TOF matrices
  extend to full TOF matrices `G^+`.
- `multiGoalAtomicTrellis`, `multiGoalAtomicTrellis_presentsJointCode`: minimal 2-goal atomic
  trellises `T(l)` for `{1, l}`.
- `multiGoalShannonTrellis`, `multiGoalShannonIsoPrefixExtend`,
  `multiGoalShannonTrellis_isMinimal_of_isRestrictedTOF`,
  `prefixExtendGenerator_isMinimal_of_isRestrictedTOF`: equivalence and minimality of the
  Shannon product of multi-goal atomic trellises and `prefixTrellis (generatorTrellis G^+)`.
- `fourQubitJointTOF`, `fourQubitJointTOF_isMinimalJoint`: verification of the `[[4, 2, 2]]`
  multi-goal trellis (`1, 4, 16, 64, 16` vertices, `|V| = 101`, `|E| = 148`, `2|E| - |V| = 195`).
-/

@[expose] public section

namespace Papers.arxiv_2410_07897

open Function

universe u u' v

/-! ## 1. Restricted TOF (`def:restof`), Multi-Goal Atomic Trellises (`def:ma`), & §5.3 -/

section RestrictedTOFAndMultiGoalAtomic

private lemma activeAt_def {n : ℕ} (g : Fin n → Pauli1) (t : Fin (n + 1)) :
    activeAt g t ↔ g ≠ 1 ∧ leftIndex g < t.1 ∧ t.1 ≤ rightIndex g := Iff.rfl

/-- Restricted TOF (`def:restof`, line 868): `(G_S ; G_L)` has the `L`-property and `G_S` is
in Trellis-Oriented Form. -/
def IsRestrictedTOF {rS rL n : ℕ}
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1) : Prop :=
  HasLProperty (Fin.append G_S G_L) ∧ IsTOF G_S

instance instDecidableIsRestrictedTOF {rS rL n : ℕ}
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1) :
    Decidable (IsRestrictedTOF G_S G_L) := instDecidableAnd

private lemma ne_one_of_append_one {n rL : ℕ} {g : Fin n → Pauli1}
    (h : Fin.append g (1 : Fin rL → Pauli1) ≠ 1) : g ≠ 1 :=
  fun hg ↦ h (by rw [hg]; ext m; induction m using Fin.addCases <;> simp)

private lemma leftIndex_append_left {n rL : ℕ} (g : Fin n → Pauli1) (b : Fin rL → Pauli1)
    (hg : g ≠ 1) : Fin.append g b ≠ 1 ∧ leftIndex (Fin.append g b) = leftIndex g := by
  have hg' : Fin.append g b ≠ 1 := fun h ↦
    hg (funext fun i ↦ by simpa using congrFun h (Fin.castAdd rL i))
  have hle : leftIndex (Fin.append g b) ≤ leftIndex g := leftIndex_le_of_ne_one
    (i := Fin.castAdd rL ⟨_, leftIndex_lt_n_of_ne_one hg⟩)
    (by rw [Fin.append_left]; exact g_leftIndex_ne_one hg)
  have hlt : leftIndex (Fin.append g b) < n := lt_of_le_of_lt hle (leftIndex_lt_n_of_ne_one hg)
  have hj₀ := g_leftIndex_ne_one hg'
  rw [show (⟨leftIndex (Fin.append g b), leftIndex_lt_n_of_ne_one hg'⟩ : Fin (n + rL)) =
    Fin.castAdd rL ⟨_, hlt⟩ from rfl, Fin.append_left] at hj₀
  exact ⟨hg', le_antisymm hle (leftIndex_le_of_ne_one hj₀)⟩

private lemma rightIndex_append_one_eq {n rL : ℕ} (g : Fin n → Pauli1) (hg : g ≠ 1) :
    rightIndex (Fin.append g (1 : Fin rL → Pauli1)) = rightIndex g := by
  have hg' := (leftIndex_append_left g (1 : Fin rL → Pauli1) hg).1
  refine le_antisymm ?_ (le_rightIndex_of_ne_one
    (i := Fin.castAdd rL ⟨_, rightIndex_lt_n_of_ne_one hg⟩)
    (by rw [Fin.append_left]; exact g_rightIndex_ne_one hg))
  have hj₀ := g_rightIndex_ne_one hg'
  rcases lt_or_ge (rightIndex (Fin.append g (1 : Fin rL → Pauli1))) n with hlt | hge
  · rw [show (⟨rightIndex (Fin.append g 1), rightIndex_lt_n_of_ne_one hg'⟩ : Fin (n + rL)) =
      Fin.castAdd rL ⟨_, hlt⟩ from rfl, Fin.append_left] at hj₀; exact le_rightIndex_of_ne_one hj₀
  · rw [show (⟨rightIndex (Fin.append g 1), rightIndex_lt_n_of_ne_one hg'⟩ : Fin (n + rL)) =
      Fin.natAdd n ⟨rightIndex (Fin.append g 1) - n, by
        have := rightIndex_lt_n_of_ne_one hg'; omega⟩ from Fin.ext (by simp; omega),
      Fin.append_right] at hj₀; exact absurd rfl hj₀

private lemma append_singleX_ne_one {n rL : ℕ} (l : Fin n → Pauli1) (j : Fin rL) :
    Fin.append l (singleX j) ≠ 1 := fun h ↦ by
  have hx := congrFun h (Fin.natAdd n j); simp [Pauli1.one_def] at hx

private lemma leftIndex_append_singleX_of_eq_one {n rL : ℕ} (j : Fin rL) :
    Fin.append (1 : Fin n → Pauli1) (singleX j) ≠ 1 ∧
      leftIndex (Fin.append (1 : Fin n → Pauli1) (singleX j)) = n + j.1 := by
  have hne := append_singleX_ne_one (1 : Fin n → Pauli1) j; have hk₀ := g_leftIndex_ne_one hne
  induction k : (⟨leftIndex (Fin.append (1 : Fin n → Pauli1) (singleX j)),
      leftIndex_lt_n_of_ne_one hne⟩ : Fin (n + rL)) using Fin.addCases with
  | left i => simp [k] at hk₀
  | right s =>
    simp only [k, Fin.append_right, singleX_apply, Pauli1.one_def, ne_eq, ite_eq_right_iff,
      reduceCtorEq, not_forall, exists_prop] at hk₀
    exact ⟨hne, (congrArg Fin.val k).trans (by rw [Fin.val_natAdd, hk₀.1])⟩

private lemma rightIndex_append_singleX {n rL : ℕ} (l : Fin n → Pauli1) (j : Fin rL) :
    Fin.append l (singleX j) ≠ 1 ∧ rightIndex (Fin.append l (singleX j)) = n + j.1 := by
  have hne := append_singleX_ne_one l j; have hk₀ := g_rightIndex_ne_one hne
  have hge : n + j.1 ≤ rightIndex (Fin.append l (singleX j)) := by
    simpa [Fin.val_natAdd] using le_rightIndex_of_ne_one (g := Fin.append l (singleX j))
      (i := Fin.natAdd n j) (by simp [Pauli1.one_def])
  let s : Fin rL := ⟨rightIndex (Fin.append l (singleX j)) - n,
    by have := rightIndex_lt_n_of_ne_one hne; omega⟩
  rw [show (⟨rightIndex (Fin.append l (singleX j)), rightIndex_lt_n_of_ne_one hne⟩ :
    Fin (n + rL)) = Fin.natAdd n s from Fin.ext (by simp [s]; omega), Fin.append_right] at hk₀
  have hsj : s = j := by by_contra hns; exact hk₀ (by simp [hns, Pauli1.one_def])
  exact ⟨hne, by have := congrArg Fin.val hsj; simp only [s] at this; omega⟩

private lemma tof_prop_of_subset_singleton {r : ℕ} (k₀ : Fin r) {S : Finset (Fin r)}
    (hS : S ⊆ {k₀}) (f : Fin r → Pauli1) :
    S.card ≤ 2 ∧ ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → f k₁ ≠ f k₂ :=
  ⟨(Finset.card_le_card hS).trans (by simp), fun _ h1 _ h2 hne ↦
    absurd ((Finset.mem_singleton.mp (hS h1)).trans (Finset.mem_singleton.mp (hS h2)).symm) hne⟩

/-- **Restricted TOF extension (line 871)**: if `(G_S, G_L)` is in restricted TOF, then
`extendPauliGenerator G_S G_L` is in TOF. -/
theorem extendPauliGenerator_isTOF_of_isRestrictedTOF {rS rL n : ℕ}
    {G_S : Fin rS → Fin n → Pauli1} {G_L : Fin rL → Fin n → Pauli1}
    (hRTOF : IsRestrictedTOF G_S G_L) : IsTOF (extendPauliGenerator G_S G_L) := by
  change HasLProperty (extendPauliGenerator G_S G_L) ∧ HasRProperty (extendPauliGenerator G_S G_L)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · induction t using Fin.addCases with
    | left s =>
      have hsub : leftRowsAt (extendPauliGenerator G_S G_L) (Fin.castAdd rL s) =
          leftRowsAt (Fin.append G_S G_L) s := by
        ext k; simp only [mem_leftRowsAt, Fin.val_castAdd]
        induction k using Fin.addCases with
        | left i =>
          simp only [extendPauliGenerator_def, Fin.append_left]
          exact ⟨fun ⟨hk, hL⟩ ↦ let hi := ne_one_of_append_one hk
              ⟨hi, (leftIndex_append_left (G_S i) 1 hi).2.symm.trans hL⟩,
            fun ⟨hi, hL⟩ ↦ ⟨(leftIndex_append_left (G_S i) 1 hi).1,
              (leftIndex_append_left (G_S i) 1 hi).2.trans hL⟩⟩
        | right j =>
          simp only [extendPauliGenerator_def, Fin.append_right]
          refine ⟨fun ⟨_, hL⟩ ↦ ?_, fun ⟨hj, hL⟩ ↦
            ⟨(leftIndex_append_left (G_L j) (singleX j) hj).1,
             (leftIndex_append_left (G_L j) (singleX j) hj).2.trans hL⟩⟩
          have hj : G_L j ≠ 1 := fun h ↦ by
            have h2 := (leftIndex_append_singleX_of_eq_one (n := n) j).2
            rw [h] at hL; rw [hL] at h2; exact absurd h2 (by have := s.2; omega)
          exact ⟨hj, (leftIndex_append_left (G_L j) (singleX j) hj).2.symm.trans hL⟩
      rw [hsub]; refine ⟨(hRTOF.1 s).1, fun k₁ hk₁ k₂ hk₂ hne ↦ ?_⟩
      have heq := (hRTOF.1 s).2 k₁ hk₁ k₂ hk₂ hne
      induction k₁ using Fin.addCases <;> induction k₂ using Fin.addCases <;>
        simpa [extendPauliGenerator_def] using heq
    | right s =>
      refine tof_prop_of_subset_singleton (Fin.natAdd rS s) (fun k hk ↦ ?_) _
      rw [mem_leftRowsAt] at hk; rw [Finset.mem_singleton]
      induction k using Fin.addCases with
      | left i =>
        simp only [extendPauliGenerator_def, Fin.append_left] at hk
        have hi := ne_one_of_append_one hk.1; have := leftIndex_lt_n_of_ne_one hi
        have hL := (leftIndex_append_left (G_S i) 1 hi).2.symm.trans hk.2; simp at hL; omega
      | right j =>
        simp only [extendPauliGenerator_def, Fin.append_right] at hk
        by_cases hj : G_L j = 1
        · rw [hj] at hk
          have hL := (leftIndex_append_singleX_of_eq_one (n := n) j).2.symm.trans hk.2
          simp only [Fin.val_natAdd, add_left_cancel_iff] at hL
          exact congrArg (Fin.natAdd rS) (Fin.ext hL)
        · have := leftIndex_lt_n_of_ne_one hj
          have hL := (leftIndex_append_left (G_L j) (singleX j) hj).2.symm.trans hk.2
          simp at hL; omega
  · induction t using Fin.addCases with
    | left s =>
      have hmap : rightRowsAt (extendPauliGenerator G_S G_L) (Fin.castAdd rL s) =
          (rightRowsAt G_S s).map (Fin.castAddEmb rL) := by
        ext k; simp only [mem_rightRowsAt, Finset.mem_map, Fin.val_castAdd]
        induction k using Fin.addCases with
        | left i =>
          simp only [extendPauliGenerator_def, Fin.append_left]; constructor
          · rintro ⟨hk, hR⟩; have hi := ne_one_of_append_one hk
            exact ⟨i, ⟨hi, (rightIndex_append_one_eq (rL := rL) (G_S i) hi).symm.trans hR⟩, rfl⟩
          · rintro ⟨i', ⟨hi', hR'⟩, hEq⟩
            obtain rfl : i' = i := Fin.ext (by simpa using congrArg Fin.val hEq)
            exact ⟨(leftIndex_append_left (G_S i') 1 hi').1,
              (rightIndex_append_one_eq (rL := rL) (G_S i') hi').trans hR'⟩
        | right j =>
          simp only [extendPauliGenerator_def, Fin.append_right]
          exact ⟨fun ⟨_, hR⟩ ↦ absurd ((rightIndex_append_singleX (G_L j) j).2.symm.trans hR)
            (by omega), fun ⟨_, _, hEq⟩ ↦ absurd hEq (by simp [Fin.ext_iff]; omega)⟩
      rw [hmap, Finset.card_map]; refine ⟨(hRTOF.2.2 s).1, fun k₁ hk₁ k₂ hk₂ hne ↦ ?_⟩
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp hk₁
      obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_map.mp hk₂
      simpa [extendPauliGenerator_def] using
        (hRTOF.2.2 s).2 i₁ hi₁ i₂ hi₂ fun h ↦ hne (congrArg _ h)
    | right s =>
      refine tof_prop_of_subset_singleton (Fin.natAdd rS s) (fun k hk ↦ ?_) _
      rw [mem_rightRowsAt] at hk; rw [Finset.mem_singleton]
      induction k using Fin.addCases with
      | left i =>
        simp only [extendPauliGenerator_def, Fin.append_left] at hk
        have hi := ne_one_of_append_one hk.1; have := rightIndex_lt_n_of_ne_one hi
        have hR := (rightIndex_append_one_eq (rL := rL) (G_S i) hi).symm.trans hk.2
        simp at hR; omega
      | right j =>
        simp only [extendPauliGenerator_def, Fin.append_right] at hk
        have hR := (rightIndex_append_singleX (G_L j) j).2.symm.trans hk.2
        simp only [Fin.val_natAdd, add_left_cancel_iff] at hR
        exact congrArg (Fin.natAdd rS) (Fin.ext hR)

/-- Multi-goal active predicate at layer `t` for `l : Fin n → Pauli1`: `l ≠ 1 ∧ L(l) < t`. -/
def mgActiveAt {n : ℕ} (l : Fin n → Pauli1) (t : Fin (n + 1)) : Prop := l ≠ 1 ∧ leftIndex l < t.1

instance instDecidableMgActiveAt {n : ℕ} (l : Fin n → Pauli1) (t : Fin (n + 1)) :
    Decidable (mgActiveAt l t) := inferInstanceAs (Decidable (l ≠ 1 ∧ leftIndex l < t.1))

@[simp] lemma not_mgActiveAt_zero {n : ℕ} (l : Fin n → Pauli1) : ¬ mgActiveAt l 0 := by
  simp [mgActiveAt]

@[simp] lemma mgActiveAt_last_iff {n : ℕ} (l : Fin n → Pauli1) :
    mgActiveAt l (Fin.last n) ↔ l ≠ 1 := ⟨fun h ↦ h.1, fun hl ↦ ⟨hl, leftIndex_lt_n_of_ne_one hl⟩⟩

/-- Multi-goal atomic trellis `T(l)` (`def:ma`, line 891): minimal 2-goal trellis of `{1, l}`. -/
def multiGoalAtomicTrellis {n : ℕ} (l : Fin n → Pauli1) : Trellis.{0, 0} n (fun _ ↦ Pauli1) where
  V t := { b : Bool // b = false ∨ mgActiveAt l t }
  fintypeV _ := inferInstance; decEqV _ := inferInstance
  E t := Finset.univ.filter fun e ↦
    (e.1.1 = false ∧ e.2.1.1 = false ∧ e.2.2 = 1) ∨
      (l ≠ 1 ∧ e.1.1 = decide (mgActiveAt l t.castSucc) ∧
        e.2.1.1 = decide (mgActiveAt l t.succ) ∧ e.2.2 = l t)

lemma mem_multiGoalAtomicTrellis_E {n : ℕ} {l : Fin n → Pauli1} {t : Fin n}
    {u : (multiGoalAtomicTrellis l).V t.castSucc} {w : (multiGoalAtomicTrellis l).V t.succ}
    {a : Pauli1} :
    (u, w, a) ∈ (multiGoalAtomicTrellis l).E t ↔
      (u.1 = false ∧ w.1 = false ∧ a = 1) ∨
        (l ≠ 1 ∧ u.1 = decide (mgActiveAt l t.castSucc) ∧
          w.1 = decide (mgActiveAt l t.succ) ∧ a = l t) :=
  (Finset.mem_filter (a := (u, w, a))).trans (and_iff_right (Finset.mem_univ _))

lemma card_multiGoalAtomicTrellis_V {n : ℕ} (l : Fin n → Pauli1) (t : Fin (n + 1)) :
    Fintype.card ((multiGoalAtomicTrellis l).V t) = if mgActiveAt l t then 2 else 1 := by
  change Fintype.card { b : Bool // b = false ∨ mgActiveAt l t } = _
  split_ifs with h
  · rw [Fintype.card_congr ⟨Subtype.val, fun b ↦ ⟨b, Or.inr h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Fintype.card_bool]
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨false, Or.inl rfl⟩, fun ⟨_, hb⟩ ↦
      Subtype.ext (hb.elim id fun ha ↦ absurd ha h)⟩

private def mgZeroPath {n : ℕ} (l : Fin n → Pauli1) : (multiGoalAtomicTrellis l).Path where
  verts _ := ⟨false, Or.inl rfl⟩; word := 1
  edge_mem _ := mem_multiGoalAtomicTrellis_E.mpr (Or.inl ⟨rfl, rfl, rfl⟩)

private def mgGenPath {n : ℕ} {l : Fin n → Pauli1} (hl : l ≠ 1) :
    (multiGoalAtomicTrellis l).Path where
  verts t := ⟨decide (mgActiveAt l t),
    if h : mgActiveAt l t then Or.inr h else Or.inl (decide_eq_false h)⟩
  word := l; edge_mem _ := mem_multiGoalAtomicTrellis_E.mpr (Or.inr ⟨hl, rfl, rfl, rfl⟩)

theorem multiGoalAtomicTrellis_isRooted {n : ℕ} (l : Fin n → Pauli1) :
    Fintype.card ((multiGoalAtomicTrellis l).V 0) = 1 := by
  rw [card_multiGoalAtomicTrellis_V]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_mgActiveAt_zero l)

lemma activeAt_castAdd_iff {rL n : ℕ} (g : Fin n → Pauli1) (t : Fin (n + 1)) :
    activeAt (Fin.append g (1 : Fin rL → Pauli1)) ⟨t.1, by omega⟩ ↔ activeAt g t := by
  simp only [activeAt_def]; constructor
  · rintro ⟨hg', hL, hR⟩; have hg := ne_one_of_append_one hg'
    exact ⟨hg, (leftIndex_append_left g (1 : Fin rL → Pauli1) hg).2 ▸ hL,
      (rightIndex_append_one_eq (rL := rL) g hg).symm ▸ hR⟩
  · rintro ⟨hg, hL, hR⟩; have h1 := leftIndex_append_left g (1 : Fin rL → Pauli1) hg
    exact ⟨h1.1, h1.2.symm ▸ hL, (rightIndex_append_one_eq (rL := rL) g hg).symm ▸ hR⟩

lemma activeAt_singleX_castAdd_iff {rL n : ℕ} (l : Fin n → Pauli1) (j : Fin rL)
    (t : Fin (n + 1)) :
    activeAt (Fin.append l (singleX j)) ⟨t.1, by omega⟩ ↔ mgActiveAt l t := by
  simp only [activeAt_def, mgActiveAt]; constructor
  · rintro ⟨_, hL, _⟩; by_cases hl : l = 1
    · rw [hl, (leftIndex_append_singleX_of_eq_one (n := n) j).2] at hL; have := t.2; omega
    · exact ⟨hl, (leftIndex_append_left l (singleX j) hl).2 ▸ hL⟩
  · rintro ⟨hl, hL⟩; have h1 := leftIndex_append_left l (singleX j) hl
    exact ⟨h1.1, h1.2.symm ▸ hL, by rw [(rightIndex_append_singleX l j).2]; have := t.2; omega⟩

lemma atomic_extend_left_edge_iff {rL n : ℕ} {g : Fin n → Pauli1} {g_ext : Fin (n + rL) → Pauli1}
    (hg_eq : g_ext = Fin.append g (1 : Fin rL → Pauli1)) (t : Fin n)
    {u : (atomicTrellis g).V t.castSucc} {w : (atomicTrellis g).V t.succ}
    {u' : (atomicTrellis g_ext).V (Fin.castAdd rL t).castSucc}
    {w' : (atomicTrellis g_ext).V (Fin.castAdd rL t).succ}
    (hu : u'.1 = u.1) (hw : w'.1 = w.1) {a : Pauli1} :
    (u, w, a) ∈ (atomicTrellis g).E t ↔
      (u', w', a) ∈ (atomicTrellis g_ext).E (Fin.castAdd rL t) := by
  subst hg_eq; rw [mem_atomicTrellis_E, mem_atomicTrellis_E, hu, hw]
  have h1 : activeAt (Fin.append g (1 : Fin rL → Pauli1)) (Fin.castAdd rL t).castSucc ↔
      activeAt g t.castSucc := activeAt_castAdd_iff g t.castSucc
  have h2 : activeAt (Fin.append g (1 : Fin rL → Pauli1)) (Fin.castAdd rL t).succ ↔
      activeAt g t.succ := activeAt_castAdd_iff g t.succ
  have hg : Fin.append g (1 : Fin rL → Pauli1) ≠ 1 ↔ g ≠ 1 :=
    ⟨ne_one_of_append_one, fun h ↦ (leftIndex_append_left g 1 h).1⟩
  simp only [h1, h2, Fin.append_left, hg]

lemma mgAtomic_extend_right_edge_iff {rL n : ℕ} {l : Fin n → Pauli1} {j : Fin rL}
    {l_ext : Fin (n + rL) → Pauli1} (hl_eq : l_ext = Fin.append l (singleX j)) (t : Fin n)
    {u : (multiGoalAtomicTrellis l).V t.castSucc} {w : (multiGoalAtomicTrellis l).V t.succ}
    {u' : (atomicTrellis l_ext).V (Fin.castAdd rL t).castSucc}
    {w' : (atomicTrellis l_ext).V (Fin.castAdd rL t).succ}
    (hu : u'.1 = u.1) (hw : w'.1 = w.1) {a : Pauli1} :
    (u, w, a) ∈ (multiGoalAtomicTrellis l).E t ↔
      (u', w', a) ∈ (atomicTrellis l_ext).E (Fin.castAdd rL t) := by
  subst hl_eq; rw [mem_multiGoalAtomicTrellis_E, mem_atomicTrellis_E, hu, hw]
  have h1 : activeAt (Fin.append l (singleX j)) (Fin.castAdd rL t).castSucc ↔
      mgActiveAt l t.castSucc := activeAt_singleX_castAdd_iff l j t.castSucc
  have h2 : activeAt (Fin.append l (singleX j)) (Fin.castAdd rL t).succ ↔
      mgActiveAt l t.succ := activeAt_singleX_castAdd_iff l j t.succ
  simp only [h1, h2, Fin.append_left, (rightIndex_append_singleX l j).1, ne_eq,
    not_false_eq_true, true_and]
  by_cases hl : l = 1
  · subst hl; simp [show ∀ t', ¬ mgActiveAt (1 : Fin n → Pauli1) t' from fun _ h ↦ h.1 rfl]
  · simp [hl]

private def mgAtomicIsoPrefix {n : ℕ} (l : Fin n → Pauli1) :
    TrellisIso (multiGoalAtomicTrellis l)
      (prefixTrellis (n := n) (r := 1)
        (atomicTrellis (Fin.append l (singleX (0 : Fin 1))))) where
  vertEquiv t := Equiv.subtypeEquivRight fun _ ↦
    (or_congr_right (activeAt_singleX_castAdd_iff l (0 : Fin 1) t)).symm
  edge_iff t _ _ _ := mgAtomic_extend_right_edge_iff rfl t rfl rfl

theorem multiGoalAtomicTrellis_isReduced {n : ℕ} (l : Fin n → Pauli1) :
    (multiGoalAtomicTrellis l).IsReduced :=
  (mgAtomicIsoPrefix l).isReduced_iff.mpr (prefixTrellis_isReduced (atomicTrellis_isReduced _))

theorem multiGoalAtomicTrellis_isBiproper {n : ℕ} (l : Fin n → Pauli1) :
    (multiGoalAtomicTrellis l).IsBiproper :=
  (mgAtomicIsoPrefix l).isBiproper_iff.mpr (prefixTrellis_isBiproper (atomicTrellis_isBiproper _))

private lemma mgPath_verts_eq_last {n : ℕ} {l : Fin n → Pauli1} (hl : l ≠ 1)
    (p : (multiGoalAtomicTrellis l).Path) :
    ∀ d (t : Fin (n + 1)), n - t.1 = d → leftIndex l < t.1 →
      (p.verts t).1 = (p.verts (Fin.last n)).1 := fun d ↦ by
  induction d with
  | zero => intro t hd _; obtain rfl : t = Fin.last n := Fin.ext (by have := t.2; simp; omega); rfl
  | succ d ih =>
    intro t hd hlt; let s : Fin n := ⟨t.1, by have := t.2; omega⟩
    have ihs := ih s.succ (by simp [s]; omega) (by simp [s]; omega)
    rcases mem_multiGoalAtomicTrellis_E.mp (p.edge_mem s) with ⟨hu, hw, _⟩ | ⟨_, hu, hw, _⟩
    · exact (hu.trans hw.symm).trans ihs
    · exact (hu.trans ((decide_eq_true ⟨hl, hlt⟩).trans
        (decide_eq_true ⟨hl, by simp [s]; omega⟩).symm)).trans (hw.symm.trans ihs)

private lemma mgGoalCode_false {n : ℕ} (l : Fin n → Pauli1) :
    ((multiGoalAtomicTrellis l).subtrellisGoal
      (⟨false, Or.inl rfl⟩ : (multiGoalAtomicTrellis l).V (Fin.last n))).code = {1} := by
  let vg : (multiGoalAtomicTrellis l).V (Fin.last n) := ⟨false, Or.inl rfl⟩
  change ((multiGoalAtomicTrellis l).subtrellisGoal vg).code = {1}
  ext c; rw [Trellis.mem_subtrellisGoal_code, Set.mem_singleton_iff]
  refine ⟨?_, fun hc ↦ ⟨mgZeroPath l, rfl, hc.symm⟩⟩; rintro ⟨p, hp, rfl⟩; ext t
  rcases mem_multiGoalAtomicTrellis_E.mp (p.edge_mem t) with ⟨_, _, hw⟩ | ⟨hl, _, hw, ha⟩
  · exact hw
  · by_cases hlt : t.1 < leftIndex l
    · exact ha.trans (eq_one_of_lt_leftIndex hlt)
    · have hlast := mgPath_verts_eq_last hl p (n - t.succ.1) t.succ rfl (by simp; omega)
      exact absurd ((congrArg Subtype.val hp).symm.trans (hlast.symm.trans
        (hw.trans (decide_eq_true ⟨hl, by simp; omega⟩)))) Bool.false_ne_true

private lemma mgGoalCode_true {n : ℕ} {l : Fin n → Pauli1} (hl : l ≠ 1) :
    ((multiGoalAtomicTrellis l).subtrellisGoal
      (⟨true, Or.inr ((mgActiveAt_last_iff l).mpr hl)⟩ :
        (multiGoalAtomicTrellis l).V (Fin.last n))).code = {l} := by
  let vg : (multiGoalAtomicTrellis l).V (Fin.last n) :=
    ⟨true, Or.inr ((mgActiveAt_last_iff l).mpr hl)⟩
  change ((multiGoalAtomicTrellis l).subtrellisGoal vg).code = {l}
  ext c; rw [Trellis.mem_subtrellisGoal_code, Set.mem_singleton_iff]
  refine ⟨?_, fun hc ↦ ⟨mgGenPath hl, Subtype.ext (by simp [mgGenPath, hl, vg]), hc.symm⟩⟩
  rintro ⟨p, hp, rfl⟩; ext t
  rcases mem_multiGoalAtomicTrellis_E.mp (p.edge_mem t) with ⟨_, hw, ha⟩ | ⟨_, _, _, ha⟩
  · by_cases hlt : t.1 < leftIndex l
    · exact ha.trans (eq_one_of_lt_leftIndex hlt).symm
    · have hlast := mgPath_verts_eq_last hl p (n - t.succ.1) t.succ rfl (by simp; omega)
      exact absurd (hw.symm.trans (hlast.trans (congrArg Subtype.val hp))) Bool.false_ne_true
  · exact ha

/-- Bijection `Bool ≃ (multiGoalAtomicTrellis l).V (Fin.last n)` for `l ≠ 1`. -/
def mgLastBoolEquiv {n : ℕ} {l : Fin n → Pauli1} (hl : l ≠ 1) :
    Bool ≃ (multiGoalAtomicTrellis l).V (Fin.last n) where
  toFun | false => ⟨false, Or.inl rfl⟩ | true => ⟨true, Or.inr ((mgActiveAt_last_iff l).mpr hl)⟩
  invFun v := v.1; left_inv | false => rfl | true => rfl
  right_inv | ⟨false, _⟩ => rfl | ⟨true, _⟩ => rfl

/-- For `l ≠ 1`, `multiGoalAtomicTrellis l` presents `![{1}, {l}]` and is minimal. -/
theorem multiGoalAtomicTrellis_presentsJointCode {n : ℕ} {l : Fin n → Pauli1} (hl : l ≠ 1) :
    (multiGoalAtomicTrellis l).PresentsJointCode ![{1}, {l}] ∧
      (multiGoalAtomicTrellis l).IsMinimalJoint ![{1}, {l}] := by
  have hP : (multiGoalAtomicTrellis l).PresentsJointCode ![{1}, {l}] :=
    ⟨multiGoalAtomicTrellis_isRooted l, finTwoEquiv.trans (mgLastBoolEquiv hl),
      fun i ↦ by fin_cases i; exacts [mgGoalCode_false l, mgGoalCode_true hl]⟩
  exact ⟨hP, ⟨hP, fun T' hT' ↦ ((min_joint_of_isReduced_isBiproper hP
    (multiGoalAtomicTrellis_isReduced l) (multiGoalAtomicTrellis_isBiproper l)).2 T' hT').2.1⟩⟩

/-- Shannon product of `generatorTrellis G_S` and `multiGoalAtomicTrellis (G_L j)` (§5.3). -/
noncomputable def multiGoalShannonTrellis {rS rL n : ℕ}
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1) :
    Trellis.{0, 0} n (fun _ ↦ Pauli1) :=
  shannonProd (generatorTrellis G_S) (shannonProdFin rL fun j ↦ multiGoalAtomicTrellis (G_L j))

theorem multiGoalShannonTrellis_isReduced {rS rL n : ℕ}
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1) :
    (multiGoalShannonTrellis G_S G_L).IsReduced :=
  shannonProd_isReduced (generatorTrellis_isReduced G_S)
    (shannonProdFin_isReduced fun j ↦ multiGoalAtomicTrellis_isReduced (G_L j))

lemma mem_multiGoalShannonTrellis_E {rS rL n : ℕ}
    {G_S : Fin rS → Fin n → Pauli1} {G_L : Fin rL → Fin n → Pauli1} {t : Fin n}
    {u : (multiGoalShannonTrellis G_S G_L).V t.castSucc}
    {w : (multiGoalShannonTrellis G_S G_L).V t.succ} {a : Pauli1} :
    (u, w, a) ∈ (multiGoalShannonTrellis G_S G_L).E t ↔
      ∃ (esS : Fin rS → Pauli1) (esL : Fin rL → Pauli1),
        (∀ i, (u.1 i, w.1 i, esS i) ∈ (atomicTrellis (G_S i)).E t) ∧
        (∀ j, (u.2 j, w.2 j, esL j) ∈ (multiGoalAtomicTrellis (G_L j)).E t) ∧
        (∏ i, esS i) * (∏ j, esL j) = a := by
  let u₁ : (generatorTrellis G_S).V t.castSucc := u.1
  let w₁ : (generatorTrellis G_S).V t.succ := w.1
  let u₂ : (shannonProdFin rL fun j ↦ multiGoalAtomicTrellis (G_L j)).V t.castSucc := u.2
  let w₂ : (shannonProdFin rL fun j ↦ multiGoalAtomicTrellis (G_L j)).V t.succ := w.2
  change ((u₁, u₂), (w₁, w₂), a) ∈ (shannonProd (generatorTrellis G_S)
    (shannonProdFin rL fun j ↦ multiGoalAtomicTrellis (G_L j))).E t ↔ _
  rw [mem_shannonProd_E]; constructor
  · rintro ⟨_, _, h1, h2, rfl⟩
    obtain ⟨esS, hs, rfl⟩ := (mem_shannonProdFin_E (u := u₁) (w := w₁)).mp h1
    obtain ⟨esL, hl, rfl⟩ := (mem_shannonProdFin_E (u := u₂) (w := w₂)).mp h2
    exact ⟨esS, esL, hs, hl, rfl⟩
  · rintro ⟨esS, esL, hs, hl, rfl⟩
    exact ⟨_, _, (mem_shannonProdFin_E (u := u₁) (w := w₁)).mpr ⟨esS, hs, rfl⟩,
      (mem_shannonProdFin_E (u := u₂) (w := w₂)).mpr ⟨esL, hl, rfl⟩, rfl⟩

lemma mem_prefix_generatorTrellis_E {r n rL : ℕ} {G : Fin r → Fin (n + rL) → Pauli1} {t : Fin n}
    {u : (prefixTrellis (generatorTrellis G)).V t.castSucc}
    {w : (prefixTrellis (generatorTrellis G)).V t.succ} {a : Pauli1} :
    (u, w, a) ∈ (prefixTrellis (generatorTrellis G)).E t ↔
      ∃ es : Fin r → Pauli1,
        (∀ k, (u k, w k, es k) ∈ (atomicTrellis (G k)).E (Fin.castAdd rL t)) ∧
        (∏ k, es k) = a := mem_shannonProdFin_E

/-- Forward vertex map from `multiGoalShannonTrellis` to `prefixTrellis (generatorTrellis _)`. -/
def mgShannonToFun {rS rL n : ℕ} (G_S : Fin rS → Fin n → Pauli1)
    (G_L : Fin rL → Fin n → Pauli1) (t : Fin (n + 1))
    (x : (generatorTrellis G_S).V t ×
      (shannonProdFin rL fun j ↦ multiGoalAtomicTrellis (G_L j)).V t) :
    (prefixTrellis (generatorTrellis (extendPauliGenerator G_S G_L))).V t :=
  Fin.addCases
    (fun i ↦ ⟨(x.1 i).1, (x.1 i).2.imp id fun h ↦ by
      rw [extendPauliGenerator_def, Fin.append_left]; exact (activeAt_castAdd_iff _ t).mpr h⟩)
    (fun j ↦ ⟨(x.2 j).1, (x.2 j).2.imp id fun h ↦ by
      rw [extendPauliGenerator_def, Fin.append_right]
      exact (activeAt_singleX_castAdd_iff (G_L j) j t).mpr h⟩)

/-- Inverse vertex map from `prefixTrellis (generatorTrellis _)` to `multiGoalShannonTrellis`. -/
def mgShannonInvFun {rS rL n : ℕ} (G_S : Fin rS → Fin n → Pauli1)
    (G_L : Fin rL → Fin n → Pauli1) (t : Fin (n + 1))
    (v : ∀ k : Fin (rS + rL),
      (atomicTrellis (extendPauliGenerator G_S G_L k)).V ⟨t.1, by omega⟩) :
    (multiGoalShannonTrellis G_S G_L).V t :=
  (fun i ↦ ⟨(v (Fin.castAdd rL i)).1, (v (Fin.castAdd rL i)).2.imp id fun h ↦
    (activeAt_castAdd_iff (rL := rL) (G_S i) t).mp (by
      rw [extendPauliGenerator_def, Fin.append_left] at h; exact h)⟩,
   fun j ↦ ⟨(v (Fin.natAdd rS j)).1, (v (Fin.natAdd rS j)).2.imp id fun h ↦
    (activeAt_singleX_castAdd_iff (G_L j) j t).mp (by
      rw [extendPauliGenerator_def, Fin.append_right] at h; exact h)⟩)

/-- Depth-`t` vertex bijection between `multiGoalShannonTrellis G_S G_L` and `prefixTrellis`. -/
def mgShannonVertEquiv {rS rL n : ℕ} (G_S : Fin rS → Fin n → Pauli1)
    (G_L : Fin rL → Fin n → Pauli1) (t : Fin (n + 1)) :
    (multiGoalShannonTrellis G_S G_L).V t ≃
      (prefixTrellis (generatorTrellis (extendPauliGenerator G_S G_L))).V t where
  toFun x := mgShannonToFun G_S G_L t x
  invFun v := mgShannonInvFun G_S G_L t v
  left_inv x := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · dsimp only [mgShannonInvFun]; apply Subtype.ext; dsimp only
      exact congrArg Subtype.val (show mgShannonToFun G_S G_L t x (Fin.castAdd rL i) =
        ⟨(x.1 i).1, (x.1 i).2.imp id fun h ↦ by
          rw [extendPauliGenerator_def, Fin.append_left]
          exact (activeAt_castAdd_iff _ t).mpr h⟩
        from by dsimp only [mgShannonToFun]; exact Fin.addCases_left i)
    · dsimp only [mgShannonInvFun]; apply Subtype.ext; dsimp only
      exact congrArg Subtype.val (show mgShannonToFun G_S G_L t x (Fin.natAdd rS j) =
        ⟨(x.2 j).1, (x.2 j).2.imp id fun h ↦ by
          rw [extendPauliGenerator_def, Fin.append_right]
          exact (activeAt_singleX_castAdd_iff (G_L j) j t).mpr h⟩
        from by dsimp only [mgShannonToFun]; exact Fin.addCases_right j)
  right_inv v := funext fun k ↦ by
    induction k using Fin.addCases with
    | left i =>
      exact Subtype.ext (congrArg Subtype.val (by
        dsimp only [mgShannonToFun, mgShannonInvFun]; exact Fin.addCases_left i))
    | right j =>
      exact Subtype.ext (congrArg Subtype.val (by
        dsimp only [mgShannonToFun, mgShannonInvFun]; exact Fin.addCases_right j))

private lemma mgShannonVert_left {rS rL n : ℕ} (G_S : Fin rS → Fin n → Pauli1)
    (G_L : Fin rL → Fin n → Pauli1) (t : Fin (n + 1))
    (x : (multiGoalShannonTrellis G_S G_L).V t) (i : Fin rS) :
    (mgShannonVertEquiv G_S G_L t x (Fin.castAdd rL i)).1 = (x.1 i).1 :=
  congrArg Subtype.val (show mgShannonToFun G_S G_L t x (Fin.castAdd rL i) =
    ⟨(x.1 i).1, (x.1 i).2.imp id fun h ↦ by
      rw [extendPauliGenerator_def, Fin.append_left]; exact (activeAt_castAdd_iff _ t).mpr h⟩
    from by dsimp only [mgShannonToFun]; exact Fin.addCases_left i)

private lemma mgShannonVert_right {rS rL n : ℕ} (G_S : Fin rS → Fin n → Pauli1)
    (G_L : Fin rL → Fin n → Pauli1) (t : Fin (n + 1))
    (x : (multiGoalShannonTrellis G_S G_L).V t) (j : Fin rL) :
    (mgShannonVertEquiv G_S G_L t x (Fin.natAdd rS j)).1 = (x.2 j).1 :=
  congrArg Subtype.val (show mgShannonToFun G_S G_L t x (Fin.natAdd rS j) =
    ⟨(x.2 j).1, (x.2 j).2.imp id fun h ↦ by
      rw [extendPauliGenerator_def, Fin.append_right]
      exact (activeAt_singleX_castAdd_iff (G_L j) j t).mpr h⟩ from by
    dsimp only [mgShannonToFun]; exact Fin.addCases_right j)

lemma mgShannonEdge_iff {rS rL n : ℕ} (G_S : Fin rS → Fin n → Pauli1)
    (G_L : Fin rL → Fin n → Pauli1) (t : Fin n)
    (u : (multiGoalShannonTrellis G_S G_L).V t.castSucc)
    (w : (multiGoalShannonTrellis G_S G_L).V t.succ) (a : Pauli1) :
    (u, w, a) ∈ (multiGoalShannonTrellis G_S G_L).E t ↔
      (mgShannonVertEquiv G_S G_L t.castSucc u, mgShannonVertEquiv G_S G_L t.succ w, a) ∈
        (prefixTrellis (generatorTrellis (extendPauliGenerator G_S G_L))).E t := by
  rw [mem_multiGoalShannonTrellis_E, mem_prefix_generatorTrellis_E]; constructor
  · rintro ⟨esS, esL, hesS, hesL, ha⟩
    refine ⟨Fin.append esS esL, fun k ↦ ?_, by rw [Fin.prod_univ_add]; simpa using ha⟩
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (atomic_extend_left_edge_iff (Fin.append_left _ _ i) t
        (mgShannonVert_left _ _ _ u i) (mgShannonVert_left _ _ _ w i)).mp (hesS i)
    | right j => rw [Fin.append_right]; exact (mgAtomic_extend_right_edge_iff
        (Fin.append_right _ _ j) t (mgShannonVert_right _ _ _ u j)
        (mgShannonVert_right _ _ _ w j)).mp (hesL j)
  · rintro ⟨es, hes, ha⟩
    exact ⟨fun i ↦ es (Fin.castAdd rL i), fun j ↦ es (Fin.natAdd rS j),
      fun i ↦ (atomic_extend_left_edge_iff (Fin.append_left _ _ i) t
        (mgShannonVert_left _ _ _ u i) (mgShannonVert_left _ _ _ w i)).mpr
        (hes (Fin.castAdd rL i)),
      fun j ↦ (mgAtomic_extend_right_edge_iff (Fin.append_right _ _ j) t
        (mgShannonVert_right _ _ _ u j) (mgShannonVert_right _ _ _ w j)).mpr
        (hes (Fin.natAdd rS j)), by rw [← Fin.prod_univ_add, ha]⟩

/-- Canonical isomorphism between `multiGoalShannonTrellis G_S G_L` and `prefixTrellis`. -/
noncomputable def multiGoalShannonIsoPrefixExtend {rS rL n : ℕ}
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1) :
    TrellisIso (multiGoalShannonTrellis G_S G_L)
      (prefixTrellis (generatorTrellis (extendPauliGenerator G_S G_L))) where
  vertEquiv := mgShannonVertEquiv G_S G_L; edge_iff := mgShannonEdge_iff G_S G_L

lemma multiGoalShannonTrellis_isBiproper_of_isRestrictedTOF {rS rL n : ℕ}
    {G_S : Fin rS → Fin n → Pauli1} {G_L : Fin rL → Fin n → Pauli1}
    (hRTOF : IsRestrictedTOF G_S G_L) : (multiGoalShannonTrellis G_S G_L).IsBiproper :=
  (multiGoalShannonIsoPrefixExtend G_S G_L).isBiproper_iff.mpr (prefixTrellis_isBiproper
    (generatorTrellis_isBiproper_of_isTOF (extendPauliGenerator_isTOF_of_isRestrictedTOF hRTOF)))

private noncomputable def mgGoalVertexEquiv {rS rL n : ℕ} (G_S : Fin rS → Fin n → Pauli1)
    {G_L : Fin rL → Fin n → Pauli1} (hL_ne : ∀ j, G_L j ≠ 1) :
    Fin (2 ^ rL) ≃ (multiGoalShannonTrellis G_S G_L).V (Fin.last n) :=
  let hS_last := (generatorTrellis_isSimple G_S).2
  let _ := Fintype.card_le_one_iff_subsingleton.mp hS_last.le
  let vS := Classical.choice (Fintype.card_pos_iff.mp (by rw [hS_last]; omega))
  (finPowTwoEquivBool rL).trans
    { toFun := fun b ↦ (vS, fun j ↦ mgLastBoolEquiv (hL_ne j) (b j))
      invFun := fun v j ↦ (mgLastBoolEquiv (hL_ne j)).symm (v.2 j)
      left_inv := fun b ↦ funext fun j ↦ (mgLastBoolEquiv (hL_ne j)).left_inv (b j)
      right_inv := fun ⟨_, f⟩ ↦ Prod.ext (Subsingleton.elim _ _)
        (funext fun j ↦ (mgLastBoolEquiv (hL_ne j)).right_inv (f j)) }

theorem multiGoalShannonTrellis_presentsJointCode {rS rL n : ℕ}
    {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H)
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1)
    (hS : Subgroup.closure (Set.range G_S) = H') (hL_mem : ∀ j, G_L j ∈ H)
    (hL_indep : ∀ b₁ b₂ : Fin rL → Bool, cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ H' → b₁ = b₂)
    (hcard : Nat.card (↥H ⧸ H'.subgroupOf H) = 2 ^ rL) :
    let eL := logicalGeneratorsEquiv G_L hL_mem hL_indep hcard
    (multiGoalShannonTrellis G_S G_L).PresentsJointCode (subgroupJointCode hsub eL) := by
  intro eL
  have hL_ne (j : Fin rL) : G_L j ≠ 1 := fun h1 ↦ by
    have h := hL_indep (fun s ↦ decide (s = j)) (fun _ ↦ false) (by
      rw [cosetWordProd_single, cosetWordProd_false, h1, mul_one]; exact H'.one_mem)
    simpa using congrFun h j
  have hcard0 : Fintype.card ((multiGoalShannonTrellis G_S G_L).V 0) = 1 := by
    change Fintype.card ((generatorTrellis G_S).V 0 ×
      (∀ j : Fin rL, (multiGoalAtomicTrellis (G_L j)).V 0)) = 1
    simp [Fintype.card_prod, Fintype.card_pi, (generatorTrellis_isSimple G_S).1,
      multiGoalAtomicTrellis_isRooted]
  refine ⟨hcard0, mgGoalVertexEquiv G_S hL_ne, fun i ↦ ?_⟩
  let b := finPowTwoEquivBool rL i
  rw [← cosetMul_eq_subgroupJointCode_of_mk hsub eL _
    (logicalGeneratorsEquiv_apply G_L hL_mem hL_indep hcard i).symm]
  ext c; rw [Trellis.mem_subtrellisGoal_code, mem_cosetMul_iff]
  have _ := Fintype.card_le_one_iff_subsingleton.mp (generatorTrellis_isSimple G_S).2.le
  constructor
  · rintro ⟨p, hp, rfl⟩
    choose a₁ a₂ ha₁ ha₂ haeq using fun t ↦ mem_shannonProd_E.mp (p.edge_mem t)
    have hpS : a₁ ∈ (generatorTrellis G_S).code := ⟨⟨fun t ↦ (p.verts t).1, a₁, ha₁⟩, rfl⟩
    rw [generatorTrellis_code, hS, SetLike.mem_coe] at hpS
    choose es hes ha₂eq using fun t ↦ mem_shannonProdFin_E.mp (ha₂ t)
    have hes_eq (j : Fin rL) : (fun t ↦ es t j) = if b j then G_L j else 1 := by
      have hmj : (fun t ↦ es t j) ∈ ((multiGoalAtomicTrellis (G_L j)).subtrellisGoal
          (mgLastBoolEquiv (hL_ne j) (b j))).code :=
        (Trellis.mem_subtrellisGoal_code _ _).mpr ⟨⟨fun t ↦ (p.verts t).2 j,
          fun t ↦ es t j, fun t ↦ hes t j⟩, congrArg (fun x ↦ x.2 j) hp, rfl⟩
      cases hbj : b j <;> rw [hbj] at hmj
      · simpa [mgLastBoolEquiv, mgGoalCode_false] using hmj
      · simpa [mgLastBoolEquiv, mgGoalCode_true (hL_ne j)] using hmj
    refine ⟨a₁, hpS, funext fun t ↦ ?_⟩
    rw [Pi.mul_apply, ← haeq t, mul_comm (a₁ t), ← ha₂eq t, cosetWordProd_def, Finset.prod_apply]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ congrFun (hes_eq j) t
  · rintro ⟨s, hs, rfl⟩
    rw [← hS, ← generatorTrellis_code, Trellis.mem_code_iff] at hs; obtain ⟨pS, hpS⟩ := hs
    let pL (j : Fin rL) := if h : b j then mgGenPath (hL_ne j) else mgZeroPath (G_L j)
    refine ⟨⟨fun t ↦ (pS.verts t, fun j ↦ (pL j).verts t), cosetWordProd G_L b * s, fun t ↦ ?_⟩,
      ?_, rfl⟩
    · refine mem_shannonProd_E.mpr ⟨pS.word t, ∏ j : Fin rL, (pL j).word t, pS.edge_mem t,
        mem_shannonProdFin_E.mpr ⟨fun j ↦ (pL j).word t, fun j ↦ (pL j).edge_mem t, rfl⟩, ?_⟩
      rw [mul_comm, hpS, Pi.mul_apply, cosetWordProd_def, Finset.prod_apply]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
        by_cases h : b j <;> simp [pL, h, mgGenPath, mgZeroPath]
    · refine Prod.ext (Subsingleton.elim _ _) (funext fun j ↦ Subtype.ext ?_)
      change ((pL j).verts (Fin.last n)).1 = (mgLastBoolEquiv (hL_ne j) (b j)).1
      by_cases h : b j <;> simp [pL, h, mgGenPath, mgZeroPath, mgLastBoolEquiv, hL_ne j]

/-- **Corollary (lines 902–904)**: under `IsRestrictedTOF G_S G_L` and coset independence of
`G_L` modulo `H'`, `multiGoalShannonTrellis G_S G_L` is reduced, biproper, presents
`subgroupJointCode hsub eL`, and is uniquely minimal across all vertex universes. -/
theorem multiGoalShannonTrellis_isMinimal_of_isRestrictedTOF {rS rL n : ℕ}
    {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H)
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1)
    (hRTOF : IsRestrictedTOF G_S G_L) (hS : Subgroup.closure (Set.range G_S) = H')
    (hL_mem : ∀ j, G_L j ∈ H)
    (hL_indep : ∀ b₁ b₂ : Fin rL → Bool, cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ H' → b₁ = b₂)
    (hcard : Nat.card (↥H ⧸ H'.subgroupOf H) = 2 ^ rL) :
    let eL := logicalGeneratorsEquiv G_L hL_mem hL_indep hcard
    let C := subgroupJointCode hsub eL
    let T := multiGoalShannonTrellis G_S G_L
    T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      (∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)), T'.IsMinimalJoint C →
        Nonempty (TrellisIso T T')) ∧
      ∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)), T'.PresentsJointCode C →
        (∀ t, Fintype.card (T.V t) ≤ Fintype.card (T'.V t)) ∧ T.numVertices ≤ T'.numVertices ∧
        (∀ t, (T.E t).card ≤ (T'.E t).card) ∧ T.numEdges ≤ T'.numEdges ∧
        (T'.IsReduced → T.edgeVertexDiff ≤ T'.edgeVertexDiff) :=
  let hP := multiGoalShannonTrellis_presentsJointCode hsub G_S G_L hS hL_mem hL_indep hcard
  let hR := multiGoalShannonTrellis_isReduced G_S G_L
  let hB := multiGoalShannonTrellis_isBiproper_of_isRestrictedTOF hRTOF
  ⟨hR, hB, hP, isMinimalJoint_bundle hP hR hB⟩

/-- **Section 5.2 construction (lines 873–878)**: the initial `n` sections of
`generatorTrellis (extendPauliGenerator G_S G_L)` under `IsRestrictedTOF G_S G_L` yield the
unique minimal multi-goal trellis of `subgroupJointCode hsub eL`. -/
theorem prefixExtendGenerator_isMinimal_of_isRestrictedTOF {rS rL n : ℕ}
    {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H)
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1)
    (hRTOF : IsRestrictedTOF G_S G_L) (hS : Subgroup.closure (Set.range G_S) = H')
    (hL_mem : ∀ j, G_L j ∈ H)
    (hL_indep : ∀ b₁ b₂ : Fin rL → Bool, cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ H' → b₁ = b₂)
    (hcard : Nat.card (↥H ⧸ H'.subgroupOf H) = 2 ^ rL) :
    let eL := logicalGeneratorsEquiv G_L hL_mem hL_indep hcard
    let C := subgroupJointCode hsub eL
    let T := prefixTrellis (generatorTrellis (extendPauliGenerator G_S G_L))
    T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      (∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)), T'.IsMinimalJoint C →
        Nonempty (TrellisIso T T')) ∧
      ∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)), T'.PresentsJointCode C →
        (∀ t, Fintype.card (T.V t) ≤ Fintype.card (T'.V t)) ∧ T.numVertices ≤ T'.numVertices ∧
        (∀ t, (T.E t).card ≤ (T'.E t).card) ∧ T.numEdges ≤ T'.numEdges ∧
        (T'.IsReduced → T.edgeVertexDiff ≤ T'.edgeVertexDiff) := by
  intro eL C T
  have iso := multiGoalShannonIsoPrefixExtend G_S G_L
  have hP := iso.presentsJointCode_iff.mp
    (multiGoalShannonTrellis_presentsJointCode hsub G_S G_L hS hL_mem hL_indep hcard)
  have hR := iso.isReduced_iff.mp (multiGoalShannonTrellis_isReduced G_S G_L)
  have hB := iso.isBiproper_iff.mp (multiGoalShannonTrellis_isBiproper_of_isRestrictedTOF hRTOF)
  exact ⟨hR, hB, hP, isMinimalJoint_bundle hP hR hB⟩

end RestrictedTOFAndMultiGoalAtomic

/-! ## 2. Example `[[4, 2, 2]]` Extended TOF Matrix (`eq:gen_joint1`, Line 879, Table 1) -/

section FourQubitJointExample

/-- Stabilizer generator matrix `G_S` of the `[[4, 2, 2]]` code (`eq:four`). -/
def fourQubitGS : Fin 2 → Fin 4 → Pauli1 :=
  ![![.X, .X, .X, .X], ![.Z, .Z, .Z, .Z]]

/-- Logical generator matrix `G_L` of the `[[4, 2, 2]]` code (`eq:four`). -/
def fourQubitGL : Fin 4 → Fin 4 → Pauli1 :=
  ![![.I, .X, .X, .I], ![.I, .Z, .Z, .I], ![.I, .I, .X, .X], ![.I, .I, .Z, .Z]]

/-- Extended TOF generator matrix `G^+` (`eq:gen_joint1`, lines 822–829) of `[[4, 2, 2]]`. -/
def fourQubitJointTOF : Fin 6 → Fin 8 → Pauli1 :=
  ![![.X, .X, .X, .X, .I, .I, .I, .I], ![.Z, .Z, .Z, .Z, .I, .I, .I, .I],
    ![.I, .X, .X, .I, .X, .I, .I, .I], ![.I, .Z, .Z, .I, .I, .X, .I, .I],
    ![.I, .I, .X, .X, .I, .I, .X, .I], ![.I, .I, .Z, .Z, .I, .I, .I, .X]]

private lemma fourQubitJointTOF_eq_extend :
    fourQubitJointTOF = extendPauliGenerator fourQubitGS fourQubitGL := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem fourQubitJointTOF_isTOF : IsTOF fourQubitJointTOF := by decide

theorem fourQubitGS_GL_isRestrictedTOF : IsRestrictedTOF fourQubitGS fourQubitGL := by decide

theorem fourQubitJointTOF_layerCards (t : Fin 5) :
    Fintype.card ((generatorTrellis fourQubitJointTOF).V (Fin.castAdd 4 t)) =
      ![1, 4, 16, 64, 16] t := by
  change Fintype.card (∀ i : Fin 6, (atomicTrellis (fourQubitJointTOF i)).V (Fin.castAdd 4 t)) = _
  rw [Fintype.card_pi]; simp_rw [card_atomicTrellis_V]; fin_cases t <;> decide

theorem fourQubitJointTOF_edgeCards (t : Fin 4) :
    ((generatorTrellis fourQubitJointTOF).E (Fin.castAdd 4 t)).card = ![4, 16, 64, 64] t := by
  rw [card_generatorTrellis_E_of_isTOF fourQubitJointTOF_isTOF]; fin_cases t <;> decide

theorem fourQubitJointTOF_prefix_numVertices :
    (prefixTrellis (n := 4) (r := 4) (generatorTrellis fourQubitJointTOF)).numVertices = 101 := by
  change (∑ t : Fin 5,
    Fintype.card ((generatorTrellis fourQubitJointTOF).V (Fin.castAdd 4 t))) = 101
  simp_rw [fourQubitJointTOF_layerCards]; decide

theorem fourQubitJointTOF_prefix_numEdges :
    (prefixTrellis (n := 4) (r := 4) (generatorTrellis fourQubitJointTOF)).numEdges = 148 := by
  change (∑ t : Fin 4, ((generatorTrellis fourQubitJointTOF).E (Fin.castAdd 4 t)).card) = 148
  simp_rw [fourQubitJointTOF_edgeCards]; decide

theorem fourQubitJointTOF_prefix_complexity :
    2 * (prefixTrellis (n := 4) (r := 4) (generatorTrellis fourQubitJointTOF)).numEdges -
      (prefixTrellis (n := 4) (r := 4)
        (generatorTrellis fourQubitJointTOF)).numVertices = 195 := by
  rw [fourQubitJointTOF_prefix_numEdges, fourQubitJointTOF_prefix_numVertices]

private lemma fourQubit_effGen_eq (i : Fin 2) : fourQubitCode.effGen i = fourQubitGS i := by
  have heq (x z : Fin 4 → Bool) : effOfPauli (QuantumInformation.equivPauliQubitGroup 4
      (0, x, z)) = fun s ↦ Pauli1.ofBool (x s) (z s) :=
    (congrArg effOfPauli
      (Subtype.ext (QuantumInformation.equivPauliQubitGroup_apply (0, x, z)))).trans
      (effOfPauli_pauliNUnitary 0 x z)
  fin_cases i
  · change effOfPauli (QuantumInformation.equivPauliQubitGroup 4
      (0, fun _ ↦ true, fun _ ↦ false)) = _; rw [heq]; ext s; fin_cases s <;> rfl
  · change effOfPauli (QuantumInformation.equivPauliQubitGroup 4
      (0, fun _ ↦ false, fun _ ↦ true)) = _; rw [heq]; ext s; fin_cases s <;> rfl

private lemma fourQubit_S_group_const {s : Fin 4 → Pauli1} (hs : s ∈ fourQubitCode.S_group) :
    ∀ i j : Fin 4, s i = s j := by
  rw [fourQubitCode.S_group_eq_closure] at hs
  induction hs using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨k, rfl⟩ := hx; rw [fourQubit_effGen_eq]
    fin_cases k <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl
  | one => intro _ _; rfl
  | mul _ _ _ _ ha hb => intro i j; simp [ha i j, hb i j]
  | inv _ _ ha => intro i j; simp [ha i j]

private lemma fourQubit_GL_indep (b₁ b₂ : Fin 4 → Bool)
    (hmem : cosetWordProd fourQubitGL b₁ * cosetWordProd fourQubitGL b₂ ∈
      fourQubitCode.S_group) : b₁ = b₂ := by
  have hconst : ∀ b : Fin 4 → Bool,
      (∀ i : Fin 4, cosetWordProd fourQubitGL b i = cosetWordProd fourQubitGL b 0) →
      ∀ j : Fin 4, b j = false := by decide
  rw [cosetWordProd_mul] at hmem
  have h0 := hconst _ (fun i ↦ fourQubit_S_group_const hmem i 0)
  ext j; have hj := h0 j; cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp_all

/-- The 4-section truncation of `generatorTrellis fourQubitJointTOF` presents
`stabilizerJointCode fourQubitCode` and is minimal (`|V|=101`, `|E|=148`, `2|E|-|V|=195`). -/
theorem fourQubitJointTOF_isMinimalJoint :
    let T := prefixTrellis (n := 4) (r := 4) (generatorTrellis fourQubitJointTOF)
    T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode (stabilizerJointCode fourQubitCode) ∧
      T.IsMinimalJoint (stabilizerJointCode fourQubitCode) ∧
      T.numVertices = 101 ∧ T.numEdges = 148 ∧ 2 * T.numEdges - T.numVertices = 195 := by
  have hS : Subgroup.closure (Set.range fourQubitGS) = fourQubitCode.S_group := by
    rw [fourQubitCode.S_group_eq_closure]; congr 1; ext x; simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi ▸ fourQubit_effGen_eq i⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, hi ▸ (fourQubit_effGen_eq i).symm⟩⟩
  have hL_mem : ∀ j, fourQubitGL j ∈ fourQubitCode.N_group := fun j ↦ by
    rw [← fourQubitCode.syndrome_eq_zero_iff_mem_N_group]; ext i; rw [fourQubitCode.syndrome_def]
    change pauliInner (fourQubitCode.effGen i) (fourQubitGL j) = 0
    rw [fourQubit_effGen_eq]; fin_cases i <;> fin_cases j <;> decide
  have hcard : Nat.card (↥fourQubitCode.N_group ⧸
      fourQubitCode.S_group.subgroupOf fourQubitCode.N_group) = 2 ^ 4 := by
    simpa using fourQubitCode.natCard_quotient_N_S
  let eL := logicalGeneratorsEquiv fourQubitGL hL_mem fourQubit_GL_indep hcard
  have hP : (prefixTrellis (n := 4) (r := 4)
      (generatorTrellis fourQubitJointTOF)).PresentsJointCode
      (stabilizerJointCode fourQubitCode) := by
    rw [fourQubitJointTOF_eq_extend]
    exact (presentsJointCode_subgroupJointCode_congr fourQubitCode.S_group_le_N_group eL
      (stabilizerQuotientEquiv fourQubitCode)).mp
      ((multiGoalShannonIsoPrefixExtend fourQubitGS fourQubitGL).presentsJointCode_iff.mp
        (multiGoalShannonTrellis_presentsJointCode fourQubitCode.S_group_le_N_group
          fourQubitGS fourQubitGL hS hL_mem fourQubit_GL_indep hcard))
  have hR := prefixTrellis_isReduced (n := 4) (r := 4)
    (generatorTrellis_isReduced fourQubitJointTOF)
  have hB := prefixTrellis_isBiproper (n := 4) (r := 4)
    (generatorTrellis_isBiproper_of_isTOF fourQubitJointTOF_isTOF)
  exact ⟨hR, hB, hP, (isMinimalJoint_bundle.{0, 0, 0} hP hR hB).1,
    fourQubitJointTOF_prefix_numVertices, fourQubitJointTOF_prefix_numEdges,
    fourQubitJointTOF_prefix_complexity⟩

end FourQubitJointExample

end Papers.arxiv_2410_07897
end
