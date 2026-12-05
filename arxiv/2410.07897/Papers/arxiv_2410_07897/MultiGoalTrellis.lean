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

public import Papers.arxiv_2410_07897.Trellis

import Mathlib.Tactic

/-!
# Multi-Goal Trellises, Extended Joint-Codes, and Minimal Multi-Goal Trellises

Formalization of Section 5.1 (`sec:tdegen`, `def:multi-goal-code`, `ExtCode`, Rectangular
joint-code, `th:joint-trellis`, and `cor1`) of Stylianou, Sidorenko, Deppe, and Boche
(`arXiv:2410.07897v1`).

## Main definitions and results
- `JointCode`, `JointCode.union`: ordered `m`-tuple of subcodes `(C_0, ..., C_{m-1})` and their
  union.
- `Trellis.subtrellisGoal`, `Trellis.PresentsJointCode`, `Trellis.IsMinimalJoint`: goal-restricted
  simple subtrellis at `v_g`, multi-goal presentation, and vertex-count minimality.
- `extendedAlphabet`, `appendTail`, `initWord`, `tailWord`, `extendedJointCode`,
  `IsRectangularJointCode`: extended length-`(n + 1)` alphabet with tail symbol in `Fin m` and
  the extended classical code `C^+`.
- `initSections`, `extendJointTrellis`: truncation of the final section and single-goal extension
  along `Fin m ≃ T.V (Fin.last n)`, preserving reducedness, biproperness, and exact vertex/edge
  counts (`|V^+| = |V| + 1`, `|E^+| = |E| + m`, `|E^+| - |V^+| = |E| - |V| + m - 1`).
- `min_joint_of_isReduced_isBiproper`, `th_joint_trellis`, `cor1_equiv`: repaired multi-goal
  minimality and characterization theorems under finite alphabets, `0 < m`, nonempty subcodes,
  and pairwise disjoint subcodes.

## Formalization notes
- `th:joint-trellis` and `cor1` require `0 < m`, each subcode `C i` nonempty, and pairwise
  disjoint subcodes `Pairwise (Disjoint on C)` so that the canonical minimal trellis of `C^+`
  has `m` vertices at layer `n`.
- As for single-goal codes, uniqueness of a minimal multi-goal trellis does not imply
  rectangularity (see `cor1_nonempty_counterexample` in `Counterexamples.lean`), and minimality of
  `|E| - |V|` holds among reduced multi-goal trellises.
-/

@[expose] public section

namespace Papers.arxiv_2410_07897

open Function

universe u u' v w

/-! ## 1. Multi-Goal Trellises and Joint Codes -/

/-- An `m`-joint-code over poly-alphabets `A` is an ordered `m`-tuple of subcodes. -/
abbrev JointCode (n : ℕ) (A : Fin n → Type v) (m : ℕ) : Type v :=
  Fin m → Set ((i : Fin n) → A i)

namespace JointCode

/-- Union code `⋃ i, C i` of a joint code `C`. -/
def union {n m : ℕ} {A : Fin n → Type v} (C : JointCode n A m) : Set ((i : Fin n) → A i) :=
  ⋃ i, C i

@[simp] lemma mem_union {n m : ℕ} {A : Fin n → Type v} (C : JointCode n A m)
    {c : (i : Fin n) → A i} : c ∈ C.union ↔ ∃ i, c ∈ C i :=
  Set.mem_iUnion

end JointCode

namespace Trellis

section SubtrellisGoal
variable {n : ℕ} {A : Fin n → Type v}

/-- Simple subtrellis of `T` consisting of all paths terminating at goal vertex `v_g`. -/
noncomputable def subtrellisGoal (T : Trellis.{u, v} n A) (v_g : T.V (Fin.last n)) :
    Trellis.{u, v} n A where
  V t := { x : T.V t // ∀ h : t = Fin.last n, h ▸ x = v_g }
  fintypeV _ := by
    classical
    exact Subtype.fintype _
  decEqV _ := inferInstance
  E t := by
    classical
    exact (T.E t).filterMap (fun e ↦
      if hu : ∀ h : t.castSucc = Fin.last n, h ▸ e.1 = v_g then
        if hw : ∀ h : t.succ = Fin.last n, h ▸ e.2.1 = v_g then
          some (⟨e.1, hu⟩, ⟨e.2.1, hw⟩, e.2.2)
        else none
      else none)
      (by
        rintro ⟨u₁, w₁, a₁⟩ ⟨u₂, w₂, a₂⟩ ⟨u, w, a⟩ h1 h2
        split_ifs at h1 <;> [skip; cases h1; cases h1]
        split_ifs at h2 <;> [skip; cases h2; cases h2]
        injection h1 with h1; injection h2 with h2
        rcases Prod.mk.inj h1 with ⟨h1u, h12⟩; rcases Prod.mk.inj h12 with ⟨h1w, rfl⟩
        rcases Prod.mk.inj h2 with ⟨h2u, h22⟩; rcases Prod.mk.inj h22 with ⟨h2w, rfl⟩
        have hu := (congrArg Subtype.val h1u).trans (congrArg Subtype.val h2u).symm
        have hw := (congrArg Subtype.val h1w).trans (congrArg Subtype.val h2w).symm
        cases hu; cases hw; rfl)

@[simp] lemma mem_subtrellisGoal_E (T : Trellis.{u, v} n A) (v_g : T.V (Fin.last n))
    {t : Fin n} {u : (T.subtrellisGoal v_g).V t.castSucc}
    {w : (T.subtrellisGoal v_g).V t.succ} {a : A t} :
    (u, w, a) ∈ (T.subtrellisGoal v_g).E t ↔ (u.1, w.1, a) ∈ T.E t := by
  classical
  dsimp only [subtrellisGoal]
  erw [Finset.mem_filterMap]; constructor
  · rintro ⟨⟨u₀, w₀, a₀⟩, he, h⟩
    split_ifs at h
    injection h with h
    rcases Prod.mk.inj h with ⟨hu, h2⟩; rcases Prod.mk.inj h2 with ⟨hw, rfl⟩
    cases congrArg Subtype.val hu; cases congrArg Subtype.val hw; exact he
  · intro he; refine ⟨(u.1, w.1, a), he, ?_⟩
    rw [dite_eq_left u.2, dite_eq_left w.2]; rfl

lemma subtrellisGoal_isSimple {T : Trellis.{u, v} n A} (h0 : Fintype.card (T.V 0) = 1)
    (v_g : T.V (Fin.last n)) : (T.subtrellisGoal v_g).IsSimple := by
  refine ⟨?_, Fintype.card_eq_one_iff.mpr ⟨⟨v_g, fun _ ↦ rfl⟩,
    fun ⟨_, hx⟩ ↦ Subtype.ext (hx rfl)⟩⟩
  have hsub : Subsingleton (T.V 0) := Fintype.card_le_one_iff_subsingleton.mp h0.le
  have hne : Nonempty ((T.subtrellisGoal v_g).V 0) := by
    by_cases hn : n = 0
    · subst hn; exact ⟨⟨v_g, fun _ ↦ rfl⟩⟩
    · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h0.symm.le)
      exact ⟨⟨v₀, fun h ↦ absurd (congrArg Fin.val h) (Ne.symm hn)⟩⟩
  have : Subsingleton ((T.subtrellisGoal v_g).V 0) := Subtype.val_injective.subsingleton
  exact Fintype.card_eq_one_iff.mpr ⟨hne.some, fun y ↦ Subsingleton.elim y hne.some⟩

lemma mem_subtrellisGoal_code (T : Trellis.{u, v} n A) (v_g : T.V (Fin.last n))
    {c : (i : Fin n) → A i} :
    c ∈ (T.subtrellisGoal v_g).code ↔ ∃ p : T.Path, p.verts (Fin.last n) = v_g ∧ p.word = c := by
  rw [Trellis.mem_code_iff]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨fun t ↦ (q.verts t).1, q.word, fun t ↦ (mem_subtrellisGoal_E T v_g).mp (q.edge_mem t)⟩,
      (q.verts (Fin.last n)).2 rfl, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨fun t ↦ ⟨p.verts t, fun h ↦ by subst h; exact hp⟩, p.word,
      fun t ↦ (mem_subtrellisGoal_E T v_g).mpr (p.edge_mem t)⟩, rfl⟩

lemma subtrellisGoal_isRightProper {T : Trellis.{u, v} n A} (hR : T.IsRightProper)
    (v_g : T.V (Fin.last n)) : (T.subtrellisGoal v_g).IsRightProper := fun t v w₁ w₂ a h1 h2 ↦ by
  rw [mem_subtrellisGoal_E] at h1 h2; exact Subtype.ext (hR t v.1 w₁.1 w₂.1 a h1 h2)

lemma subtrellisGoal_isLeftProper {T : Trellis.{u, v} n A} (hL : T.IsLeftProper)
    (v_g : T.V (Fin.last n)) : (T.subtrellisGoal v_g).IsLeftProper := fun t u₁ u₂ v a h1 h2 ↦ by
  rw [mem_subtrellisGoal_E] at h1 h2; exact Subtype.ext (hL t u₁.1 u₂.1 v.1 a h1 h2)

lemma subtrellisGoal_isBiproper {T : Trellis.{u, v} n A} (hB : T.IsBiproper)
    (v_g : T.V (Fin.last n)) : (T.subtrellisGoal v_g).IsBiproper :=
  ⟨subtrellisGoal_isRightProper hB.1 v_g, subtrellisGoal_isLeftProper hB.2 v_g⟩

/-- `T` presents joint code `C` if it has a unique root and goal vertices biject with `Fin m`
so each goal subtrellis presents `C i`. -/
def PresentsJointCode {m : ℕ} (T : Trellis.{u, v} n A) (C : JointCode n A m) : Prop :=
  Fintype.card (T.V 0) = 1 ∧
    ∃ e : Fin m ≃ T.V (Fin.last n), ∀ i : Fin m, (T.subtrellisGoal (e i)).code = C i

/-- `T` is a minimal multi-goal trellis for `C` (within vertex universe `u`). -/
def IsMinimalJoint {m : ℕ} (T : Trellis.{u, v} n A) (C : JointCode n A m) : Prop :=
  T.PresentsJointCode C ∧
    ∀ (T' : Trellis.{u, v} n A), T'.PresentsJointCode C → T.numVertices ≤ T'.numVertices

lemma Path.verts_eq_of_card_V_zero_isRightProper {T : Trellis.{u, v} n A}
    (h0 : Fintype.card (T.V 0) = 1) (hR : T.IsRightProper) {p₁ p₂ : T.Path}
    {t : Fin (n + 1)} (hw : prefixWord t p₁.word = prefixWord t p₂.word) :
    p₁.verts t = p₂.verts t := by
  suffices ∀ (k : ℕ) (hk : k ≤ t.1),
      p₁.verts ⟨k, by omega⟩ = p₂.verts ⟨k, by omega⟩ from this t.1 le_rfl
  have hsub : Subsingleton (T.V 0) := Fintype.card_le_one_iff_subsingleton.mp h0.le
  intro k hk; induction k with
  | zero => exact @Subsingleton.elim _ hsub _ _
  | succ k ih =>
    let s : Fin n := ⟨k, by omega⟩
    have hprev : p₁.verts s.castSucc = p₂.verts s.castSucc := ih (by omega)
    have hws : p₁.word s = p₂.word s := congr_fun hw ⟨s, by simp [s]; omega⟩
    have he := p₁.edge_mem s; rw [hprev, hws] at he; exact hR s _ _ _ _ he (p₂.edge_mem s)

lemma isOneToOne_of_card_V_zero_isRightProper {T : Trellis.{u, v} n A}
    (h0 : Fintype.card (T.V 0) = 1) (hR : T.IsRightProper) : T.IsOneToOne := fun _ _ hw ↦ by
  ext t
  · exact Path.verts_eq_of_card_V_zero_isRightProper h0 hR (congrArg (prefixWord t) hw)
  · exact congr_fun hw t

lemma PresentsJointCode.code_eq_union {m : ℕ} {T : Trellis.{u, v} n A}
    {C : JointCode n A m} (hP : T.PresentsJointCode C) : T.code = C.union := by
  obtain ⟨e, he⟩ := hP.2; ext c; rw [Trellis.mem_code_iff, JointCode.mem_union]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨e.symm (p.verts (Fin.last n)), ?_⟩
    rw [← he _, mem_subtrellisGoal_code]; exact ⟨p, by simp, rfl⟩
  · rintro ⟨i, hc⟩; rw [← he i, mem_subtrellisGoal_code] at hc
    obtain ⟨p, _, hp⟩ := hc; exact ⟨p, hp⟩

lemma PresentsJointCode.nonempty_of_isReduced {m : ℕ} {T : Trellis.{u, v} n A}
    {C : JointCode n A m} (hP : T.PresentsJointCode C) (hR : T.IsReduced) (i : Fin m) :
    (C i).Nonempty := by
  obtain ⟨e, he⟩ := hP.2; obtain ⟨p, hp⟩ := hR (Fin.last n) (e i)
  refine ⟨p.word, ?_⟩; rw [← he i, mem_subtrellisGoal_code]; exact ⟨p, hp, rfl⟩

lemma PresentsJointCode.pos_of_isReduced {m : ℕ} {T : Trellis.{u, v} n A}
    {C : JointCode n A m} (hP : T.PresentsJointCode C) (hR : T.IsReduced) : 0 < m := by
  obtain ⟨e, _⟩ := hP.2
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hP.1.symm.le)
  obtain ⟨p, _⟩ := hR 0 v₀
  exact Fin.pos_iff_nonempty.mpr ⟨e.symm (p.verts (Fin.last n))⟩

lemma PresentsJointCode.pairwise_disjoint_of_isRightProper {m : ℕ} {T : Trellis.{u, v} n A}
    {C : JointCode n A m} (hP : T.PresentsJointCode C) (hR : T.IsRightProper) :
    Pairwise (Disjoint on C) := by
  obtain ⟨e, he⟩ := hP.2; intro i j hij
  change Disjoint (C i) (C j); rw [Set.disjoint_left]; intro c hci hcj
  rw [← he i, mem_subtrellisGoal_code] at hci; rw [← he j, mem_subtrellisGoal_code] at hcj
  obtain ⟨p₁, hp₁v, hp₁w⟩ := hci; obtain ⟨p₂, hp₂v, hp₂w⟩ := hcj
  have hv := Path.verts_eq_of_card_V_zero_isRightProper hP.1 hR
    (congrArg (prefixWord (Fin.last n)) (hp₁w.trans hp₂w.symm))
  exact hij (e.injective (hp₁v.symm.trans (hv.trans hp₂v)))

end SubtrellisGoal

end Trellis

section IsoExt
variable {n m : ℕ} {A : Fin n → Type v}

lemma TrellisIso.edgeVertexDiff_eq {T₁ : Trellis.{u, v} n A} {T₂ : Trellis.{u', v} n A}
    (e : TrellisIso T₁ T₂) : T₁.edgeVertexDiff = T₂.edgeVertexDiff := by
  change (T₁.numEdges : ℤ) - (T₁.numVertices : ℤ) = (T₂.numEdges : ℤ) - (T₂.numVertices : ℤ)
  rw [e.numEdges_eq, e.numVertices_eq]

lemma TrellisIso.presentsJointCode_iff {T₁ : Trellis.{u, v} n A} {T₂ : Trellis.{u', v} n A}
    (e : TrellisIso T₁ T₂) {C : JointCode n A m} :
    T₁.PresentsJointCode C ↔ T₂.PresentsJointCode C := by
  have hcard0 : Fintype.card (T₁.V 0) = Fintype.card (T₂.V 0) :=
    Fintype.card_congr (e.vertEquiv 0)
  have hcode (v_g : T₁.V (Fin.last n)) :
      (T₁.subtrellisGoal v_g).code = (T₂.subtrellisGoal (e.vertEquiv (Fin.last n) v_g)).code := by
    ext c; simp only [Trellis.mem_subtrellisGoal_code]; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨e.mapPath p, by simp [hp], rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨e.mapPath.symm q, ?_, rfl⟩
      apply (e.vertEquiv (Fin.last n)).injective
      rw [← e.mapPath_verts, e.mapPath.apply_symm_apply, hq]
  constructor
  · rintro ⟨h0, ⟨eqv, heqv⟩⟩
    refine ⟨hcard0.symm.trans h0, eqv.trans (e.vertEquiv (Fin.last n)), fun i ↦ ?_⟩
    exact (hcode (eqv i)).symm.trans (heqv i)
  · rintro ⟨h0, ⟨eqv, heqv⟩⟩
    refine ⟨hcard0.trans h0, eqv.trans (e.vertEquiv (Fin.last n)).symm, fun i ↦ ?_⟩
    simpa [hcode] using heqv i

lemma TrellisIso.isMinimalJoint_iff {T₁ : Trellis.{u, v} n A} {T₂ : Trellis.{u', v} n A}
    (e : TrellisIso T₁ T₂) {C : JointCode n A m} :
    T₁.IsMinimalJoint C ↔ T₂.IsMinimalJoint C := by
  constructor
  · rintro ⟨hP, hmin⟩
    refine ⟨e.presentsJointCode_iff.mp hP, fun T' hT' ↦ ?_⟩
    let e' : TrellisIso T' (T'.liftFin : Trellis.{u, v} n A) := T'.liftFinIso
    have hle := hmin T'.liftFin (e'.presentsJointCode_iff.mp hT')
    rw [e.numVertices_eq, ← e'.numVertices_eq] at hle; exact hle
  · rintro ⟨hP, hmin⟩
    refine ⟨e.presentsJointCode_iff.mpr hP, fun T' hT' ↦ ?_⟩
    let e' : TrellisIso T' (T'.liftFin : Trellis.{u', v} n A) := T'.liftFinIso
    have hle := hmin T'.liftFin (e'.presentsJointCode_iff.mp hT')
    rw [← e.numVertices_eq, ← e'.numVertices_eq] at hle; exact hle

end IsoExt

/-! ## 2. Extended Joint-Code and Rectangularity -/

section ExtendedCode

/-- Alphabet of length `n + 1` obtained by appending `ULift (Fin m)` at depth `n`. -/
def extendedAlphabet {n : ℕ} (A : Fin n → Type v) (m : ℕ) (t : Fin (n + 1)) : Type v :=
  if h : t.1 < n then A ⟨t.1, h⟩ else ULift.{v} (Fin m)

/-- Identification of `extendedAlphabet A m t.castSucc` with `A t`. -/
def extendedAlphabetCastSuccEquiv {n : ℕ} (A : Fin n → Type v) (m : ℕ) (t : Fin n) :
    extendedAlphabet A m t.castSucc ≃ A t :=
  Equiv.cast (dite_eq_left t.2)

/-- Identification of `extendedAlphabet A m (Fin.last n)` with `ULift (Fin m)`. -/
def extendedAlphabetLastEquiv {n : ℕ} (A : Fin n → Type v) (m : ℕ) :
    extendedAlphabet A m (Fin.last n) ≃ ULift.{v} (Fin m) :=
  Equiv.cast (dite_eq_right (Nat.lt_irrefl n))

instance instFiniteExtendedAlphabet {n m : ℕ} {A : Fin n → Type v} [∀ t, Finite (A t)]
    (t : Fin (n + 1)) : Finite (extendedAlphabet A m t) := by
  by_cases h : t.1 < n
  · exact (Equiv.finite_iff (Equiv.cast (dite_eq_left h) :
      extendedAlphabet A m t ≃ A ⟨t.1, h⟩)).mpr inferInstance
  · exact (Equiv.finite_iff (Equiv.cast (dite_eq_right h) :
      extendedAlphabet A m t ≃ ULift.{v} (Fin m))).mpr inferInstance

/-- Append tail index `k : Fin m` to a word `c` of length `n`. -/
def appendTail {n m : ℕ} {A : Fin n → Type v} (c : (i : Fin n) → A i) (k : Fin m) :
    (t : Fin (n + 1)) → extendedAlphabet A m t :=
  Fin.lastCases ((extendedAlphabetLastEquiv A m).symm (ULift.up k))
    (fun i ↦ (extendedAlphabetCastSuccEquiv A m i).symm (c i))

/-- Initial length-`n` prefix of an extended word `c'`. -/
def initWord {n m : ℕ} {A : Fin n → Type v}
    (c' : (t : Fin (n + 1)) → extendedAlphabet A m t) : (i : Fin n) → A i :=
  fun i ↦ extendedAlphabetCastSuccEquiv A m i (c' i.castSucc)

/-- Tail symbol in `Fin m` of an extended word `c'`. -/
def tailWord {n m : ℕ} {A : Fin n → Type v}
    (c' : (t : Fin (n + 1)) → extendedAlphabet A m t) : Fin m :=
  (extendedAlphabetLastEquiv A m (c' (Fin.last n))).down

@[simp] lemma appendTail_castSucc {n m : ℕ} {A : Fin n → Type v} (c : (i : Fin n) → A i)
    (k : Fin m) (i : Fin n) :
    appendTail c k i.castSucc = (extendedAlphabetCastSuccEquiv A m i).symm (c i) :=
  Fin.lastCases_castSucc i

@[simp] lemma appendTail_last {n m : ℕ} {A : Fin n → Type v} (c : (i : Fin n) → A i)
    (k : Fin m) :
    appendTail c k (Fin.last n) = (extendedAlphabetLastEquiv A m).symm (ULift.up k) :=
  Fin.lastCases_last

@[simp] lemma initWord_appendTail {n m : ℕ} {A : Fin n → Type v} (c : (i : Fin n) → A i)
    (k : Fin m) : initWord (appendTail c k) = c := by
  funext i; simp [initWord]

@[simp] lemma tailWord_appendTail {n m : ℕ} {A : Fin n → Type v} (c : (i : Fin n) → A i)
    (k : Fin m) : tailWord (appendTail c k) = k := by
  simp [tailWord]

@[simp] lemma appendTail_initWord_tailWord {n m : ℕ} {A : Fin n → Type v}
    (c' : (t : Fin (n + 1)) → extendedAlphabet A m t) :
    appendTail (initWord c') (tailWord c') = c' := by
  funext t
  induction t using Fin.lastCases with
  | cast s => simp [initWord]
  | last =>
    simp only [appendTail_last, tailWord]
    exact (extendedAlphabetLastEquiv A m).symm_apply_apply _

/-- Extended classical code `C^+ = ⋃ i, (C i, i)` of length `n + 1`. -/
def extendedJointCode {n m : ℕ} {A : Fin n → Type v} (C : JointCode n A m) :
    Set ((t : Fin (n + 1)) → extendedAlphabet A m t) :=
  { c' | ∃ i : Fin m, initWord c' ∈ C i ∧ tailWord c' = i }

@[simp] lemma mem_extendedJointCode {n m : ℕ} {A : Fin n → Type v} {C : JointCode n A m}
    {c' : (t : Fin (n + 1)) → extendedAlphabet A m t} :
    c' ∈ extendedJointCode C ↔ ∃ i : Fin m, initWord c' ∈ C i ∧ tailWord c' = i :=
  Iff.rfl

lemma appendTail_mem_extendedJointCode {n m : ℕ} {A : Fin n → Type v} {C : JointCode n A m}
    {c : (i : Fin n) → A i} {k : Fin m} :
    appendTail c k ∈ extendedJointCode C ↔ c ∈ C k := by
  simp

/-- A joint code `C` is rectangular if its extended classical code `C^+` is rectangular. -/
def IsRectangularJointCode {n m : ℕ} {A : Fin n → Type v} (C : JointCode n A m) : Prop :=
  IsRectangular (extendedJointCode C)

end ExtendedCode

/-! ## 3. Truncation (`initSections`) and Extension (`extendJointTrellis`) -/

section TruncationAndExtension

/-- Truncate a length-`(n + 1)` extended trellis `Te` to its initial `n` sections. -/
def initSections {n m : ℕ} {A : Fin n → Type v}
    (Te : Trellis.{u, v} (n + 1) (extendedAlphabet A m)) : Trellis.{u, v} n A where
  V t := Te.V t.castSucc
  fintypeV t := Te.fintypeV t.castSucc
  decEqV t := Te.decEqV t.castSucc
  E t := (Te.E t.castSucc).map
    ⟨fun e ↦ (e.1, e.2.1, extendedAlphabetCastSuccEquiv A m t e.2.2),
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, ha⟩
        rw [(extendedAlphabetCastSuccEquiv A m t).injective ha]⟩

@[simp] lemma mem_initSections_E {n m : ℕ} {A : Fin n → Type v}
    (Te : Trellis.{u, v} (n + 1) (extendedAlphabet A m)) {t : Fin n}
    {u : (initSections Te).V t.castSucc} {w : (initSections Te).V t.succ} {a : A t} :
    (u, w, a) ∈ (initSections Te).E t ↔
      ((u : Te.V t.castSucc.castSucc), (w : Te.V t.succ.castSucc),
        (extendedAlphabetCastSuccEquiv A m t).symm a) ∈ Te.E t.castSucc := by
  dsimp only [initSections]
  erw [Finset.mem_map]
  exact ⟨fun ⟨⟨_, _, _⟩, he, h⟩ ↦ by
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h; obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
      rw [← h3, Equiv.symm_apply_apply]; exact he,
    fun he ↦ ⟨_, he, Prod.ext rfl (Prod.ext rfl (Equiv.apply_symm_apply _ a))⟩⟩

/-- Isomorphism on initial-`n`-section truncations induced by an extended trellis isomorphism. -/
def initSectionsIso {n m : ℕ} {A : Fin n → Type v}
    {Te₁ : Trellis.{u, v} (n + 1) (extendedAlphabet A m)}
    {Te₂ : Trellis.{u', v} (n + 1) (extendedAlphabet A m)}
    (e : TrellisIso Te₁ Te₂) : TrellisIso (initSections Te₁) (initSections Te₂) where
  vertEquiv t := e.vertEquiv t.castSucc
  edge_iff t u w a := by
    simp only [mem_initSections_E]
    exact e.edge_iff t.castSucc u w ((extendedAlphabetCastSuccEquiv A m t).symm a)

lemma initSections_numVertices_add {n m : ℕ} {A : Fin n → Type v}
    (Te : Trellis.{u, v} (n + 1) (extendedAlphabet A m)) :
    Te.numVertices = (initSections Te).numVertices + Fintype.card (Te.V (Fin.last (n + 1))) := by
  change ∑ t : Fin (n + 2), Fintype.card (Te.V t) =
    (∑ t : Fin (n + 1), Fintype.card (Te.V t.castSucc)) + Fintype.card (Te.V (Fin.last (n + 1)))
  exact Fin.sum_univ_castSucc (fun t ↦ Fintype.card (Te.V t))

lemma initSections_numEdges_add {n m : ℕ} {A : Fin n → Type v}
    (Te : Trellis.{u, v} (n + 1) (extendedAlphabet A m)) :
    Te.numEdges = (initSections Te).numEdges + (Te.E (Fin.last n)).card := by
  change ∑ t : Fin (n + 1), (Te.E t).card =
    (∑ t : Fin n, ((initSections Te).E t).card) + (Te.E (Fin.last n)).card
  rw [Fin.sum_univ_castSucc (fun t ↦ (Te.E t).card)]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ (Finset.card_map _).symm

private def restrictInitPath {n m : ℕ} {A : Fin n → Type v}
    {Te : Trellis.{u, v} (n + 1) (extendedAlphabet A m)} (p' : Te.Path) :
    (initSections Te).Path where
  verts t := p'.verts t.castSucc
  word := initWord p'.word
  edge_mem t := (mem_initSections_E Te).mpr (by
    change (p'.verts t.castSucc.castSucc, p'.verts t.castSucc.succ,
      (extendedAlphabetCastSuccEquiv A m t).symm (initWord p'.word t)) ∈ Te.E t.castSucc
    simpa [initWord] using p'.edge_mem t.castSucc)

lemma initSections_isReduced {n m : ℕ} {A : Fin n → Type v}
    {Te : Trellis.{u, v} (n + 1) (extendedAlphabet A m)} (hRe : Te.IsReduced) :
    (initSections Te).IsReduced := fun t v ↦ by
  obtain ⟨p', hp'⟩ := hRe t.castSucc v; exact ⟨restrictInitPath p', hp'⟩

lemma initSections_isBiproper {n m : ℕ} {A : Fin n → Type v}
    {Te : Trellis.{u, v} (n + 1) (extendedAlphabet A m)} (hBe : Te.IsBiproper) :
    (initSections Te).IsBiproper := by
  refine ⟨fun t v w₁ w₂ a h1 h2 ↦ ?_, fun t u₁ u₂ v a h1 h2 ↦ ?_⟩
  · rw [mem_initSections_E] at h1 h2; exact hBe.1 t.castSucc v w₁ w₂ _ h1 h2
  · rw [mem_initSections_E] at h1 h2; exact hBe.2 t.castSucc u₁ u₂ v _ h1 h2

/-- Vertex layers of the `n + 1` extension of `T` with a single goal vertex in `ULift Unit`. -/
def extendVert {n : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (t : Fin (n + 2)) : Type u :=
  if h : t.1 < n + 1 then T.V ⟨t.1, h⟩ else ULift.{u} Unit

/-- Identification of `extendVert T s.castSucc` with `T.V s`. -/
def extendVertCastSuccEquiv {n : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (s : Fin (n + 1)) : extendVert T s.castSucc ≃ T.V s :=
  Equiv.cast (dite_eq_left s.2)

/-- Identification of `extendVert T (Fin.last (n + 1))` with `ULift Unit`. -/
def extendVertLastEquiv {n : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A) :
    extendVert T (Fin.last (n + 1)) ≃ ULift.{u} Unit :=
  Equiv.cast (dite_eq_right (Nat.lt_irrefl (n + 1)))

/-- Extend a multi-goal trellis `T` along `e : Fin m ≃ T.V (Fin.last n)` by adding a single goal
vertex at layer `n + 1`. -/
noncomputable def extendJointTrellisWith {n m : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (e : Fin m ≃ T.V (Fin.last n)) : Trellis.{u, v} (n + 1) (extendedAlphabet A m) where
  V := extendVert T
  fintypeV t := by
    by_cases h : t.1 < n + 1
    · exact Fintype.ofEquiv (T.V ⟨t.1, h⟩)
        (Equiv.cast (dite_eq_left h : extendVert T t = T.V ⟨t.1, h⟩)).symm
    · exact Fintype.ofEquiv (ULift.{u} Unit)
        (Equiv.cast (dite_eq_right h : extendVert T t = ULift.{u} Unit)).symm
  decEqV _ := by
    classical
    exact Classical.decEq _
  E := Fin.lastCases
    ((Finset.univ : Finset (Fin m)).map
      ⟨fun i ↦ ((extendVertCastSuccEquiv T (Fin.last n)).symm (e i),
          (extendVertLastEquiv T).symm (ULift.up ()),
          (extendedAlphabetLastEquiv A m).symm (ULift.up i)),
        fun _ _ heq ↦ congrArg ULift.down ((extendedAlphabetLastEquiv A m).symm.injective
          (Prod.mk.inj (Prod.mk.inj heq).2).2)⟩)
    (fun s ↦ (T.E s).map
      ((extendVertCastSuccEquiv T s.castSucc).symm.prodCongr
        ((extendVertCastSuccEquiv T s.succ).symm.prodCongr
          (extendedAlphabetCastSuccEquiv A m s).symm)).toEmbedding)

/-- Extend a multi-goal trellis `T` presenting `C` to a simple trellis presenting `C^+`. -/
noncomputable def extendJointTrellis {n m : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (C : JointCode n A m) (hP : T.PresentsJointCode C) :
    Trellis.{u, v} (n + 1) (extendedAlphabet A m) :=
  extendJointTrellisWith T (Classical.choose hP.2)

private lemma mem_extendJointTrellisWith_E_castSucc {n m : ℕ} {A : Fin n → Type v}
    (T : Trellis.{u, v} n A) (e : Fin m ≃ T.V (Fin.last n)) {s : Fin n}
    {u : extendVert T s.castSucc.castSucc} {w : extendVert T s.succ.castSucc}
    {a : extendedAlphabet A m s.castSucc} :
    (u, w, a) ∈ (extendJointTrellisWith T e).E s.castSucc ↔
      (extendVertCastSuccEquiv T s.castSucc u, extendVertCastSuccEquiv T s.succ w,
        extendedAlphabetCastSuccEquiv A m s a) ∈ T.E s := by
  dsimp only [extendJointTrellisWith]; rw [Fin.lastCases_castSucc]
  erw [Finset.mem_map_equiv]; rfl

private lemma mem_extendJointTrellisWith_E_last {n m : ℕ} {A : Fin n → Type v}
    (T : Trellis.{u, v} n A) (e : Fin m ≃ T.V (Fin.last n))
    {u : extendVert T (Fin.last n).castSucc} {w : extendVert T (Fin.last (n + 1))}
    {a : extendedAlphabet A m (Fin.last n)} :
    (u, w, a) ∈ (extendJointTrellisWith T e).E (Fin.last n) ↔
      extendVertCastSuccEquiv T (Fin.last n) u = e (extendedAlphabetLastEquiv A m a).down := by
  dsimp only [extendJointTrellisWith]; rw [Fin.lastCases_last]; erw [Finset.mem_map]; constructor
  · rintro ⟨i, _, h⟩
    have hu := (Prod.mk.inj h).1; have ha := (Prod.mk.inj (Prod.mk.inj h).2).2
    have hi : (extendedAlphabetLastEquiv A m a).down = i := by
      rw [← ha, Equiv.apply_symm_apply]
    rw [hi, ← hu, Equiv.apply_symm_apply]
  · intro h
    refine ⟨(extendedAlphabetLastEquiv A m a).down, Finset.mem_univ _, ?_⟩
    change ((extendVertCastSuccEquiv T (Fin.last n)).symm
        (e (extendedAlphabetLastEquiv A m a).down),
      (extendVertLastEquiv T).symm (ULift.up ()),
      (extendedAlphabetLastEquiv A m).symm
        (ULift.up (extendedAlphabetLastEquiv A m a).down)) = (u, w, a)
    refine Prod.ext (by rw [← h, Equiv.symm_apply_apply]) (Prod.ext ?_ ?_)
    · exact (extendVertLastEquiv T).injective (Subsingleton.elim _ _)
    · exact (extendedAlphabetLastEquiv A m).symm_apply_apply a

/-- Canonical isomorphism between `initSections (extendJointTrellisWith T e)` and `T`. -/
def extendJointTrellisWithInitIso {n m : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (e : Fin m ≃ T.V (Fin.last n)) :
    TrellisIso (initSections (extendJointTrellisWith T e)) T where
  vertEquiv t := extendVertCastSuccEquiv T t
  edge_iff t u w a := by
    rw [mem_initSections_E]
    have h := mem_extendJointTrellisWith_E_castSucc T e (s := t) (u := u) (w := w)
      (a := (extendedAlphabetCastSuccEquiv A m t).symm a)
    rwa [Equiv.apply_symm_apply] at h

lemma extendJointTrellis_card_vert_castSucc {n m : ℕ} {A : Fin n → Type v}
    (T : Trellis.{u, v} n A) (C : JointCode n A m) (hP : T.PresentsJointCode C)
    (t : Fin (n + 1)) :
    Fintype.card ((extendJointTrellis T C hP).V t.castSucc) = Fintype.card (T.V t) :=
  Fintype.card_congr ((extendJointTrellisWithInitIso T (Classical.choose hP.2)).vertEquiv t)

lemma extendJointTrellis_card_edge_castSucc {n m : ℕ} {A : Fin n → Type v}
    (T : Trellis.{u, v} n A) (C : JointCode n A m) (hP : T.PresentsJointCode C)
    (t : Fin n) :
    ((extendJointTrellis T C hP).E t.castSucc).card = (T.E t).card := by
  dsimp only [extendJointTrellis, extendJointTrellisWith]
  rw [Fin.lastCases_castSucc, Finset.card_map]

lemma extendJointTrellis_numVertices {n m : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (C : JointCode n A m) (hP : T.PresentsJointCode C) :
    (extendJointTrellis T C hP).numVertices = T.numVertices + 1 := by
  rw [initSections_numVertices_add]
  have h1 := (extendJointTrellisWithInitIso T (Classical.choose hP.2)).numVertices_eq
  change (initSections (extendJointTrellis T C hP)).numVertices = T.numVertices at h1
  have h2 : Fintype.card ((extendJointTrellis T C hP).V (Fin.last (n + 1))) = 1 := by
    let eqv : (extendJointTrellis T C hP).V (Fin.last (n + 1)) ≃ ULift.{u} Unit :=
      extendVertLastEquiv T
    rw [Fintype.card_congr eqv]; simp
  omega

lemma extendJointTrellis_numEdges {n m : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (C : JointCode n A m) (hP : T.PresentsJointCode C) :
    (extendJointTrellis T C hP).numEdges = T.numEdges + m := by
  rw [initSections_numEdges_add]
  have h1 := (extendJointTrellisWithInitIso T (Classical.choose hP.2)).numEdges_eq
  change (initSections (extendJointTrellis T C hP)).numEdges = T.numEdges at h1
  have h2 : ((extendJointTrellis T C hP).E (Fin.last n)).card = m := by
    dsimp only [extendJointTrellis, extendJointTrellisWith]
    rw [Fin.lastCases_last, Finset.card_map, Finset.card_fin]
  omega

lemma extendJointTrellis_edgeVertexDiff {n m : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (C : JointCode n A m) (hP : T.PresentsJointCode C) :
    (extendJointTrellis T C hP).edgeVertexDiff = T.edgeVertexDiff + m - 1 := by
  change ((extendJointTrellis T C hP).numEdges : ℤ) -
      ((extendJointTrellis T C hP).numVertices : ℤ) =
    (T.numEdges : ℤ) - (T.numVertices : ℤ) + (m : ℤ) - 1
  rw [extendJointTrellis_numEdges, extendJointTrellis_numVertices]; omega

private def liftVert {n : ℕ} {A : Fin n → Type v} {T : Trellis.{u, v} n A}
    (p : T.Path) (t : Fin (n + 2)) : extendVert T t :=
  Fin.lastCases ((extendVertLastEquiv T).symm (ULift.up ()))
    (fun s ↦ (extendVertCastSuccEquiv T s).symm (p.verts s)) t

private lemma liftVert_castSucc {n : ℕ} {A : Fin n → Type v} {T : Trellis.{u, v} n A}
    (p : T.Path) (s : Fin (n + 1)) :
    liftVert p s.castSucc = (extendVertCastSuccEquiv T s).symm (p.verts s) :=
  Fin.lastCases_castSucc s

private def liftJointPath {n m : ℕ} {A : Fin n → Type v} {T : Trellis.{u, v} n A}
    (e : Fin m ≃ T.V (Fin.last n)) (p : T.Path) (i : Fin m)
    (hp : p.verts (Fin.last n) = e i) : (extendJointTrellisWith T e).Path where
  verts := liftVert p
  word := appendTail p.word i
  edge_mem t := by
    induction t using Fin.lastCases with
    | cast s =>
      change (liftVert p s.castSucc.castSucc, liftVert p s.succ.castSucc,
        appendTail p.word i s.castSucc) ∈ (extendJointTrellisWith T e).E s.castSucc
      rw [mem_extendJointTrellisWith_E_castSucc, liftVert_castSucc, liftVert_castSucc,
        appendTail_castSucc, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact p.edge_mem s
    | last =>
      change (liftVert p (Fin.last n).castSucc, liftVert p (Fin.last (n + 1)),
        appendTail p.word i (Fin.last n)) ∈ (extendJointTrellisWith T e).E (Fin.last n)
      rw [mem_extendJointTrellisWith_E_last, liftVert_castSucc, appendTail_last,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hp

private def projJointPath {n m : ℕ} {A : Fin n → Type v} {T : Trellis.{u, v} n A}
    (e : Fin m ≃ T.V (Fin.last n)) (p' : (extendJointTrellisWith T e).Path) : T.Path where
  verts t := extendVertCastSuccEquiv T t (p'.verts t.castSucc)
  word := initWord p'.word
  edge_mem t := (mem_extendJointTrellisWith_E_castSucc T e).mp (p'.edge_mem t.castSucc)

lemma extendJointTrellis_presentsCode {n m : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (C : JointCode n A m) (hP : T.PresentsJointCode C) :
    (extendJointTrellis T C hP).PresentsCode (extendedJointCode C) := by
  let e := Classical.choose hP.2; have he := Classical.choose_spec hP.2
  refine ⟨⟨(extendJointTrellis_card_vert_castSucc T C hP 0).trans hP.1, ?_⟩, ?_⟩
  · let eqv : (extendJointTrellis T C hP).V (Fin.last (n + 1)) ≃ ULift.{u} Unit :=
      extendVertLastEquiv T
    rw [Fintype.card_congr eqv]; simp
  · ext c'; rw [Trellis.mem_code_iff, mem_extendedJointCode]; constructor
    · rintro ⟨p', rfl⟩
      let p := projJointPath e p'
      have hv := (mem_extendJointTrellisWith_E_last T e).mp (p'.edge_mem (Fin.last n))
      refine ⟨tailWord p'.word, ?_, rfl⟩
      rw [← he (tailWord p'.word), Trellis.mem_subtrellisGoal_code]; exact ⟨p, hv, rfl⟩
    · rintro ⟨i, hc, htail⟩
      rw [← he i, Trellis.mem_subtrellisGoal_code] at hc; obtain ⟨p, hpv, hpw⟩ := hc
      refine ⟨liftJointPath e p i hpv, ?_⟩
      change appendTail p.word i = c'; rw [hpw, ← htail, appendTail_initWord_tailWord]

lemma extendJointTrellis_isReduced {n m : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (C : JointCode n A m) (hP : T.PresentsJointCode C) :
    (extendJointTrellis T C hP).IsReduced ↔ T.IsReduced := by
  let e := Classical.choose hP.2; constructor
  · intro hRe t v
    obtain ⟨p', hp'⟩ := hRe t.castSucc ((extendVertCastSuccEquiv T t).symm v)
    exact ⟨projJointPath e p', by simp [projJointPath, hp']⟩
  · intro hR t v; induction t using Fin.lastCases with
    | cast s =>
      obtain ⟨p, hp⟩ := hR s (extendVertCastSuccEquiv T s v)
      refine ⟨liftJointPath e p (e.symm (p.verts (Fin.last n))) (by simp), ?_⟩
      change liftVert p s.castSucc = v
      rw [liftVert_castSucc]
      exact ((extendVertCastSuccEquiv T s).eq_symm_apply.mpr hp.symm).symm
    | last =>
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hP.1.symm.le)
      obtain ⟨p, _⟩ := hR 0 v₀
      refine ⟨liftJointPath e p (e.symm (p.verts (Fin.last n))) (by simp), ?_⟩
      apply (extendVertLastEquiv T).injective; exact Subsingleton.elim _ _

private lemma extendJointTrellisWith_isBiproper {n m : ℕ} {A : Fin n → Type v}
    (T : Trellis.{u, v} n A) (e : Fin m ≃ T.V (Fin.last n)) :
    (extendJointTrellisWith T e).IsBiproper ↔ T.IsBiproper := by
  have hiso := extendJointTrellisWithInitIso T e; constructor
  · intro hBe; exact hiso.isBiproper_iff.mp (initSections_isBiproper hBe)
  · intro hB; refine ⟨fun t v w₁ w₂ a h1 h2 ↦ ?_, fun t u₁ u₂ v a h1 h2 ↦ ?_⟩
    · induction t using Fin.lastCases with
      | cast s =>
        exact (extendVertCastSuccEquiv T _).injective (hB.1 s _ _ _ _
          ((mem_extendJointTrellisWith_E_castSucc T e).mp h1)
          ((mem_extendJointTrellisWith_E_castSucc T e).mp h2))
      | last => apply (extendVertLastEquiv T).injective; exact Subsingleton.elim _ _
    · induction t using Fin.lastCases with
      | cast s =>
        exact (extendVertCastSuccEquiv T _).injective (hB.2 s _ _ _ _
          ((mem_extendJointTrellisWith_E_castSucc T e).mp h1)
          ((mem_extendJointTrellisWith_E_castSucc T e).mp h2))
      | last =>
        have e1 := (mem_extendJointTrellisWith_E_last T e).mp h1
        have e2 := (mem_extendJointTrellisWith_E_last T e).mp h2
        exact (extendVertCastSuccEquiv T (Fin.last n)).injective (e1.trans e2.symm)

lemma extendJointTrellis_isBiproper {n m : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (C : JointCode n A m) (hP : T.PresentsJointCode C) :
    (extendJointTrellis T C hP).IsBiproper ↔ T.IsBiproper :=
  extendJointTrellisWith_isBiproper T (Classical.choose hP.2)

section InitSectionsConverse
variable {n m : ℕ} {A : Fin n → Type v}

private noncomputable def vertGoalLabel
    {Te : Trellis.{u, v} (n + 1) (extendedAlphabet A m)}
    (hRe : Te.IsReduced) (v : Te.V (Fin.last n).castSucc) : Fin m :=
  tailWord (Classical.choose (hRe (Fin.last n).castSucc v)).word

private lemma vertGoalLabel_eq_of_path {C : JointCode n A m}
    (hdisj : Pairwise (Disjoint on C))
    {Te : Trellis.{u, v} (n + 1) (extendedAlphabet A m)}
    (hCode : Te.code = extendedJointCode C) (hRe : Te.IsReduced)
    {p' : Te.Path} {v : Te.V (Fin.last n).castSucc}
    (hp : p'.verts (Fin.last n).castSucc = v) :
    vertGoalLabel hRe v = tailWord p'.word := by
  let q' := Classical.choose (hRe (Fin.last n).castSucc v)
  have hq' : q'.verts (Fin.last n).castSucc = v :=
    Classical.choose_spec (hRe (Fin.last n).castSucc v)
  let s' : Te.Path := Trellis.Path.splice (Fin.last n).castSucc q' p' (hq'.trans hp.symm)
  have hqC : q'.word ∈ extendedJointCode C := by rw [← hCode, Trellis.mem_code_iff]; exact ⟨q', rfl⟩
  have hsC : s'.word ∈ extendedJointCode C := by rw [← hCode, Trellis.mem_code_iff]; exact ⟨s', rfl⟩
  rw [mem_extendedJointCode] at hqC hsC
  obtain ⟨iq, hqmem, hqeq⟩ := hqC; obtain ⟨is, hsmem, hseq⟩ := hsC
  have hinit : initWord s'.word = initWord q'.word := by
    funext i
    simp only [initWord, s', Trellis.Path.splice_word]
    have hi : i.castSucc.1 < ((Fin.last n).castSucc : Fin (n + 2)).1 := i.2
    change extendedAlphabetCastSuccEquiv A m i
      (joinWord (Fin.last n).castSucc (prefixWord (Fin.last n).castSucc q'.word)
        (suffixWord (Fin.last n).castSucc p'.word) i.castSucc) = _
    have hpref := congr_fun
      (prefix_join (Fin.last n).castSucc (prefixWord (Fin.last n).castSucc q'.word)
        (suffixWord (Fin.last n).castSucc p'.word)) ⟨i.castSucc, hi⟩
    exact congrArg (extendedAlphabetCastSuccEquiv A m i) hpref
  have htail : tailWord s'.word = tailWord p'.word := by
    simp only [tailWord, s', Trellis.Path.splice_word]
    have hsuf := congr_fun
      (suffix_join (Fin.last n).castSucc (prefixWord (Fin.last n).castSucc q'.word)
        (suffixWord (Fin.last n).castSucc p'.word)) ⟨Fin.last n, le_rfl⟩
    exact congrArg (fun x ↦ (extendedAlphabetLastEquiv A m x).down) hsuf
  rw [hinit] at hsmem; rw [← hqeq] at hqmem
  by_contra hne
  exact (Set.disjoint_left.mp (hdisj hne)) hqmem (by rwa [← htail, hseq])

private lemma vertGoalLabel_bijective {C : JointCode n A m}
    (hne : ∀ i, (C i).Nonempty) (hdisj : Pairwise (Disjoint on C))
    {Te : Trellis.{u, v} (n + 1) (extendedAlphabet A m)}
    (hPe : Te.PresentsCode (extendedJointCode C)) (hRe : Te.IsReduced) (hLe : Te.IsLeftProper) :
    Function.Bijective (vertGoalLabel hRe) := by
  refine ⟨fun v₁ v₂ heq ↦ ?_, fun i ↦ ?_⟩
  · let p₁ := Classical.choose (hRe (Fin.last n).castSucc v₁)
    let p₂ := Classical.choose (hRe (Fin.last n).castSucc v₂)
    have hp₁ : p₁.verts (Fin.last n).castSucc = v₁ :=
      Classical.choose_spec (hRe (Fin.last n).castSucc v₁)
    have hp₂ : p₂.verts (Fin.last n).castSucc = v₂ :=
      Classical.choose_spec (hRe (Fin.last n).castSucc v₂)
    have hsuf : suffixWord (Fin.last n).castSucc p₁.word =
        suffixWord (Fin.last n).castSucc p₂.word := by
      funext ⟨j, hj⟩
      obtain rfl : j = Fin.last n := Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.2 (Nat.not_lt.mpr hj))
      apply (extendedAlphabetLastEquiv A m).injective; apply ULift.down_injective; exact heq
    exact hp₁.symm.trans ((Trellis.Path.verts_eq_of_isLeftProper hPe.1 hLe hsuf).trans hp₂)
  · obtain ⟨c, hc⟩ := hne i
    have hce : appendTail c i ∈ Te.code := by
      rw [hPe.2, appendTail_mem_extendedJointCode]; exact hc
    rw [Trellis.mem_code_iff] at hce; obtain ⟨p', hp'⟩ := hce
    refine ⟨p'.verts (Fin.last n).castSucc, ?_⟩
    rw [vertGoalLabel_eq_of_path hdisj hPe.2 hRe rfl, hp', tailWord_appendTail]

lemma initSections_presentsJointCode {C : JointCode n A m}
    (hne : ∀ i, (C i).Nonempty) (hdisj : Pairwise (Disjoint on C))
    {Te : Trellis.{u, v} (n + 1) (extendedAlphabet A m)}
    (hPe : Te.PresentsCode (extendedJointCode C)) (hRe : Te.IsReduced) (hBe : Te.IsBiproper) :
    Fintype.card (Te.V (Fin.last n).castSucc) = m ∧
    (initSections Te).PresentsJointCode C ∧
    (initSections Te).IsReduced ∧
    (initSections Te).IsBiproper ∧
    Te.numVertices = (initSections Te).numVertices + 1 ∧
    Te.numEdges = (initSections Te).numEdges + m := by
  have hbij := vertGoalLabel_bijective hne hdisj hPe hRe hBe.2
  let eqv : Fin m ≃ (initSections Te).V (Fin.last n) := (Equiv.ofBijective _ hbij).symm
  have heqv_apply (i : Fin m) : vertGoalLabel hRe (eqv i) = i :=
    (Equiv.ofBijective _ hbij).apply_symm_apply i
  have hcardV : Fintype.card (Te.V (Fin.last n).castSucc) = m :=
    (Fintype.card_congr (Equiv.ofBijective _ hbij)).trans (Fintype.card_fin m)
  have hpres : (initSections Te).PresentsJointCode C := by
    refine ⟨hPe.1.1, eqv, fun i ↦ ?_⟩
    ext c; rw [Trellis.mem_subtrellisGoal_code]; constructor
    · rintro ⟨p, hp, rfl⟩
      let q' := Classical.choose (hRe (Fin.last n).castSucc (eqv i))
      have hq' : q'.verts (Fin.last n).castSucc = eqv i :=
        Classical.choose_spec (hRe (Fin.last n).castSucc (eqv i))
      have hqt : tailWord q'.word = i := by
        rw [← vertGoalLabel_eq_of_path hdisj hPe.2 hRe hq', heqv_apply i]
      let pv : ∀ t : Fin (n + 1), Te.V t.castSucc := p.verts
      let verts : ∀ t : Fin (n + 2), Te.V t :=
        Fin.lastCases (q'.verts (Fin.last (n + 1))) pv
      have hverts_cast (s : Fin (n + 1)) : verts s.castSucc = pv s :=
        Fin.lastCases_castSucc s
      have hverts_last : verts (Fin.last (n + 1)) = q'.verts (Fin.last (n + 1)) :=
        Fin.lastCases_last
      let p' : Te.Path :=
        { verts := verts
          word := appendTail p.word i
          edge_mem := fun t ↦ by
            induction t using Fin.lastCases with
            | cast s =>
              change (verts s.castSucc.castSucc, verts s.succ.castSucc,
                appendTail p.word i s.castSucc) ∈ Te.E s.castSucc
              rw [hverts_cast s.castSucc, hverts_cast s.succ, appendTail_castSucc]
              exact (mem_initSections_E Te).mp (p.edge_mem s)
            | last =>
              change (verts (Fin.last n).castSucc, verts (Fin.last (n + 1)),
                appendTail p.word i (Fin.last n)) ∈ Te.E (Fin.last n)
              rw [hverts_cast (Fin.last n), hverts_last, appendTail_last]
              have hsrc : pv (Fin.last n) = q'.verts (Fin.last n).castSucc := hp.trans hq'.symm
              have hlab : (extendedAlphabetLastEquiv A m).symm (ULift.up i) =
                  q'.word (Fin.last n) := by
                apply (extendedAlphabetLastEquiv A m).injective
                apply ULift.down_injective; simpa [tailWord] using hqt.symm
              rw [hsrc, hlab]; exact q'.edge_mem (Fin.last n) }
      have hp' : p'.word ∈ extendedJointCode C := by
        rw [← hPe.2, Trellis.mem_code_iff]; exact ⟨p', rfl⟩
      rwa [appendTail_mem_extendedJointCode] at hp'
    · intro hc
      have hce : appendTail c i ∈ Te.code := by
        rw [hPe.2, appendTail_mem_extendedJointCode]; exact hc
      rw [Trellis.mem_code_iff] at hce; obtain ⟨p', hp'⟩ := hce
      refine ⟨restrictInitPath p', ?_, ?_⟩
      · apply eqv.symm.injective
        change vertGoalLabel hRe (p'.verts (Fin.last n).castSucc) = vertGoalLabel hRe (eqv i)
        rw [vertGoalLabel_eq_of_path hdisj hPe.2 hRe rfl, heqv_apply i, hp', tailWord_appendTail]
      · change initWord p'.word = c; rw [hp', initWord_appendTail]
  have hsub_last : Subsingleton (Te.V (Fin.last (n + 1))) := Te.subsingleton_V_last hPe.1
  have hcardE : (Te.E (Fin.last n)).card = m := by
    let proj : Te.E (Fin.last n) → Te.V (Fin.last n).castSucc := fun e ↦ e.1.1
    have hproj_bij : Function.Bijective proj := by
      refine ⟨fun e₁ e₂ heq ↦ Subtype.ext (Prod.ext heq (Prod.ext
        (@Subsingleton.elim _ hsub_last _ _) ?_)), fun v ↦ ?_⟩
      · obtain ⟨p₁, hp₁u, _, hp₁a⟩ := Trellis.Path.throughEdge hRe (Fin.last n) e₁.2
        obtain ⟨p₂, hp₂u, _, hp₂a⟩ := Trellis.Path.throughEdge hRe (Fin.last n) e₂.2
        have ht1 := vertGoalLabel_eq_of_path hdisj hPe.2 hRe hp₁u
        have ht2 := vertGoalLabel_eq_of_path hdisj hPe.2 hRe (hp₂u.trans heq.symm)
        apply (extendedAlphabetLastEquiv A m).injective; apply ULift.down_injective
        rw [← hp₁a, ← hp₂a]; exact ht1.symm.trans ht2
      · obtain ⟨p', hp'⟩ := hRe (Fin.last n).castSucc v
        refine ⟨⟨(p'.verts (Fin.last n).castSucc, p'.verts (Fin.last (n + 1)),
          p'.word (Fin.last n)), p'.edge_mem (Fin.last n)⟩, hp'⟩
    calc (Te.E (Fin.last n)).card = Fintype.card (Te.E (Fin.last n)) := (Fintype.card_coe _).symm
      _ = Fintype.card (Te.V (Fin.last n).castSucc) :=
        Fintype.card_congr (Equiv.ofBijective _ hproj_bij)
      _ = m := hcardV
  refine ⟨hcardV, hpres, initSections_isReduced hRe, initSections_isBiproper hBe, ?_, ?_⟩
  · rw [initSections_numVertices_add, hPe.1.2]
  · rw [initSections_numEdges_add, hcardE]

end InitSectionsConverse

end TruncationAndExtension

/-! ## 4. Repaired Multi-Goal Minimality and Equivalence (`th:joint-trellis`, `cor1`) -/

section MainTheorems

/-- Canonical multi-goal trellis of `C`, truncating `canonicalTrellis (extendedJointCode C)`. -/
noncomputable def jointCanonicalTrellis {n m : ℕ} {A : Fin n → Type v} [∀ t, Finite (A t)]
    (C : JointCode n A m) : Trellis.{v, v} n A :=
  initSections (canonicalTrellis (extendedJointCode C))

/-- Repaired multi-goal minimality theorem: any reduced biproper multi-goal trellis presenting `C`
is one-to-one and simultaneously minimizes layerwise vertices, total vertices, section edges,
total edges, and (among reduced multi-goal trellises presenting `C`) the cyclic rank `|E| - |V|`. -/
theorem min_joint_of_isReduced_isBiproper {n m : ℕ} {A : Fin n → Type v}
    {C : JointCode n A m} {T : Trellis.{u, v} n A}
    (hP : T.PresentsJointCode C) (hR : T.IsReduced) (hB : T.IsBiproper) :
    T.IsOneToOne ∧ ∀ (T' : Trellis.{u', v} n A), T'.PresentsJointCode C →
      (∀ t, Fintype.card (T.V t) ≤ Fintype.card (T'.V t)) ∧
      T.numVertices ≤ T'.numVertices ∧
      (∀ t, (T.E t).card ≤ (T'.E t).card) ∧
      T.numEdges ≤ T'.numEdges ∧
      (T'.IsReduced → T.edgeVertexDiff ≤ T'.edgeVertexDiff) := by
  refine ⟨Trellis.isOneToOne_of_card_V_zero_isRightProper hP.1 hB.1, fun T' hP' ↦ ?_⟩
  let Te := extendJointTrellis T C hP
  let Te' := extendJointTrellis T' C hP'
  have hmin := (min_of_isReduced_isBiproper
    (extendJointTrellis_presentsCode T C hP)
    ((extendJointTrellis_isReduced T C hP).mpr hR)
    ((extendJointTrellis_isBiproper T C hP).mpr hB)).2
    Te' (extendJointTrellis_presentsCode T' C hP')
  refine ⟨fun t ↦ ?_, ?_, fun t ↦ ?_, ?_, fun hR' ↦ ?_⟩
  · have hv := hmin.1 t.castSucc
    rwa [extendJointTrellis_card_vert_castSucc, extendJointTrellis_card_vert_castSucc] at hv
  · have hnv := hmin.2.1; change Te.numVertices ≤ Te'.numVertices at hnv
    rw [extendJointTrellis_numVertices, extendJointTrellis_numVertices] at hnv; omega
  · have he := hmin.2.2.1 t.castSucc
    rwa [extendJointTrellis_card_edge_castSucc, extendJointTrellis_card_edge_castSucc] at he
  · have hne := hmin.2.2.2.1; change Te.numEdges ≤ Te'.numEdges at hne
    rw [extendJointTrellis_numEdges, extendJointTrellis_numEdges] at hne; omega
  · have hdiff := hmin.2.2.2.2 ((extendJointTrellis_isReduced T' C hP').mpr hR')
    change Te.edgeVertexDiff ≤ Te'.edgeVertexDiff at hdiff
    rw [extendJointTrellis_edgeVertexDiff, extendJointTrellis_edgeVertexDiff] at hdiff; omega

/-- Uniqueness of a reduced biproper multi-goal trellis presenting `C` across vertex universes. -/
theorem isMinimalJoint_unique_of_isReduced_isBiproper {n m : ℕ} {A : Fin n → Type v}
    [∀ t, Finite (A t)] {C : JointCode n A m} {T : Trellis.{u, v} n A}
    (hP : T.PresentsJointCode C) (hR : T.IsReduced) (hB : T.IsBiproper)
    {T' : Trellis.{u', v} n A} (hmin' : T'.IsMinimalJoint C) :
    Nonempty (TrellisIso T T') := by
  have hm : 0 < m := hP.pos_of_isReduced hR
  obtain ⟨c₀, hc₀⟩ := hP.nonempty_of_isReduced hR ⟨0, hm⟩
  have hCe : (extendedJointCode C).Nonempty :=
    ⟨appendTail c₀ ⟨0, hm⟩, appendTail_mem_extendedJointCode.mpr hc₀⟩
  let Te := extendJointTrellis T C hP
  let Te' := extendJointTrellis T' C hmin'.1
  have hPe := extendJointTrellis_presentsCode T C hP
  have hRe := (extendJointTrellis_isReduced T C hP).mpr hR
  have hBe := (extendJointTrellis_isBiproper T C hP).mpr hB
  have hPe' := extendJointTrellis_presentsCode T' C hmin'.1
  have hmin_ge : T.numVertices ≤ T'.numVertices :=
    ((min_joint_of_isReduced_isBiproper hP hR hB).2 T' hmin'.1).2.1
  have hmin_le : T'.numVertices ≤ T.numVertices := by
    let e : TrellisIso T (T.liftFin : Trellis.{u', v} n A) := T.liftFinIso
    have h1 := hmin'.2 T.liftFin (e.presentsJointCode_iff.mp hP)
    rw [← e.numVertices_eq] at h1; exact h1
  have hTe'_min : Te'.IsMinimal (extendedJointCode C) := by
    refine ⟨hPe', fun U hU ↦ ?_⟩
    have hle := ((min_of_isReduced_isBiproper hPe hRe hBe).2 U hU).2.1
    change Te.numVertices ≤ U.numVertices at hle
    change Te'.numVertices ≤ U.numVertices
    rw [extendJointTrellis_numVertices] at hle ⊢; omega
  obtain ⟨ee⟩ := ((th2Ksch_equiv_and_unique.{u, u', v} hCe).2 Te hPe hRe hBe).2.2 Te' hTe'_min
  exact ⟨((extendJointTrellisWithInitIso T (Classical.choose hP.2)).symm.trans
    (initSectionsIso ee)).trans (extendJointTrellisWithInitIso T' (Classical.choose hmin'.1.2))⟩

/-- Repaired Theorem (`th:joint-trellis`): for a rectangular joint code `C` with `0 < m`,
nonempty subcodes, and pairwise disjoint subcodes over finite alphabets, `jointCanonicalTrellis C`
is the unique minimal reduced biproper multi-goal trellis presenting `C`, minimizing layerwise
vertices, total vertices, section edges, total edges, and (among reduced multi-goal trellises)
cyclic rank `|E| - |V|`. -/
theorem th_joint_trellis {n m : ℕ} {A : Fin n → Type v} [∀ t, Finite (A t)]
    {C : JointCode n A m} (hm : 0 < m) (hne : ∀ i, (C i).Nonempty)
    (hdisj : Pairwise (Disjoint on C)) (hRect : IsRectangularJointCode C) :
    (jointCanonicalTrellis C).PresentsJointCode C ∧
    (jointCanonicalTrellis C).IsReduced ∧
    (jointCanonicalTrellis C).IsBiproper ∧
    (jointCanonicalTrellis C).IsMinimalJoint C ∧
    (∀ (T' : Trellis.{u', v} n A), T'.IsMinimalJoint C →
      Nonempty (TrellisIso (jointCanonicalTrellis C) T')) ∧
    (∀ (T' : Trellis.{u', v} n A), T'.PresentsJointCode C →
      (∀ t, Fintype.card ((jointCanonicalTrellis C).V t) ≤ Fintype.card (T'.V t)) ∧
      (jointCanonicalTrellis C).numVertices ≤ T'.numVertices ∧
      (∀ t, ((jointCanonicalTrellis C).E t).card ≤ (T'.E t).card) ∧
      (jointCanonicalTrellis C).numEdges ≤ T'.numEdges ∧
      (T'.IsReduced → (jointCanonicalTrellis C).edgeVertexDiff ≤ T'.edgeVertexDiff)) := by
  obtain ⟨c₀, hc₀⟩ := hne ⟨0, hm⟩
  have hCe : (extendedJointCode C).Nonempty :=
    ⟨appendTail c₀ ⟨0, hm⟩, appendTail_mem_extendedJointCode.mpr hc₀⟩
  have hinit := initSections_presentsJointCode hne hdisj
    (canonicalTrellis_presentsCode hCe)
    (canonicalTrellis_isReduced (extendedJointCode C))
    (canonicalTrellis_isBiproper hRect)
  rcases hinit with ⟨_, hP, hR, hB, _, _⟩
  refine ⟨hP, hR, hB, ⟨hP, fun T' hT' ↦
      ((min_joint_of_isReduced_isBiproper hP hR hB).2 T' hT').2.1⟩,
    fun _ hT' ↦ isMinimalJoint_unique_of_isReduced_isBiproper hP hR hB hT',
    fun T' hT' ↦ (min_joint_of_isReduced_isBiproper hP hR hB).2 T' hT'⟩

/-- Repaired Corollary (`cor1`): for `0 < m` with nonempty, pairwise disjoint subcodes over finite
alphabets, (1) `C` has a reduced biproper multi-goal trellis presentation iff `C` is rectangular,
and (2) any reduced biproper multi-goal trellis presenting `C` is the unique minimal multi-goal
trellis of `C` across vertex universes. -/
theorem cor1_equiv {n m : ℕ} {A : Fin n → Type v} [∀ t, Finite (A t)]
    {C : JointCode n A m} (hm : 0 < m) (hne : ∀ i, (C i).Nonempty)
    (hdisj : Pairwise (Disjoint on C)) :
    ((∃ T : Trellis.{u, v} n A, T.PresentsJointCode C ∧ T.IsReduced ∧ T.IsBiproper) ↔
      IsRectangularJointCode C) ∧
    (∀ (T : Trellis.{u, v} n A), T.PresentsJointCode C → T.IsReduced → T.IsBiproper →
      T.IsMinimalJoint C ∧
      (∀ (T' : Trellis.{u', v} n A), T'.PresentsJointCode C → T.numVertices ≤ T'.numVertices) ∧
      (∀ (T' : Trellis.{u', v} n A), T'.IsMinimalJoint C → Nonempty (TrellisIso T T'))) := by
  constructor
  · refine ⟨fun ⟨T, hP, _, hB⟩ ↦ ?_, fun hRect ↦ ?_⟩
    · exact isRectangular_of_trellis
        (extendJointTrellis_presentsCode T C hP)
        ((extendJointTrellis_isBiproper T C hP).mpr hB)
    · obtain ⟨hP, hR, hB, _, _, _⟩ := th_joint_trellis.{u, v} hm hne hdisj hRect
      let e : TrellisIso (jointCanonicalTrellis C)
          ((jointCanonicalTrellis C).liftFin : Trellis.{u, v} n A) :=
        (jointCanonicalTrellis C).liftFinIso
      exact ⟨_, e.presentsJointCode_iff.mp hP, e.isReduced_iff.mp hR, e.isBiproper_iff.mp hB⟩
  · intro T hP hR hB
    exact ⟨⟨hP, fun T' hT' ↦ ((min_joint_of_isReduced_isBiproper hP hR hB).2 T' hT').2.1⟩,
      fun T' hT' ↦ ((min_joint_of_isReduced_isBiproper hP hR hB).2 T' hT').2.1,
      fun _ hT' ↦ isMinimalJoint_unique_of_isReduced_isBiproper hP hR hB hT'⟩

end MainTheorems

section PublicApi

/-- Definitional characterization of `Trellis.IsMinimalJoint`. -/
theorem Trellis.IsMinimalJoint_def {n m : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (C : JointCode n A m) :
    T.IsMinimalJoint C ↔ T.PresentsJointCode C ∧
      ∀ (T' : Trellis.{u, v} n A), T'.PresentsJointCode C → T.numVertices ≤ T'.numVertices :=
  Iff.rfl

/-- Definitional unfolding of `initWord`. -/
theorem initWord_def {n m : ℕ} {A : Fin n → Type v}
    (c' : (t : Fin (n + 1)) → extendedAlphabet A m t) :
    initWord c' = fun i ↦ extendedAlphabetCastSuccEquiv A m i (c' i.castSucc) := rfl

/-- Componentwise evaluation of `initWord`. -/
theorem initWord_apply_eq {n m : ℕ} {A : Fin n → Type v}
    (c' : (t : Fin (n + 1)) → extendedAlphabet A m t) (i : Fin n) :
    initWord c' i = extendedAlphabetCastSuccEquiv A m i (c' i.castSucc) := rfl

/-- Definitional unfolding of `tailWord`. -/
theorem tailWord_def {n m : ℕ} {A : Fin n → Type v}
    (c' : (t : Fin (n + 1)) → extendedAlphabet A m t) :
    tailWord c' = (extendedAlphabetLastEquiv A m (c' (Fin.last n))).down := rfl

/-- Evaluation of `tailWord`. -/
theorem tailWord_apply_eq {n m : ℕ} {A : Fin n → Type v}
    (c' : (t : Fin (n + 1)) → extendedAlphabet A m t) :
    tailWord c' = (extendedAlphabetLastEquiv A m (c' (Fin.last n))).down := rfl

end PublicApi

end Papers.arxiv_2410_07897
end
