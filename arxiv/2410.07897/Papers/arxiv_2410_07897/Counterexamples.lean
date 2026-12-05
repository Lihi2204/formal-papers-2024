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
public import Papers.arxiv_2410_07897.ChannelDecoding
public import Papers.arxiv_2410_07897.ShannonProduct
public import Papers.arxiv_2410_07897.MultiGoalTrellis
public import Papers.arxiv_2410_07897.ExtendedJointGenerator
public import Papers.arxiv_2410_07897.MultiGoalShannon
public import Papers.arxiv_2410_07897.CSSCodes
public import Papers.arxiv_2410_07897.CSSTrellis
public import Papers.arxiv_2410_07897.ComplexityBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# Genuine-Carrier Counterexamples to Unrepaired Claims in `arXiv:2410.07897v1`

Disproofs on canonical `Trellis`, `JointCode`, `Pauli1`, `StabilizerCode`, and `cssStabilizerCode`
carriers for compiled-source statement discrepancies in `arXiv:2410.07897v1` (`Th2Ksch`, `cor1`,
cyclic rank, disjointness/nonemptiness, left-multiplication degeneracy, §6.3, Table 1, and
Examples 4–5).
-/

public section

namespace Papers.arxiv_2410_07897

open QuantumInformation TauCeti

/-! ## 1. `Th2Ksch` (`L272-278`) and `cor1` (`L777-783`) Counterexamples -/

private lemma eq_or_eq_of_card_two {α : Type*} [Fintype α] {a b : α} (hab : a ≠ b)
    (hc : Fintype.card α = 2) (x : α) : x = a ∨ x = b := by
  let _ := Classical.decEq α; by_contra hx; push Not at hx
  have h := Finset.card_le_univ ({x, a, b} : Finset α)
  rw [Finset.card_insert_of_notMem (by simp [hx.1, hx.2]),
    Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton, hc] at h; omega

/-- Canonical minimal trellis for the empty length-`n` binary code. -/
def emptyTrellis (n : ℕ) : Trellis.{0, 0} n (fun _ ↦ Bool) where
  V t := { _u : Unit // t = 0 ∨ t = Fin.last n }
  fintypeV _ := inferInstance; decEqV _ := inferInstance; E _ := ∅

/-- **Note 1a (`Th2Ksch`, `C = ∅`)**: for `n ≥ 2`, `(∅ : Set (Fin n → Bool))` is rectangular
and has unique minimal trellis `emptyTrellis n`, yet no reduced biproper presentation exists. -/
theorem th2Ksch_empty_counterexample {n : ℕ} (hn : 2 ≤ n) :
    IsRectangular (∅ : Set (Fin n → Bool)) ∧
      (emptyTrellis n).IsMinimal (∅ : Set (Fin n → Bool)) ∧
      (∀ T' : Trellis.{0, 0} n (fun _ ↦ Bool),
        T'.IsMinimal (∅ : Set (Fin n → Bool)) → Nonempty (TrellisIso (emptyTrellis n) T')) ∧
      ¬ ∃ T : Trellis.{0, 0} n (fun _ ↦ Bool),
        T.PresentsCode (∅ : Set (Fin n → Bool)) ∧ T.IsReduced ∧ T.IsBiproper := by
  have hInt {t : Fin (n + 1)} (h0 : t ≠ 0) (hn' : t ≠ Fin.last n) :
      IsEmpty ((emptyTrellis n).V t) := ⟨fun ⟨_, h⟩ ↦ h.elim h0 hn'⟩
  have hpres : (emptyTrellis n).PresentsCode (∅ : Set (Fin n → Bool)) :=
    ⟨⟨Fintype.card_eq_one_iff.mpr ⟨⟨(), Or.inl rfl⟩, fun ⟨(), _⟩ ↦ rfl⟩,
      Fintype.card_eq_one_iff.mpr ⟨⟨(), Or.inr rfl⟩, fun ⟨(), _⟩ ↦ rfl⟩⟩,
     Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨p, _⟩ ↦
       Finset.notMem_empty _ (p.edge_mem ⟨0, by omega⟩)⟩
  have hle (T' : Trellis.{0, 0} n (fun _ ↦ Bool)) (hS' : T'.IsSimple) (t : Fin (n + 1)) :
      Fintype.card ((emptyTrellis n).V t) ≤ Fintype.card (T'.V t) :=
    if ht0 : t = 0 then by subst ht0; rw [hpres.1.1, hS'.1]
    else if htn : t = Fin.last n then by subst htn; rw [hpres.1.2, hS'.2]
    else let _ := hInt ht0 htn; by simp
  refine ⟨fun _ _ _ _ _ h ↦ h.elim,
    ⟨hpres, fun T' hT' ↦ Finset.sum_le_sum fun t _ ↦ hle T' hT'.1 t⟩, fun T' hT' ↦ ?_,
    fun ⟨T, hP, hR, _⟩ ↦ let ⟨p, _⟩ := hR 0 (Trellis.nonempty_V_zero hP.1).some
      Set.notMem_empty p.word (hP.2 ▸ (Trellis.mem_code_iff T).mpr ⟨p, rfl⟩)⟩
  have hcard_eq (t : Fin (n + 1)) :
      Fintype.card ((emptyTrellis n).V t) = Fintype.card (T'.V t) := by_contra fun hne ↦
    absurd ((Finset.sum_lt_sum (fun s _ ↦ hle T' hT'.1.1 s)
      ⟨t, Finset.mem_univ t, lt_of_le_of_ne (hle T' hT'.1.1 t) hne⟩).trans_le
      (hT'.2 (emptyTrellis n) hpres)) (lt_irrefl _)
  refine ⟨⟨fun t ↦ if ht0 : t = 0 then ht0 ▸ Fintype.equivOfCardEq (hpres.1.1.trans hT'.1.1.1.symm)
    else if htn : t = Fin.last n then htn ▸ Fintype.equivOfCardEq (hpres.1.2.trans hT'.1.1.2.symm)
    else let _ := hInt ht0 htn
      let _ := Fintype.card_eq_zero_iff.mp (hcard_eq t ▸ Fintype.card_eq_zero)
      Equiv.equivOfIsEmpty _ _, fun t u w _ ↦ False.elim (if ht0 : t.1 = 0 then
      (hInt (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp; omega))).false w
    else (hInt (Fin.ne_of_val_ne (by simp [ht0])) (Fin.ne_of_val_ne (by simp; omega))).false u)⟩⟩

/-- Nonempty 6-word binary block code `C₃ = {000, 001, 010, 101, 110, 111}`. -/
def C₃ : Set (Fin 3 → Bool) :=
  {![false, false, false], ![false, false, true], ![false, true, false],
   ![true, false, true], ![true, true, false], ![true, true, true]}

private lemma mem_C₃_iff {w : Fin 3 → Bool} :
    w ∈ C₃ ↔ w ≠ ![false, true, true] ∧ w ≠ ![true, false, false] := by
  simp only [C₃, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
    fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Bool, w = ![a, b, c] :=
    ⟨w 0, w 1, w 2, funext fun i ↦ by fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide

/-- Unique minimal trellis `T₃` presenting the non-rectangular code `C₃`. -/
def T₃ : Trellis.{0, 0} 3 (fun _ ↦ Bool) where
  V t := { b : Bool // b = false ∨ t = 1 ∨ t = 2 }
  fintypeV _ := inferInstance; decEqV _ := inferInstance
  E t := Finset.univ.filter fun e ↦
    if t.1 = 0 then e.1.1 = false ∧ e.2.1.1 = e.2.2
    else if t.1 = 1 then ¬ (e.1.1 = false ∧ e.2.1.1 = true ∧ e.2.2 = true) ∧
      ¬ (e.1.1 = true ∧ e.2.1.1 = false ∧ e.2.2 = false)
    else e.1.1 = e.2.2 ∧ e.2.1.1 = false

private lemma mem_T₃_E {t : Fin 3} {u : T₃.V t.castSucc} {w : T₃.V t.succ} {a : Bool} :
    (u, w, a) ∈ T₃.E t ↔ if t.1 = 0 then u.1 = false ∧ w.1 = a else if t.1 = 1 then
      ¬ (u.1 = false ∧ w.1 = true ∧ a = true) ∧ ¬ (u.1 = true ∧ w.1 = false ∧ a = false)
    else u.1 = a ∧ w.1 = false :=
  (Finset.mem_filter (a := (u, w, a))).trans (and_iff_right (Finset.mem_univ _))

private lemma T₃_presentsCode : T₃.PresentsCode C₃ := by
  have hS : T₃.IsSimple := by
    refine ⟨?_, ?_⟩ <;> exact Fintype.card_eq_one_iff.mpr
      ⟨⟨false, Or.inl rfl⟩, fun ⟨_, hb⟩ ↦ Subtype.ext (hb.elim id fun h ↦ by simp at h)⟩
  refine ⟨hS, Set.ext fun w ↦ ?_⟩; rw [Trellis.mem_code_iff, mem_C₃_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    have h0 := mem_T₃_E.mp (p.edge_mem 0); have h1 := mem_T₃_E.mp (p.edge_mem 1)
    have h2 := mem_T₃_E.mp (p.edge_mem 2); simp only [Fin.val_zero, ↓reduceIte, Fin.val_one,
      Nat.one_ne_zero, Fin.val_two, Nat.reduceEqDiff] at h0 h1 h2
    have hv1 : (p.verts (Fin.castSucc 1)).1 = p.word 0 := h0.2
    have hv2 : (p.verts (Fin.succ 1)).1 = p.word 2 := h2.1
    rw [hv1, hv2] at h1
    exact ⟨fun hw ↦ h1.1 (by simp [hw]), fun hw ↦ h1.2 (by simp [hw])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun t ↦ ⟨if t = 1 then w 0 else if t = 2 then w 2 else false,
      by fin_cases t <;> simp⟩, w, fun t ↦ mem_T₃_E.mpr ?_⟩, rfl⟩
    fin_cases t <;> [exact ⟨rfl, rfl⟩; skip; exact ⟨rfl, rfl⟩]
    exact ⟨fun h ↦ h1 (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2.2; exact h.2.1]),
      fun h ↦ h2 (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2.2; exact h.2.1])⟩

private lemma joinWord3_1 (u v : Fin 3 → Bool) :
    joinWord 1 (prefixWord 1 u) (suffixWord 1 v) = ![u 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
private lemma joinWord3_2 (u v : Fin 3 → Bool) :
    joinWord 2 (prefixWord 2 u) (suffixWord 2 v) = ![u 0, u 1, v 2] := by ext i; fin_cases i <;> rfl
private lemma C₃_splice_ne {T' : Trellis.{0, 0} 3 (fun _ ↦ Bool)} (hC : T'.code = C₃)
    (t : Fin 4) {p q : T'.Path} {wp wq : Fin 3 → Bool} (hp : p.word = wp) (hq : q.word = wq)
    (hbad : let w := joinWord t (prefixWord t wp) (suffixWord t wq)
      w = ![false, true, true] ∨ w = ![true, false, false]) : p.verts t ≠ q.verts t := by
  intro h; have hm := mem_C₃_iff.mp
    (hC ▸ (Trellis.mem_code_iff T').mpr ⟨Trellis.Path.splice t p q h, rfl⟩)
  rw [Trellis.Path.splice_word, hp, hq] at hm; exact hbad.elim hm.1 hm.2
private lemma C₃_bad_edge {T' : Trellis.{0, 0} 3 (fun _ ↦ Bool)} (hC : T'.code = C₃)
    (t : Fin 3) {p q : T'.Path} {wp wq : Fin 3 → Bool} (hp : p.word = wp) (hq : q.word = wq)
    (a : Bool) (hbad : let w : Fin 3 → Bool := fun i ↦ if i = t then a else
      if i.1 < t.1 then wp i else wq i; w = ![false, true, true] ∨ w = ![true, false, false])
    (h : (p.verts t.castSucc, q.verts t.succ, a) ∈ T'.E t) : False := by
  have hm := mem_C₃_iff.mp
    (hC ▸ (Trellis.mem_code_iff T').mpr ⟨Trellis.Path.spliceEdge t p q a h, rfl⟩)
  have hw : (Trellis.Path.spliceEdge t p q a h).word =
      fun i : Fin 3 ↦ if i = t then a else if i.1 < t.1 then wp i else wq i := by
    ext i; rw [Trellis.Path.spliceEdge_word]; split_ifs <;> simp [hp, hq]
  rw [hw] at hm; exact hbad.elim hm.1 hm.2
private lemma C₃_layer_cards {T' : Trellis.{0, 0} 3 (fun _ ↦ Bool)} (hC : T'.code = C₃) :
    2 ≤ Fintype.card (T'.V 1) ∧ 2 ≤ Fintype.card (T'.V 2) := by
  have gp w (hw : w ∈ C₃) := (Trellis.mem_code_iff T').mp (hC ▸ hw)
  obtain ⟨p0, hp0⟩ := gp ![false, false, false] (by simp [C₃])
  obtain ⟨p1, hp1⟩ := gp ![true, true, true] (by simp [C₃])
  obtain ⟨q0, hq0⟩ := gp ![false, true, false] (by simp [C₃])
  obtain ⟨q1, hq1⟩ := gp ![true, false, true] (by simp [C₃])
  exact ⟨Fintype.one_lt_card_iff.mpr ⟨_, _, C₃_splice_ne hC 1 hp0 hp1 (by decide)⟩,
    Fintype.one_lt_card_iff.mpr ⟨_, _, C₃_splice_ne hC 2 hq0 hq1 (by decide)⟩⟩
private lemma bij_bool_ite {T : Trellis.{0, 0} 3 (fun _ ↦ Bool)} {t : Fin 4}
    (ht : t = 1 ∨ t = 2) {a b : T.V t} (hab : a ≠ b) (hc : Fintype.card (T.V t) = 2) :
    Function.Bijective (fun u : T₃.V t ↦ if u.1 then b else a) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u₁ u₂ hu ↦ Subtype.ext (by
    rcases u₁ with ⟨_ | _, _⟩ <;> rcases u₂ with ⟨_ | _, _⟩ <;> simp_all),
    by rw [hc]; rcases ht with rfl | rfl <;> decide⟩

/-- **Note 1b (`Th2Ksch`, nonempty `C₃`)**: `C₃` is nonempty and non-rectangular, yet `T₃` is
its unique minimal trellis up to `TrellisIso`, refuting `(3) → (1)` and `(3) → (2)`. -/
theorem th2Ksch_nonempty_counterexample :
    C₃.Nonempty ∧ ¬ IsRectangular C₃ ∧
      (¬ ∃ T : Trellis.{0, 0} 3 (fun _ ↦ Bool), T.PresentsCode C₃ ∧ T.IsReduced ∧ T.IsBiproper) ∧
      T₃.IsMinimal C₃ ∧
      (∀ T' : Trellis.{0, 0} 3 (fun _ ↦ Bool), T'.IsMinimal C₃ → Nonempty (TrellisIso T₃ T')) := by
  have hnRect : ¬ IsRectangular C₃ := fun hR ↦ by
    have h := hR 1 (prefixWord 1 ![false, false, false]) (prefixWord 1 ![true, true, false])
      (suffixWord 1 ![false, true, false]) (suffixWord 1 ![false, false, false])
    simp only [joinWord3_1, mem_C₃_iff] at h; exact (h (by decide) (by decide) (by decide)).2 rfl
  have hmin : T₃.IsMinimal C₃ := ⟨T₃_presentsCode, fun T' hP' ↦ by
    obtain ⟨hc1, hc2⟩ := C₃_layer_cards hP'.2; change (6 : ℕ) ≤ ∑ t : Fin 4, Fintype.card _
    rw [Fin.sum_univ_four, hP'.1.1, show (3 : Fin 4) = Fin.last 3 from rfl, hP'.1.2]; omega⟩
  refine ⟨⟨![false, false, false], by simp [C₃]⟩, hnRect,
    fun ⟨_, hP, _, hB⟩ ↦ hnRect (isRectangular_of_trellis hP hB), hmin, fun T' hT' ↦ ?_⟩
  have hP' := hT'.1; obtain ⟨hc1_ge, hc2_ge⟩ := C₃_layer_cards hP'.2
  have hsum : T'.numVertices ≤ 6 := (by decide : T₃.numVertices = 6) ▸ hT'.2 T₃ T₃_presentsCode
  rw [Trellis.numVertices_def, Fin.sum_univ_four, hP'.1.1,
    show (3 : Fin 4) = Fin.last 3 from rfl, hP'.1.2] at hsum
  have ⟨hc1_eq, hc2_eq⟩ : Fintype.card (T'.V 1) = 2 ∧ Fintype.card (T'.V 2) = 2 :=
    ⟨by omega, by omega⟩
  have gp (w) (hw : w ∈ C₃) : ∃ p : T'.Path, p.word = w := (Trellis.mem_code_iff T').mp (hP'.2 ▸ hw)
  obtain ⟨p0, hp0⟩ := gp ![false, false, false] (by simp [C₃])
  obtain ⟨p1, hp1⟩ := gp ![true, true, true] (by simp [C₃])
  obtain ⟨p001, hp001⟩ := gp ![false, false, true] (by simp [C₃])
  obtain ⟨p010, hp010⟩ := gp ![false, true, false] (by simp [C₃])
  obtain ⟨p101, hp101⟩ := gp ![true, false, true] (by simp [C₃])
  obtain ⟨p110, hp110⟩ := gp ![true, true, false] (by simp [C₃])
  have h1ne := C₃_splice_ne hP'.2 1 hp0 hp1 (by decide)
  have h2ne := C₃_splice_ne hP'.2 2 hp010 hp101 (by decide)
  have hv1 (q : T'.Path) : q.verts 1 = if q.word 0 then p1.verts 1 else p0.verts 1 :=
    have hc := eq_or_eq_of_card_two h1ne hc1_eq (q.verts 1)
    if h : q.word 0 then by
      simp [h, hc.resolve_left (C₃_splice_ne hP'.2 1 rfl hp0 (by rw [joinWord3_1, h]; decide))]
    else by
      simp [h, hc.resolve_right (C₃_splice_ne hP'.2 1 rfl hp1
        (by rw [joinWord3_1, Bool.eq_false_iff.mpr h]; decide))]
  have hv2 (q : T'.Path) : q.verts 2 = if q.word 2 then p101.verts 2 else p010.verts 2 :=
    have hc := eq_or_eq_of_card_two h2ne hc2_eq (q.verts 2)
    if h : q.word 2 then by simp [h, hc.resolve_left fun h' ↦
      (C₃_splice_ne hP'.2 2 hp010 rfl (by rw [joinWord3_2, h]; decide)) h'.symm]
    else by simp [h, hc.resolve_right fun h' ↦
      (C₃_splice_ne hP'.2 2 hp101 rfl (by rw [joinWord3_2, Bool.eq_false_iff.mpr h]; decide))
        h'.symm]
  let eqv : ∀ t : Fin 4, T₃.V t ≃ T'.V t
    | 0 => Fintype.equivOfCardEq (T₃_presentsCode.1.1.trans hP'.1.1.symm)
    | 1 => Equiv.ofBijective _ (bij_bool_ite (Or.inl rfl) h1ne hc1_eq)
    | 2 => Equiv.ofBijective _ (bij_bool_ite (Or.inr rfl) h2ne hc2_eq)
    | 3 => Fintype.equivOfCardEq (T₃_presentsCode.1.2.trans hP'.1.2.symm)
  have _ : Subsingleton (T'.V 0) := T'.subsingleton_V_zero hP'.1
  have _ : Subsingleton (T'.V 3) := T'.subsingleton_V_last hP'.1
  have he1 (u : T₃.V 1) : eqv 1 u = if u.1 then p1.verts 1 else p0.verts 1 := rfl
  have he2 (w : T₃.V 2) : eqv 2 w = if w.1 then p101.verts 2 else p010.verts 2 := rfl
  have h0 (q : T'.Path) (u : T₃.V 0) : eqv 0 u = q.verts 0 := Subsingleton.elim _ _
  have h3 (q : T'.Path) (w : T₃.V 3) : eqv 3 w = q.verts 3 := Subsingleton.elim _ _
  have bad := @C₃_bad_edge T' hP'.2
  refine ⟨⟨eqv, fun t u w a ↦ ?_⟩⟩; rw [mem_T₃_E]; rcases t with ⟨_ | _ | _ | _, ht⟩
  · have hu : u.1 = false := u.2.elim id fun h ↦ by simp at h
    simp only [↓reduceIte, hu, true_and]; change w.1 = a ↔ (eqv 0 u, eqv 1 w, a) ∈ T'.E 0
    cases hbw : w.1 <;> cases a <;> simp only [he1, hbw, Bool.false_eq_true, ite_true, ite_false]
    · exact iff_of_true (by decide) (by simpa [h0 p0, hp0] using p0.edge_mem 0)
    · exact iff_of_false (by decide) fun h ↦ bad 0 hp0 hp0 true (by decide) (h0 p0 u ▸ h)
    · exact iff_of_false (by decide) fun h ↦ bad 0 hp0 hp1 false (by decide) (h0 p0 u ▸ h)
    · exact iff_of_true (by decide) (by simpa [h0 p1, hp1] using p1.edge_mem 0)
  · simp only [↓reduceIte]
    have e1 {q : T'.Path} {b₀ b₂ : Bool} (hq : q.word = ![b₀, a, b₂])
        (hu : u.1 = b₀) (hw : w.1 = b₂) : (eqv 1 u, eqv 2 w, a) ∈ T'.E 1 := by
      simpa [he1, he2, hu, hw, hv1 q, hv2 q, hq] using q.edge_mem 1
    change (¬ (u.1 = false ∧ w.1 = true ∧ a = true) ∧
      ¬ (u.1 = true ∧ w.1 = false ∧ a = false)) ↔ (eqv 1 u, eqv 2 w, a) ∈ T'.E 1
    rcases u with ⟨_ | _, _⟩ <;> rcases w with ⟨_ | _, _⟩ <;> cases a
    · exact iff_of_true (by simp) (e1 hp0 rfl rfl)
    · exact iff_of_true (by simp) (e1 hp010 rfl rfl)
    · exact iff_of_true (by simp) (e1 hp001 rfl rfl)
    · exact iff_of_false (by simp) fun h ↦ bad 1 hp0 hp101 true (by decide) h
    · exact iff_of_false (by simp) fun h ↦ bad 1 hp1 hp010 false (by decide) h
    · exact iff_of_true (by simp) (e1 hp110 rfl rfl)
    · exact iff_of_true (by simp) (e1 hp101 rfl rfl)
    · exact iff_of_true (by simp) (e1 hp1 rfl rfl)
  · have hw : w.1 = false := w.2.elim id fun h ↦ by simp at h
    simp only [Nat.reduceEqDiff, ↓reduceIte, hw, and_true]
    change u.1 = a ↔ (eqv 2 u, eqv 3 w, a) ∈ T'.E 2
    cases hbu : u.1 <;> cases a <;> simp only [he2, hbu, Bool.false_eq_true, ite_true, ite_false]
    · exact iff_of_true (by decide) (by simpa [h3 p010, hp010] using p010.edge_mem 2)
    · exact iff_of_false (by decide) fun h ↦ bad 2 hp010 hp0 true (by decide) (h3 p0 w ▸ h)
    · exact iff_of_false (by decide) fun h ↦ bad 2 hp101 hp0 false (by decide) (h3 p0 w ▸ h)
    · exact iff_of_true (by decide) (by simpa [h3 p101, hp101] using p101.edge_mem 2)
  · omega

/-- **Note 1c (`cor1`, `m = 1` nonempty)**: `![C₃]` has no reduced biproper multi-goal
presentation and is not rectangular, yet `T₃` is its unique minimal multi-goal trellis. -/
theorem cor1_nonempty_counterexample :
    ¬ IsRectangularJointCode (![C₃] : JointCode 3 (fun _ ↦ Bool) 1) ∧
      (¬ ∃ T : Trellis.{0, 0} 3 (fun _ ↦ Bool),
        T.PresentsJointCode ![C₃] ∧ T.IsReduced ∧ T.IsBiproper) ∧
      T₃.IsMinimalJoint ![C₃] ∧
      ∀ T' : Trellis.{0, 0} 3 (fun _ ↦ Bool),
        T'.IsMinimalJoint ![C₃] → Nonempty (TrellisIso T₃ T') := by
  have hunion : JointCode.union (![C₃] : JointCode 3 (fun _ ↦ Bool) 1) = C₃ := by
    ext w; simp
  have hJ_iff (T : Trellis.{0, 0} 3 (fun _ ↦ Bool)) :
      T.PresentsJointCode ![C₃] ↔ T.PresentsCode C₃ := by
    refine ⟨fun hP ↦ ⟨⟨hP.1, ?_⟩, hP.code_eq_union.trans hunion⟩, fun hP ↦ ⟨hP.1.1, ?_⟩⟩
    · obtain ⟨e, _⟩ := hP.2; rw [Fintype.card_congr e.symm, Fintype.card_fin]
    · have _ := T.subsingleton_V_last hP.1
      refine ⟨⟨fun _ ↦ (Fintype.card_pos_iff.mp (by rw [hP.1.2]; omega)).some, fun _ ↦ 0,
        fun i ↦ (Fin.fin_one_eq_zero i).symm, fun _ ↦ Subsingleton.elim _ _⟩, fun i ↦ ?_⟩
      rw [Fin.fin_one_eq_zero i]; ext w; rw [Trellis.mem_subtrellisGoal_code]
      exact ⟨fun ⟨p, _, hp⟩ ↦ hP.2 ▸ ⟨p, hp⟩,
        fun hw ↦ by obtain ⟨p, hp⟩ := hP.2.symm ▸ hw; exact ⟨p, Subsingleton.elim _ _, hp⟩⟩
  have hmin_iff (T : Trellis.{0, 0} 3 (fun _ ↦ Bool)) : T.IsMinimalJoint ![C₃] ↔ T.IsMinimal C₃ :=
    by simp only [Trellis.IsMinimalJoint_def, Trellis.IsMinimal_def, hJ_iff]
  have hnRectJ : ¬ IsRectangularJointCode (![C₃] : JointCode 3 (fun _ ↦ Bool) 1) := fun hR ↦ by
    let e (w : Fin 3 → Bool) := appendTail w (0 : Fin 1)
    have hj (a b c : Bool) : joinWord (1 : Fin 5) (prefixWord 1 (e ![a, b, false]))
        (suffixWord 1 (e ![false, c, false])) = e ![a, c, false] := by funext t; fin_cases t <;> rfl
    have h := hR 1 (prefixWord 1 (e ![false, false, false]))
      (prefixWord 1 (e ![true, true, false])) (suffixWord 1 (e ![false, true, false]))
      (suffixWord 1 (e ![false, false, false]))
    simp only [hj, e, appendTail_mem_extendedJointCode, Matrix.cons_val_zero] at h
    exact (mem_C₃_iff.mp (h (by simp [C₃]) (by simp [C₃]) (by simp [C₃]))).2 rfl
  obtain ⟨_, _, hnoBip, hmin, huniq⟩ := th2Ksch_nonempty_counterexample
  exact ⟨hnRectJ, fun ⟨T, hP, hR, hB⟩ ↦ hnoBip ⟨T, (hJ_iff T).mp hP, hR, hB⟩,
    (hmin_iff T₃).mpr hmin, fun T' hT' ↦ huniq T' ((hmin_iff T').mp hT')⟩

/-! ## 2. Cyclic Rank Without `IsReduced` (`min` L280–287 & `th:joint-trellis` L752–763) -/

/-- Add one unreachable dead vertex at depth `t₀` without adding any edges. -/
def addDeadVertex {n : ℕ} {A : Fin n → Type} (T : Trellis.{0, 0} n A) (t₀ : Fin (n + 1)) :
    Trellis.{0, 0} n A where
  V t := T.V t ⊕ { _u : Unit // t = t₀ }
  fintypeV _ := inferInstance; decEqV _ := inferInstance
  E t := (T.E t).map ⟨fun e ↦ (Sum.inl e.1, Sum.inl e.2.1, e.2.2), fun _ _ h ↦ by
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩

private lemma mem_addDeadVertex_E {n : ℕ} {A : Fin n → Type} {T : Trellis.{0, 0} n A}
    {t₀ : Fin (n + 1)} {t : Fin n} {u : (addDeadVertex T t₀).V t.castSucc}
    {w : (addDeadVertex T t₀).V t.succ} {a : A t} : (u, w, a) ∈ (addDeadVertex T t₀).E t ↔
      ∃ u₀ w₀, u = Sum.inl u₀ ∧ w = Sum.inl w₀ ∧ (u₀, w₀, a) ∈ T.E t := by
  dsimp only [addDeadVertex]; erw [Finset.mem_map]
  exact ⟨fun ⟨⟨u₀, w₀, _⟩, he, h⟩ ↦ by rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨u₀, w₀, rfl, rfl, he⟩,
    fun ⟨u₀, w₀, hu, hw, he⟩ ↦ ⟨(u₀, w₀, a), he, by subst hu hw; rfl⟩⟩
private lemma addDeadVertex_card_V {n : ℕ} {A : Fin n → Type} (T : Trellis.{0, 0} n A)
    (t₀ t : Fin (n + 1)) : Fintype.card ((addDeadVertex T t₀).V t) =
      Fintype.card (T.V t) + if t = t₀ then 1 else 0 := by
  have hs : Fintype.card ((addDeadVertex T t₀).V t) =
      Fintype.card (T.V t) + Fintype.card { _u : Unit // t = t₀ } :=
    @Fintype.card_sum (T.V t) { _u : Unit // t = t₀ } (T.fintypeV t) _
  rw [hs]; congr 1; split_ifs with h
  · subst h; exact Fintype.card_eq_one_iff.mpr ⟨⟨(), rfl⟩, fun ⟨(), _⟩ ↦ rfl⟩
  · exact @Fintype.card_eq_zero _ _ ⟨fun ⟨(), ht⟩ ↦ h ht⟩
private lemma addDeadVertex_edgeVertexDiff {n : ℕ} {A : Fin n → Type} (T : Trellis.{0, 0} n A)
    (t₀ : Fin (n + 1)) : (addDeadVertex T t₀).edgeVertexDiff = T.edgeVertexDiff - 1 := by
  have hV : (addDeadVertex T t₀).numVertices = T.numVertices + 1 := by
    rw [Trellis.numVertices_def, Trellis.numVertices_def]
    simp_rw [addDeadVertex_card_V, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  have hE : (addDeadVertex T t₀).numEdges = T.numEdges :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
  rw [Trellis.edgeVertexDiff_def, Trellis.edgeVertexDiff_def, hE, hV]; omega
private lemma addDeadVertex_path_proj {n : ℕ} {A : Fin n → Type} (hn : 1 ≤ n)
    {T : Trellis.{0, 0} n A} {t₀ : Fin (n + 1)} (q : (addDeadVertex T t₀).Path) :
    (∀ t, ∃ v : T.V t, q.verts t = Sum.inl v) ∧
      ∃ p : T.Path, p.word = q.word ∧ Sum.inl (p.verts (Fin.last n)) = q.verts (Fin.last n) := by
  have hv (t : Fin (n + 1)) : ∃ v : T.V t, q.verts t = Sum.inl v := by
    by_cases ht : t.1 < n
    · obtain ⟨_, _, h, _⟩ := mem_addDeadVertex_E.mp (q.edge_mem ⟨t.1, ht⟩)
      rw [← (Fin.ext rfl : (⟨t.1, ht⟩ : Fin n).castSucc = t)]; exact ⟨_, h⟩
    · obtain ⟨_, _, _, h, _⟩ := mem_addDeadVertex_E.mp (q.edge_mem ⟨n - 1, by omega⟩)
      rw [← (Fin.ext (by have := t.2; simp; omega) : (⟨n - 1, by omega⟩ : Fin n).succ = t)]
      exact ⟨_, h⟩
  refine ⟨hv, ⟨fun t ↦ (hv t).choose, q.word, fun t ↦ ?_⟩, rfl, (hv _).choose_spec.symm⟩
  obtain ⟨_, _, hu, hw, he⟩ := mem_addDeadVertex_E.mp (q.edge_mem t)
  rwa [Sum.inl.inj ((hv t.castSucc).choose_spec.symm.trans hu),
    Sum.inl.inj ((hv t.succ).choose_spec.symm.trans hw)]
private lemma addDeadVertex_not_isReduced_card_ne {n : ℕ} {A : Fin n → Type} (hn : 1 ≤ n)
    (T : Trellis.{0, 0} n A) (t₀ : Fin (n + 1)) : ¬ (addDeadVertex T t₀).IsReduced ∧
      ∀ {t : Fin (n + 1)}, t ≠ t₀ →
        Fintype.card ((addDeadVertex T t₀).V t) = Fintype.card (T.V t) :=
  ⟨fun hR ↦ let ⟨p, hp⟩ := hR t₀ (Sum.inr ⟨(), rfl⟩)
    let ⟨_, hv⟩ := (addDeadVertex_path_proj hn p).1 t₀; absurd (hp ▸ hv) (by simp),
   fun ht ↦ by rw [addDeadVertex_card_V, ite_eq_right_iff.mpr fun h ↦ absurd h ht, add_zero]⟩

/-- **Note 2a (`min`, `L280-287`)**: without `IsReduced`, a non-reduced trellis presenting
`fourQubitCode.N_group` has strictly smaller cyclic rank `|E| - |V|`. -/
theorem min_cyclicRank_requires_isReduced :
    let T_min := generatorTrellis fourQubitTOFMatrix
    let T_nr := addDeadVertex T_min 1
    T_min.IsMinimal (fourQubitCode.N_group : Set (Fin 4 → Pauli1)) ∧
      T_nr.PresentsCode (fourQubitCode.N_group : Set (Fin 4 → Pauli1)) ∧
      ¬ T_nr.IsReduced ∧ T_nr.edgeVertexDiff < T_min.edgeVertexDiff := by
  have hmin := (generatorTrellis_isMinimal_of_isTOF.{0} fourQubitTOFMatrix_isTOF).1
  rw [fourQubitTOFMatrix_closure] at hmin
  obtain ⟨hnR, hcard⟩ := addDeadVertex_not_isReduced_card_ne (by omega) _ (1 : Fin 5)
  refine ⟨hmin, ⟨⟨(hcard (by decide)).trans hmin.1.1.1,
      (hcard (by decide)).trans hmin.1.1.2⟩, ?_⟩, hnR, by rw [addDeadVertex_edgeVertexDiff]; omega⟩
  ext c; rw [Trellis.mem_code_iff, ← hmin.1.2, Trellis.mem_code_iff]
  exact ⟨fun ⟨q, hq⟩ ↦ let ⟨p, hp, _⟩ := (addDeadVertex_path_proj (by omega) q).2; ⟨p, hp.trans hq⟩,
    fun ⟨p, hp⟩ ↦ ⟨⟨fun t ↦ Sum.inl (p.verts t), p.word,
      fun t ↦ mem_addDeadVertex_E.mpr ⟨_, _, rfl, rfl, p.edge_mem t⟩⟩, hp⟩⟩

/-- **Note 2b (`th:joint-trellis`, `L752-763`)**: without `IsReduced`, a non-reduced
multi-goal trellis presenting `stabilizerJointCode fourQubitCode` has smaller cyclic rank. -/
theorem thJointTrellis_cyclicRank_requires_isReduced :
    let J_min := prefixTrellis (n := 4) (r := 4) (generatorTrellis fourQubitJointTOF)
    let J_nr := addDeadVertex J_min 1
    J_min.IsMinimalJoint (stabilizerJointCode fourQubitCode) ∧
      J_nr.PresentsJointCode (stabilizerJointCode fourQubitCode) ∧
      ¬ J_nr.IsReduced ∧ J_nr.edgeVertexDiff < J_min.edgeVertexDiff := by
  intro J_min J_nr
  have hJ := fourQubitJointTOF_isMinimalJoint; obtain ⟨e, he⟩ := hJ.2.2.1.2
  obtain ⟨hnR, hcard⟩ := addDeadVertex_not_isReduced_card_ne (by omega) J_min 1
  let _ : IsEmpty { _u : Unit // Fin.last 4 = (1 : Fin 5) } := ⟨fun ⟨_, h⟩ ↦ by revert h; decide⟩
  refine ⟨hJ.2.2.2.1, ⟨(hcard (by decide)).trans hJ.2.2.1.1, e.trans (Equiv.sumEmpty _ _).symm,
    fun i ↦ ?_⟩, hnR, by rw [addDeadVertex_edgeVertexDiff]; omega⟩
  rw [← he i]; ext c; simp only [Trellis.mem_subtrellisGoal_code]
  exact ⟨fun ⟨q, hq, hc⟩ ↦ let ⟨p, hp, hv⟩ := (addDeadVertex_path_proj (by omega) q).2
      ⟨p, Sum.inl.inj (hv.trans hq), hp.trans hc⟩,
    fun ⟨p, hp, hc⟩ ↦ ⟨⟨fun t ↦ Sum.inl (p.verts t), p.word,
      fun t ↦ mem_addDeadVertex_E.mpr ⟨_, _, rfl, rfl, p.edge_mem t⟩⟩, congrArg Sum.inl hp, hc⟩⟩

/-! ## 3. `th:joint-trellis` (`L752`) & `cor1` (`L777`) Without Disjointness or Nonemptiness -/

/-- **Note 3a (`th:joint-trellis` / `cor1` without disjointness)**: for `m = 2, n = 2` with
`C 0 = C 1 = {00}`, `C` has nonempty subcodes and is rectangular, yet has no biproper trellis. -/
theorem thJointTrellis_without_disjointness :
    let C : JointCode 2 (fun _ ↦ Bool) 2 := fun _ ↦ {fun _ ↦ false}
    (∀ i, (C i).Nonempty) ∧ IsRectangularJointCode C ∧
      ¬ ∃ T : Trellis.{0, 0} 2 (fun _ ↦ Bool), T.PresentsJointCode C ∧ T.IsBiproper := by
  refine ⟨fun _ ↦ ⟨_, rfl⟩, fun t a b c d hac had hbc ↦ ?_, fun ⟨T, hP, hB⟩ ↦ ?_⟩
  · rw [mem_extendedJointCode] at hac had hbc ⊢
    obtain ⟨_, h1, _⟩ := had; obtain ⟨_, h3, _⟩ := hbc
    refine ⟨tailWord (joinWord t b d), funext fun i ↦ ?_, rfl⟩
    have hci := congrFun h3 i; have hdi := congrFun h1 i
    simp only [initWord_apply_eq] at hci hdi ⊢
    by_cases hi : i.1 < t.1
    · have hlt : i.castSucc.1 < t.1 := hi
      rw [joinWord_of_lt t b d hlt]; rwa [joinWord_of_lt t b c hlt] at hci
    · have hge : ¬ i.castSucc.1 < t.1 := hi
      rw [joinWord_of_ge t b d hge]; rwa [joinWord_of_ge t a d hge] at hdi
  · exact (Set.disjoint_left.mp (hP.pairwise_disjoint_of_isRightProper hB.1
      (by decide : (0 : Fin 2) ≠ 1))) rfl rfl

/-- **Note 3b (`th:joint-trellis` / `cor1` without nonemptiness)**: for `m = 2, n = 2` with
`C = ![{00}, ∅]`, `C` is rectangular, yet no reduced multi-goal trellis presents `C`. -/
theorem thJointTrellis_without_nonemptiness :
    let C : JointCode 2 (fun _ ↦ Bool) 2 := ![{fun _ ↦ false}, ∅]
    IsRectangularJointCode C ∧
      ¬ ∃ T : Trellis.{0, 0} 2 (fun _ ↦ Bool), T.PresentsJointCode C ∧ T.IsReduced := by
  refine ⟨fun t a b c d hac had hbc ↦ ?_,
    fun ⟨_, hP, hR⟩ ↦ absurd (hP.nonempty_of_isReduced hR 1) (by simp)⟩
  have heq : ∀ x ∈ extendedJointCode (![{fun _ ↦ false}, ∅] : JointCode 2 _ 2),
      x = appendTail (fun _ ↦ false) 0 := fun x ⟨i, hi, ht⟩ ↦ by
    fin_cases i
    · have hw : initWord x = fun _ ↦ false := by simpa using hi
      have ht0 : tailWord x = 0 := by simpa using ht
      rw [← ht0, ← hw, appendTail_initWord_tailWord]
    · exact absurd hi (by simp)
  have hba : b = a := funext fun i ↦ by
    have h := congrFun ((heq _ hbc).trans (heq _ hac).symm) i.1
    rwa [joinWord_of_lt _ _ _ i.2, joinWord_of_lt _ _ _ i.2] at h
  rw [hba]; exact had

/-! ## 4. Channel Degeneracy Left vs. Right Multiplication (`L357`) -/

/-- **Note 4 (`L357`)**: on `fourQubitCode`, left multiplication `E₁ = A * E₂` by
`A = XXXX ∈ S_unitary` and `E₂ = ZIII` need not preserve action on `codespace`. -/
theorem channel_degeneracy_left_mul_counterexample :
    let A := fourQubitGenX
    let E₂ := equivPauliQubitGroup 4 (0, fun _ ↦ false, fun i ↦ decide (i = 0))
    let E₁ := A * E₂
    A ∈ fourQubitCode.S_unitary ∧
      ∃ ψ ∈ fourQubitCode.codespace,
        Matrix.toEuclideanLin E₁.1.1 ψ ≠ Matrix.toEuclideanLin E₂.1.1 ψ := by
  intro A E₂ E₁; refine ⟨Subgroup.subset_closure (by simp [A]), ?_⟩
  have _ := fourQubitCode.nontrivial_codespace
  obtain ⟨⟨ψ, hψC⟩, hψ0⟩ := exists_ne (0 : fourQubitCode.codespace)
  have hs (x z) : effOfPauli (equivPauliQubitGroup 4 (0, x, z)) = fun i ↦ .ofBool (x i) (z i) :=
    (congrArg effOfPauli (Subtype.ext (QuantumInformation.equivPauliQubitGroup_apply _))).trans
      (effOfPauli_pauliNUnitary 0 x z)
  have hinner : pauliInner (effOfPauli A) (effOfPauli E₂) ≠ 0 := by
    change pauliInner (effOfPauli (equivPauliQubitGroup 4 (0, _, _)))
      (effOfPauli (equivPauliQubitGroup 4 (0, _, _))) ≠ 0; rw [hs, hs]; decide
  have hanti : (A.1 : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) * E₂.1.1 = -(E₂.1.1 * A.1.1) :=
    (commute_or_anticommute A E₂).resolve_left
      ((commute_iff_pauliInner_eq_zero 4 A E₂).not.mpr hinner)
  have hmul (M₁ M₂ : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) :
      Matrix.toEuclideanLin (M₁ * M₂) = Matrix.toEuclideanLin M₁ ∘ₗ Matrix.toEuclideanLin M₂ := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul]
  have hneg : Matrix.toEuclideanLin E₁.1.1 ψ = -Matrix.toEuclideanLin E₂.1.1 ψ := by
    change Matrix.toEuclideanLin (A.1.1 * E₂.1.1) ψ = _
    rw [hanti, map_neg, LinearMap.neg_apply, hmul, LinearMap.comp_apply,
      hψC A (Subgroup.subset_closure (by simp [A]))]
  refine ⟨ψ, hψC, fun heq ↦ hψ0 (Subtype.ext ?_)⟩
  have h0 : Matrix.toEuclideanLin E₂.1.1 ψ = 0 := (smul_eq_zero_iff_right (two_ne_zero' ℂ)).mp
    (by rw [two_smul]; nth_rw 1 [← heq]; rw [hneg, neg_add_cancel])
  have h1 := congrArg (Matrix.toEuclideanLin (E₂⁻¹).1.1) h0
  rwa [map_zero, ← LinearMap.comp_apply, ← hmul, Subgroup.coe_inv, ← Matrix.UnitaryGroup.mul_val,
    inv_mul_cancel, Matrix.UnitaryGroup.one_val, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_one, LinearMap.id_apply] at h1

/-! ## 5. Section 6.3, Table 1, and Examples 4–5 (`L1055-1238`) -/

private lemma finrank_checkedBy_decide {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hli : ∀ g : Fin r → ZMod 2, ∑ i, g i • H.row i = 0 → ∀ i, g i = 0) :
    Module.finrank (ZMod 2) H.checkedBy = n - r := by
  have hd := Submodule.finrank_add_finrank_euclideanDual H.checkedBy
  have heq : Module.finrank (ZMod 2) H.checkedBy.euclideanDual = r := by
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual,
      Matrix.generatedBy_eq_span_rows]
    exact (finrank_span_eq_card (Fintype.linearIndependent_iff.mpr hli)).trans (Fintype.card_fin r)
  rw [Fintype.card_fin, heq] at hd; omega
private lemma checkedBy_dual_le {r₁ r₂ n : ℕ} (H₁ : Matrix (Fin r₁) (Fin n) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n) (ZMod 2)) (h : H₂.generatedBy ≤ H₁.checkedBy) :
    (Matrix.checkedBy H₂).euclideanDual ≤ Matrix.checkedBy H₁ := by
  nth_rw 1 [Matrix.checkedBy_eq_euclideanDual_generatedBy]
  rwa [Submodule.euclideanDual_euclideanDual]
private lemma cssDim_eq_of_finrank {n : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    (hdual : C₂.euclideanDual ≤ C₁) :
    cssDim C₁ C₂ + n = Module.finrank (ZMod 2) C₂ + Module.finrank (ZMod 2) C₁ := by
  have h := (cssStabilizerCode C₁ C₂ hdual).finrank_N_eff
  rw [cssStabilizerCode_N_eff, (Submodule.prodEquiv C₂ C₁).finrank_eq, Module.finrank_prod] at h
  omega
private lemma cosetWordProd_indep_of_single {n r : ℕ} [NeZero n]
    {S : Subgroup (Fin n → Pauli1)} {G_S : Fin 1 → Fin n → Pauli1}
    (hG : ∀ i j, G_S 0 i = G_S 0 j) (hS : S = Subgroup.closure (Set.range G_S))
    (G_L : Fin r → Fin n → Pauli1) (hc : ∀ b : Fin r → Bool,
      (∀ i, cosetWordProd G_L b i = cosetWordProd G_L b 0) → ∀ j, b j = false)
    (b₁ b₂ : Fin r → Bool) (hm : cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ S) :
    b₁ = b₂ := by
  have hconst {s : Fin n → Pauli1} (hs : s ∈ S) (i j : Fin n) : s i = s j := by
    rw [hS] at hs; induction hs using Subgroup.closure_induction with
    | mem _ hx => obtain ⟨k, rfl⟩ := hx; fin_cases k; exact hG i j
    | one => rfl | mul _ _ _ _ ha hb => simp [ha, hb] | inv _ _ ha => simp [ha]
  rw [cosetWordProd_mul] at hm; ext j
  have hj := hc _ (fun i ↦ hconst hm i 0) j; cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp_all
private lemma prefixGen_counts {rS rL n : ℕ}
    {G_S : Fin rS → Fin n → Pauli1} {G_L : Fin rL → Fin n → Pauli1}
    (hTOF : IsTOF (extendPauliGenerator G_S G_L)) :
    let T := prefixTrellis (n := n) (r := rL) (generatorTrellis (extendPauliGenerator G_S G_L))
    T.numVertices = (∑ t : Fin (n + 1), ∏ k : Fin (rS + rL),
      if activeAt (extendPauliGenerator G_S G_L k) ⟨t.1, by omega⟩ then 2 else 1) ∧
    T.numEdges = ∑ t : Fin n, ∏ k : Fin (rS + rL),
      ((atomicTrellis (extendPauliGenerator G_S G_L k)).E (Fin.castAdd rL t)).card := by
  refine ⟨?_, ?_⟩
  · change (∑ t : Fin (n + 1), Fintype.card (∀ k : Fin (rS + rL),
      (atomicTrellis (extendPauliGenerator G_S G_L k)).V ⟨t.1, by omega⟩)) = _
    simp_rw [Fintype.card_pi, card_atomicTrellis_V]
  · change (∑ t : Fin n, ((generatorTrellis (extendPauliGenerator G_S G_L)).E
      (Fin.castAdd rL t)).card) = _; simp_rw [card_generatorTrellis_E_of_isTOF hTOF]

private lemma isMinimalJoint_subgroup_cast {n m₁ m₂ : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    {hsub : H' ≤ H} {T : Trellis.{0, 0} n (fun _ ↦ Pauli1)} (hm : m₁ = m₂)
    (e : Fin m₁ ≃ (↥H ⧸ H'.subgroupOf H))
    (hMin : T.IsMinimalJoint (subgroupJointCode hsub e)) :
    T.IsMinimalJoint (subgroupJointCode hsub ((finCongr hm.symm).trans e)) := by
  subst hm; simpa using hMin

/-- **Note 5a (`L1193`)**: any multi-goal trellis presenting `stabilizerJointCode fourQubitCode`
has `2 ^ (2 * 2) = 16` goal vertices at depth `n = 4`, not `2 ^ (4 + 2) = 64`. -/
theorem fourQubitJoint_last_card_ne (T : Trellis.{0, 0} 4 (fun _ ↦ Pauli1))
    (hP : T.PresentsJointCode (stabilizerJointCode fourQubitCode)) :
    Fintype.card (T.V (Fin.last 4)) = 16 ∧ Fintype.card (T.V (Fin.last 4)) ≠ 2 ^ (4 + 2) := by
  obtain ⟨e, _⟩ := hP.2; rw [Fintype.card_congr e.symm, Fintype.card_fin]; decide

/-- **Note 5b (`eq:upEcss`, `L1236`)**: for the balanced `[[4, 2, 2]]` CSS code (`n + k = 6`),
the minimal multi-goal trellis `T_X` has `19` vertices and `22` edges, refuting `< 16`. -/
theorem fourQubitCSS_eq_upEcss_counterexample :
    ∃ (eL : Fin (2 ^ 2) ≃ (↥(cssNormalizerX fourEvenCode) ⧸
        (cssStabilizerX fourEvenCode).subgroupOf (cssNormalizerX fourEvenCode)))
      (T_X : Trellis.{0, 0} 4 (fun _ ↦ Pauli1)),
      T_X.IsMinimalJoint
        (subgroupJointCode (cssStabilizerX_le_cssNormalizerX fourEven_dual_le) eL) ∧
      T_X.numVertices = 19 ∧ T_X.numEdges = 22 ∧
      ¬ (T_X.numEdges < 2 * 2 ^ ((4 + cssDim fourEvenCode fourEvenCode) / 2)) := by
  have hm := fourEvenTrellisX_isMinimal
  have hMin : fourEvenTrellisX.IsMinimalJoint
      (subgroupJointCode (cssStabilizerX_le_cssNormalizerX fourEven_dual_le)
        (cssXQuotientEquiv fourEvenCode fourEvenCode fourEven_dual_le)) :=
    cssJointCodeX_def fourEvenCode fourEvenCode fourEven_dual_le ▸ hm.2.2.2.1
  refine ⟨(finCongr (congrArg (2 ^ ·) fourEven_cssDim.symm)).trans
      (cssXQuotientEquiv fourEvenCode fourEvenCode fourEven_dual_le),
    fourEvenTrellisX,
    isMinimalJoint_subgroup_cast (congrArg (2 ^ ·) fourEven_cssDim) _ hMin,
    hm.2.2.2.2.1, hm.2.2.2.2.2.1, ?_⟩
  rw [hm.2.2.2.2.2.1, fourEven_cssDim]; decide

/-- Parity-check matrix `[1 1]` of the `[2, 1, 2]` repetition code. -/
def twoEvenH : Matrix (Fin 1) (Fin 2) (ZMod 2) := ![![1, 1]]
/-- First classical code `C₁ = ⊤` for the `[[2, 1]]` CSS code (`n + k = 3`). -/
def twoQubitC1 : LinearCode (ZMod 2) (Fin 2) := ⊤
/-- Second classical code `C₂ = span {(1, 1)}` for the `[[2, 1]]` CSS code. -/
def twoQubitC2 : LinearCode (ZMod 2) (Fin 2) := Matrix.checkedBy twoEvenH
/-- Dual-containment `twoQubitC2.euclideanDual ≤ twoQubitC1`. -/
theorem twoQubit_dual_le : twoQubitC2.euclideanDual ≤ twoQubitC1 := le_top
private lemma twoQubit_cssDim : cssDim twoQubitC1 twoQubitC2 = 1 := by
  have hf1 : Module.finrank (ZMod 2) twoQubitC1 = 2 := by
    rw [twoQubitC1, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hf2 : Module.finrank (ZMod 2) twoQubitC2 = 1 := finrank_checkedBy_decide (by decide)
  have hd := cssDim_eq_of_finrank twoQubit_dual_le; omega
private def twoQubitGS_Z : Fin 1 → Fin 2 → Pauli1 := ![![.Z, .Z]]
private def twoQubitGL_Z : Fin 1 → Fin 2 → Pauli1 := ![![.I, .Z]]

/-- **Note 5c (odd `n + k` middle bounds of `eq:upEcss` and `eq:upcompcss`, `L1236-1237`)**:
for the `[[2, 1]]` CSS code (`n + k = 3`), `T_Z` has `|V| = 5` and `|E| = 6`, exceeding both. -/
theorem twoQubitCSS_odd_nk_counterexample :
    ∃ (eL : Fin (2 ^ 1) ≃ (↥(cssNormalizerZ twoQubitC1) ⧸
        (cssStabilizerZ twoQubitC2).subgroupOf (cssNormalizerZ twoQubitC1)))
      (T_Z : Trellis.{0, 0} 2 (fun _ ↦ Pauli1)),
      T_Z.IsMinimalJoint
        (subgroupJointCode (cssStabilizerZ_le_cssNormalizerZ twoQubit_dual_le) eL) ∧
      T_Z.numVertices = 5 ∧ T_Z.numEdges = 6 ∧ 2 * T_Z.numEdges - T_Z.numVertices = 7 ∧
      2 * ((2 : ℝ) ^ (((2 + cssDim twoQubitC1 twoQubitC2 : ℕ) : ℝ) / 2 + 1) -
        (2 : ℝ) ^ (cssDim twoQubitC1 twoQubitC2) - 1) < (T_Z.numEdges : ℝ) ∧
      5 * (2 : ℝ) ^ (((2 + cssDim twoQubitC1 twoQubitC2 : ℕ) : ℝ) / 2) -
        3 * (2 : ℝ) ^ (cssDim twoQubitC1 twoQubitC2) - 3 <
        ((2 * T_Z.numEdges - T_Z.numVertices : ℕ) : ℝ) := by
  have hRTOF : IsRestrictedTOF twoQubitGS_Z twoQubitGL_Z := by decide
  have hSZ : Subgroup.closure (Set.range twoQubitGS_Z) = cssStabilizerZ twoQubitC2 := by
    rw [twoQubitC2, cssStabilizerZ_eq_closure_rows (Matrix.isParityCheckMatrix_checkedBy _),
      show (fun j ↦ cssZVec (twoEvenH.row j)) = twoQubitGS_Z from by
        ext i j; fin_cases i; fin_cases j <;> decide]
  have hL_indep := cosetWordProd_indep_of_single (by decide) hSZ.symm twoQubitGL_Z (by decide)
  have hL_mem (j : Fin 1) : twoQubitGL_Z j ∈ cssNormalizerZ twoQubitC1 := by
    fin_cases j; rw [mem_cssNormalizerZ_iff]
    exact ⟨![0, 1], by rw [twoQubitC1]; exact Submodule.mem_top, by ext i; fin_cases i <;> rfl⟩
  have hcard : Nat.card (↥(cssNormalizerZ twoQubitC1) ⧸
      (cssStabilizerZ twoQubitC2).subgroupOf (cssNormalizerZ twoQubitC1)) = 2 ^ 1 := by
    rw [natCard_quotient_cssNormalizerZ_stabilizerZ twoQubit_dual_le, twoQubit_cssDim]
  let T_Z := prefixTrellis (n := 2) (r := 1)
    (generatorTrellis (extendPauliGenerator twoQubitGS_Z twoQubitGL_Z))
  have ⟨hV', hE'⟩ := prefixGen_counts (extendPauliGenerator_isTOF_of_isRestrictedTOF hRTOF)
  have ⟨hV, hE⟩ : T_Z.numVertices = 5 ∧ T_Z.numEdges = 6 :=
    ⟨by rw [hV']; decide, by rw [hE']; decide⟩
  have hpow : (2 : ℝ) ^ ((3 : ℝ) / 2) < 3 := by
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) from by positivity,
      show ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
  refine ⟨logicalGeneratorsEquiv twoQubitGL_Z hL_mem hL_indep hcard, T_Z,
    (prefixExtendGenerator_isMinimal_of_isRestrictedTOF.{0}
      (cssStabilizerZ_le_cssNormalizerZ twoQubit_dual_le) twoQubitGS_Z twoQubitGL_Z
      hRTOF hSZ hL_mem hL_indep hcard).2.2.2.1, hV, hE, by rw [hV, hE], ?_, ?_⟩
  · rw [twoQubit_cssDim, hE]; norm_num
    rw [show (5 : ℝ) / 2 = 1 + (3 : ℝ) / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    linarith
  · rw [twoQubit_cssDim, hV, hE]; norm_num; linarith

/-- **Notes 5d & 5e (Examples 4–5, `L1055`, `L1108/L1115`)**: `steaneCode` has `C⊥ ⊊ C`
(dimensions `3` vs `4`) rather than `C⊥ = C`, and `ρ_Z = ZIIZIII` has syndrome `![0, 0, 1]`. -/
theorem steane_ex4_ex5_counterexamples :
    steaneCode.euclideanDual < steaneCode ∧
      Module.finrank (ZMod 2) steaneCode.euclideanDual = 3 ∧
      Module.finrank (ZMod 2) steaneCode = 4 ∧ steaneCode.euclideanDual ≠ steaneCode ∧
      cssSyndromeX steaneH ![.Z, .I, .I, .Z, .I, .I, .I] = ![0, 0, 1] ∧
      cssSyndromeX steaneH ![.Z, .I, .I, .Z, .I, .I, .I] ≠ ![1, 0, 1] := by
  have hle := steaneCode_dual_le
  have hf : Module.finrank (ZMod 2) steaneCode = 4 := finrank_steaneCode
  have hd : Module.finrank (ZMod 2) steaneCode.euclideanDual = 3 := by
    have := Submodule.finrank_add_finrank_euclideanDual steaneCode
    rw [Fintype.card_fin, hf] at this; omega
  have hne : steaneCode.euclideanDual ≠ steaneCode := fun h ↦ by
    have := congrArg (fun M : Submodule (ZMod 2) (Fin 7 → ZMod 2) ↦ Module.finrank (ZMod 2) M) h
    omega
  have hsyn : cssSyndromeX steaneH ![.Z, .I, .I, .Z, .I, .I, .I] = ![0, 0, 1] := by
    rw [cssSyndromeX_eq_mulVec, steaneH_def]; ext i; fin_cases i <;> decide
  exact ⟨lt_of_le_of_ne hle hne, hd, hf, hne, hsyn, by rw [hsyn]; decide⟩

/-- Two-row `X`-check matrix of Shor's `[[9, 1, 3]]` CSS code. -/
@[expose] def shorH1 : Matrix (Fin 2) (Fin 9) (ZMod 2) :=
  ![![1, 1, 1, 1, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 1, 1, 1]]
/-- Six-row `Z`-check matrix of Shor's `[[9, 1, 3]]` CSS code. -/
@[expose] def shorH2 : Matrix (Fin 6) (Fin 9) (ZMod 2) :=
  ![![1, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1]]
/-- Classical `[9, 7]` code `shorC1` for Shor's `[[9, 1, 3]]` CSS code. -/
@[expose] def shorC1 : LinearCode (ZMod 2) (Fin 9) := Matrix.checkedBy shorH1
theorem shorC1_def : shorC1 = Matrix.checkedBy shorH1 := rfl
/-- Classical `[9, 3]` code `shorC2` for Shor's `[[9, 1, 3]]` CSS code. -/
@[expose] def shorC2 : LinearCode (ZMod 2) (Fin 9) := Matrix.checkedBy shorH2
theorem shorC2_def : shorC2 = Matrix.checkedBy shorH2 := rfl

/-- **Notes 5f & 5g (Table 1 arithmetic `L1141-1142` and Shor `[[9, 1, 3]]` asymmetry
`L1225`)**: Table 1 reports three wrong `2|E| - |V|` entries, and Shor's `[[9, 1, 3]]` CSS code
has `|S_X| = 4 ≠ 64 = |S_Z|`, refuting the "WLOG `|S_X| = |S_Z|`" assumption at `L1225`. -/
theorem table1_arithmetic_and_shor_asymmetry :
    (2 * 131 - 81 ≠ 183 ∧ 2 * 30 - 27 ≠ 32 ∧ 2 * 273 - 219 ≠ 246) ∧
      shorC2.euclideanDual ≤ shorC1 ∧ cssDim shorC1 shorC2 = 1 ∧
      Nat.card ↥(cssStabilizerX shorC1) = 4 ∧ Nat.card ↥(cssStabilizerZ shorC2) = 64 ∧
      Nat.card ↥(cssStabilizerX shorC1) ≠ Nat.card ↥(cssStabilizerZ shorC2) := by
  have hdual :=
    checkedBy_dual_le shorH1 shorH2 (Matrix.generatedBy_le_checkedBy_iff.mpr (by decide))
  have hf1 : Module.finrank (ZMod 2) shorC1 = 7 := finrank_checkedBy_decide (by decide)
  have hf2 : Module.finrank (ZMod 2) shorC2 = 3 := finrank_checkedBy_decide (by decide)
  have hdim : cssDim shorC1 shorC2 = 1 := by
    have := cssDim_eq_of_finrank (C₁ := shorC1) (C₂ := shorC2) hdual; omega
  have hSX : Nat.card ↥(cssStabilizerX shorC1) = 4 := by rw [natCard_cssStabilizerX, hf1]; decide
  have hSZ : Nat.card ↥(cssStabilizerZ shorC2) = 64 := by rw [natCard_cssStabilizerZ, hf2]; decide
  exact ⟨by decide, hdual, hdim, hSX, hSZ, by rw [hSX, hSZ]; decide⟩

/-- `T₃` is one-to-one, confirming that `(3) → (1)/(2)` in `Th2Ksch` and `cor1` fails even among
one-to-one trellises. -/
theorem T₃_isOneToOne : T₃.IsOneToOne := by
  intro p q hword
  ext t
  · fin_cases t
    · exact Subtype.ext (by rcases (p.verts 0).2 with h | h | h <;>
        rcases (q.verts 0).2 with h' | h' | h' <;> simp_all)
    · have hp := (mem_T₃_E.mp (p.edge_mem 0)); have hq := (mem_T₃_E.mp (q.edge_mem 0))
      simp only [Fin.val_zero, ↓reduceIte] at hp hq
      exact Subtype.ext (hp.2.trans ((congrFun hword 0).trans hq.2.symm))
    · have hp := (mem_T₃_E.mp (p.edge_mem 2)); have hq := (mem_T₃_E.mp (q.edge_mem 2))
      simp only [show (2 : Fin 3).1 ≠ 0 by decide, show (2 : Fin 3).1 ≠ 1 by decide,
        ↓reduceIte] at hp hq
      exact Subtype.ext (hp.1.trans ((congrFun hword 2).trans hq.1.symm))
    · exact Subtype.ext (by rcases (p.verts 3).2 with h | h | h <;>
        rcases (q.verts 3).2 with h' | h' | h' <;> simp_all)
  · exact congrFun hword t

/-- **Note 4 (`L430`, Viterbi additions)**: on the simple minimal reduced biproper normalizer
trellis `T := generatorTrellis fourQubitTOFMatrix` of `fourQubitCode.N_group`,
`viterbiAddCount T = 40 ≠ 14 = T.numVertices`. -/
theorem viterbi_addCount_ne_numVertices :
    let T := generatorTrellis fourQubitTOFMatrix
    T.IsSimple ∧ T.IsReduced ∧ T.IsBiproper ∧
      T.PresentsCode (fourQubitCode.N_group : Set (Fin 4 → Pauli1)) ∧
      T.IsMinimal (fourQubitCode.N_group : Set (Fin 4 → Pauli1)) ∧
      viterbiAddCount T = 40 ∧ T.numVertices = 14 ∧
      viterbiAddCount T ≠ T.numVertices := by
  intro T
  have hmin := (generatorTrellis_isMinimal_of_isTOF.{0} fourQubitTOFMatrix_isTOF).1
  rw [fourQubitTOFMatrix_closure] at hmin
  have hadd : viterbiAddCount T = 40 := by
    rw [viterbiAddCount_eq]; exact fourQubitTOFMatrix_numEdges
  have hV : T.numVertices = 14 := fourQubitTOFMatrix_numVertices
  exact ⟨hmin.1.1, generatorTrellis_isReduced _,
    generatorTrellis_isBiproper_of_isTOF fourQubitTOFMatrix_isTOF,
    hmin.1, hmin, hadd, hV, by rw [hadd, hV]; decide⟩

end Papers.arxiv_2410_07897
end
