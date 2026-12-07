module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarek Kędra, Assaf Libman, "Are free groups
   of different ranks bi-invariantly quasi-isometric?", arXiv:2407.18027,
   https://arxiv.org/abs/2407.18027, DOI: https://doi.org/10.1017/s0017089524000429. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18027.KillerWords
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

import Mathlib.Tactic.FinCases

/-!
# Appendix A, Example A.3: Explicit Killer Word in Rank 2

Formalization of Example A.3 from Kędra and Libman,
*Are free groups of different ranks bi-invariantly quasi-isometric?* (`arXiv:2407.18027v2`),
constructing the 7-vertex folded Stallings core graph `exStallingsGraph` for
$G = \langle a b a^{-1} b^{-1}, b^4, a^3 \rangle \le \mathbf{F}_2$ and proving that $a^{-1} b a^2$
is a killer word for $G$ (with cyclically reduced extension $a^{-1} b a^2 b$).

## Main declarations

- `Papers.arxiv_2407_18027.exStallingsGraph`
- `Papers.arxiv_2407_18027.exSubgroup`
- `Papers.arxiv_2407_18027.exStallingsGraph_subgroup`
- `Papers.arxiv_2407_18027.isKillerWord_ex`
- `Papers.arxiv_2407_18027.isKillerWord_ex_cyclicallyReduced`
-/

public section

namespace Papers.arxiv_2407_18027

open TauCeti

/-! ### Appendix A, Example A.3: Explicit Killer Word in Rank 2 -/

section ExampleA3

private lemma ex_word_length_eq {α : Type*} (S : StallingsGraph α) {a b : S.graph.V}
    (p : S.graph.Path a b) : (S.word p).length = p.length := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

private lemma ex_path_split_at {V : Type*} [Quiver V] :
    ∀ {a b : V} (p : Quiver.Path a b) (k : ℕ), k ≤ p.length →
      ∃ (x : V) (p₁ : Quiver.Path a x) (p₂ : Quiver.Path x b), p = p₁.comp p₂ ∧ p₁.length = k
  | a, _, .nil, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0; exact ⟨a, .nil, .nil, rfl, rfl⟩
  | a, b, .cons p e, k, hk => by
    rw [Quiver.Path.length_cons] at hk
    by_cases hkeq : k = p.length + 1
    · subst hkeq; exact ⟨b, p.cons e, .nil, by simp, by simp⟩
    · obtain ⟨x, p₁, p₂, rfl, hp₁⟩ := ex_path_split_at p k (by omega)
      exact ⟨x, p₁, p₂.cons e, by simp [Quiver.Path.comp_cons], hp₁⟩

/-- Initial vertex of each dart `0, ..., 17` in Example A.3. -/
@[expose] def exDartSrc (e : Fin 18) : Fin 7 :=
  match e.1 with
  | 0 | 5 | 6 | 13 => 0
  | 3 | 4 => 1
  | 1 | 2 | 14 => 2
  | 15 | 17 => 3
  | 7 | 8 | 16 => 4
  | 9 | 10 => 5
  | _ => 6

/-- Reversal involution on the darts `0, ..., 17` in Example A.3. -/
@[expose] def exDartRev (e : Fin 18) : Fin 18 :=
  match e.1 with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
  | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10
  | 12 => 13 | 13 => 12 | 14 => 15 | 15 => 14 | 16 => 17 | _ => 16

/-- Signed-letter label of each dart `0, ..., 17` in Example A.3 (`0` = `a`, `1` = `b`). -/
@[expose] def exDartLabel (e : Fin 18) : Fin 2 × Bool :=
  match e.1 with
  | 0 | 2 | 4 | 16 => (0, true)
  | 1 | 3 | 5 | 17 => (0, false)
  | 6 | 8 | 10 | 12 | 14 => (1, true)
  | _ => (1, false)

/-- The 7-vertex folded Stallings core graph of `⟨a b a⁻¹ b⁻¹, b⁴, a³⟩ ≤ FreeGroup (Fin 2)` from
Example A.3. Vertices `0, ..., 6` correspond to `v₀, ..., v₆` in the
figure, with `v₀ = 0` as basepoint. -/
@[expose] def exStallingsGraph : StallingsGraph (Fin 2) where
  graph := {
    V := Fin 7, E := Fin 18, src := exDartSrc, rev := exDartRev
    rev_rev := by decide, rev_ne := by decide }
  base := 0
  label := exDartLabel
  label_rev := by decide

/-- The subgroup `G = ⟨a b a⁻¹ b⁻¹, b⁴, a³⟩ ≤ FreeGroup (Fin 2)` from Example A.3. -/
@[expose] def exSubgroup : Subgroup (FreeGroup (Fin 2)) :=
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  Subgroup.closure {a * b * a⁻¹ * b⁻¹, b ^ 4, a ^ 3}

/-- `exStallingsGraph` is folded: distinct outgoing darts at each vertex carry distinct labels. -/
theorem exStallingsGraph_isFolded : exStallingsGraph.IsFolded := by
  rw [exStallingsGraph.isFolded_def]
  exact (by decide : ∀ e f : Fin 18,
    exDartSrc e = exDartSrc f → exDartLabel e = exDartLabel f → e = f)
private def exV (v : exStallingsGraph.graph.V) : Fin 7 := v
private def exE (e : exStallingsGraph.graph.E) : Fin 18 := e
private abbrev exAr (k : Fin 18) : exStallingsGraph.graph.E := k

@[simp] private lemma exStallingsGraph_label (e : exStallingsGraph.graph.E) :
    exStallingsGraph.label e = exDartLabel (exE e) := rfl
private lemma exStallingsGraph_src_ar (k : Fin 18) :
    exStallingsGraph.graph.src (exAr k) = exDartSrc k := rfl
private lemma exStallingsGraph_tgt_ar (k : Fin 18) :
    exStallingsGraph.graph.tgt (exAr k) = exDartSrc (exDartRev k) := rfl
private lemma exStallingsGraph_label_ar (k : Fin 18) :
    exStallingsGraph.label (exAr k) = exDartLabel k := rfl
private abbrev exV0 : exStallingsGraph.graph.V := exStallingsGraph.base
private abbrev exV1 : exStallingsGraph.graph.V := (1 : Fin 7)
private abbrev exV2 : exStallingsGraph.graph.V := (2 : Fin 7)
private abbrev exV3 : exStallingsGraph.graph.V := (3 : Fin 7)
private abbrev exV4 : exStallingsGraph.graph.V := (4 : Fin 7)
private abbrev exV5 : exStallingsGraph.graph.V := (5 : Fin 7)
private abbrev exV6 : exStallingsGraph.graph.V := (6 : Fin 7)
private def exD0 : exV0 ⟶ exV2 := ⟨(0 : Fin 18), rfl, rfl⟩
private def exD2 : exV2 ⟶ exV1 := ⟨(2 : Fin 18), rfl, rfl⟩
private def exD4 : exV1 ⟶ exV0 := ⟨(4 : Fin 18), rfl, rfl⟩
private def exD6 : exV0 ⟶ exV4 := ⟨(6 : Fin 18), rfl, rfl⟩
private def exD8 : exV4 ⟶ exV5 := ⟨(8 : Fin 18), rfl, rfl⟩
private def exD10 : exV5 ⟶ exV6 := ⟨(10 : Fin 18), rfl, rfl⟩
private def exD12 : exV6 ⟶ exV0 := ⟨(12 : Fin 18), rfl, rfl⟩
private def exD14 : exV2 ⟶ exV3 := ⟨(14 : Fin 18), rfl, rfl⟩
private def exD17 : exV3 ⟶ exV4 := ⟨(17 : Fin 18), rfl, rfl⟩
private def exD7 : exV4 ⟶ exV0 := ⟨(7 : Fin 18), rfl, rfl⟩
private def exCycleA : exStallingsGraph.graph.Path exStallingsGraph.base exStallingsGraph.base :=
  ((Quiver.Path.nil.cons exD0).cons exD2).cons exD4
private def exCycleB : exStallingsGraph.graph.Path exStallingsGraph.base exStallingsGraph.base :=
  (((Quiver.Path.nil.cons exD6).cons exD8).cons exD10).cons exD12
private def exCycleComm : exStallingsGraph.graph.Path exStallingsGraph.base exStallingsGraph.base :=
  (((Quiver.Path.nil.cons exD0).cons exD14).cons exD17).cons exD7
private lemma exCycles_isReduced :
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleA ∧
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleA.reverse ∧
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleB ∧
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleB.reverse ∧
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleComm ∧
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleComm.reverse := by
  simp only [exCycleA, exCycleB, exCycleComm, exD0, exD2, exD4, exD6, exD8,
    exD10, exD12, exD14, exD17, exD7, SerreGraph.Path.isReduced_iff_isChain,
    SerreGraph.Path.darts_reverse, SerreGraph.Path.darts_cons, SerreGraph.Path.darts_nil,
    List.nil_append]
  simp only [exStallingsGraph, exDartRev]; decide

/-- `exStallingsGraph` is a based core at vertex `0` (`v₀`). -/
theorem exStallingsGraph_isCore :
    exStallingsGraph.graph.IsCore exStallingsGraph.base := by
  rw [SerreGraph.isCore_iff]
  obtain ⟨hrA, hrAr, hrB, hrBr, hrC, hrCr⟩ := exCycles_isReduced
  refine ⟨?_, ?_⟩
  · change ∀ v : Fin 7, Nonempty (exStallingsGraph.graph.Path exStallingsGraph.base v)
    intro v; fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨(Quiver.Path.nil.cons exD0).cons exD2⟩
    · exact ⟨Quiver.Path.nil.cons exD0⟩
    · exact ⟨(Quiver.Path.nil.cons exD0).cons exD14⟩
    · exact ⟨Quiver.Path.nil.cons exD6⟩
    · exact ⟨(Quiver.Path.nil.cons exD6).cons exD8⟩
    · exact ⟨((Quiver.Path.nil.cons exD6).cons exD8).cons exD10⟩
  · have hRevMem : ∀ {u v : exStallingsGraph.graph.V} (p : exStallingsGraph.graph.Path u v)
        (k : Fin 18),
        exStallingsGraph.graph.rev (exAr k) ∈ SerreGraph.Path.darts exStallingsGraph.graph p →
        exAr k ∈ SerreGraph.Path.darts exStallingsGraph.graph p.reverse := fun p k hk ↦ by
      simpa [exStallingsGraph.graph.rev_rev] using
        List.mem_map_of_mem (f := exStallingsGraph.graph.rev) (List.mem_reverse.mpr hk)
    have hFwd : ∀ (p : exStallingsGraph.graph.Path exStallingsGraph.base exStallingsGraph.base)
        (k : Fin 18), exAr k ∈ SerreGraph.Path.darts exStallingsGraph.graph p →
        SerreGraph.Path.IsReduced exStallingsGraph.graph p →
        ∃ q : exStallingsGraph.graph.Path exStallingsGraph.base exStallingsGraph.base,
          SerreGraph.Path.IsReduced exStallingsGraph.graph q ∧
          exAr k ∈ SerreGraph.Path.darts exStallingsGraph.graph q :=
      fun p _ hk hred => ⟨p, hred, hk⟩
    change ∀ e : Fin 18, ∃ p : exStallingsGraph.graph.Path exStallingsGraph.base
      exStallingsGraph.base, SerreGraph.Path.IsReduced exStallingsGraph.graph p ∧
      exAr e ∈ SerreGraph.Path.darts exStallingsGraph.graph p
    intro e; fin_cases e
    all_goals first
      | (apply hFwd exCycleA _ _ hrA
         simp only [exCycleA, exD0, exD2, exD4, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph]; change _ ∈ (_ : List (Fin 18)); decide)
      | (apply hFwd exCycleA.reverse _ _ hrAr; apply hRevMem exCycleA
         simp only [exCycleA, exD0, exD2, exD4, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph, exDartRev]; change _ ∈ (_ : List (Fin 18)); decide)
      | (apply hFwd exCycleB _ _ hrB
         simp only [exCycleB, exD6, exD8, exD10, exD12, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph]; change _ ∈ (_ : List (Fin 18)); decide)
      | (apply hFwd exCycleB.reverse _ _ hrBr; apply hRevMem exCycleB
         simp only [exCycleB, exD6, exD8, exD10, exD12, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph, exDartRev]; change _ ∈ (_ : List (Fin 18)); decide)
      | (apply hFwd exCycleComm _ _ hrC
         simp only [exCycleComm, exD0, exD14, exD17, exD7, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph]; change _ ∈ (_ : List (Fin 18)); decide)
      | (apply hFwd exCycleComm.reverse _ _ hrCr; apply hRevMem exCycleComm
         simp only [exCycleComm, exD0, exD14, exD17, exD7, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph, exDartRev]; change _ ∈ (_ : List (Fin 18)); decide)
private def exPot (v : exStallingsGraph.graph.V) : FreeGroup (Fin 2) :=
  match (exV v).1 with
  | 0 => 1 | 1 => FreeGroup.of 0 ^ 2 | 2 => FreeGroup.of 0 | 3 => FreeGroup.of 0 * FreeGroup.of 1
  | 4 => FreeGroup.of 1 | 5 => FreeGroup.of 1 ^ 2 | _ => FreeGroup.of 1 ^ 3
private lemma ex_of_mk :
    FreeGroup.mk [((0 : Fin 2), true)] = FreeGroup.of 0 ∧
    FreeGroup.mk [((0 : Fin 2), false)] = (FreeGroup.of 0)⁻¹ ∧
    FreeGroup.mk [((1 : Fin 2), true)] = FreeGroup.of 1 ∧
    FreeGroup.mk [((1 : Fin 2), false)] = (FreeGroup.of 1)⁻¹ := by
  refine ⟨rfl, ?_, rfl, ?_⟩ <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
private lemma exDart_pot_mem : ∀ e : exStallingsGraph.graph.E,
    exPot (exStallingsGraph.graph.src e) * FreeGroup.mk [exStallingsGraph.label e] *
      (exPot (exStallingsGraph.graph.tgt e))⁻¹ ∈ exSubgroup := by
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  have hcomm : a * (b * (a⁻¹ * b⁻¹)) ∈ exSubgroup := by
    have h : a * b * a⁻¹ * b⁻¹ ∈ exSubgroup := Subgroup.subset_closure (by simp [a, b])
    rwa [mul_assoc, mul_assoc] at h
  have hcomm_inv : b * (a * (b⁻¹ * a⁻¹)) ∈ exSubgroup := by
    convert Subgroup.inv_mem exSubgroup hcomm using 1; simp [mul_assoc, mul_inv_rev]
  have hb4 : b * (b * (b * b)) ∈ exSubgroup := by
    have h : b ^ 4 ∈ exSubgroup := Subgroup.subset_closure (by simp [b])
    rwa [pow_succ, pow_succ, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc, mul_assoc] at h
  have hb4_inv : b⁻¹ * (b⁻¹ * (b⁻¹ * b⁻¹)) ∈ exSubgroup := by
    convert Subgroup.inv_mem exSubgroup hb4 using 1; simp [mul_assoc, mul_inv_rev]
  have ha3 : a * (a * a) ∈ exSubgroup := by
    have h : a ^ 3 ∈ exSubgroup := Subgroup.subset_closure (by simp [a])
    rwa [pow_succ, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc] at h
  have ha3_inv : a⁻¹ * (a⁻¹ * a⁻¹) ∈ exSubgroup := by
    convert Subgroup.inv_mem exSubgroup ha3 using 1; simp [mul_assoc, mul_inv_rev]
  obtain ⟨hof0, hof0_inv, hof1, hof1_inv⟩ := ex_of_mk
  change ∀ k : Fin 18, exPot (exStallingsGraph.graph.src (exAr k)) *
    FreeGroup.mk [exStallingsGraph.label (exAr k)] *
    (exPot (exStallingsGraph.graph.tgt (exAr k)))⁻¹ ∈ exSubgroup
  intro k
  rw [exStallingsGraph_src_ar, exStallingsGraph_tgt_ar, exStallingsGraph_label_ar]
  fin_cases k <;>
    simp [a, b, exPot, exV, exDartSrc, exDartRev, exDartLabel, hof0, hof0_inv, hof1, hof1_inv,
      pow_succ, pow_zero, mul_assoc, ha3, ha3_inv, hb4, hb4_inv, hcomm, hcomm_inv]
private lemma exPath_pot_mem {u v : exStallingsGraph.graph.V}
    (p : exStallingsGraph.graph.Path u v) :
    exPot u * exStallingsGraph.read p * (exPot v)⁻¹ ∈ exSubgroup := by
  induction p with
  | nil => rw [exStallingsGraph.read_nil, mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
  | @cons b c p e ih =>
    have hdart := exDart_pot_mem e.1
    rw [e.2.1, e.2.2] at hdart; rw [exStallingsGraph.read_cons]
    convert Subgroup.mul_mem exSubgroup ih hdart using 1; simp [mul_assoc]
private lemma exCycle_reads :
    exStallingsGraph.read exCycleComm =
      1 * FreeGroup.mk [exDartLabel 0] * FreeGroup.mk [exDartLabel 14] *
        FreeGroup.mk [exDartLabel 17] * FreeGroup.mk [exDartLabel 7] ∧
    exStallingsGraph.read exCycleB =
      1 * FreeGroup.mk [exDartLabel 6] * FreeGroup.mk [exDartLabel 8] *
        FreeGroup.mk [exDartLabel 10] * FreeGroup.mk [exDartLabel 12] ∧
    exStallingsGraph.read exCycleA =
      1 * FreeGroup.mk [exDartLabel 0] * FreeGroup.mk [exDartLabel 2] *
        FreeGroup.mk [exDartLabel 4] :=
  ⟨by dsimp only [exCycleComm, exV0]; rw [StallingsGraph.read_cons, StallingsGraph.read_cons,
      StallingsGraph.read_cons, StallingsGraph.read_cons, StallingsGraph.read_nil]; rfl,
   by dsimp only [exCycleB, exV0]; rw [StallingsGraph.read_cons, StallingsGraph.read_cons,
      StallingsGraph.read_cons, StallingsGraph.read_cons, StallingsGraph.read_nil]; rfl,
   by dsimp only [exCycleA, exV0]; rw [StallingsGraph.read_cons, StallingsGraph.read_cons,
      StallingsGraph.read_cons, StallingsGraph.read_nil]; rfl⟩

/-- The subgroup accepted at base vertex `0` by `exStallingsGraph` equals `exSubgroup`. -/
theorem exStallingsGraph_subgroup :
    exStallingsGraph.subgroup exStallingsGraph.base = exSubgroup := by
  obtain ⟨hrA, _, hrB, _, hrC, _⟩ := exCycles_isReduced
  obtain ⟨hof0, hof0_inv, hof1, hof1_inv⟩ := ex_of_mk
  obtain ⟨hreadC, hreadB, hreadA⟩ := exCycle_reads
  apply le_antisymm
  · intro g hg; rw [exStallingsGraph.mem_subgroup_iff_exists_reduced_path] at hg
    obtain ⟨p, _, rfl⟩ := hg; simpa [exStallingsGraph, exPot, exV] using exPath_pot_mem p
  · rw [exSubgroup, Subgroup.closure_le]
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · change _ ∈ exStallingsGraph.subgroup exStallingsGraph.base
      rw [exStallingsGraph.mem_subgroup_iff_exists_reduced_path]
      exact ⟨exCycleComm, hrC, by
        rw [hreadC]; simp [exDartLabel, hof0, hof0_inv, hof1, hof1_inv, mul_assoc]⟩
    · change _ ∈ exStallingsGraph.subgroup exStallingsGraph.base
      rw [exStallingsGraph.mem_subgroup_iff_exists_reduced_path]
      exact ⟨exCycleB, hrB, by rw [hreadB]; simp [exDartLabel, hof1, pow_succ, pow_zero, mul_assoc]⟩
    · change _ ∈ exStallingsGraph.subgroup exStallingsGraph.base
      rw [exStallingsGraph.mem_subgroup_iff_exists_reduced_path]
      exact ⟨exCycleA, hrA, by rw [hreadA]; simp [exDartLabel, hof0, pow_succ, pow_zero, mul_assoc]⟩
private def exStep (verts : List (Fin 7)) (l : Fin 2 × Bool) : List (Fin 7) :=
  (List.finRange 7).filter fun w =>
    verts.any fun v => (List.finRange 18).any fun e =>
      exDartSrc e == v && exDartSrc (exDartRev e) == w && exDartLabel e == l
private def exCanTrace : List (Fin 7) → List (Fin 2 × Bool) → List (Fin 7)
  | verts, [] => verts
  | verts, l :: ls => exCanTrace (exStep verts l) ls
private lemma exCanTrace_append (verts : List (Fin 7)) (w₁ w₂ : List (Fin 2 × Bool)) :
    exCanTrace verts (w₁ ++ w₂) = exCanTrace (exCanTrace verts w₁) w₂ := by
  induction w₁ generalizing verts with | nil => rfl | cons l ls ih => exact ih (exStep verts l)
private lemma mem_exStep_of_dart {verts : List (Fin 7)} (e : Fin 18) (hv : exDartSrc e ∈ verts) :
    exDartSrc (exDartRev e) ∈ exStep verts (exDartLabel e) := by
  simp only [exStep, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  exact ⟨exDartSrc e, hv, e, ⟨rfl, rfl⟩, rfl⟩
private lemma exCanTrace_mem {u w : exStallingsGraph.graph.V} (q : exStallingsGraph.graph.Path u w)
    (verts : List (Fin 7)) (hu : exV u ∈ verts) :
    exV w ∈ exCanTrace verts (exStallingsGraph.word q) := by
  induction q with
  | nil => rw [exStallingsGraph.word_nil]; exact hu
  | @cons b c q e ih =>
    rw [exStallingsGraph.word_cons, exCanTrace_append, exStallingsGraph_label]
    dsimp only [exCanTrace]
    have hsrc : exDartSrc e.1 = exV b := e.2.1
    have htgt : exDartSrc (exDartRev e.1) = exV c := e.2.2
    rw [← htgt]; exact mem_exStep_of_dart e.1 (hsrc ▸ ih)
private lemma exKiller_toWord :
    ((FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1 * (FreeGroup.of 0) ^ 2).toWord =
      [(0, false), (1, true), (0, true), (0, true)] := by decide

/-- **Example A.3, part 1**: The reduced word `a⁻¹ b a²` is a killer word
for `exSubgroup = ⟨a b a⁻¹ b⁻¹, b⁴, a³⟩ ≤ FreeGroup (Fin 2)`. -/
theorem isKillerWord_ex :
    IsKillerWord exSubgroup ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 ^ 2) := by
  have hword := exKiller_toWord
  refine ⟨fun h1 => by rw [h1, FreeGroup.toWord_one] at hword; simp at hword, fun g hg hinfx => ?_⟩
  rw [← exStallingsGraph_subgroup, exStallingsGraph.mem_subgroup_iff_exists_reduced_path] at hg
  obtain ⟨γ, hγ_red, hγ_read⟩ := hg
  have hg_word : g.toWord = exStallingsGraph.word γ :=
    hγ_read ▸ exStallingsGraph_isFolded.toWord_read_eq_word exStallingsGraph γ hγ_red
  rw [hword, hg_word] at hinfx; obtain ⟨pref, suff, hγ_word⟩ := hinfx
  have hlen_ge : pref.length + 4 ≤ γ.length := by
    rw [← ex_word_length_eq exStallingsGraph γ, ← hγ_word]; simp [List.length_append]
  obtain ⟨u, γ₁, γ_rest, hγ₁, hlen₁⟩ := ex_path_split_at γ pref.length (by omega)
  obtain ⟨w, γ_mid, γ₂, hγ₂, hlen_mid⟩ := ex_path_split_at γ_rest 4 (by
    have := congrArg Quiver.Path.length hγ₁; simp [hlen₁] at this; omega)
  rw [hγ₁, hγ₂, exStallingsGraph.word_comp, exStallingsGraph.word_comp] at hγ_word
  have hrest : [(0, false), (1, true), (0, true), (0, true)] ++ suff =
      exStallingsGraph.word γ_mid ++ exStallingsGraph.word γ₂ :=
    (List.append_inj (by simpa [List.append_assoc] using hγ_word)
      (by simp [ex_word_length_eq, hlen₁] : pref.length = (exStallingsGraph.word γ₁).length)).2
  have hmid_word : [(0, false), (1, true), (0, true), (0, true)] = exStallingsGraph.word γ_mid :=
    (List.append_inj hrest
      (by simp [ex_word_length_eq, hlen_mid] : (4 : ℕ) = (exStallingsGraph.word γ_mid).length)).1
  have hmem := exCanTrace_mem γ_mid (List.finRange 7) (List.mem_finRange (exV u))
  rw [← hmid_word, (by decide : exCanTrace (List.finRange 7)
    [(0, false), (1, true), (0, true), (0, true)] = [])] at hmem
  simp at hmem

/-- **Example A.3, part 2**: Multiplying `a⁻¹ b a²` on the right by `b`
produces a cyclically reduced killer word `a⁻¹ b a² b` for `exSubgroup`. -/
theorem isKillerWord_ex_cyclicallyReduced :
    IsKillerWord exSubgroup
        ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 ^ 2 * FreeGroup.of 1) ∧
      FreeGroup.IsCyclicallyReduced
        ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 ^ 2 *
          FreeGroup.of 1 : FreeGroup (Fin 2)).toWord := by
  have hword2 : ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 ^ 2 *
      FreeGroup.of 1 : FreeGroup (Fin 2)).toWord =
      [(0, false), (1, true), (0, true), (0, true), (1, true)] := by decide
  refine ⟨⟨fun h1 => by rw [h1, FreeGroup.toWord_one] at hword2; simp at hword2,
    fun g hg hinfx => ?_⟩, ?_⟩
  · apply isKillerWord_ex.2 g hg; rw [exKiller_toWord]; rw [hword2] at hinfx
    exact List.IsInfix.trans ⟨[], [(1, true)], rfl⟩ hinfx
  · rw [hword2, FreeGroup.isCyclicallyReduced_iff]; simp [FreeGroup.IsReduced]

end ExampleA3

end Papers.arxiv_2407_18027
