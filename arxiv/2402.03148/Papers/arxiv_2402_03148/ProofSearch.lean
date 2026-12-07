module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Kees van Berkel, "Proof Theory
   and Decision Procedures for Deontic STIT Logics", arXiv:2402.03148 (v2),
   https://arxiv.org/abs/2402.03148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03148.AdmissibleRules
public import Papers.arxiv_2402_03148.ProofSearchTermination
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.OfMap

/-!
# Repaired Proof-Search Decision Procedure, Completeness, and FMP

Formalizes the terminating, sound, and complete proof-search decision procedure `proveRepaired`
for the multi-agent deontic STIT logics `DS_n^k` and their labeled sequent calculi `G3DS_n^k`
from Sections 3 and 4 (`calculi.tex`, `proofsearch_new.tex`) of Lyon and van Berkel
(`arXiv:2402.03148v2`), under standard Lean axioms.

Because the literal `alg:ProveDSk-logical` and literal stability model have two repairable gaps
(refuted in `LiteralErrata.lean`), `proveRepaired` enforces the repaired stability conditions
(`IsRepStable`) with prioritized non-generating saturation before generating rules.
This yields a computable, well-founded decision procedure returning a `G3DS_n^k` proof certificate
or a finite falsifying `DS_n^k`-model.

## Main declarations
- `Papers.arxiv_2402_03148.proveStateCert`, `proveRepaired`: Computable, well-founded
  repaired proof-search algorithm (`alg:ProveDSk-logical`, `thm:termination-prove`).
- `Papers.arxiv_2402_03148.proveRepaired_true_provable`, `proveRepaired_true_valid`,
  `proveRepaired_false_countermodel`, `proveRepaired_false_invalid`:
  Correctness of `proveRepaired` (`thm:correctness-prove` parts (i) and (ii)).
- `Papers.arxiv_2402_03148.proveRepaired_eq_true_iff_dsValid`, `decidableDSValid`:
  Computable decidability of `DS_n^k` (`cor:fmp`).
- `Papers.arxiv_2402_03148.ds_finite_model_property`:
  Finite model property of `DS_n^k` (`cor:fmp`).
- `Papers.arxiv_2402_03148.gtdsnk_complete`, `provable_singleton_iff_dsValid`:
  Completeness and soundness-completeness equivalence of `G3DS_n^k` (`thm:completness-gtdsn`).

## Source correspondence
- `calculi.tex` (`thm:gtdsnk-properties` item 6 / `thm:completness-gtdsn`, lines 310–311).
- `proofsearch_new.tex` (`alg:ProveDSk-logical`, `thm:correctness-prove`,
  `lem:termination-label-intro`, `thm:termination-prove`, `cor:fmp`, lines 498–818).
-/

namespace Papers.arxiv_2402_03148

public section

/-! ### Computable Enumeration and Search Helpers -/

/-- Computable list of all subformulae of `φ`. -/
def Formula.subformulaList {n : ℕ} : Formula n → List (Formula n)
  | .var p => [.var p]
  | .nvar p => [.nvar p]
  | .or φ ψ => .or φ ψ :: (φ.subformulaList ++ ψ.subformulaList)
  | .and φ ψ => .and φ ψ :: (φ.subformulaList ++ ψ.subformulaList)
  | .box φ => .box φ :: φ.subformulaList
  | .dia φ => .dia φ :: φ.subformulaList
  | .agBox i φ => .agBox i φ :: φ.subformulaList
  | .agDia i φ => .agDia i φ :: φ.subformulaList
  | .ought i φ => .ought i φ :: φ.subformulaList
  | .perm i φ => .perm i φ :: φ.subformulaList

theorem Formula.mem_subformulaList_iff {n : ℕ} {φ ψ : Formula n} :
    ψ ∈ φ.subformulaList ↔ ψ ∈ φ.subformulas := by
  induction φ with
  | var _ | nvar _ => simp [subformulaList]
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ => simp [subformulaList, ih₁, ih₂]
  | box φ₁ ih | dia φ₁ ih | agBox _ φ₁ ih | agDia _ φ₁ ih | ought _ φ₁ ih | perm _ φ₁ ih =>
    simp [subformulaList, ih]

private def piList (L : List ℕ) : (m : ℕ) → List (Fin m → ℕ)
  | 0 => [Fin.elim0]
  | m + 1 => L.flatMap fun x ↦ (piList L m).map fun f ↦ Fin.cons x f

private theorem mem_piList_iff {L : List ℕ} {m : ℕ} {f : Fin m → ℕ} :
    f ∈ piList L m ↔ ∀ i : Fin m, f i ∈ L := by
  induction m with
  | zero =>
    simp only [piList, List.mem_singleton]
    constructor
    · rintro rfl i; exact Fin.elim0 i
    · intro _; funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [piList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, g, hg, rfl⟩ i
      refine Fin.cases ?_ ?_ i
      · simpa using hx
      · intro j; simpa using ih.mp hg j
    · intro hf
      refine ⟨f 0, hf 0, Fin.tail f, ih.mpr (fun j ↦ hf j.succ), Fin.cons_self_tail f⟩

private def findFirst {α : Type*} (p : α → Bool) :
    (l : List α) → Option { a : α // a ∈ l ∧ p a = true }
  | [] => none
  | a :: l =>
    if h : p a = true then some ⟨a, List.mem_cons_self, h⟩
    else (findFirst p l).map (fun ⟨x, hx, hp⟩ ↦ ⟨x, List.mem_cons_of_mem a hx, hp⟩)

private theorem findFirst_eq_none {α : Type*} {p : α → Bool} {l : List α}
    (h : findFirst p l = none) : ∀ a ∈ l, p a = false := by
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [findFirst] at h
    cases hx : p x with
    | true => simp [hx] at h
    | false =>
      have hrest : findFirst p xs = none := by simpa [hx] using h
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hx
      · exact ih hrest a ha

private def listProd {α β : Type*} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.flatMap fun a ↦ l₂.map fun b ↦ (a, b)

private theorem mem_listProd_iff {α β : Type*} {l₁ : List α} {l₂ : List β} {a : α} {b : β} :
    (a, b) ∈ listProd l₁ l₂ ↔ a ∈ l₁ ∧ b ∈ l₂ := by
  simp [listProd]

private def checkAllCert {n k w₀ : ℕ} {φ₀ : Formula n} {α : Type*}
    (nextSeq : α → Sequent n) :
    (l : List α) →
    (∀ a ∈ l, { b : Bool //
      (b = true → Provable n k (nextSeq a)) ∧
      (b = false → ∃ s' : SearchState n k w₀ φ₀, IsRepStable k s'.Λ s'.T s'.ioa s'.anchor) }) →
    { b : Bool //
      (b = true → ∀ a ∈ l, Provable n k (nextSeq a)) ∧
      (b = false → ∃ s' : SearchState n k w₀ φ₀, IsRepStable k s'.Λ s'.T s'.ioa s'.anchor) }
  | [], _ => ⟨true, ⟨fun _ _ h ↦ (by cases h), fun h ↦ (by cases h)⟩⟩
  | a :: l, f =>
    match f a List.mem_cons_self with
    | ⟨false, ⟨_, hfalse⟩⟩ => ⟨false, ⟨fun h ↦ (by cases h), hfalse⟩⟩
    | ⟨true, ⟨htrue, _⟩⟩ =>
      match checkAllCert nextSeq l (fun x hx ↦ f x (List.mem_cons_of_mem a hx)) with
      | ⟨false, ⟨_, hfalse⟩⟩ => ⟨false, ⟨fun h ↦ (by cases h), hfalse⟩⟩
      | ⟨true, ⟨hrest, _⟩⟩ =>
        ⟨true, ⟨fun _ x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact htrue rfl
          · exact hrest rfl x hx,
         fun h ↦ (by cases h)⟩⟩

/-! ### Invariant and Atom-Count Helpers for Search Steps -/

private theorem root_child_properAncestor_eq {T : GenTree} {u z : ℕ}
    (hpar : T.parent u = some T.root) (hanc : T.ProperAncestor z u) : z = T.root := by
  rw [GenTree.properAncestor_iff] at hanc
  cases hanc with
  | single h1 =>
    rw [hpar, Option.some.injEq] at h1
    exact h1.symm
  | tail hprev h2 =>
    rw [hpar, Option.some.injEq] at h2
    subst h2
    cases hprev with
    | single h3 => rw [T.parent_root] at h3; cases h3
    | tail _ h3 => rw [T.parent_root] at h3; cases h3

private theorem root_child_activeUnblocked {n k w₀ : ℕ} {φ₀ : Formula n}
    (s : SearchState n k w₀ φ₀) {u : ℕ} (hu : u ∈ s.T.vertices)
    (hpar : s.T.parent u = some w₀) :
    IsActiveUnblocked s.Λ s.T s.ioa s.anchor u := by
  have hpar' : s.T.parent u = some s.T.root := by rwa [s.root_eq]
  have hndir : ¬ DirectlyBlocked s.Λ s.T u := by
    rw [directlyBlocked_iff]
    rintro ⟨z, hz⟩
    have hz' := (directlyBlockedBy_iff s.Λ s.T u z).mp hz
    exact hz'.2.1 (root_child_properAncestor_eq hpar' hz'.1)
  have hnind : ¬ IndirectlyBlocked s.Λ s.T u := by
    rw [indirectlyBlocked_iff]
    rintro ⟨z, hanc, hzdir⟩
    have hzroot : z = s.T.root := root_child_properAncestor_eq hpar' hanc
    subst hzroot
    exact (unblocked_iff s.Λ s.T s.T.root).mp (unblocked_root s.Λ s.T)
      ((blocked_iff s.Λ s.T s.T.root).mpr (Or.inl hzdir))
  rw [isActiveUnblocked_iff]
  exact ⟨s.verts_sub hu, by simp [s.verts_disj u hu, unblocked_iff, blocked_iff, hndir, hnind]⟩

private theorem card_insert_gt_of_not_mem {α : Type*} [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∉ S) : S.card < (insert a S).card := by
  rw [Finset.card_insert_of_notMem ha]; exact Nat.lt_succ_self _

private theorem card_insert2_gt_of_not_mem {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (h : a ∉ S ∨ b ∉ S) : S.card < (insert a (insert b S)).card := by
  rcases h with ha | hb
  · by_cases hab : a = b
    · subst hab
      rw [Finset.insert_idem, Finset.card_insert_of_notMem ha]; exact Nat.lt_succ_self _
    · have ha' : a ∉ insert b S := by simp [hab, ha]
      rw [Finset.card_insert_of_notMem ha']
      exact Nat.lt_of_le_of_lt (Finset.card_le_card (Finset.subset_insert b S))
        (Nat.lt_succ_self _)
  · exact Nat.lt_of_lt_of_le (card_insert_gt_of_not_mem hb)
      (Finset.card_le_card (Finset.subset_insert a _))

private theorem labels_eq_insert_rel {n : ℕ} {Λ : Sequent n} {i : Fin n} {w u : ℕ}
    (hw : w ∈ Λ.labels) (hu : u ∈ Λ.labels) :
    (Sequent.mk (insert (i, w, u) Λ.rel) Λ.ideal Λ.gamma).labels = Λ.labels := by
  refine Finset.Subset.antisymm ?_ (Sequent.labels_mono
    (Λ₁ := Λ) (Λ₂ := Sequent.mk (insert (i, w, u) Λ.rel) Λ.ideal Λ.gamma)
    (Sequent.subset_mk (Finset.subset_insert _ _) Finset.Subset.rfl Finset.Subset.rfl))
  intro x hx
  rcases mem_labels_insert_rel.mp hx with rfl | rfl | hx <;> assumption

private theorem labels_eq_insert_ideal {n : ℕ} {Λ : Sequent n} {i : Fin n} {u : ℕ}
    (hu : u ∈ Λ.labels) :
    (Sequent.mk Λ.rel (insert (i, u) Λ.ideal) Λ.gamma).labels = Λ.labels := by
  refine Finset.Subset.antisymm ?_ (Sequent.labels_mono
    (Λ₁ := Λ) (Λ₂ := Sequent.mk Λ.rel (insert (i, u) Λ.ideal) Λ.gamma)
    (Sequent.subset_mk Finset.Subset.rfl (Finset.subset_insert _ _) Finset.Subset.rfl))
  intro x hx
  rcases mem_labels_insert_ideal.mp hx with rfl | hx <;> assumption

private theorem labels_eq_insert_gamma {n : ℕ} {Λ : Sequent n} {u : ℕ} {φ : Formula n}
    (hu : u ∈ Λ.labels) :
    (Sequent.mk Λ.rel Λ.ideal (insert (u, φ) Λ.gamma)).labels = Λ.labels := by
  refine Finset.Subset.antisymm ?_ (Sequent.labels_mono
    (Λ₁ := Λ) (Λ₂ := Sequent.mk Λ.rel Λ.ideal (insert (u, φ) Λ.gamma))
    (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _)))
  intro x hx
  rcases mem_labels_insert_gamma.mp hx with rfl | hx <;> assumption

private theorem labels_eq_insert2_gamma {n : ℕ} {Λ : Sequent n} {u : ℕ} {φ ψ : Formula n}
    (hu : u ∈ Λ.labels) :
    (Sequent.mk Λ.rel Λ.ideal (insert (u, φ) (insert (u, ψ) Λ.gamma))).labels = Λ.labels := by
  have h1 : (Sequent.mk Λ.rel Λ.ideal (insert (u, ψ) Λ.gamma)).labels = Λ.labels :=
    labels_eq_insert_gamma hu
  have hu1 : u ∈ (Sequent.mk Λ.rel Λ.ideal (insert (u, ψ) Λ.gamma)).labels := h1 ▸ hu
  exact (labels_eq_insert_gamma (Λ := ⟨Λ.rel, Λ.ideal, insert (u, ψ) Λ.gamma⟩) hu1).trans h1

private theorem sub_closed_insert {n : ℕ} {φ₀ : Formula n} {Λ : Sequent n}
    (hcl : ∀ {w ψ}, (w, ψ) ∈ Λ.gamma → ψ ∈ φ₀.subformulas)
    {u : ℕ} {φ : Formula n} (hφ : φ ∈ φ₀.subformulas) :
    ∀ {w ψ}, (w, ψ) ∈ insert (u, φ) Λ.gamma → ψ ∈ φ₀.subformulas := by
  intro x ξ hξ
  simp only [Finset.mem_insert, Prod.mk.injEq] at hξ
  rcases hξ with ⟨_, rfl⟩ | hξ
  · exact hφ
  · exact hcl hξ

private theorem sub_closed_insert2 {n : ℕ} {φ₀ : Formula n} {Λ : Sequent n}
    (hcl : ∀ {w ψ}, (w, ψ) ∈ Λ.gamma → ψ ∈ φ₀.subformulas)
    {u : ℕ} {φ ψ : Formula n} (hφ : φ ∈ φ₀.subformulas) (hψ : ψ ∈ φ₀.subformulas) :
    ∀ {w ξ}, (w, ξ) ∈ insert (u, φ) (insert (u, ψ) Λ.gamma) → ξ ∈ φ₀.subformulas := by
  intro x ξ hξ
  simp only [Finset.mem_insert, Prod.mk.injEq] at hξ
  rcases hξ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hξ
  · exact hφ
  · exact hψ
  · exact hcl hξ

/-! ### Repaired Proof-Search Decision Procedure (`alg:ProveDSk-logical`) -/

/-- Certified repaired proof-search procedure `proveStateCert`, defined by well-founded recursion
on `s.measure`. Returns `true` with a `G3DS_n^k` proof of `s.Λ`, or `false` with a reachable
repaired-stable search state `s'`. -/
def proveStateCert {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) :
    { b : Bool //
      (b = true → Provable n k s.Λ) ∧
      (b = false → ∃ s' : SearchState n k w₀ φ₀, IsRepStable k s'.Λ s'.T s'.ioa s'.anchor) } :=
  let labs : List ℕ := s.Λ.labels.sort (· ≤ ·)
  let agents : List (Fin n) := List.finRange n
  let subfs : List (Formula n) := φ₀.subformulaList
  let labSubfs : List (ℕ × Formula n) := listProd labs subfs
  -- 1. Axiom check `(C_id)`
  match hId : findFirst
      (fun p : ℕ × Formula n ↦ decide ((p.1, p.2) ∈ s.Λ.gamma ∧ (p.1, p.2.neg) ∈ s.Λ.gamma))
      labSubfs with
  | some ⟨⟨w, φ⟩, _, hmem⟩ =>
    ⟨true, ⟨fun _ ↦
      have h' : (w, φ) ∈ s.Λ.gamma ∧ (w, φ.neg) ∈ s.Λ.gamma := of_decide_eq_true hmem
      provable_generalized_id φ s.Λ w h'.1 h'.2,
     fun h ↦ by cases h⟩⟩
  | none =>
  -- 2. Reflexivity `(C_ref)`
  match hRef : findFirst
      (fun p : Fin n × ℕ ↦ decide ((p.1, p.2, p.2) ∉ s.Λ.rel)) (listProd agents labs) with
  | some ⟨⟨i, w⟩, hmem_l, hnot⟩ =>
    have hw : w ∈ s.Λ.labels := (Finset.mem_sort _).mp (mem_listProd_iff.mp hmem_l).2
    have hnr : (i, w, w) ∉ s.Λ.rel := of_decide_eq_true hnot
    let Λ' : Sequent n := ⟨insert (i, w, w) s.Λ.rel, s.Λ.ideal, s.Λ.gamma⟩
    let s' := s.stepNonGen Λ'
      (Sequent.subset_mk (Finset.subset_insert _ _) Finset.Subset.rfl Finset.Subset.rfl)
      (labels_eq_insert_rel hw hw) s.sub_closed
    have hlt : s'.measure < s.measure :=
      s.stepNonGen_measure_lt _ _ _ _ (by
        simp only [SearchState.atomCount_def, Λ']
        have hc := card_insert_gt_of_not_mem hnr; omega)
    let res := proveStateCert s'
    ⟨res.1, ⟨fun htrue ↦ by
       have hp : Provable n k Λ' := by simpa [s'] using res.2.1 htrue
       rcases (provable_iff n k Λ').mp hp with ⟨h, ⟨d⟩⟩
       exact (provable_iff n k s.Λ).mpr ⟨h + 1, ⟨.ref i w d⟩⟩,
     res.2.2⟩⟩
  | none =>
  -- 3. Euclideanity `(C_euc)`
  match hEuc : findFirst
      (fun p : (Fin n × ℕ) × (ℕ × ℕ) ↦
        decide ((p.1.1, p.1.2, p.2.1) ∈ s.Λ.rel ∧ (p.1.1, p.1.2, p.2.2) ∈ s.Λ.rel ∧
          (p.1.1, p.2.1, p.2.2) ∉ s.Λ.rel))
      (listProd (listProd agents labs) (listProd labs labs)) with
  | some ⟨⟨⟨i, w⟩, ⟨u, v⟩⟩, hmem_l, hcond⟩ =>
    have h' : (i, w, u) ∈ s.Λ.rel ∧ (i, w, v) ∈ s.Λ.rel ∧ (i, u, v) ∉ s.Λ.rel :=
      of_decide_eq_true hcond
    have hu : u ∈ s.Λ.labels := (Finset.mem_sort _).mp (mem_listProd_iff.mp
      (mem_listProd_iff.mp hmem_l).2).1
    have hv : v ∈ s.Λ.labels := (Finset.mem_sort _).mp (mem_listProd_iff.mp
      (mem_listProd_iff.mp hmem_l).2).2
    let Λ' : Sequent n := ⟨insert (i, u, v) s.Λ.rel, s.Λ.ideal, s.Λ.gamma⟩
    let s' := s.stepNonGen Λ'
      (Sequent.subset_mk (Finset.subset_insert _ _) Finset.Subset.rfl Finset.Subset.rfl)
      (labels_eq_insert_rel hu hv) s.sub_closed
    have hlt : s'.measure < s.measure :=
      s.stepNonGen_measure_lt _ _ _ _ (by
        simp only [SearchState.atomCount_def, Λ']
        have hc := card_insert_gt_of_not_mem h'.2.2; omega)
    let res := proveStateCert s'
    ⟨res.1, ⟨fun htrue ↦ by
       have hp : Provable n k Λ' := by simpa [s'] using res.2.1 htrue
       rcases (provable_iff n k Λ').mp hp with ⟨h, ⟨d⟩⟩
       exact (provable_iff n k s.Λ).mpr ⟨h + 1, ⟨.euc i w u v h'.1 h'.2.1 d⟩⟩,
     res.2.2⟩⟩
  | none =>
  -- 4. Deontic closure `(C_D3)`
  match hD3 : findFirst
      (fun p : (Fin n × ℕ) × ℕ ↦
        decide ((p.1.1, p.1.2) ∈ s.Λ.ideal ∧ (p.1.1, p.1.2, p.2) ∈ s.Λ.rel ∧
          (p.1.1, p.2) ∉ s.Λ.ideal))
      (listProd (listProd agents labs) labs) with
  | some ⟨⟨⟨i, w⟩, u⟩, hmem_l, hcond⟩ =>
    have h' : (i, w) ∈ s.Λ.ideal ∧ (i, w, u) ∈ s.Λ.rel ∧ (i, u) ∉ s.Λ.ideal :=
      of_decide_eq_true hcond
    have hu : u ∈ s.Λ.labels := (Finset.mem_sort _).mp (mem_listProd_iff.mp hmem_l).2
    let Λ' : Sequent n := ⟨s.Λ.rel, insert (i, u) s.Λ.ideal, s.Λ.gamma⟩
    let s' := s.stepNonGen Λ'
      (Sequent.subset_mk Finset.Subset.rfl (Finset.subset_insert _ _) Finset.Subset.rfl)
      (labels_eq_insert_ideal hu) s.sub_closed
    have hlt : s'.measure < s.measure :=
      s.stepNonGen_measure_lt _ _ _ _ (by
        simp only [SearchState.atomCount_def, Λ']
        have hc := card_insert_gt_of_not_mem h'.2.2; omega)
    let res := proveStateCert s'
    ⟨res.1, ⟨fun htrue ↦ by
       have hp : Provable n k Λ' := by simpa [s'] using res.2.1 htrue
       rcases (provable_iff n k Λ').mp hp with ⟨h, ⟨d⟩⟩
       exact (provable_iff n k s.Λ).mpr ⟨h + 1, ⟨.d3 i w u h'.2.1 h'.1 d⟩⟩,
     res.2.2⟩⟩
  | none =>
  -- 5. Bounded choice `(C_APC)`
  match hApc : (if _ : 0 < k then
      findFirst
        (fun p : Fin n × (Fin (k + 1) → ℕ) ↦
          decide (∀ m j : Fin (k + 1), m ≠ j → (p.1, p.2 m, p.2 j) ∉ s.Λ.rel))
        (listProd agents (piList labs (k + 1)))
    else none) with
  | some ⟨⟨i, w⟩, hmem_l, hcond⟩ =>
    have hk : 0 < k := by
      by_contra hnk; simp [hnk] at hApc
    have hmem_l' : (i, w) ∈ listProd agents (piList labs (k + 1)) := by
      simpa [hk] using hmem_l
    have hw_lab : ∀ r : Fin (k + 1), w r ∈ s.Λ.labels := fun r ↦
      (Finset.mem_sort _).mp (mem_piList_iff.mp (mem_listProd_iff.mp hmem_l').2 r)
    have hno : ∀ m j : Fin (k + 1), m ≠ j → (i, w m, w j) ∉ s.Λ.rel :=
      of_decide_eq_true (by simpa [hk] using hcond)
    let pairs : List (Fin (k + 1) × Fin (k + 1)) :=
      (listProd (List.finRange (k + 1)) (List.finRange (k + 1))).filter (fun p ↦ decide (p.1 < p.2))
    let nextSeq : Fin (k + 1) × Fin (k + 1) → Sequent n :=
      fun p ↦ ⟨insert (i, w p.1, w p.2) s.Λ.rel, s.Λ.ideal, s.Λ.gamma⟩
    let res := checkAllCert (k := k) (w₀ := w₀) (φ₀ := φ₀) nextSeq pairs fun p hp ↦
      have hlt_p : p.1 < p.2 := of_decide_eq_true (List.mem_filter.mp hp).2
      let s' := s.stepNonGen (nextSeq p)
        (Sequent.subset_mk (Finset.subset_insert _ _) Finset.Subset.rfl Finset.Subset.rfl)
        (labels_eq_insert_rel (hw_lab p.1) (hw_lab p.2)) s.sub_closed
      have hmeas : s'.measure < s.measure :=
        s.stepNonGen_measure_lt _ _ _ _ (by
          simp only [SearchState.atomCount_def, nextSeq]
          have hc := card_insert_gt_of_not_mem (hno p.1 p.2 (ne_of_lt hlt_p)); omega)
      let r := proveStateCert s'
      ⟨r.1, ⟨fun ht ↦ by simpa [s'] using r.2.1 ht, r.2.2⟩⟩
    ⟨res.1, ⟨fun htrue ↦ by
       have hall : ∀ m j : Fin (k + 1), m < j → Provable n k (nextSeq (m, j)) := fun m j hmj ↦
         res.2.1 htrue (m, j) (List.mem_filter.mpr
           ⟨mem_listProd_iff.mpr ⟨List.mem_finRange m, List.mem_finRange j⟩,
            decide_eq_true hmj⟩)
       have hex : ∀ m j : Fin (k + 1), (hmj : m < j) →
           ∃ h : ℕ, Nonempty (Derives n k (nextSeq (m, j)) h) :=
         fun m j hmj ↦ (provable_iff n k _).mp (hall m j hmj)
       let hs : ∀ m j : Fin (k + 1), m < j → ℕ := fun m j hmj ↦ Classical.choose (hex m j hmj)
       let d : ∀ m j : Fin (k + 1), (hmj : m < j) →
           Derives n k (nextSeq (m, j)) (hs m j hmj) :=
         fun m j hmj ↦ Classical.choice (Classical.choose_spec (hex m j hmj))
       exact (provable_iff n k s.Λ).mpr ⟨_, ⟨.apc hk i w hs d⟩⟩,
     res.2.2⟩⟩
  | none =>
  -- 6. Disjunction `(C_∨)`
  match hDis : findFirst
      (fun p : ℕ × Formula n ↦
        match p.2 with
        | .or φ ψ => decide ((p.1, .or φ ψ) ∈ s.Λ.gamma ∧
            ((p.1, φ) ∉ s.Λ.gamma ∨ (p.1, ψ) ∉ s.Λ.gamma))
        | _ => false)
      labSubfs with
  | some ⟨⟨w, χ⟩, hmem_l, hcond⟩ =>
    match hχ : χ with
    | .or φ ψ =>
      have h' : (w, .or φ ψ) ∈ s.Λ.gamma ∧ ((w, φ) ∉ s.Λ.gamma ∨ (w, ψ) ∉ s.Λ.gamma) :=
        of_decide_eq_true (by simpa [hχ] using hcond)
      have hw : w ∈ s.Λ.labels := (Finset.mem_sort _).mp (mem_listProd_iff.mp hmem_l).1
      have hsub_or : (Formula.or φ ψ).subformulas ⊆ φ₀.subformulas :=
        Formula.subformulas_sub (s.sub_closed h'.1)
      let Λ' : Sequent n := ⟨s.Λ.rel, s.Λ.ideal, insert (w, φ) (insert (w, ψ) s.Λ.gamma)⟩
      have hsub_cl : ∀ {u ξ}, (u, ξ) ∈ Λ'.gamma → ξ ∈ φ₀.subformulas :=
        sub_closed_insert2 s.sub_closed (hsub_or (by simp)) (hsub_or (by simp))
      let s' := s.stepNonGen Λ'
        (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
          ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
        (labels_eq_insert2_gamma hw) hsub_cl
      have hlt : s'.measure < s.measure :=
        s.stepNonGen_measure_lt _ _ _ hsub_cl (by
          simp only [SearchState.atomCount_def, Λ']
          have hc := card_insert2_gt_of_not_mem h'.2; omega)
      let res := proveStateCert s'
      ⟨res.1, ⟨fun htrue ↦ by
         have hp : Provable n k Λ' := by simpa [s'] using res.2.1 htrue
         rcases (provable_iff n k Λ').mp hp with ⟨h, ⟨d⟩⟩
         exact (provable_iff n k s.Λ).mpr ⟨h + 1, ⟨.disR w φ ψ h'.1 d⟩⟩,
       res.2.2⟩⟩
    | .var _ | .nvar _ | .and _ _ | .box _ | .dia _ | .agBox _ _ | .agDia _ _
    | .ought _ _ | .perm _ _ => by simp at hcond
  | none =>
  -- 7. Conjunction `(C_∧)`
  match hCon : findFirst
      (fun p : ℕ × Formula n ↦
        match p.2 with
        | .and φ ψ => decide ((p.1, .and φ ψ) ∈ s.Λ.gamma ∧
            (p.1, φ) ∉ s.Λ.gamma ∧ (p.1, ψ) ∉ s.Λ.gamma)
        | _ => false)
      labSubfs with
  | some ⟨⟨w, χ⟩, hmem_l, hcond⟩ =>
    match hχ : χ with
    | .and φ ψ =>
      have h' : (w, .and φ ψ) ∈ s.Λ.gamma ∧ (w, φ) ∉ s.Λ.gamma ∧ (w, ψ) ∉ s.Λ.gamma :=
        of_decide_eq_true (by simpa [hχ] using hcond)
      have hw : w ∈ s.Λ.labels := (Finset.mem_sort _).mp (mem_listProd_iff.mp hmem_l).1
      have hsub_and : (Formula.and φ ψ).subformulas ⊆ φ₀.subformulas :=
        Formula.subformulas_sub (s.sub_closed h'.1)
      let Λ₁ : Sequent n := ⟨s.Λ.rel, s.Λ.ideal, insert (w, φ) s.Λ.gamma⟩
      let Λ₂ : Sequent n := ⟨s.Λ.rel, s.Λ.ideal, insert (w, ψ) s.Λ.gamma⟩
      have hsub_cl₁ : ∀ {u ξ}, (u, ξ) ∈ Λ₁.gamma → ξ ∈ φ₀.subformulas :=
        sub_closed_insert s.sub_closed (hsub_and (by simp))
      have hsub_cl₂ : ∀ {u ξ}, (u, ξ) ∈ Λ₂.gamma → ξ ∈ φ₀.subformulas :=
        sub_closed_insert s.sub_closed (hsub_and (by simp))
      let s₁ := s.stepNonGen Λ₁
        (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _))
        (labels_eq_insert_gamma hw) hsub_cl₁
      let s₂ := s.stepNonGen Λ₂
        (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _))
        (labels_eq_insert_gamma hw) hsub_cl₂
      have hlt₁ : s₁.measure < s.measure :=
        s.stepNonGen_measure_lt _ _ _ hsub_cl₁ (by
          simp only [SearchState.atomCount_def, Λ₁]
          have hc := card_insert_gt_of_not_mem h'.2.1; omega)
      have hlt₂ : s₂.measure < s.measure :=
        s.stepNonGen_measure_lt _ _ _ hsub_cl₂ (by
          simp only [SearchState.atomCount_def, Λ₂]
          have hc := card_insert_gt_of_not_mem h'.2.2; omega)
      match proveStateCert s₁ with
      | ⟨false, ⟨_, hfalse₁⟩⟩ => ⟨false, ⟨fun h ↦ (by cases h), hfalse₁⟩⟩
      | ⟨true, ⟨htrue₁, _⟩⟩ =>
        match proveStateCert s₂ with
        | ⟨false, ⟨_, hfalse₂⟩⟩ => ⟨false, ⟨fun h ↦ (by cases h), hfalse₂⟩⟩
        | ⟨true, ⟨htrue₂, _⟩⟩ =>
          ⟨true, ⟨fun _ ↦ by
            have hp₁ : Provable n k Λ₁ := by simpa [s₁] using htrue₁ rfl
            have hp₂ : Provable n k Λ₂ := by simpa [s₂] using htrue₂ rfl
            rcases (provable_iff n k Λ₁).mp hp₁ with ⟨h₁, ⟨d₁⟩⟩
            rcases (provable_iff n k Λ₂).mp hp₂ with ⟨h₂, ⟨d₂⟩⟩
            exact (provable_iff n k s.Λ).mpr ⟨max h₁ h₂ + 1, ⟨.conR w φ ψ h'.1 d₁ d₂⟩⟩,
           fun h ↦ (by cases h)⟩⟩
    | .var _ | .nvar _ | .or _ _ | .box _ | .dia _ | .agBox _ _ | .agDia _ _
    | .ought _ _ | .perm _ _ => by simp at hcond
  | none =>
  -- 8. Diamond `(C_◇)`
  match hDia : findFirst
      (fun p : (ℕ × Formula n) × ℕ ↦
        match p.1.2 with
        | .dia φ => decide ((p.1.1, .dia φ) ∈ s.Λ.gamma ∧ (p.2, φ) ∉ s.Λ.gamma)
        | _ => false)
      (listProd labSubfs labs) with
  | some ⟨⟨⟨w, χ⟩, u⟩, hmem_l, hcond⟩ =>
    match hχ : χ with
    | .dia φ =>
      have h' : (w, .dia φ) ∈ s.Λ.gamma ∧ (u, φ) ∉ s.Λ.gamma :=
        of_decide_eq_true (by simpa [hχ] using hcond)
      have hu : u ∈ s.Λ.labels := (Finset.mem_sort _).mp (mem_listProd_iff.mp hmem_l).2
      have hsub_d : (Formula.dia φ).subformulas ⊆ φ₀.subformulas :=
        Formula.subformulas_sub (s.sub_closed h'.1)
      let Λ' : Sequent n := ⟨s.Λ.rel, s.Λ.ideal, insert (u, φ) s.Λ.gamma⟩
      have hsub_cl : ∀ {x ξ}, (x, ξ) ∈ Λ'.gamma → ξ ∈ φ₀.subformulas :=
        sub_closed_insert s.sub_closed (hsub_d (by simp))
      let s' := s.stepNonGen Λ'
        (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _))
        (labels_eq_insert_gamma hu) hsub_cl
      have hlt : s'.measure < s.measure :=
        s.stepNonGen_measure_lt _ _ _ hsub_cl (by
          simp only [SearchState.atomCount_def, Λ']
          have hc := card_insert_gt_of_not_mem h'.2; omega)
      let res := proveStateCert s'
      ⟨res.1, ⟨fun htrue ↦ by
         have hp : Provable n k Λ' := by simpa [s'] using res.2.1 htrue
         rcases (provable_iff n k Λ').mp hp with ⟨h, ⟨d⟩⟩
         exact (provable_iff n k s.Λ).mpr ⟨h + 1, ⟨.diaR w u φ h'.1 d⟩⟩,
       res.2.2⟩⟩
    | .var _ | .nvar _ | .or _ _ | .and _ _ | .box _ | .agBox _ _ | .agDia _ _
    | .ought _ _ | .perm _ _ => by simp at hcond
  | none =>
  -- 9. Agent diamond `(C_⟨i⟩)` via `⟨i⟩_LC`
  match hAgDia : findFirst
      (fun p : (ℕ × Formula n) × ℕ ↦
        match p.1.2 with
        | .agDia i φ => decide ((p.1.1, .agDia i φ) ∈ s.Λ.gamma ∧ (i, p.1.1, p.2) ∈ s.Λ.rel ∧
            ((p.2, φ) ∉ s.Λ.gamma ∨ (p.2, .agDia i φ) ∉ s.Λ.gamma))
        | _ => false)
      (listProd labSubfs labs) with
  | some ⟨⟨⟨w, χ⟩, u⟩, hmem_l, hcond⟩ =>
    match hχ : χ with
    | .agDia i φ =>
      have h' : (w, .agDia i φ) ∈ s.Λ.gamma ∧ (i, w, u) ∈ s.Λ.rel ∧
          ((u, φ) ∉ s.Λ.gamma ∨ (u, .agDia i φ) ∉ s.Λ.gamma) :=
        of_decide_eq_true (by simpa [hχ] using hcond)
      have hu : u ∈ s.Λ.labels := (Finset.mem_sort _).mp (mem_listProd_iff.mp hmem_l).2
      have hsub_ad : (Formula.agDia i φ).subformulas ⊆ φ₀.subformulas :=
        Formula.subformulas_sub (s.sub_closed h'.1)
      let Λ' : Sequent n :=
        ⟨s.Λ.rel, s.Λ.ideal, insert (u, .agDia i φ) (insert (u, φ) s.Λ.gamma)⟩
      have hsub_cl : ∀ {x ξ}, (x, ξ) ∈ Λ'.gamma → ξ ∈ φ₀.subformulas :=
        sub_closed_insert2 s.sub_closed (s.sub_closed h'.1) (hsub_ad (by simp))
      let s' := s.stepNonGen Λ'
        (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
          ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
        (labels_eq_insert2_gamma hu) hsub_cl
      have hlt : s'.measure < s.measure :=
        s.stepNonGen_measure_lt _ _ _ hsub_cl (by
          simp only [SearchState.atomCount_def, Λ']
          have hc := card_insert2_gt_of_not_mem h'.2.2.symm; omega)
      let res := proveStateCert s'
      ⟨res.1, ⟨fun htrue ↦
         provable_stitdialc_of_mem h'.2.1 h'.1 (by simpa [s'] using res.2.1 htrue),
       res.2.2⟩⟩
    | .var _ | .nvar _ | .or _ _ | .and _ _ | .box _ | .dia _ | .agBox _ _
    | .ought _ _ | .perm _ _ => by simp at hcond
  | none =>
  -- 10. Permission `(C_⟐)`
  match hPerm : findFirst
      (fun p : (ℕ × Formula n) × ℕ ↦
        match p.1.2 with
        | .perm i φ => decide ((p.1.1, .perm i φ) ∈ s.Λ.gamma ∧ (i, p.2) ∈ s.Λ.ideal ∧
            (p.2, φ) ∉ s.Λ.gamma)
        | _ => false)
      (listProd labSubfs labs) with
  | some ⟨⟨⟨w, χ⟩, u⟩, hmem_l, hcond⟩ =>
    match hχ : χ with
    | .perm i φ =>
      have h' : (w, .perm i φ) ∈ s.Λ.gamma ∧ (i, u) ∈ s.Λ.ideal ∧ (u, φ) ∉ s.Λ.gamma :=
        of_decide_eq_true (by simpa [hχ] using hcond)
      have hu : u ∈ s.Λ.labels := (Finset.mem_sort _).mp (mem_listProd_iff.mp hmem_l).2
      have hsub_p : (Formula.perm i φ).subformulas ⊆ φ₀.subformulas :=
        Formula.subformulas_sub (s.sub_closed h'.1)
      let Λ' : Sequent n := ⟨s.Λ.rel, s.Λ.ideal, insert (u, φ) s.Λ.gamma⟩
      have hsub_cl : ∀ {x ξ}, (x, ξ) ∈ Λ'.gamma → ξ ∈ φ₀.subformulas :=
        sub_closed_insert s.sub_closed (hsub_p (by simp))
      let s' := s.stepNonGen Λ'
        (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _))
        (labels_eq_insert_gamma hu) hsub_cl
      have hlt : s'.measure < s.measure :=
        s.stepNonGen_measure_lt _ _ _ hsub_cl (by
          simp only [SearchState.atomCount_def, Λ']
          have hc := card_insert_gt_of_not_mem h'.2.2; omega)
      let res := proveStateCert s'
      ⟨res.1, ⟨fun htrue ↦ by
         have hp : Provable n k Λ' := by simpa [s'] using res.2.1 htrue
         rcases (provable_iff n k Λ').mp hp with ⟨h, ⟨d⟩⟩
         exact (provable_iff n k s.Λ).mpr ⟨h + 1, ⟨.permR i w u φ h'.2.1 h'.1 d⟩⟩,
       res.2.2⟩⟩
    | .var _ | .nvar _ | .or _ _ | .and _ _ | .box _ | .dia _ | .agBox _ _
    | .agDia _ _ | .ought _ _ => by simp at hcond
  | none =>
  -- 11. Generating `(C_□)` (repaired)
  match hBox : findFirst
      (fun p : ℕ × Formula n ↦
        match p.2 with
        | .box φ => decide ((p.1, .box φ) ∈ s.Λ.gamma ∧
            ∀ u ∈ s.Λ.labels, decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true →
              (u, φ) ∉ s.Λ.gamma)
        | _ => false)
      labSubfs with
  | some ⟨⟨w, χ⟩, _, hcond⟩ =>
    match hχ : χ with
    | .box φ =>
      have h' : (w, .box φ) ∈ s.Λ.gamma ∧
          ∀ u ∈ s.Λ.labels, decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true →
            (u, φ) ∉ s.Λ.gamma :=
        of_decide_eq_true (by simpa [hχ] using hcond)
      have hφ_sub : φ ∈ φ₀.subformulas :=
        Formula.subformulas_sub (s.sub_closed h'.1) (by simp)
      let v : ℕ := s.Λ.fresh
      have hv : v ∉ s.Λ.labels := s.Λ.fresh_not_mem_labels
      have hv_ioa : v ∉ s.ioa := fun hm ↦ hv (s.ioa_sub hm)
      let Λ' : Sequent n := ⟨s.Λ.rel, s.Λ.ideal, insert (v, φ) s.Λ.gamma⟩
      have hno_dup : ∀ u ∈ s.T.vertices, u ≠ w₀ → s.T.parent u = some w₀ →
          s.childKey u ≠ some (.box φ) := fun u hu _ hpar hck ↦ by
        have hwit := ((childWitness_box w₀ s.Λ w₀ u φ).mp
          (s.child_witness u hu w₀ (.box φ) hpar hck)).2
        have hact := root_child_activeUnblocked s hu hpar
        exact h'.2 u (s.verts_sub hu)
          ((decideActiveUnblocked_eq_true_iff s.isTree).mpr hact) hwit
      have hsub_cl : ∀ {x ξ}, (x, ξ) ∈ Λ'.gamma → ξ ∈ φ₀.subformulas :=
        sub_closed_insert s.sub_closed hφ_sub
      let s' := s.stepAddChild Λ' w₀ v (.box φ) s.root_mem_verts
        (by have hr := unblocked_root s.Λ s.T; rwa [s.root_eq] at hr)
        hv hv_ioa (mem_childKeySet_box hφ_sub) hno_dup
        (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl (Finset.subset_insert _ _))
        hsub_cl
        (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, Finset.mem_insert_self _ _⟩))))
        (fun x hx ↦ mem_labels_insert_gamma.mp hx)
        ((childWitness_box w₀ Λ' w₀ v φ).mpr ⟨rfl, Finset.mem_insert_self _ _⟩)
      have hlt : s'.measure < s.measure := s.stepAddChild_measure_lt (hsub_cl := hsub_cl) ..
      let res := proveStateCert s'
      ⟨res.1, ⟨fun htrue ↦ by
         have hp : Provable n k Λ' := by simpa [s'] using res.2.1 htrue
         rcases (provable_iff n k Λ').mp hp with ⟨h, ⟨d⟩⟩
         exact (provable_iff n k s.Λ).mpr ⟨h + 1, ⟨.boxR w v φ h'.1 hv d⟩⟩,
       res.2.2⟩⟩
    | .var _ | .nvar _ | .or _ _ | .and _ _ | .dia _ | .agBox _ _ | .agDia _ _
    | .ought _ _ | .perm _ _ => by simp at hcond
  | none =>
  -- 12. Generating `(C_⊗)` (repaired)
  match hOi : findFirst
      (fun p : ℕ × Formula n ↦
        match p.2 with
        | .ought i φ => decide ((p.1, .ought i φ) ∈ s.Λ.gamma ∧
            ∀ u ∈ s.Λ.labels, decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true →
              (i, u) ∈ s.Λ.ideal → (u, φ) ∉ s.Λ.gamma)
        | _ => false)
      labSubfs with
  | some ⟨⟨w, χ⟩, _, hcond⟩ =>
    match hχ : χ with
    | .ought i φ =>
      have h' : (w, .ought i φ) ∈ s.Λ.gamma ∧
          ∀ u ∈ s.Λ.labels, decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true →
            (i, u) ∈ s.Λ.ideal → (u, φ) ∉ s.Λ.gamma :=
        of_decide_eq_true (by simpa [hχ] using hcond)
      have hφ_sub : φ ∈ φ₀.subformulas :=
        Formula.subformulas_sub (s.sub_closed h'.1) (by simp)
      let v : ℕ := s.Λ.fresh
      have hv : v ∉ s.Λ.labels := s.Λ.fresh_not_mem_labels
      have hv_ioa : v ∉ s.ioa := fun hm ↦ hv (s.ioa_sub hm)
      let Λ' : Sequent n := ⟨s.Λ.rel, insert (i, v) s.Λ.ideal, insert (v, φ) s.Λ.gamma⟩
      have hno_dup : ∀ u ∈ s.T.vertices, u ≠ w₀ → s.T.parent u = some w₀ →
          s.childKey u ≠ some (.ought i φ) := fun u hu _ hpar hck ↦ by
        have hwit := (childWitness_ought w₀ s.Λ w₀ u i φ).mp
          (s.child_witness u hu w₀ (.ought i φ) hpar hck)
        have hact := root_child_activeUnblocked s hu hpar
        exact h'.2 u (s.verts_sub hu)
          ((decideActiveUnblocked_eq_true_iff s.isTree).mpr hact) hwit.2.1 hwit.2.2
      have hsub_cl : ∀ {x ξ}, (x, ξ) ∈ Λ'.gamma → ξ ∈ φ₀.subformulas :=
        sub_closed_insert s.sub_closed hφ_sub
      let s' := s.stepAddChild Λ' w₀ v (.ought i φ) s.root_mem_verts
        (by have hr := unblocked_root s.Λ s.T; rwa [s.root_eq] at hr)
        hv hv_ioa (mem_childKeySet_ought i hφ_sub) hno_dup
        (Sequent.subset_mk Finset.Subset.rfl (Finset.subset_insert _ _) (Finset.subset_insert _ _))
        hsub_cl
        (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, Finset.mem_insert_self _ _⟩))))
        (fun x hx ↦ by
          rcases mem_labels_insert_gamma.mp hx with rfl | hx
          · exact Or.inl rfl
          · exact mem_labels_insert_ideal.mp hx)
        ((childWitness_ought w₀ Λ' w₀ v i φ).mpr
          ⟨rfl, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩)
      have hlt : s'.measure < s.measure := s.stepAddChild_measure_lt (hsub_cl := hsub_cl) ..
      let res := proveStateCert s'
      ⟨res.1, ⟨fun htrue ↦ by
         have hp : Provable n k Λ' := by simpa [s'] using res.2.1 htrue
         rcases (provable_iff n k Λ').mp hp with ⟨h, ⟨d⟩⟩
         exact (provable_iff n k s.Λ).mpr ⟨h + 1, ⟨.oughtR i w v φ h'.1 hv d⟩⟩,
       res.2.2⟩⟩
    | .var _ | .nvar _ | .or _ _ | .and _ _ | .box _ | .dia _ | .agBox _ _
    | .agDia _ _ | .perm _ _ => by simp at hcond
  | none =>
  -- 13. Generating `(C_D2)` (repaired)
  match hD2 : findFirst
      (fun i : Fin n ↦
        decide (∀ u ∈ s.Λ.labels, decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true →
          (i, u) ∉ s.Λ.ideal))
      agents with
  | some ⟨i, _, hcond⟩ =>
    have hno : ∀ u ∈ s.Λ.labels, decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true →
        (i, u) ∉ s.Λ.ideal := of_decide_eq_true hcond
    let v : ℕ := s.Λ.fresh
    have hv : v ∉ s.Λ.labels := s.Λ.fresh_not_mem_labels
    have hv_ioa : v ∉ s.ioa := fun hm ↦ hv (s.ioa_sub hm)
    let Λ' : Sequent n := ⟨s.Λ.rel, insert (i, v) s.Λ.ideal, s.Λ.gamma⟩
    have hno_dup : ∀ u ∈ s.T.vertices, u ≠ w₀ → s.T.parent u = some w₀ →
        s.childKey u ≠ some (.d2 i) := fun u hu _ hpar hck ↦ by
      have hwit := ((childWitness_d2 w₀ s.Λ w₀ u i).mp
        (s.child_witness u hu w₀ (.d2 i) hpar hck)).2
      have hact := root_child_activeUnblocked s hu hpar
      exact hno u (s.verts_sub hu)
        ((decideActiveUnblocked_eq_true_iff s.isTree).mpr hact) hwit
    let s' := s.stepAddChild Λ' w₀ v (.d2 i) s.root_mem_verts
      (by have hr := unblocked_root s.Λ s.T; rwa [s.root_eq] at hr)
      hv hv_ioa (mem_childKeySet_d2 i) hno_dup
      (Sequent.subset_mk Finset.Subset.rfl (Finset.subset_insert _ _) Finset.Subset.rfl)
      s.sub_closed
      (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, Finset.mem_insert_self _ _⟩))))
      (fun x hx ↦ mem_labels_insert_ideal.mp hx)
      ((childWitness_d2 w₀ Λ' w₀ v i).mpr ⟨rfl, Finset.mem_insert_self _ _⟩)
    have hlt : s'.measure < s.measure := s.stepAddChild_measure_lt ..
    let res := proveStateCert s'
    ⟨res.1, ⟨fun htrue ↦ by
       have hp : Provable n k Λ' := by simpa [s'] using res.2.1 htrue
       rcases (provable_iff n k Λ').mp hp with ⟨h, ⟨d⟩⟩
       exact (provable_iff n k s.Λ).mpr ⟨h + 1, ⟨.d2 i v hv d⟩⟩,
     res.2.2⟩⟩
  | none =>
  -- 14. Generating `(C_[i])` (repaired; uses `agBoxR` for tree labels and `[i]_LC` for `Ioa^T`)
  match hAgBox : findFirst
      (fun p : ℕ × Formula n ↦
        match p.2 with
        | .agBox i φ => decide (decideActiveUnblocked s.Λ s.T s.ioa s.anchor p.1 = true ∧
            (p.1, .agBox i φ) ∈ s.Λ.gamma ∧
            ∀ u ∈ s.Λ.labels, decideEligibleAgBoxTarget s.Λ s.T s.ioa s.anchor u = true →
              (i, p.1, u) ∈ s.Λ.rel → (u, φ) ∉ s.Λ.gamma)
        | _ => false)
      labSubfs with
  | some ⟨⟨w, χ⟩, _, hcond⟩ =>
    match hχ : χ with
    | .agBox i φ =>
      have h' : decideActiveUnblocked s.Λ s.T s.ioa s.anchor w = true ∧
          (w, .agBox i φ) ∈ s.Λ.gamma ∧
          ∀ u ∈ s.Λ.labels, decideEligibleAgBoxTarget s.Λ s.T s.ioa s.anchor u = true →
            (i, w, u) ∈ s.Λ.rel → (u, φ) ∉ s.Λ.gamma :=
        of_decide_eq_true (by simpa [hχ] using hcond)
      have hw_act : IsActiveUnblocked s.Λ s.T s.ioa s.anchor w :=
        (decideActiveUnblocked_eq_true_iff s.isTree).mp h'.1
      have hw_act' := (isActiveUnblocked_iff s.Λ s.T s.ioa s.anchor w).mp hw_act
      have hφ_sub : φ ∈ φ₀.subformulas :=
        Formula.subformulas_sub (s.sub_closed h'.2.1) (by simp)
      let v : ℕ := s.Λ.fresh
      have hv : v ∉ s.Λ.labels := s.Λ.fresh_not_mem_labels
      have hv_ioa : v ∉ s.ioa := fun hm ↦ hv (s.ioa_sub hm)
      if hw_ioa : w ∈ s.ioa then
        let p : ℕ := s.anchor w i
        have hp_mem : p ∈ s.T.vertices ∧ (i, p, w) ∈ s.Λ.rel := s.anchor_mem w hw_ioa i
        have hp_unb : Unblocked s.Λ s.T p := by
          have h1 := hw_act'.2; simp only [hw_ioa, ↓reduceIte] at h1; exact h1 i
        let Λ' : Sequent n := ⟨insert (i, p, v) s.Λ.rel, s.Λ.ideal, insert (v, φ) s.Λ.gamma⟩
        have hno_dup : ∀ u ∈ s.T.vertices, u ≠ w₀ → s.T.parent u = some p →
            s.childKey u ≠ some (.agBox i φ) := fun u hu _ hpar hck ↦ by
          have hwit := (childWitness_agBox w₀ s.Λ p u i φ).mp
            (s.child_witness u hu p (.agBox i φ) hpar hck)
          have helig := s.child_of_unblocked_eligible hp_unb hu hpar
          have heuc_none := findFirst_eq_none hEuc ((i, p), (w, u)) (mem_listProd_iff.mpr
            ⟨mem_listProd_iff.mpr ⟨List.mem_finRange i, (Finset.mem_sort _).mpr
                (s.verts_sub hp_mem.1)⟩,
             mem_listProd_iff.mpr ⟨(Finset.mem_sort _).mpr hw_act'.1,
                (Finset.mem_sort _).mpr (s.verts_sub hu)⟩⟩)
          have hwu : (i, w, u) ∈ s.Λ.rel := by
            by_contra hnot_wu
            have htrue : decide ((i, p, w) ∈ s.Λ.rel ∧ (i, p, u) ∈ s.Λ.rel ∧
                (i, w, u) ∉ s.Λ.rel) = true := decide_eq_true ⟨hp_mem.2, hwit.1, hnot_wu⟩
            rw [htrue] at heuc_none; cases heuc_none
          exact h'.2.2 u (s.verts_sub hu)
            ((decideEligibleAgBoxTarget_eq_true_iff s.isTree).mpr helig) hwu hwit.2
        have hsub_cl : ∀ {x ξ}, (x, ξ) ∈ Λ'.gamma → ξ ∈ φ₀.subformulas :=
          sub_closed_insert s.sub_closed hφ_sub
        let s' := s.stepAddChild Λ' p v (.agBox i φ) hp_mem.1 hp_unb hv hv_ioa
          (mem_childKeySet_agBox i hφ_sub) hno_dup
          (Sequent.subset_mk (Finset.subset_insert _ _) Finset.Subset.rfl
            (Finset.subset_insert _ _))
          hsub_cl
          (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, Finset.mem_insert_self _ _⟩))))
          (fun x hx ↦ by
            rcases mem_labels_insert_gamma.mp hx with rfl | hx
            · exact Or.inl rfl
            · rcases mem_labels_insert_rel.mp hx with rfl | rfl | hx
              · exact Or.inr (s.verts_sub hp_mem.1)
              · exact Or.inl rfl
              · exact Or.inr hx)
          ((childWitness_agBox w₀ Λ' p v i φ).mpr
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩)
        have hlt : s'.measure < s.measure := s.stepAddChild_measure_lt (hsub_cl := hsub_cl) ..
        let res := proveStateCert s'
        ⟨res.1, ⟨fun htrue ↦
           provable_stitlc_of_mem hp_mem.2 h'.2.1 hv (by simpa [s'] using res.2.1 htrue),
         res.2.2⟩⟩
      else
        have hw_vert : w ∈ s.T.vertices := s.verts_cov w hw_act'.1 hw_ioa
        have hw_unb : Unblocked s.Λ s.T w := by simpa [hw_ioa] using hw_act'.2
        let Λ' : Sequent n := ⟨insert (i, w, v) s.Λ.rel, s.Λ.ideal, insert (v, φ) s.Λ.gamma⟩
        have hno_dup : ∀ u ∈ s.T.vertices, u ≠ w₀ → s.T.parent u = some w →
            s.childKey u ≠ some (.agBox i φ) := fun u hu _ hpar hck ↦ by
          have hwit := (childWitness_agBox w₀ s.Λ w u i φ).mp
            (s.child_witness u hu w (.agBox i φ) hpar hck)
          have helig := s.child_of_unblocked_eligible hw_unb hu hpar
          exact h'.2.2 u (s.verts_sub hu)
            ((decideEligibleAgBoxTarget_eq_true_iff s.isTree).mpr helig) hwit.1 hwit.2
        have hsub_cl : ∀ {x ξ}, (x, ξ) ∈ Λ'.gamma → ξ ∈ φ₀.subformulas :=
          sub_closed_insert s.sub_closed hφ_sub
        let s' := s.stepAddChild Λ' w v (.agBox i φ) hw_vert hw_unb hv hv_ioa
          (mem_childKeySet_agBox i hφ_sub) hno_dup
          (Sequent.subset_mk (Finset.subset_insert _ _) Finset.Subset.rfl
            (Finset.subset_insert _ _))
          hsub_cl
          (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, Finset.mem_insert_self _ _⟩))))
          (fun x hx ↦ by
            rcases mem_labels_insert_gamma.mp hx with rfl | hx
            · exact Or.inl rfl
            · rcases mem_labels_insert_rel.mp hx with rfl | rfl | hx
              · exact Or.inr hw_act'.1
              · exact Or.inl rfl
              · exact Or.inr hx)
          ((childWitness_agBox w₀ Λ' w v i φ).mpr
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩)
        have hlt : s'.measure < s.measure := s.stepAddChild_measure_lt (hsub_cl := hsub_cl) ..
        let res := proveStateCert s'
        ⟨res.1, ⟨fun htrue ↦ by
           have hp : Provable n k Λ' := by simpa [s'] using res.2.1 htrue
           rcases (provable_iff n k Λ').mp hp with ⟨h, ⟨d⟩⟩
           exact (provable_iff n k s.Λ).mpr ⟨h + 1, ⟨.agBoxR i w v φ h'.2.1 hv d⟩⟩,
         res.2.2⟩⟩
    | .var _ | .nvar _ | .or _ _ | .and _ _ | .box _ | .dia _ | .agDia _ _
    | .ought _ _ | .perm _ _ => by simp at hcond
  | none =>
  -- 15. Generating `RepIoaSatisfied` (`IOA` on tree-anchor tuples)
  let actLabs : List ℕ :=
    labs.filter (fun x ↦ decideActiveUnblocked s.Λ s.T s.ioa s.anchor x)
  match hIoa : findFirst
      (fun w : Fin n → ℕ ↦
        decide (∀ u ∈ s.Λ.labels, decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true →
          ¬ ∀ i : Fin n, u ∈ riComponent s.Λ.rel s.Λ.labels i (w i)))
      (piList actLabs n) with
  | some ⟨w, hmem_l, hcond⟩ =>
    have hw_act : ∀ i : Fin n, IsActiveUnblocked s.Λ s.T s.ioa s.anchor (w i) := fun i ↦ by
      have hi := List.mem_filter.mp (mem_piList_iff.mp hmem_l i)
      exact (decideActiveUnblocked_eq_true_iff s.isTree).mp hi.2
    have hno : ∀ u ∈ s.Λ.labels, decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true →
        ¬ ∀ i : Fin n, u ∈ riComponent s.Λ.rel s.Λ.labels i (w i) := of_decide_eq_true hcond
    have hn : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0
      exact hno w₀ (s.verts_sub s.root_mem_verts)
        ((decideActiveUnblocked_eq_true_iff s.isTree).mpr s.root_activeUnblocked)
        (fun i ↦ Fin.elim0 i)
    let w' : Fin n → ℕ := fun i ↦ if w i ∈ s.ioa then s.anchor (w i) i else w i
    have hw'_vert : ∀ i : Fin n, w' i ∈ s.T.vertices := fun i ↦ by
      dsimp only [w']
      split_ifs with hi
      · exact (s.anchor_mem (w i) hi i).1
      · exact s.verts_cov (w i) ((isActiveUnblocked_iff ..).mp (hw_act i)).1 hi
    have hw'_unb : ∀ i : Fin n, Unblocked s.Λ s.T (w' i) := fun i ↦ by
      have hi := ((isActiveUnblocked_iff ..).mp (hw_act i)).2
      dsimp only [w']
      split_ifs with hmem
      · simp only [hmem, ↓reduceIte] at hi; exact hi i
      · simp only [hmem, ↓reduceIte] at hi; exact hi
    have hw'_path : ∀ i : Fin n, RiPath s.Λ.rel i (w i) (w' i) := fun i ↦ by
      dsimp only [w']
      split_ifs with hi
      · exact riPath_symm (riPath_step (s.anchor_mem (w i) hi i).2)
      · exact riPath_refl _ _ _
    have hno_dup : ∀ z ∈ s.ioa, s.anchor z ≠ w' := fun z hz heq ↦ by
      have hz_act : IsActiveUnblocked s.Λ s.T s.ioa s.anchor z := by
        rw [isActiveUnblocked_iff]
        exact ⟨s.ioa_sub hz, by simp [hz, heq, hw'_unb]⟩
      refine hno z (s.ioa_sub hz) ((decideActiveUnblocked_eq_true_iff s.isTree).mpr hz_act) ?_
      intro i
      rw [mem_riComponent_iff ((isActiveUnblocked_iff ..).mp (hw_act i)).1]
      have hrel : (i, w' i, z) ∈ s.Λ.rel := by
        have hm := (s.anchor_mem z hz i).2; rwa [heq] at hm
      exact riPath_trans (hw'_path i) (riPath_step hrel)
    let s' := s.stepAddIoa hn w' hw'_vert hno_dup
    have hlt : s'.measure < s.measure := s.stepAddIoa_measure_lt hn w' hw'_vert hno_dup
    let res := proveStateCert s'
    ⟨res.1, ⟨fun htrue ↦ by
       have hp : Provable n k
           ⟨s.Λ.rel ∪ ioaAtoms w' (ioaOpStepLabel (s.Λ, s.ioa)), s.Λ.ideal, s.Λ.gamma⟩ := by
         simpa [s'] using res.2.1 htrue
       rcases (provable_iff n k _).mp hp with ⟨h, ⟨d⟩⟩
       exact (provable_iff n k s.Λ).mpr
         ⟨h + 1, ⟨.ioa w' (ioaOpStepLabel (s.Λ, s.ioa))
           (ioaOpStepLabel_not_mem_labels (s.Λ, s.ioa)) d⟩⟩,
     res.2.2⟩⟩
  | none =>
  -- All 15 saturation conditions hold: `s` is repaired-stable!
  ⟨false, ⟨fun h ↦ (by cases h), fun _ ↦ ⟨s, {
    id := by
      rw [satCId_iff]
      intro w hw φ hmem hneg
      have hnone := findFirst_eq_none hId (w, φ) (mem_listProd_iff.mpr
        ⟨(Finset.mem_sort _).mpr hw, Formula.mem_subformulaList_iff.mpr (s.sub_closed hmem)⟩)
      have htrue : decide ((w, φ) ∈ s.Λ.gamma ∧ (w, φ.neg) ∈ s.Λ.gamma) = true :=
        decide_eq_true ⟨hmem, hneg⟩
      rw [htrue] at hnone; cases hnone
    dis := by
      rw [satCDis_iff]
      intro w hw φ ψ hmem
      by_contra hnot
      rw [not_and_or] at hnot
      have hnone := findFirst_eq_none hDis (w, .or φ ψ) (mem_listProd_iff.mpr
        ⟨(Finset.mem_sort _).mpr hw, Formula.mem_subformulaList_iff.mpr (s.sub_closed hmem)⟩)
      have htrue : decide ((w, .or φ ψ) ∈ s.Λ.gamma ∧
          ((w, φ) ∉ s.Λ.gamma ∨ (w, ψ) ∉ s.Λ.gamma)) = true := decide_eq_true ⟨hmem, hnot⟩
      simp only [htrue] at hnone; cases hnone
    con := by
      rw [satCCon_iff]
      intro w hw φ ψ hmem
      by_contra hnot
      rw [not_or] at hnot
      have hnone := findFirst_eq_none hCon (w, .and φ ψ) (mem_listProd_iff.mpr
        ⟨(Finset.mem_sort _).mpr hw, Formula.mem_subformulaList_iff.mpr (s.sub_closed hmem)⟩)
      have htrue : decide ((w, .and φ ψ) ∈ s.Λ.gamma ∧
          (w, φ) ∉ s.Λ.gamma ∧ (w, ψ) ∉ s.Λ.gamma) = true := decide_eq_true ⟨hmem, hnot⟩
      simp only [htrue] at hnone; cases hnone
    dia := by
      rw [satCDia_iff]
      intro w hw u hu φ hmem
      by_contra hnot
      have hnone := findFirst_eq_none hDia ((w, .dia φ), u) (mem_listProd_iff.mpr
        ⟨mem_listProd_iff.mpr ⟨(Finset.mem_sort _).mpr hw,
            Formula.mem_subformulaList_iff.mpr (s.sub_closed hmem)⟩,
         (Finset.mem_sort _).mpr hu⟩)
      have htrue : decide ((w, .dia φ) ∈ s.Λ.gamma ∧ (u, φ) ∉ s.Λ.gamma) = true :=
        decide_eq_true ⟨hmem, hnot⟩
      simp only [htrue] at hnone; cases hnone
    box := by
      rw [satCBoxRep_iff]
      intro w hw φ hmem
      by_contra hnot
      push Not at hnot
      have hnone := findFirst_eq_none hBox (w, .box φ) (mem_listProd_iff.mpr
        ⟨(Finset.mem_sort _).mpr hw, Formula.mem_subformulaList_iff.mpr (s.sub_closed hmem)⟩)
      have htrue : decide ((w, .box φ) ∈ s.Λ.gamma ∧
          ∀ u ∈ s.Λ.labels, decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true →
            (u, φ) ∉ s.Λ.gamma) = true :=
        decide_eq_true ⟨hmem, fun u _ hu ↦
          hnot u ((decideActiveUnblocked_eq_true_iff s.isTree).mp hu)⟩
      simp only [htrue] at hnone; cases hnone
    agDia := by
      rw [satCAgDia_iff]
      intro w hw u hu i φ hmem hrel
      by_contra hnot
      rw [not_and_or] at hnot
      have hnone := findFirst_eq_none hAgDia ((w, .agDia i φ), u) (mem_listProd_iff.mpr
        ⟨mem_listProd_iff.mpr ⟨(Finset.mem_sort _).mpr hw,
            Formula.mem_subformulaList_iff.mpr (s.sub_closed hmem)⟩,
         (Finset.mem_sort _).mpr hu⟩)
      have htrue : decide ((w, .agDia i φ) ∈ s.Λ.gamma ∧ (i, w, u) ∈ s.Λ.rel ∧
          ((u, φ) ∉ s.Λ.gamma ∨ (u, .agDia i φ) ∉ s.Λ.gamma)) = true :=
        decide_eq_true ⟨hmem, hrel, hnot⟩
      simp only [htrue] at hnone; cases hnone
    agBox := by
      rw [satCAgBoxRep_iff]
      intro w hw i φ hmem
      by_contra hnot
      push Not at hnot
      have hw_lab : w ∈ s.Λ.labels := ((isActiveUnblocked_iff ..).mp hw).1
      have hnone := findFirst_eq_none hAgBox (w, .agBox i φ) (mem_listProd_iff.mpr
        ⟨(Finset.mem_sort _).mpr hw_lab, Formula.mem_subformulaList_iff.mpr (s.sub_closed hmem)⟩)
      have htrue : decide (decideActiveUnblocked s.Λ s.T s.ioa s.anchor w = true ∧
          (w, .agBox i φ) ∈ s.Λ.gamma ∧
          ∀ u ∈ s.Λ.labels, decideEligibleAgBoxTarget s.Λ s.T s.ioa s.anchor u = true →
            (i, w, u) ∈ s.Λ.rel → (u, φ) ∉ s.Λ.gamma) = true :=
        decide_eq_true ⟨(decideActiveUnblocked_eq_true_iff s.isTree).mpr hw, hmem,
          fun u _ hu hrel ↦ hnot u ((decideEligibleAgBoxTarget_eq_true_iff s.isTree).mp hu) hrel⟩
      simp only [htrue] at hnone; cases hnone
    ref := by
      rw [satCRef_iff]
      intro w hw i
      by_contra hnot
      have hnone := findFirst_eq_none hRef (i, w) (mem_listProd_iff.mpr
        ⟨List.mem_finRange i, (Finset.mem_sort _).mpr hw⟩)
      have htrue : decide ((i, w, w) ∉ s.Λ.rel) = true := decide_eq_true hnot
      rw [htrue] at hnone; cases hnone
    euc := by
      rw [satCEuc_iff]
      intro w hw u hu v hv i hwu hwv
      by_contra hnot
      have hnone := findFirst_eq_none hEuc ((i, w), (u, v)) (mem_listProd_iff.mpr
        ⟨mem_listProd_iff.mpr ⟨List.mem_finRange i, (Finset.mem_sort _).mpr hw⟩,
         mem_listProd_iff.mpr ⟨(Finset.mem_sort _).mpr hu, (Finset.mem_sort _).mpr hv⟩⟩)
      have htrue : decide ((i, w, u) ∈ s.Λ.rel ∧ (i, w, v) ∈ s.Λ.rel ∧
          (i, u, v) ∉ s.Λ.rel) = true := decide_eq_true ⟨hwu, hwv, hnot⟩
      rw [htrue] at hnone; cases hnone
    odi := by
      rw [satCODi_iff]
      intro w hw u hu i φ hmem hid
      by_contra hnot
      have hnone := findFirst_eq_none hPerm ((w, .perm i φ), u) (mem_listProd_iff.mpr
        ⟨mem_listProd_iff.mpr ⟨(Finset.mem_sort _).mpr hw,
            Formula.mem_subformulaList_iff.mpr (s.sub_closed hmem)⟩,
         (Finset.mem_sort _).mpr hu⟩)
      have htrue : decide ((w, .perm i φ) ∈ s.Λ.gamma ∧ (i, u) ∈ s.Λ.ideal ∧
          (u, φ) ∉ s.Λ.gamma) = true := decide_eq_true ⟨hmem, hid, hnot⟩
      simp only [htrue] at hnone; cases hnone
    oi := by
      rw [satCOiRep_iff]
      intro w hw i φ hmem
      by_contra hnot
      push Not at hnot
      have hnone := findFirst_eq_none hOi (w, .ought i φ) (mem_listProd_iff.mpr
        ⟨(Finset.mem_sort _).mpr hw, Formula.mem_subformulaList_iff.mpr (s.sub_closed hmem)⟩)
      have htrue : decide ((w, .ought i φ) ∈ s.Λ.gamma ∧
          ∀ u ∈ s.Λ.labels, decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true →
            (i, u) ∈ s.Λ.ideal → (u, φ) ∉ s.Λ.gamma) = true :=
        decide_eq_true ⟨hmem, fun u _ hu hid ↦
          hnot u ((decideActiveUnblocked_eq_true_iff s.isTree).mp hu) hid⟩
      simp only [htrue] at hnone; cases hnone
    d2 := by
      rw [satCD2Rep_iff]
      intro i
      by_contra hnot
      push Not at hnot
      have hnone := findFirst_eq_none hD2 i (List.mem_finRange i)
      have htrue : decide (∀ u ∈ s.Λ.labels,
          decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true → (i, u) ∉ s.Λ.ideal) = true :=
        decide_eq_true (fun u _ hu ↦ hnot u ((decideActiveUnblocked_eq_true_iff s.isTree).mp hu))
      rw [htrue] at hnone; cases hnone
    d3 := by
      rw [satCD3_iff]
      intro w hw u hu i hid hrel
      by_contra hnot
      have hnone := findFirst_eq_none hD3 ((i, w), u) (mem_listProd_iff.mpr
        ⟨mem_listProd_iff.mpr ⟨List.mem_finRange i, (Finset.mem_sort _).mpr hw⟩,
         (Finset.mem_sort _).mpr hu⟩)
      have htrue : decide ((i, w) ∈ s.Λ.ideal ∧ (i, w, u) ∈ s.Λ.rel ∧
          (i, u) ∉ s.Λ.ideal) = true := decide_eq_true ⟨hid, hrel, hnot⟩
      rw [htrue] at hnone; cases hnone
    apc := by
      rw [satCAPC_iff]
      intro hk i w hw
      by_contra hnot
      push Not at hnot
      simp only [hk, ↓reduceDIte] at hApc
      have hnone := findFirst_eq_none hApc (i, w) (mem_listProd_iff.mpr
        ⟨List.mem_finRange i, mem_piList_iff.mpr (fun r ↦ (Finset.mem_sort _).mpr (hw r))⟩)
      have htrue : decide (∀ m j : Fin (k + 1), m ≠ j → (i, w m, w j) ∉ s.Λ.rel) = true :=
        decide_eq_true hnot
      rw [htrue] at hnone; cases hnone
    ioa := by
      rw [repIoaSatisfied_iff]
      intro w hw
      by_contra hnot
      push Not at hnot
      have hw_mem : w ∈ piList actLabs n := mem_piList_iff.mpr fun i ↦
        List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr ((isActiveUnblocked_iff ..).mp (hw i)).1,
          (decideActiveUnblocked_eq_true_iff s.isTree).mpr (hw i)⟩
      have hnone := findFirst_eq_none hIoa w hw_mem
      have htrue : decide (∀ u ∈ s.Λ.labels,
          decideActiveUnblocked s.Λ s.T s.ioa s.anchor u = true →
            ¬ ∀ i : Fin n, u ∈ riComponent s.Λ.rel s.Λ.labels i (w i)) = true :=
        decide_eq_true fun u _ hu hall ↦
          let ⟨i, hi⟩ := hnot u ((decideActiveUnblocked_eq_true_iff s.isTree).mp hu)
          hi ((mem_riComponent_iff ((isActiveUnblocked_iff ..).mp (hw i)).1).mp (hall i))
      rw [htrue] at hnone; cases hnone }⟩⟩⟩
termination_by s.measure

/-- The repaired proof-search decision procedure `proveRepaired` on input `∅ ⇒ w₀ : φ`
(`alg:ProveDSk-logical`, `thm:termination-prove`). -/
def proveRepaired (n k w₀ : ℕ) (φ : Formula n) : Bool :=
  (proveStateCert (SearchState.init n k w₀ φ)).1

theorem proveRepaired_def (n k w₀ : ℕ) (φ : Formula n) :
    proveRepaired n k w₀ φ = (proveStateCert (SearchState.init n k w₀ φ)).1 := by rfl

/-! ### Correctness, Completeness, Decidability, and Finite Model Property -/

/-- `thm:correctness-prove` part (i) (`proofsearch_new.tex:707`): if `proveRepaired` returns `true`,
then `∅ ⇒ w₀ : φ` is provable in `G3DS_n^k`. -/
theorem proveRepaired_true_provable {n k w₀ : ℕ} {φ : Formula n}
    (h : proveRepaired n k w₀ φ = true) :
    Provable n k (Sequent.singleton n w₀ φ) := by
  simpa [SearchState.init_Λ] using (proveStateCert (SearchState.init n k w₀ φ)).2.1 h

/-- `thm:correctness-prove` part (i) (`proofsearch_new.tex:707`): if `proveRepaired` returns `true`,
then `φ` is `DS_n^k`-valid. -/
theorem proveRepaired_true_valid.{u} {n k w₀ : ℕ} {φ : Formula n}
    (h : proveRepaired n k w₀ φ = true) :
    DSValid.{u} n k φ :=
  (validSeq_singleton_iff w₀ φ).mp (provable_sound (proveRepaired_true_provable h))

/-- `thm:correctness-prove` part (ii) (`proofsearch_new.tex:709`): if `proveRepaired` returns
`false`, then there exists a finite `DS_n^k`-model falsifying `φ`. -/
theorem proveRepaired_false_countermodel {n k w₀ : ℕ} {φ : Formula n}
    (h : proveRepaired n k w₀ φ = false) :
    ∃ (W : Type) (_ : Fintype W) (M : DSModel W n k) (w : W), ¬ Satisfies M w φ := by
  rcases (proveStateCert (SearchState.init n k w₀ φ)).2.2 h with ⟨s', hstab⟩
  let W := stabilityWorlds s'.Λ (IsActiveUnblocked s'.Λ s'.T s'.ioa s'.anchor)
  have hfin : Finite W := stabilityWorlds_finite s'.Λ _
  let hF : Fintype W := Fintype.ofFinite W
  let w₀' : W := ⟨w₀, s'.verts_sub s'.root_mem_verts, s'.root_activeUnblocked⟩
  have hne : Nonempty W := ⟨w₀'⟩
  refine ⟨W, hF, repStabilityModel hstab hne, w₀', ?_⟩
  exact stability_truth_lemma hstab s'.verts_disj hne φ w₀' s'.init_mem

/-- `thm:correctness-prove` part (ii) (`proofsearch_new.tex:709`): if `proveRepaired` returns
`false`, then `φ` is `DS_n^k`-invalid. -/
theorem proveRepaired_false_invalid.{u} {n k w₀ : ℕ} {φ : Formula n}
    (h : proveRepaired n k w₀ φ = false) :
    ¬ DSValid.{u} n k φ := by
  intro hval
  rcases proveRepaired_false_countermodel h with ⟨W, _, M, w, hnsat⟩
  exact hnsat (dsValid_iff.mp (dsValid_zero_of_dsValid hval) W M w)

/-- Exact equivalence between `proveRepaired` returning `true` and `DS_n^k`-validity. -/
theorem proveRepaired_eq_true_iff_dsValid.{u} {n k w₀ : ℕ} {φ : Formula n} :
    proveRepaired n k w₀ φ = true ↔ DSValid.{u} n k φ := by
  constructor
  · exact proveRepaired_true_valid.{u}
  · intro hval
    cases h : proveRepaired n k w₀ φ with
    | true => rfl
    | false => exact absurd hval (proveRepaired_false_invalid.{u} h)

/-- `thm:gtdsnk-properties` item 6 / `thm:completness-gtdsn` (`calculi.tex:310`):
completeness of `G3DS_n^k` — every `DS_n^k`-valid formula is provable in `G3DS_n^k`. -/
theorem gtdsnk_complete.{u} {n k w₀ : ℕ} {φ : Formula n} (h : DSValid.{u} n k φ) :
    Provable n k (Sequent.singleton n w₀ φ) :=
  proveRepaired_true_provable ((proveRepaired_eq_true_iff_dsValid.{u}).mpr h)

/-- Soundness and completeness of `G3DS_n^k` for single-formula sequents
(`thm:soundness-gtdsn`, `thm:completness-gtdsn`, `calculi.tex:308-311`). -/
theorem provable_singleton_iff_dsValid.{u} {n k w₀ : ℕ} {φ : Formula n} :
    Provable n k (Sequent.singleton n w₀ φ) ↔ DSValid.{u} n k φ :=
  ⟨fun h ↦ (validSeq_singleton_iff w₀ φ).mp (provable_sound h), gtdsnk_complete.{u}⟩

/-- `cor:fmp` (`proofsearch_new.tex:815`): constructive decidability of `DS_n^k`-validity. -/
def decidableDSValid.{u} (n k : ℕ) (φ : Formula n) : Decidable (DSValid.{u} n k φ) :=
  decidable_of_iff (proveRepaired n k 0 φ = true) (proveRepaired_eq_true_iff_dsValid.{u})

/-- `cor:fmp` (`proofsearch_new.tex:815`): finite model property of `DS_n^k` — a formula is
`DS_n^k`-valid iff it holds in every finite `DS_n^k`-model. -/
theorem ds_finite_model_property.{u} {n k : ℕ} {φ : Formula n} :
    DSValid.{u} n k φ ↔
      ∀ (W : Type) (_ : Fintype W) (M : DSModel W n k) (w : W), Satisfies M w φ := by
  constructor
  · intro hval W _ M w
    exact dsValid_iff.mp (dsValid_zero_of_dsValid hval) W M w
  · intro hfin
    by_contra hnval
    have hfalse : proveRepaired n k 0 φ = false := by
      cases h : proveRepaired n k 0 φ with
      | false => rfl
      | true => exact absurd (proveRepaired_true_valid.{u} h) hnval
    rcases proveRepaired_false_countermodel hfalse with ⟨W, hF, M, w, hnsat⟩
    exact hnsat (hfin W hF M w)

end

end Papers.arxiv_2402_03148
