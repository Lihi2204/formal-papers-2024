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

public import Papers.arxiv_2402_03148.Calculus
import Mathlib.Data.Fintype.Pi

/-!
# Proof-Search Threads and `IoaOp`

Formalizes proof-search threads (`def:thread`) and the `IoaOp` terminology and operation
(`def:ioa-terminology-operation`, `lem:IOA-sat`) from Section 5 (`proofsearch_new.tex`) of Lyon
and van Berkel (`arXiv:2402.03148v2`).

## Main declarations
- `Papers.arxiv_2402_03148.ThreadKind`, `NonGenStep`, `ThreadStep`, `Thread`: Proof-search
  threads tracking `Ioa^T`-labels.
- `Papers.arxiv_2402_03148.IsIoaLabel`, `IsIoaTuple`, `IoaTupleSatisfied`,
  `IoaSequentSatisfied`: `Ioa^T`-satisfiability predicates.
- `Papers.arxiv_2402_03148.ioaOpStep`, `ioaOpFold`, `ioaOp`, `ioaOp_satisfied`:
  The `IoaOp` operation and `lem:IOA-sat`.

## Source correspondence
- `proofsearch_new.tex` (`def:thread`, `def:ioa-terminology-operation`, `lem:IOA-sat`,
  lines 35–99).
-/

namespace Papers.arxiv_2402_03148

public section

/-! ### Label-membership helpers -/

theorem mem_labels_insert_rel {n : ℕ} {R : Finset (Fin n × ℕ × ℕ)}
    {I : Finset (Fin n × ℕ)} {G : Finset (ℕ × Formula n)} {i : Fin n} {w u x : ℕ} :
    x ∈ (Sequent.mk (insert (i, w, u) R) I G).labels ↔
      x = w ∨ x = u ∨ x ∈ (Sequent.mk R I G).labels := by
  simp only [Sequent.mem_labels_iff, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · rintro (⟨j, y, ⟨_, rfl, _⟩ | h⟩ | ⟨j, y, ⟨_, _, rfl⟩ | h⟩ | ⟨j, h⟩ | ⟨φ, h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨j, y, h⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, y, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨φ, h⟩))))
  · rintro (rfl | rfl | (⟨j, y, h⟩ | ⟨j, y, h⟩ | ⟨j, h⟩ | ⟨φ, h⟩))
    · exact Or.inl ⟨i, u, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨i, w, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inl ⟨j, y, Or.inr h⟩
    · exact Or.inr (Or.inl ⟨j, y, Or.inr h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨φ, h⟩))

theorem mem_labels_insert_ideal {n : ℕ} {R : Finset (Fin n × ℕ × ℕ)}
    {I : Finset (Fin n × ℕ)} {G : Finset (ℕ × Formula n)} {i : Fin n} {u x : ℕ} :
    x ∈ (Sequent.mk R (insert (i, u) I) G).labels ↔
      x = u ∨ x ∈ (Sequent.mk R I G).labels := by
  simp only [Sequent.mem_labels_iff, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · rintro (⟨j, y, h⟩ | ⟨j, y, h⟩ | ⟨j, ⟨_, rfl⟩ | h⟩ | ⟨φ, h⟩)
    · exact Or.inr (Or.inl ⟨j, y, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, y, h⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨φ, h⟩)))
  · rintro (rfl | (⟨j, y, h⟩ | ⟨j, y, h⟩ | ⟨j, h⟩ | ⟨φ, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩))
    · exact Or.inl ⟨j, y, h⟩
    · exact Or.inr (Or.inl ⟨j, y, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, Or.inr h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨φ, h⟩))

theorem mem_labels_insert_gamma {n : ℕ} {R : Finset (Fin n × ℕ × ℕ)}
    {I : Finset (Fin n × ℕ)} {G : Finset (ℕ × Formula n)} {u : ℕ} {φ : Formula n} {x : ℕ} :
    x ∈ (Sequent.mk R I (insert (u, φ) G)).labels ↔
      x = u ∨ x ∈ (Sequent.mk R I G).labels := by
  simp only [Sequent.mem_labels_iff, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · rintro (⟨j, y, h⟩ | ⟨j, y, h⟩ | ⟨j, h⟩ | ⟨ψ, ⟨rfl, _⟩ | h⟩)
    · exact Or.inr (Or.inl ⟨j, y, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, y, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h⟩)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ψ, h⟩)))
  · rintro (rfl | (⟨j, y, h⟩ | ⟨j, y, h⟩ | ⟨j, h⟩ | ⟨ψ, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨φ, Or.inl ⟨rfl, rfl⟩⟩))
    · exact Or.inl ⟨j, y, h⟩
    · exact Or.inr (Or.inl ⟨j, y, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ψ, Or.inr h⟩))

theorem mem_labels_union_ioa {n : ℕ} {Λ : Sequent n} {w : Fin n → ℕ} {u x : ℕ}
    (hx : x ∈ (Sequent.mk (Λ.rel ∪ ioaAtoms w u) Λ.ideal Λ.gamma).labels) :
    x ∈ Λ.labels ∨ (∃ i : Fin n, x = w i) ∨ x = u := by
  rw [Sequent.mem_labels_iff] at hx
  rcases hx with ⟨i, y, h'⟩ | ⟨i, y, h'⟩ | ⟨i, h'⟩ | ⟨φ, h'⟩
  · rw [Finset.mem_union, mem_ioaAtoms_iff] at h'
    rcases h' with h' | ⟨hxw, _⟩
    · exact Or.inl (Sequent.mem_labels_iff.mpr (Or.inl ⟨i, y, h'⟩))
    · exact Or.inr (Or.inl ⟨i, hxw⟩)
  · rw [Finset.mem_union, mem_ioaAtoms_iff] at h'
    rcases h' with h' | ⟨_, hxu⟩
    · exact Or.inl (Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, y, h'⟩)))
    · exact Or.inr (Or.inr hxu)
  · exact Or.inl (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, h'⟩))))
  · exact Or.inl (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, h'⟩))))

/-! ### Threads (`def:thread`) -/

/-- Classification of one bottom-up proof-search step (`def:thread`, `def:generation-tree`). -/
inductive ThreadKind (n : ℕ) : Type
  | nonGen : ThreadKind n
  | boxR (w u : ℕ) (φ : Formula n) : ThreadKind n
  | oughtR (i : Fin n) (w u : ℕ) (φ : Formula n) : ThreadKind n
  | d2 (i : Fin n) (u : ℕ) : ThreadKind n
  | agBoxR (i : Fin n) (u v : ℕ) (φ : Formula n) : ThreadKind n
  | stitlc (i : Fin n) (u v z : ℕ) (φ : Formula n) : ThreadKind n
  | ioa (w : Fin n → ℕ) (u : ℕ) : ThreadKind n

/-- Non-generating bottom-up step from `G3DS_n^k` or the admissible rules of
`fig:admiss-rules-for-proof-search` that introduces no fresh labels. -/
inductive NonGenStep (n k : ℕ) : Sequent n → Sequent n → Prop
  | conRL {Λ : Sequent n} (w : ℕ) (φ ψ : Formula n) (hmem : (w, .and φ ψ) ∈ Λ.gamma) :
      NonGenStep n k Λ ⟨Λ.rel, Λ.ideal, insert (w, φ) Λ.gamma⟩
  | conRR {Λ : Sequent n} (w : ℕ) (φ ψ : Formula n) (hmem : (w, .and φ ψ) ∈ Λ.gamma) :
      NonGenStep n k Λ ⟨Λ.rel, Λ.ideal, insert (w, ψ) Λ.gamma⟩
  | disR {Λ : Sequent n} (w : ℕ) (φ ψ : Formula n) (hmem : (w, .or φ ψ) ∈ Λ.gamma) :
      NonGenStep n k Λ ⟨Λ.rel, Λ.ideal, insert (w, φ) (insert (w, ψ) Λ.gamma)⟩
  | diaR {Λ : Sequent n} (w u : ℕ) (φ : Formula n)
      (hmem : (w, .dia φ) ∈ Λ.gamma) (hu : u ∈ Λ.labels) :
      NonGenStep n k Λ ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩
  | agDiaR {Λ : Sequent n} (i : Fin n) (w u : ℕ) (φ : Formula n)
      (hrel : (i, w, u) ∈ Λ.rel) (hmem : (w, .agDia i φ) ∈ Λ.gamma) :
      NonGenStep n k Λ ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩
  | agDiaLC {Λ : Sequent n} (i : Fin n) (w u : ℕ) (φ : Formula n)
      (hrel : (i, w, u) ∈ Λ.rel) (hmem : (w, .agDia i φ) ∈ Λ.gamma) :
      NonGenStep n k Λ ⟨Λ.rel, Λ.ideal, insert (u, φ) (insert (u, .agDia i φ) Λ.gamma)⟩
  | permR {Λ : Sequent n} (i : Fin n) (w u : ℕ) (φ : Formula n)
      (hideal : (i, u) ∈ Λ.ideal) (hmem : (w, .perm i φ) ∈ Λ.gamma) :
      NonGenStep n k Λ ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩
  | ref {Λ : Sequent n} (i : Fin n) (w : ℕ) (hw : w ∈ Λ.labels) :
      NonGenStep n k Λ ⟨insert (i, w, w) Λ.rel, Λ.ideal, Λ.gamma⟩
  | euc {Λ : Sequent n} (i : Fin n) (w u v : ℕ)
      (hwu : (i, w, u) ∈ Λ.rel) (hwv : (i, w, v) ∈ Λ.rel) :
      NonGenStep n k Λ ⟨insert (i, u, v) Λ.rel, Λ.ideal, Λ.gamma⟩
  | d3 {Λ : Sequent n} (i : Fin n) (w u : ℕ)
      (hrel : (i, w, u) ∈ Λ.rel) (hideal : (i, w) ∈ Λ.ideal) :
      NonGenStep n k Λ ⟨Λ.rel, insert (i, u) Λ.ideal, Λ.gamma⟩
  | apc {Λ : Sequent n} (hk : 0 < k) (i : Fin n) (w : Fin (k + 1) → ℕ)
      (hw : ∀ r, w r ∈ Λ.labels) (m j : Fin (k + 1)) (hmj : m < j) :
      NonGenStep n k Λ ⟨insert (i, w m, w j) Λ.rel, Λ.ideal, Λ.gamma⟩
  | boxLC {Λ : Sequent n} (w u : ℕ) (φ : Formula n)
      (hmem : (w, .box φ) ∈ Λ.gamma) (hu : u ∈ Λ.labels) :
      NonGenStep n k Λ ⟨Λ.rel, Λ.ideal, insert (u, .box φ) Λ.gamma⟩
  | oughtLC {Λ : Sequent n} (i : Fin n) (w u : ℕ) (φ : Formula n)
      (hmem : (w, .ought i φ) ∈ Λ.gamma) (hu : u ∈ Λ.labels) :
      NonGenStep n k Λ ⟨Λ.rel, Λ.ideal, insert (u, .ought i φ) Λ.gamma⟩

theorem NonGenStep.subset {n k : ℕ} {Λ Λ' : Sequent n} (h : NonGenStep n k Λ Λ') : Λ ⊆ Λ' := by
  cases h <;> refine Sequent.subset_mk ?_ ?_ ?_ <;>
    first
    | exact Finset.Subset.refl _
    | exact Finset.subset_insert _ _
    | exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)

theorem NonGenStep.labels_eq {n k : ℕ} {Λ Λ' : Sequent n} (h : NonGenStep n k Λ Λ') :
    Λ'.labels = Λ.labels := by
  apply Finset.Subset.antisymm _ (Sequent.labels_mono h.subset)
  intro x hx
  cases h with
  | conRL w _ _ hmem | conRR w _ _ hmem =>
    rcases mem_labels_insert_gamma.mp hx with rfl | hx
    · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, hmem⟩)))
    · exact hx
  | disR w _ _ hmem =>
    rcases mem_labels_insert_gamma.mp hx with rfl | hx
    · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, hmem⟩)))
    · rcases mem_labels_insert_gamma.mp hx with rfl | hx
      · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, hmem⟩)))
      · exact hx
  | diaR _ _ _ _ hu | boxLC _ _ _ _ hu | oughtLC _ _ _ _ _ hu =>
    rcases mem_labels_insert_gamma.mp hx with rfl | hx
    · exact hu
    · exact hx
  | agDiaR i w _ _ hrel _ =>
    rcases mem_labels_insert_gamma.mp hx with rfl | hx
    · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w, hrel⟩))
    · exact hx
  | agDiaLC i w _ _ hrel _ =>
    rcases mem_labels_insert_gamma.mp hx with rfl | hx
    · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w, hrel⟩))
    · rcases mem_labels_insert_gamma.mp hx with rfl | hx
      · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w, hrel⟩))
      · exact hx
  | permR i _ _ _ hideal _ =>
    rcases mem_labels_insert_gamma.mp hx with rfl | hx
    · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, hideal⟩)))
    · exact hx
  | ref _ _ hw =>
    rcases mem_labels_insert_rel.mp hx with rfl | rfl | hx <;> assumption
  | euc i w _ _ hwu hwv =>
    rcases mem_labels_insert_rel.mp hx with rfl | rfl | hx
    · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w, hwu⟩))
    · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w, hwv⟩))
    · exact hx
  | d3 i w _ hrel _ =>
    rcases mem_labels_insert_ideal.mp hx with rfl | hx
    · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w, hrel⟩))
    · exact hx
  | apc _ _ w hw m j _ =>
    rcases mem_labels_insert_rel.mp hx with rfl | rfl | hx
    · exact hw m
    · exact hw j
    · exact hx

/-- One valid bottom-up step in a proof-search thread (`def:thread`, `proofsearch_new.tex:35-47`),
tracking `ioaLabels` and enforcing that `ioa` applies only to non-`Ioa^T`-labels. -/
inductive ThreadStep (n k : ℕ) :
    Sequent n → Finset ℕ → ThreadKind n → Sequent n → Finset ℕ → Prop
  | nonGen {Λ Λ' : Sequent n} {ioa : Finset ℕ} (h : NonGenStep n k Λ Λ') :
      ThreadStep n k Λ ioa .nonGen Λ' ioa
  | boxR {Λ : Sequent n} {ioa : Finset ℕ} (w u : ℕ) (φ : Formula n)
      (hmem : (w, .box φ) ∈ Λ.gamma) (hu : u ∉ Λ.labels) (hu_ioa : u ∉ ioa) :
      ThreadStep n k Λ ioa (.boxR w u φ) ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ ioa
  | oughtR {Λ : Sequent n} {ioa : Finset ℕ} (i : Fin n) (w u : ℕ) (φ : Formula n)
      (hmem : (w, .ought i φ) ∈ Λ.gamma) (hu : u ∉ Λ.labels) (hu_ioa : u ∉ ioa) :
      ThreadStep n k Λ ioa (.oughtR i w u φ)
        ⟨Λ.rel, insert (i, u) Λ.ideal, insert (u, φ) Λ.gamma⟩ ioa
  | d2 {Λ : Sequent n} {ioa : Finset ℕ} (i : Fin n) (u : ℕ)
      (hu : u ∉ Λ.labels) (hu_ioa : u ∉ ioa) :
      ThreadStep n k Λ ioa (.d2 i u) ⟨Λ.rel, insert (i, u) Λ.ideal, Λ.gamma⟩ ioa
  | agBoxR {Λ : Sequent n} {ioa : Finset ℕ} (i : Fin n) (u v : ℕ) (φ : Formula n)
      (hmem : (u, .agBox i φ) ∈ Λ.gamma) (hu_nioa : u ∉ ioa)
      (hv : v ∉ Λ.labels) (hv_ioa : v ∉ ioa) :
      ThreadStep n k Λ ioa (.agBoxR i u v φ)
        ⟨insert (i, u, v) Λ.rel, Λ.ideal, insert (v, φ) Λ.gamma⟩ ioa
  | stitlc {Λ : Sequent n} {ioa : Finset ℕ} (i : Fin n) (u v z : ℕ) (φ : Formula n)
      (hrel : (i, u, v) ∈ Λ.rel) (hmem : (v, .agBox i φ) ∈ Λ.gamma)
      (hu_nioa : u ∉ ioa) (hz : z ∉ Λ.labels) (hz_ioa : z ∉ ioa) :
      ThreadStep n k Λ ioa (.stitlc i u v z φ)
        ⟨insert (i, u, z) Λ.rel, Λ.ideal, insert (z, φ) Λ.gamma⟩ ioa
  | ioa {Λ : Sequent n} {ioa : Finset ℕ} (w : Fin n → ℕ) (u : ℕ)
      (hw : ∀ i : Fin n, w i ∈ Λ.labels ∧ w i ∉ ioa)
      (hu : u ∉ Λ.labels) (hu_ioa : u ∉ ioa) :
      ThreadStep n k Λ ioa (.ioa w u)
        ⟨Λ.rel ∪ ioaAtoms w u, Λ.ideal, Λ.gamma⟩ (insert u ioa)

/-- A proof-search thread (`def:thread`, `proofsearch_new.tex:35-47`) from `start` to `top`
recording the set `ioaLabels` of `Ioa^T`-labels introduced along the thread. -/
inductive Thread (n k : ℕ) (start : Sequent n) : Sequent n → Finset ℕ → Type
  | nil : Thread n k start start ∅
  | snoc {Λ Λ' : Sequent n} {ioa ioa' : Finset ℕ} (kind : ThreadKind n)
      (t : Thread n k start Λ ioa) (step : ThreadStep n k Λ ioa kind Λ' ioa') :
      Thread n k start Λ' ioa'

/-- Height of a thread (number of bottom-up rule applications). -/
def Thread.height {n k : ℕ} {start top : Sequent n} {ioa : Finset ℕ} :
    Thread n k start top ioa → ℕ
  | .nil => 0
  | .snoc _ t _ => t.height + 1

@[simp] theorem Thread.height_nil {n k : ℕ} {start : Sequent n} :
    (Thread.nil (n := n) (k := k) (start := start)).height = 0 := by rfl

@[simp] theorem Thread.height_snoc {n k : ℕ} {start Λ Λ' : Sequent n} {ioa ioa' : Finset ℕ}
    (kind : ThreadKind n) (t : Thread n k start Λ ioa)
    (step : ThreadStep n k Λ ioa kind Λ' ioa') :
    (Thread.snoc kind t step).height = t.height + 1 := by rfl

theorem ThreadStep.subset {n k : ℕ} {Λ Λ' : Sequent n} {ioa ioa' : Finset ℕ}
    {kind : ThreadKind n} (h : ThreadStep n k Λ ioa kind Λ' ioa') : Λ ⊆ Λ' := by
  cases h with
  | nonGen h' => exact h'.subset
  | boxR _ _ _ _ _ _ =>
    exact Sequent.subset_mk (Finset.Subset.refl _) (Finset.Subset.refl _) (Finset.subset_insert _ _)
  | oughtR _ _ _ _ _ _ _ =>
    exact Sequent.subset_mk (Finset.Subset.refl _) (Finset.subset_insert _ _)
      (Finset.subset_insert _ _)
  | d2 _ _ _ _ =>
    exact Sequent.subset_mk (Finset.Subset.refl _) (Finset.subset_insert _ _) (Finset.Subset.refl _)
  | agBoxR _ _ _ _ _ _ _ _ | stitlc _ _ _ _ _ _ _ _ _ _ =>
    exact Sequent.subset_mk (Finset.subset_insert _ _) (Finset.Subset.refl _)
      (Finset.subset_insert _ _)
  | ioa _ _ _ _ _ =>
    exact Sequent.subset_mk Finset.subset_union_left (Finset.Subset.refl _) (Finset.Subset.refl _)

theorem Thread.subset {n k : ℕ} {start top : Sequent n} {ioa : Finset ℕ}
    (t : Thread n k start top ioa) : start ⊆ top := by
  induction t with
  | nil => exact Sequent.subset_refl _
  | snoc _ _ step ih => exact Sequent.subset_trans ih step.subset

/-- Every `Ioa^T`-label introduced in a thread has non-`Ioa^T` predecessors in `top.rel`. -/
theorem Thread.ioa_predecessors {n k : ℕ} {start top : Sequent n} {ioa : Finset ℕ}
    (t : Thread n k start top ioa) :
    ∀ u ∈ ioa, ∃ w : Fin n → ℕ,
      ∀ i : Fin n, w i ∈ top.labels ∧ w i ∉ ioa ∧ (i, w i, u) ∈ top.rel := by
  induction t with
  | nil => intro u hu; simp at hu
  | snoc kind t step ih =>
    have hsub := step.subset
    cases step with
    | ioa w u hw hu _ =>
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · refine ⟨w, fun i ↦ ?_⟩
        have hne : w i ≠ x := fun h' ↦ hu (h' ▸ (hw i).1)
        exact ⟨Sequent.labels_mono hsub (hw i).1, by simp [hne, (hw i).2],
          Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩)⟩
      · rcases ih x hx with ⟨w', hw'⟩
        refine ⟨w', fun i ↦ ?_⟩
        have hne : w' i ≠ u := fun h' ↦ hu (h' ▸ (hw' i).1)
        exact ⟨Sequent.labels_mono hsub (hw' i).1, by simp [hne, (hw' i).2.1],
          Sequent.subset_rel hsub (hw' i).2.2⟩
    | nonGen _ | boxR _ _ _ _ _ _ | oughtR _ _ _ _ _ _ _ | d2 _ _ _ _
    | agBoxR _ _ _ _ _ _ _ _ | stitlc _ _ _ _ _ _ _ _ _ _ =>
      intro x hx
      rcases ih x hx with ⟨w', hw'⟩
      exact ⟨w', fun i ↦ ⟨Sequent.labels_mono hsub (hw' i).1, (hw' i).2.1,
        Sequent.subset_rel hsub (hw' i).2.2⟩⟩

/-! ### `IoaOp` and `lem:IOA-sat` (`proofsearch_new.tex:59-99`) -/

/-- Predicate indicating that `w` is an `Ioa^T`-label (`def:ioa-terminology-operation`). -/
def IsIoaLabel (ioaLabels : Finset ℕ) (w : ℕ) : Prop :=
  w ∈ ioaLabels

@[simp] theorem isIoaLabel_iff (ioaLabels : Finset ℕ) (w : ℕ) :
    IsIoaLabel ioaLabels w ↔ w ∈ ioaLabels := by rfl

/-- An `Ioa^T`-tuple of `Λ` is an `n`-tuple of non-`Ioa^T`-labels in `Lab(Λ)`
(`def:ioa-terminology-operation`, `proofsearch_new.tex:61`). -/
def IsIoaTuple {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) (w : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, w i ∈ Λ.labels ∧ w i ∉ ioaLabels

theorem isIoaTuple_iff {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) (w : Fin n → ℕ) :
    IsIoaTuple Λ ioaLabels w ↔ ∀ i : Fin n, w i ∈ Λ.labels ∧ w i ∉ ioaLabels := by rfl

/-- A tuple `w : Fin n → ℕ` is `Ioa^T`-satisfied in `(Λ, ioaLabels)` if some `Ioa^T`-label
`u ∈ Lab(Λ)` satisfies `w i ~_i^R u` for all `i : Fin n` (`proofsearch_new.tex:63`). -/
def IoaTupleSatisfied {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) (w : Fin n → ℕ) : Prop :=
  ∃ u ∈ Λ.labels, u ∈ ioaLabels ∧ ∀ i : Fin n, RiPath Λ.rel i (w i) u

theorem ioaTupleSatisfied_iff {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) (w : Fin n → ℕ) :
    IoaTupleSatisfied Λ ioaLabels w ↔
      ∃ u ∈ Λ.labels, u ∈ ioaLabels ∧ ∀ i : Fin n, RiPath Λ.rel i (w i) u := by rfl

/-- A sequent `Λ` is `Ioa^T`-satisfied if every `n`-tuple in `Lab(Λ)^n` is `Ioa^T`-satisfied
(`proofsearch_new.tex:63`). -/
def IoaSequentSatisfied {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) : Prop :=
  ∀ w : Fin n → ℕ, (∀ i : Fin n, w i ∈ Λ.labels) → IoaTupleSatisfied Λ ioaLabels w

theorem ioaSequentSatisfied_iff {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) :
    IoaSequentSatisfied Λ ioaLabels ↔
      ∀ w : Fin n → ℕ, (∀ i : Fin n, w i ∈ Λ.labels) → IoaTupleSatisfied Λ ioaLabels w := by rfl

/-- Fresh label selected by `ioaOpStep`. -/
def ioaOpStepLabel {n : ℕ} (state : Sequent n × Finset ℕ) : ℕ :=
  max state.1.fresh (state.2.sup id + 1)

theorem ioaOpStepLabel_def {n : ℕ} (state : Sequent n × Finset ℕ) :
    ioaOpStepLabel state = max state.1.fresh (state.2.sup id + 1) := by rfl

/-- Single fresh-label `ioa` extension for a tuple `w : Fin n → ℕ`. -/
def ioaOpStep {n : ℕ} (state : Sequent n × Finset ℕ) (w : Fin n → ℕ) : Sequent n × Finset ℕ :=
  let u := ioaOpStepLabel state
  (⟨state.1.rel ∪ ioaAtoms w u, state.1.ideal, state.1.gamma⟩, insert u state.2)

theorem ioaOpStep_def {n : ℕ} (state : Sequent n × Finset ℕ) (w : Fin n → ℕ) :
    ioaOpStep state w =
      (⟨state.1.rel ∪ ioaAtoms w (ioaOpStepLabel state), state.1.ideal, state.1.gamma⟩,
        insert (ioaOpStepLabel state) state.2) := by rfl

theorem ioaOpStepLabel_not_mem_labels {n : ℕ} (state : Sequent n × Finset ℕ) :
    ioaOpStepLabel state ∉ state.1.labels :=
  state.1.not_mem_labels_of_fresh_le (le_max_left _ _)

theorem ioaOpStepLabel_not_mem_ioa {n : ℕ} (state : Sequent n × Finset ℕ) :
    ioaOpStepLabel state ∉ state.2 := by
  intro hmem
  have hle : ioaOpStepLabel state ≤ state.2.sup id := Finset.le_sup (f := id) hmem
  have hge : state.2.sup id + 1 ≤ ioaOpStepLabel state := le_max_right _ _
  omega

theorem ioaOpStep_rel {n : ℕ} (state : Sequent n × Finset ℕ) (w : Fin n → ℕ) :
    (ioaOpStep state w).1.rel = state.1.rel ∪ ioaAtoms w (ioaOpStepLabel state) := by rfl

theorem ioaOpStep_ideal {n : ℕ} (state : Sequent n × Finset ℕ) (w : Fin n → ℕ) :
    (ioaOpStep state w).1.ideal = state.1.ideal := by rfl

theorem ioaOpStep_gamma {n : ℕ} (state : Sequent n × Finset ℕ) (w : Fin n → ℕ) :
    (ioaOpStep state w).1.gamma = state.1.gamma := by rfl

theorem ioaOpStep_ioa {n : ℕ} (state : Sequent n × Finset ℕ) (w : Fin n → ℕ) :
    (ioaOpStep state w).2 = insert (ioaOpStepLabel state) state.2 := by rfl

theorem ioaOpStep_subset {n : ℕ} (state : Sequent n × Finset ℕ) (w : Fin n → ℕ) :
    state.1 ⊆ (ioaOpStep state w).1 :=
  Sequent.subset_mk Finset.subset_union_left (Finset.Subset.refl _) (Finset.Subset.refl _)

theorem ioaOpStep_ioa_subset {n : ℕ} (state : Sequent n × Finset ℕ) (w : Fin n → ℕ) :
    state.2 ⊆ (ioaOpStep state w).2 :=
  Finset.subset_insert _ _

theorem ioaOpStep_labels_sdiff {n : ℕ} (state : Sequent n × Finset ℕ) (w : Fin n → ℕ)
    (hw : ∀ i : Fin n, w i ∈ state.1.labels) :
    (ioaOpStep state w).1.labels \ (ioaOpStep state w).2 = state.1.labels \ state.2 := by
  ext x
  simp only [Finset.mem_sdiff, ioaOpStep_ioa, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨hx, hne, hnioa⟩
    rcases mem_labels_union_ioa hx with h' | ⟨i, hxw⟩ | hxu
    · exact ⟨h', hnioa⟩
    · exact ⟨hxw ▸ hw i, hnioa⟩
    · exact absurd hxu hne
  · rintro ⟨hx, hnioa⟩
    exact ⟨Sequent.labels_mono (ioaOpStep_subset state w) hx,
      fun hxu ↦ ioaOpStepLabel_not_mem_labels state (hxu ▸ hx), hnioa⟩

/-- Fold `ioaOpStep` over a list of `Ioa^T`-tuples. -/
def ioaOpFold {n : ℕ} : Sequent n × Finset ℕ → List (Fin n → ℕ) → Sequent n × Finset ℕ
  | state, [] => state
  | state, w :: ws => ioaOpFold (ioaOpStep state w) ws

theorem ioaOpFold_nil {n : ℕ} (state : Sequent n × Finset ℕ) : ioaOpFold state [] = state := by rfl
theorem ioaOpFold_cons {n : ℕ} (state : Sequent n × Finset ℕ) (w : Fin n → ℕ)
    (ws : List (Fin n → ℕ)) :
    ioaOpFold state (w :: ws) = ioaOpFold (ioaOpStep state w) ws := by rfl

theorem ioaOpFold_subset {n : ℕ} (state : Sequent n × Finset ℕ) (ws : List (Fin n → ℕ)) :
    state.1 ⊆ (ioaOpFold state ws).1 := by
  induction ws generalizing state with
  | nil => exact Sequent.subset_refl _
  | cons w ws ih => exact Sequent.subset_trans (ioaOpStep_subset state w) (ih _)

theorem ioaOpFold_ioa_subset {n : ℕ} (state : Sequent n × Finset ℕ) (ws : List (Fin n → ℕ)) :
    state.2 ⊆ (ioaOpFold state ws).2 := by
  induction ws generalizing state with
  | nil => exact Finset.Subset.refl _
  | cons w ws ih => exact (ioaOpStep_ioa_subset state w).trans (ih _)

theorem ioaOpFold_ideal {n : ℕ} (state : Sequent n × Finset ℕ) (ws : List (Fin n → ℕ)) :
    (ioaOpFold state ws).1.ideal = state.1.ideal := by
  induction ws generalizing state with
  | nil => rfl
  | cons w ws ih => exact (ih _).trans (ioaOpStep_ideal state w)

theorem ioaOpFold_gamma {n : ℕ} (state : Sequent n × Finset ℕ) (ws : List (Fin n → ℕ)) :
    (ioaOpFold state ws).1.gamma = state.1.gamma := by
  induction ws generalizing state with
  | nil => rfl
  | cons w ws ih => exact (ih _).trans (ioaOpStep_gamma state w)

theorem ioaOpFold_labels_sdiff {n : ℕ} (state : Sequent n × Finset ℕ) (ws : List (Fin n → ℕ))
    (hws : ∀ w ∈ ws, ∀ i : Fin n, w i ∈ state.1.labels) :
    (ioaOpFold state ws).1.labels \ (ioaOpFold state ws).2 = state.1.labels \ state.2 := by
  induction ws generalizing state with
  | nil => rfl
  | cons w ws ih =>
    have hw : ∀ i : Fin n, w i ∈ state.1.labels := hws w (by simp)
    have hws' : ∀ w' ∈ ws, ∀ i : Fin n, w' i ∈ (ioaOpStep state w).1.labels :=
      fun w' hw' i ↦ Sequent.labels_mono (ioaOpStep_subset state w) (hws w' (by simp [hw']) i)
    exact (ih (ioaOpStep state w) hws').trans (ioaOpStep_labels_sdiff state w hw)

private theorem ioaOpFold_mem_satisfied {n : ℕ} (hn : 0 < n) (state : Sequent n × Finset ℕ)
    (ws : List (Fin n → ℕ)) :
    ∀ w ∈ ws, IoaTupleSatisfied (ioaOpFold state ws).1 (ioaOpFold state ws).2 w := by
  induction ws generalizing state with
  | nil => intro w hw; simp at hw
  | cons w₀ ws ih =>
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · let u := ioaOpStepLabel state
      have hsub := ioaOpFold_subset (ioaOpStep state w) ws
      have hu_ioa : u ∈ (ioaOpFold (ioaOpStep state w) ws).2 :=
        ioaOpFold_ioa_subset (ioaOpStep state w) ws (by simp [ioaOpStep_ioa, u])
      have hu_rel : ∀ i : Fin n, (i, w i, u) ∈ (ioaOpFold (ioaOpStep state w) ws).1.rel :=
        fun i ↦ Sequent.subset_rel hsub
          (Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩))
      have hu_lab : u ∈ (ioaOpFold (ioaOpStep state w) ws).1.labels :=
        Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨⟨0, hn⟩, w ⟨0, hn⟩, hu_rel ⟨0, hn⟩⟩))
      exact ⟨u, hu_lab, hu_ioa, fun i ↦ riPath_step (hu_rel i)⟩
    · exact ih (ioaOpStep state w₀) w hw

private theorem ioaOpFold_new_label_pred {n : ℕ} (state : Sequent n × Finset ℕ)
    (ws : List (Fin n → ℕ)) (hws : ∀ w ∈ ws, IsIoaTuple state.1 state.2 w) :
    ∀ x ∈ (ioaOpFold state ws).1.labels, x ∉ state.1.labels →
      ∀ i : Fin n, ∃ v ∈ state.1.labels, v ∉ state.2 ∧
        RiPath (ioaOpFold state ws).1.rel i v x := by
  induction ws generalizing state with
  | nil => intro x hx hnx; exact absurd hx hnx
  | cons w₀ ws ih =>
    have hw₀ : IsIoaTuple state.1 state.2 w₀ := hws w₀ (by simp)
    have hws' : ∀ w ∈ ws, IsIoaTuple (ioaOpStep state w₀).1 (ioaOpStep state w₀).2 w := by
      intro w hw i
      have hwi := hws w (by simp [hw]) i
      refine ⟨Sequent.labels_mono (ioaOpStep_subset state w₀) hwi.1, ?_⟩
      simp only [ioaOpStep_ioa, Finset.mem_insert, not_or]
      exact ⟨fun h' ↦ ioaOpStepLabel_not_mem_labels state (h' ▸ hwi.1), hwi.2⟩
    intro x hx hnx i
    by_cases hx1 : x ∈ (ioaOpStep state w₀).1.labels
    · rcases mem_labels_union_ioa hx1 with h' | ⟨j, hxw⟩ | hxu
      · exact absurd h' hnx
      · exact absurd (hxw ▸ (hw₀ j).1) hnx
      · subst hxu
        have hrel : (i, w₀ i, ioaOpStepLabel state) ∈ (ioaOpFold (ioaOpStep state w₀) ws).1.rel :=
          Sequent.subset_rel (ioaOpFold_subset (ioaOpStep state w₀) ws)
            (Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩))
        exact ⟨w₀ i, (hw₀ i).1, (hw₀ i).2, riPath_step hrel⟩
    · rcases ih (ioaOpStep state w₀) hws' x hx hx1 i with ⟨v, hv1, hv_nioa, hpath⟩
      have hvsdiff : v ∈ (ioaOpStep state w₀).1.labels \ (ioaOpStep state w₀).2 :=
        Finset.mem_sdiff.mpr ⟨hv1, hv_nioa⟩
      rw [ioaOpStep_labels_sdiff state w₀ (fun j ↦ (hw₀ j).1), Finset.mem_sdiff] at hvsdiff
      exact ⟨v, hvsdiff.1, hvsdiff.2, hpath⟩

/-- Finite set of unsatisfied `Ioa^T`-tuples of `(Λ, ioaLabels)` (`proofsearch_new.tex:65`). -/
noncomputable def unsatisfiedIoaTuples {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) :
    Finset (Fin n → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin n ↦ Λ.labels \ ioaLabels)).filter
    (fun w ↦ ¬ IoaTupleSatisfied Λ ioaLabels w)

theorem mem_unsatisfiedIoaTuples_iff {n : ℕ} {Λ : Sequent n} {ioaLabels : Finset ℕ}
    {w : Fin n → ℕ} :
    w ∈ unsatisfiedIoaTuples Λ ioaLabels ↔
      IsIoaTuple Λ ioaLabels w ∧ ¬ IoaTupleSatisfied Λ ioaLabels w := by
  classical
  simp [unsatisfiedIoaTuples, IsIoaTuple, Fintype.mem_piFinset, Finset.mem_sdiff]

/-- The `IoaOp` operation (`def:ioa-terminology-operation`, `proofsearch_new.tex:65-69`):
applies `ioa` with a fresh label for every unsatisfied `Ioa^T`-tuple of `Λ`. -/
noncomputable def ioaOp {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) : Sequent n × Finset ℕ :=
  ioaOpFold (Λ, ioaLabels) (unsatisfiedIoaTuples Λ ioaLabels).toList

theorem ioaOp_def {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) :
    ioaOp Λ ioaLabels = ioaOpFold (Λ, ioaLabels) (unsatisfiedIoaTuples Λ ioaLabels).toList := by
  rfl

theorem ioaOp_subset {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) :
    Λ ⊆ (ioaOp Λ ioaLabels).1 := ioaOpFold_subset (Λ, ioaLabels) _

theorem ioaOp_ioa_subset {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) :
    ioaLabels ⊆ (ioaOp Λ ioaLabels).2 := ioaOpFold_ioa_subset (Λ, ioaLabels) _

theorem ioaOp_ideal {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) :
    (ioaOp Λ ioaLabels).1.ideal = Λ.ideal := ioaOpFold_ideal (Λ, ioaLabels) _

theorem ioaOp_gamma {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) :
    (ioaOp Λ ioaLabels).1.gamma = Λ.gamma := ioaOpFold_gamma (Λ, ioaLabels) _

theorem ioaOp_labels_sdiff {n : ℕ} (Λ : Sequent n) (ioaLabels : Finset ℕ) :
    (ioaOp Λ ioaLabels).1.labels \ (ioaOp Λ ioaLabels).2 = Λ.labels \ ioaLabels := by
  refine ioaOpFold_labels_sdiff (Λ, ioaLabels) _ fun w hw i ↦ ?_
  rw [Finset.mem_toList, mem_unsatisfiedIoaTuples_iff] at hw
  exact (hw.1 i).1

/-- Extending a thread by `ioaOpFold` over a list of `Ioa^T`-tuples yields a valid thread. -/
def Thread.appendIoaOpFold {n k : ℕ} {start Λ : Sequent n} {ioa : Finset ℕ}
    (t : Thread n k start Λ ioa) (ws : List (Fin n → ℕ))
    (hws : ∀ w ∈ ws, IsIoaTuple Λ ioa w) :
    Thread n k start (ioaOpFold (Λ, ioa) ws).1 (ioaOpFold (Λ, ioa) ws).2 :=
  match ws with
  | [] => t
  | w :: ws' =>
    have hw : IsIoaTuple Λ ioa w := hws w (by simp)
    have hstep : ThreadStep n k Λ ioa (.ioa w (ioaOpStepLabel (Λ, ioa)))
        (ioaOpStep (Λ, ioa) w).1 (ioaOpStep (Λ, ioa) w).2 :=
      .ioa w (ioaOpStepLabel (Λ, ioa)) hw
        (ioaOpStepLabel_not_mem_labels (Λ, ioa)) (ioaOpStepLabel_not_mem_ioa (Λ, ioa))
    have hws' : ∀ w' ∈ ws', IsIoaTuple (ioaOpStep (Λ, ioa) w).1 (ioaOpStep (Λ, ioa) w).2 w' := by
      intro w' hw' i
      have hwi := hws w' (by simp [hw']) i
      refine ⟨Sequent.labels_mono (ioaOpStep_subset (Λ, ioa) w) hwi.1, ?_⟩
      simp only [ioaOpStep_ioa, Finset.mem_insert, not_or]
      exact ⟨fun h' ↦ ioaOpStepLabel_not_mem_labels (Λ, ioa) (h' ▸ hwi.1), hwi.2⟩
    (t.snoc (.ioa w (ioaOpStepLabel (Λ, ioa))) hstep).appendIoaOpFold ws' hws'

/-- `lem:IOA-sat` (`proofsearch_new.tex:84-99`): when `0 < n` and every existing `Ioa^T`-label
in `Lab(Λ)` is `R^i`-reachable from a non-`Ioa^T`-label in `Lab(Λ)`, every `n`-tuple in
`Lab(ioaOp Λ)^n` is `Ioa^T`-satisfied in `ioaOp Λ`. -/
theorem ioaOp_satisfied {n : ℕ} (hn : 0 < n) (Λ : Sequent n) (ioaLabels : Finset ℕ)
    (hprior : ∀ u ∈ ioaLabels, u ∈ Λ.labels →
      ∀ i : Fin n, ∃ v ∈ Λ.labels, v ∉ ioaLabels ∧ RiPath Λ.rel i v u) :
    IoaSequentSatisfied (ioaOp Λ ioaLabels).1 (ioaOp Λ ioaLabels).2 := by
  intro w hw
  let Λ' := (ioaOp Λ ioaLabels).1
  let ioa' := (ioaOp Λ ioaLabels).2
  have hsub : Λ ⊆ Λ' := ioaOp_subset Λ ioaLabels
  have hioa_sub : ioaLabels ⊆ ioa' := ioaOp_ioa_subset Λ ioaLabels
  have hws : ∀ w₀ ∈ (unsatisfiedIoaTuples Λ ioaLabels).toList, IsIoaTuple Λ ioaLabels w₀ := by
    intro w₀ hw₀; rw [Finset.mem_toList, mem_unsatisfiedIoaTuples_iff] at hw₀; exact hw₀.1
  have hrep : ∀ i : Fin n, ∃ v ∈ Λ.labels, v ∉ ioaLabels ∧ RiPath Λ'.rel i v (w i) := by
    intro i
    by_cases hmem : w i ∈ Λ.labels
    · by_cases hioa : w i ∈ ioaLabels
      · rcases hprior (w i) hioa hmem i with ⟨v, hv_lab, hv_nioa, hpath⟩
        exact ⟨v, hv_lab, hv_nioa, riPath_mono (Sequent.subset_rel hsub) hpath⟩
      · exact ⟨w i, hmem, hioa, riPath_refl _ _ _⟩
    · exact ioaOpFold_new_label_pred (Λ, ioaLabels) _ hws (w i) (hw i) hmem i
  choose v hv_lab hv_nioa hv_path using hrep
  have hv_tuple : IsIoaTuple Λ ioaLabels v := fun i ↦ ⟨hv_lab i, hv_nioa i⟩
  have hv_sat : IoaTupleSatisfied Λ' ioa' v := by
    by_cases hsat : IoaTupleSatisfied Λ ioaLabels v
    · rcases hsat with ⟨z, hz_lab, hz_ioa, hz_path⟩
      exact ⟨z, Sequent.labels_mono hsub hz_lab, hioa_sub hz_ioa,
        fun i ↦ riPath_mono (Sequent.subset_rel hsub) (hz_path i)⟩
    · have hmem_list : v ∈ (unsatisfiedIoaTuples Λ ioaLabels).toList := by
        rw [Finset.mem_toList, mem_unsatisfiedIoaTuples_iff]; exact ⟨hv_tuple, hsat⟩
      exact ioaOpFold_mem_satisfied hn (Λ, ioaLabels) _ v hmem_list
  rcases hv_sat with ⟨z, hz_lab, hz_ioa, hz_path⟩
  exact ⟨z, hz_lab, hz_ioa, fun i ↦ riPath_trans (riPath_symm (hv_path i)) (hz_path i)⟩

end

end Papers.arxiv_2402_03148
