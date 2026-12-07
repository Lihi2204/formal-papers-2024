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

public import Papers.arxiv_2402_03148.Semantics
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Labeled Sequents, Label Substitution, and `R^i`-Paths

Formalizes labeled sequents (`def:language_seq`), sequent semantics (`def:sequent-semantics-dsn`),
label substitution (`calculi.tex:255`), `R^i`-paths (`def:Ri-path`, `lem:ripath-equiv-rel`), and
the corresponding graph of a labeled sequent (`proofsearch_new.tex:898`).

## Main declarations
- `Papers.arxiv_2402_03148.Sequent`: Finite sets of relational atoms and labeled formulae.
- `Papers.arxiv_2402_03148.Sequent.labels`, `restrict`, `subst`, `Subset`.
- `Papers.arxiv_2402_03148.RiPath`, `riPath_equivalence`: `R^i`-path equivalence relation.
- `Papers.arxiv_2402_03148.SatSeq`, `ValidSeq`: Semantic interpretation of labeled sequents.
- `Papers.arxiv_2402_03148.SequentGraph`: Graph representation `G(Λ)` of a labeled sequent.

## Source correspondence
- `calculi.tex` (`def:language_seq`, `def:sequent-semantics-dsn`, line 255).
- `proofsearch_new.tex` (`def:Ri-path`, `lem:ripath-equiv-rel`, line 898).
-/

namespace Papers.arxiv_2402_03148

public section

/-- A labeled sequent `Λ := R ⇒ Γ` represented by finite sets of relational choice atoms
`R_{[i]} w u` (`rel`), deontic ideality atoms `I_{⊗_i} w` (`ideal`), and labeled formulae
`w : φ` (`gamma`), with labels in `ℕ`. -/
@[ext]
structure Sequent (n : ℕ) where
  /-- Finite set of relational choice atoms `R_{[i]} w u`. -/
  rel : Finset (Fin n × ℕ × ℕ)
  /-- Finite set of deontic ideality atoms `I_{⊗_i} w`. -/
  ideal : Finset (Fin n × ℕ)
  /-- Finite set of labeled formulae `w : φ`. -/
  gamma : Finset (ℕ × Formula n)
  deriving DecidableEq

namespace Sequent

/-- Empty sequent `∅ ⇒ ∅`. -/
def empty (n : ℕ) : Sequent n := ⟨∅, ∅, ∅⟩

@[simp] theorem empty_rel (n : ℕ) : (empty n).rel = ∅ := by rfl
@[simp] theorem empty_ideal (n : ℕ) : (empty n).ideal = ∅ := by rfl
@[simp] theorem empty_gamma (n : ℕ) : (empty n).gamma = ∅ := by rfl

/-- Initial single-formula sequent `∅ ⇒ w : φ`. -/
def singleton (n : ℕ) (w : ℕ) (φ : Formula n) : Sequent n := ⟨∅, ∅, {(w, φ)}⟩

@[simp] theorem singleton_rel (n : ℕ) (w : ℕ) (φ : Formula n) : (singleton n w φ).rel = ∅ := by
  rfl
@[simp] theorem singleton_ideal (n : ℕ) (w : ℕ) (φ : Formula n) : (singleton n w φ).ideal = ∅ := by
  rfl
@[simp] theorem singleton_gamma (n : ℕ) (w : ℕ) (φ : Formula n) :
    (singleton n w φ).gamma = {(w, φ)} := by rfl

/-- Componentwise inclusion `Λ₁ ⊆ Λ₂` of labeled sequents. -/
def Subset {n : ℕ} (Λ₁ Λ₂ : Sequent n) : Prop :=
  Λ₁.rel ⊆ Λ₂.rel ∧ Λ₁.ideal ⊆ Λ₂.ideal ∧ Λ₁.gamma ⊆ Λ₂.gamma

instance {n : ℕ} : HasSubset (Sequent n) := ⟨Subset⟩

theorem subset_def {n : ℕ} (Λ₁ Λ₂ : Sequent n) :
    (Λ₁ ⊆ Λ₂) = (Λ₁.rel ⊆ Λ₂.rel ∧ Λ₁.ideal ⊆ Λ₂.ideal ∧ Λ₁.gamma ⊆ Λ₂.gamma) := by
  rfl

theorem subset_iff {n : ℕ} {Λ₁ Λ₂ : Sequent n} :
    Λ₁ ⊆ Λ₂ ↔ Λ₁.rel ⊆ Λ₂.rel ∧ Λ₁.ideal ⊆ Λ₂.ideal ∧ Λ₁.gamma ⊆ Λ₂.gamma := by
  rfl

theorem subset_mk {n : ℕ} {Λ₁ Λ₂ : Sequent n} (hrel : Λ₁.rel ⊆ Λ₂.rel)
    (hideal : Λ₁.ideal ⊆ Λ₂.ideal) (hgamma : Λ₁.gamma ⊆ Λ₂.gamma) : Λ₁ ⊆ Λ₂ :=
  ⟨hrel, hideal, hgamma⟩

theorem subset_rel {n : ℕ} {Λ₁ Λ₂ : Sequent n} (h : Λ₁ ⊆ Λ₂) : Λ₁.rel ⊆ Λ₂.rel := h.1
theorem subset_ideal {n : ℕ} {Λ₁ Λ₂ : Sequent n} (h : Λ₁ ⊆ Λ₂) : Λ₁.ideal ⊆ Λ₂.ideal := h.2.1
theorem subset_gamma {n : ℕ} {Λ₁ Λ₂ : Sequent n} (h : Λ₁ ⊆ Λ₂) : Λ₁.gamma ⊆ Λ₂.gamma := h.2.2

@[simp] theorem subset_refl {n : ℕ} (Λ : Sequent n) : Λ ⊆ Λ :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _⟩

theorem subset_trans {n : ℕ} {Λ₁ Λ₂ Λ₃ : Sequent n} (h₁ : Λ₁ ⊆ Λ₂) (h₂ : Λ₂ ⊆ Λ₃) :
    Λ₁ ⊆ Λ₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- Finite set `Lab(Λ)` of all world labels appearing in `Λ`. -/
def labels {n : ℕ} (Λ : Sequent n) : Finset ℕ :=
  (Λ.rel.image (fun p ↦ p.2.1)) ∪ (Λ.rel.image (fun p ↦ p.2.2)) ∪
    (Λ.ideal.image (fun p ↦ p.2)) ∪ (Λ.gamma.image (fun p ↦ p.1))

theorem mem_labels_iff {n : ℕ} {Λ : Sequent n} {w : ℕ} :
    w ∈ Λ.labels ↔
      (∃ i u, (i, w, u) ∈ Λ.rel) ∨ (∃ i u, (i, u, w) ∈ Λ.rel) ∨
      (∃ i, (i, w) ∈ Λ.ideal) ∨ (∃ φ, (w, φ) ∈ Λ.gamma) := by
  simp [labels, Finset.mem_union, Finset.mem_image]

theorem labels_mono {n : ℕ} {Λ₁ Λ₂ : Sequent n} (h : Λ₁ ⊆ Λ₂) :
    Λ₁.labels ⊆ Λ₂.labels := by
  intro w hw
  rw [mem_labels_iff] at hw ⊢
  rcases hw with ⟨i, u, h'⟩ | ⟨i, u, h'⟩ | ⟨i, h'⟩ | ⟨φ, h'⟩
  · exact Or.inl ⟨i, u, h.1 h'⟩
  · exact Or.inr (Or.inl ⟨i, u, h.1 h'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, h.2.1 h'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨φ, h.2.2 h'⟩))

/-- Fresh label outside `Λ.labels`. -/
def fresh {n : ℕ} (Λ : Sequent n) : ℕ :=
  Λ.labels.sup id + 1

theorem fresh_def {n : ℕ} (Λ : Sequent n) : Λ.fresh = Λ.labels.sup id + 1 := by rfl

theorem not_mem_labels_of_fresh_le {n : ℕ} (Λ : Sequent n) {u : ℕ} (h : Λ.fresh ≤ u) :
    u ∉ Λ.labels := by
  intro hmem
  have hle : u ≤ Λ.labels.sup id := Finset.le_sup (f := id) hmem
  rw [fresh_def] at h
  omega

theorem fresh_not_mem_labels {n : ℕ} (Λ : Sequent n) : Λ.fresh ∉ Λ.labels :=
  Λ.not_mem_labels_of_fresh_le (Nat.le_refl _)

/-- Restriction `Γ ↾ w := {φ | (w, φ) ∈ Λ.gamma}`. -/
def restrict {n : ℕ} (Λ : Sequent n) (w : ℕ) : Finset (Formula n) :=
  (Λ.gamma.filter (fun p ↦ p.1 = w)).image (fun p ↦ p.2)

@[simp]
theorem mem_restrict_iff {n : ℕ} {Λ : Sequent n} {w : ℕ} {φ : Formula n} :
    φ ∈ Λ.restrict w ↔ (w, φ) ∈ Λ.gamma := by
  simp [restrict, Finset.mem_image, Finset.mem_filter]

/-- Ideality profile `I ↾ w := {i | (i, w) ∈ Λ.ideal}`. -/
def idealAt {n : ℕ} (Λ : Sequent n) (w : ℕ) : Finset (Fin n) :=
  (Λ.ideal.filter (fun p ↦ p.2 = w)).image (fun p ↦ p.1)

@[simp]
theorem mem_idealAt_iff {n : ℕ} {Λ : Sequent n} {w : ℕ} {i : Fin n} :
    i ∈ Λ.idealAt w ↔ (i, w) ∈ Λ.ideal := by
  simp [idealAt, Finset.mem_image, Finset.mem_filter]

/-- Label substitution `(a / b)` on a single label. -/
def substLabel (a b x : ℕ) : ℕ := if x = b then a else x

theorem substLabel_def (a b x : ℕ) : substLabel a b x = if x = b then a else x := by rfl
@[simp] theorem substLabel_self (a b : ℕ) : substLabel a b b = a := by simp [substLabel]
@[simp] theorem substLabel_ne (a b x : ℕ) (h : x ≠ b) : substLabel a b x = x := by
  simp [substLabel, h]

/-- Label substitution `Λ(a / b)` replacing every occurrence of `b` by `a`. -/
def subst {n : ℕ} (Λ : Sequent n) (a b : ℕ) : Sequent n where
  rel := Λ.rel.image (fun p ↦ (p.1, substLabel a b p.2.1, substLabel a b p.2.2))
  ideal := Λ.ideal.image (fun p ↦ (p.1, substLabel a b p.2))
  gamma := Λ.gamma.image (fun p ↦ (substLabel a b p.1, p.2))

@[simp]
theorem mem_subst_rel_iff {n : ℕ} {Λ : Sequent n} {a b : ℕ} {i : Fin n} {w u : ℕ} :
    (i, w, u) ∈ (Λ.subst a b).rel ↔
      ∃ w' u', (i, w', u') ∈ Λ.rel ∧ substLabel a b w' = w ∧ substLabel a b u' = u := by
  simp only [subst, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨i', w', u', h, rfl, hw, hu⟩; exact ⟨w', u', h, hw, hu⟩
  · rintro ⟨w', u', h, hw, hu⟩; exact ⟨i, w', u', h, rfl, hw, hu⟩

@[simp]
theorem mem_subst_ideal_iff {n : ℕ} {Λ : Sequent n} {a b : ℕ} {i : Fin n} {w : ℕ} :
    (i, w) ∈ (Λ.subst a b).ideal ↔
      ∃ w', (i, w') ∈ Λ.ideal ∧ substLabel a b w' = w := by
  simp only [subst, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨i', w', h, rfl, hw⟩; exact ⟨w', h, hw⟩
  · rintro ⟨w', h, hw⟩; exact ⟨i, w', h, rfl, hw⟩

@[simp]
theorem mem_subst_gamma_iff {n : ℕ} {Λ : Sequent n} {a b : ℕ} {w : ℕ} {φ : Formula n} :
    (w, φ) ∈ (Λ.subst a b).gamma ↔
      ∃ w', (w', φ) ∈ Λ.gamma ∧ substLabel a b w' = w := by
  simp only [subst, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨w', φ', h, hw, rfl⟩; exact ⟨w', h, hw⟩
  · rintro ⟨w', h, hw⟩; exact ⟨w', φ, h, hw, rfl⟩

@[simp]
theorem substLabel_eq_self (a x : ℕ) : substLabel a a x = x := by
  by_cases hx : x = a <;> simp [substLabel, hx]

theorem subst_self {n : ℕ} (Λ : Sequent n) (a : ℕ) : Λ.subst a a = Λ := by
  ext p
  · rcases p with ⟨i, w, u⟩; simp [mem_subst_rel_iff]
  · rcases p with ⟨i, w⟩; simp [mem_subst_ideal_iff]
  · rcases p with ⟨w, φ⟩; simp [mem_subst_gamma_iff]

theorem mem_labels_subst {n : ℕ} {Λ : Sequent n} {a b x : ℕ} :
    x ∈ (Λ.subst a b).labels ↔ ∃ y ∈ Λ.labels, substLabel a b y = x := by
  rw [mem_labels_iff]
  simp only [mem_subst_rel_iff, mem_subst_ideal_iff, mem_subst_gamma_iff]
  constructor
  · rintro (⟨i, u, w', u', h, hw, rfl⟩ | ⟨i, u, w', u', h, rfl, hu⟩ |
      ⟨i, w', h, hw⟩ | ⟨φ, w', h, hw⟩)
    · exact ⟨w', mem_labels_iff.mpr (Or.inl ⟨i, u', h⟩), hw⟩
    · exact ⟨u', mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w', h⟩)), hu⟩
    · exact ⟨w', mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, h⟩))), hw⟩
    · exact ⟨w', mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, h⟩))), hw⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_labels_iff] at hy
    rcases hy with ⟨i, u, h⟩ | ⟨i, u, h⟩ | ⟨i, h⟩ | ⟨φ, h⟩
    · exact Or.inl ⟨i, substLabel a b u, y, u, h, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨i, substLabel a b u, u, y, h, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, y, h, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨φ, y, h, rfl⟩))

theorem subst_not_mem_labels {n : ℕ} {Λ : Sequent n} {a b u : ℕ}
    (hu : u ∉ Λ.labels) (hua : u ≠ a) : u ∉ (Λ.subst a b).labels := by
  rw [mem_labels_subst]
  rintro ⟨y, hy, hxy⟩
  by_cases hyb : y = b
  · subst hyb; simp only [substLabel_self] at hxy; exact hua hxy.symm
  · rw [substLabel_ne a b y hyb] at hxy; subst hxy; exact hu hy

theorem subst_not_mem_labels_of_eq {n : ℕ} {Λ : Sequent n} {a u : ℕ}
    (hu : u ∉ Λ.labels) (hua : u ≠ a) : u ∉ (Λ.subst a u).labels :=
  subst_not_mem_labels hu hua

theorem subst_eq_of_not_mem_labels {n : ℕ} {Λ : Sequent n} {a b : ℕ}
    (hb : b ∉ Λ.labels) : Λ.subst a b = Λ := by
  ext p
  · rcases p with ⟨i, w, u⟩
    simp only [mem_subst_rel_iff]
    constructor
    · rintro ⟨w', u', h, rfl, rfl⟩
      have hw' : w' ≠ b := fun h' ↦ hb (h' ▸ mem_labels_iff.mpr (Or.inl ⟨i, u', h⟩))
      have hu' : u' ≠ b := fun h' ↦ hb (h' ▸ mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w', h⟩)))
      simpa [substLabel, hw', hu'] using h
    · intro h
      have hw : w ≠ b := fun h' ↦ hb (h' ▸ mem_labels_iff.mpr (Or.inl ⟨i, u, h⟩))
      have hu : u ≠ b := fun h' ↦ hb (h' ▸ mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w, h⟩)))
      exact ⟨w, u, h, by simp [substLabel, hw], by simp [substLabel, hu]⟩
  · rcases p with ⟨i, w⟩
    simp only [mem_subst_ideal_iff]
    constructor
    · rintro ⟨w', h, rfl⟩
      have hw' : w' ≠ b :=
        fun h' ↦ hb (h' ▸ mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, h⟩))))
      simpa [substLabel, hw'] using h
    · intro h
      have hw : w ≠ b :=
        fun h' ↦ hb (h' ▸ mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, h⟩))))
      exact ⟨w, h, by simp [substLabel, hw]⟩
  · rcases p with ⟨w, φ⟩
    simp only [mem_subst_gamma_iff]
    constructor
    · rintro ⟨w', h, rfl⟩
      have hw' : w' ≠ b :=
        fun h' ↦ hb (h' ▸ mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, h⟩))))
      simpa [substLabel, hw'] using h
    · intro h
      have hw : w ≠ b :=
        fun h' ↦ hb (h' ▸ mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, h⟩))))
      exact ⟨w, h, by simp [substLabel, hw]⟩

theorem subst_mono {n : ℕ} {Λ₁ Λ₂ : Sequent n} (a b : ℕ) (h : Λ₁ ⊆ Λ₂) :
    Λ₁.subst a b ⊆ Λ₂.subst a b := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, w, u⟩ hp
    rw [mem_subst_rel_iff] at hp ⊢
    rcases hp with ⟨w', u', hw', rfl, rfl⟩
    exact ⟨w', u', h.1 hw', rfl, rfl⟩
  · rintro ⟨i, w⟩ hp
    rw [mem_subst_ideal_iff] at hp ⊢
    rcases hp with ⟨w', hw', rfl⟩
    exact ⟨w', h.2.1 hw', rfl⟩
  · rintro ⟨w, φ⟩ hp
    rw [mem_subst_gamma_iff] at hp ⊢
    rcases hp with ⟨w', hw', rfl⟩
    exact ⟨w', h.2.2 hw', rfl⟩

theorem subst_rel_congr {n : ℕ} {Λ₁ Λ₂ : Sequent n} (h : Λ₁.rel = Λ₂.rel) (a b : ℕ) :
    (Λ₁.subst a b).rel = (Λ₂.subst a b).rel := by
  ext ⟨i, w, u⟩
  simp only [mem_subst_rel_iff, h]

theorem subst_ideal_congr {n : ℕ} {Λ₁ Λ₂ : Sequent n} (h : Λ₁.ideal = Λ₂.ideal) (a b : ℕ) :
    (Λ₁.subst a b).ideal = (Λ₂.subst a b).ideal := by
  ext ⟨i, w⟩
  simp only [mem_subst_ideal_iff, h]

theorem subst_gamma_congr {n : ℕ} {Λ₁ Λ₂ : Sequent n} (h : Λ₁.gamma = Λ₂.gamma) (a b : ℕ) :
    (Λ₁.subst a b).gamma = (Λ₂.subst a b).gamma := by
  ext ⟨w, φ⟩
  simp only [mem_subst_gamma_iff, h]

theorem subst_rel_eq_of_not_mem_labels {n : ℕ} {Λ Λ' : Sequent n} {a b : ℕ}
    (hb : b ∉ Λ.labels) (h : Λ'.rel = Λ.rel) : (Λ'.subst a b).rel = Λ.rel := by
  rw [subst_rel_congr h a b, subst_eq_of_not_mem_labels hb]

theorem subst_ideal_eq_of_not_mem_labels {n : ℕ} {Λ Λ' : Sequent n} {a b : ℕ}
    (hb : b ∉ Λ.labels) (h : Λ'.ideal = Λ.ideal) : (Λ'.subst a b).ideal = Λ.ideal := by
  rw [subst_ideal_congr h a b, subst_eq_of_not_mem_labels hb]

theorem subst_gamma_eq_of_not_mem_labels {n : ℕ} {Λ Λ' : Sequent n} {a b : ℕ}
    (hb : b ∉ Λ.labels) (h : Λ'.gamma = Λ.gamma) : (Λ'.subst a b).gamma = Λ.gamma := by
  rw [subst_gamma_congr h a b, subst_eq_of_not_mem_labels hb]

theorem subst_rel_subset {n : ℕ} {Λ₁ Λ₂ Λ' : Sequent n} {a b : ℕ}
    {R : Finset (Fin n × ℕ × ℕ)}
    (hsub : Λ₂.subst a b ⊆ Λ') (h : Λ₁.rel = Λ₂.rel) (hR : Λ'.rel ⊆ R) :
    (Λ₁.subst a b).rel ⊆ R := by
  rw [subst_rel_congr h a b]; exact (subset_rel hsub).trans hR

theorem subst_ideal_subset {n : ℕ} {Λ₁ Λ₂ Λ' : Sequent n} {a b : ℕ}
    {I : Finset (Fin n × ℕ)}
    (hsub : Λ₂.subst a b ⊆ Λ') (h : Λ₁.ideal = Λ₂.ideal) (hI : Λ'.ideal ⊆ I) :
    (Λ₁.subst a b).ideal ⊆ I := by
  rw [subst_ideal_congr h a b]; exact (subset_ideal hsub).trans hI

theorem subst_gamma_subset {n : ℕ} {Λ₁ Λ₂ Λ' : Sequent n} {a b : ℕ}
    {G : Finset (ℕ × Formula n)}
    (hsub : Λ₂.subst a b ⊆ Λ') (h : Λ₁.gamma = Λ₂.gamma) (hG : Λ'.gamma ⊆ G) :
    (Λ₁.subst a b).gamma ⊆ G := by
  rw [subst_gamma_congr h a b]; exact (subset_gamma hsub).trans hG

theorem subst_rel_subset_of_not_mem {n : ℕ} {Λ₁ Λ₂ : Sequent n} {a b : ℕ}
    {R : Finset (Fin n × ℕ × ℕ)}
    (hb : b ∉ Λ₂.labels) (h : Λ₁.rel = Λ₂.rel) (hR : Λ₂.rel ⊆ R) :
    (Λ₁.subst a b).rel ⊆ R := by
  rw [subst_rel_congr h a b, subst_eq_of_not_mem_labels hb]; exact hR

theorem subst_ideal_subset_of_not_mem {n : ℕ} {Λ₁ Λ₂ : Sequent n} {a b : ℕ}
    {I : Finset (Fin n × ℕ)}
    (hb : b ∉ Λ₂.labels) (h : Λ₁.ideal = Λ₂.ideal) (hI : Λ₂.ideal ⊆ I) :
    (Λ₁.subst a b).ideal ⊆ I := by
  rw [subst_ideal_congr h a b, subst_eq_of_not_mem_labels hb]; exact hI

theorem subst_gamma_subset_of_not_mem {n : ℕ} {Λ₁ Λ₂ : Sequent n} {a b : ℕ}
    {G : Finset (ℕ × Formula n)}
    (hb : b ∉ Λ₂.labels) (h : Λ₁.gamma = Λ₂.gamma) (hG : Λ₂.gamma ⊆ G) :
    (Λ₁.subst a b).gamma ⊆ G := by
  rw [subst_gamma_congr h a b, subst_eq_of_not_mem_labels hb]; exact hG

end Sequent

/-- Undirected `R_{[i]}` adjacency `w ~_i u` in a finite set of relational atoms `R`. -/
def RiStep {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (i : Fin n) (w u : ℕ) : Prop :=
  (i, w, u) ∈ R ∨ (i, u, w) ∈ R

/-- `R^i`-path relation `w ~_i^R u` (`def:Ri-path`, `proofsearch_new.tex:18-19`):
the reflexive-transitive closure of undirected `R_{[i]}` steps. -/
def RiPath {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (i : Fin n) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (RiStep R i)

theorem riPath_refl {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (i : Fin n) (w : ℕ) :
    RiPath R i w w :=
  Relation.ReflTransGen.refl

theorem riPath_step {n : ℕ} {R : Finset (Fin n × ℕ × ℕ)} {i : Fin n} {w u : ℕ}
    (h : (i, w, u) ∈ R) : RiPath R i w u :=
  Relation.ReflTransGen.single (Or.inl h)

theorem riPath_step_symm {n : ℕ} {R : Finset (Fin n × ℕ × ℕ)} {i : Fin n} {w u : ℕ}
    (h : (i, u, w) ∈ R) : RiPath R i w u :=
  Relation.ReflTransGen.single (Or.inr h)

theorem riPath_symm {n : ℕ} {R : Finset (Fin n × ℕ × ℕ)} {i : Fin n} {w u : ℕ}
    (h : RiPath R i w u) : RiPath R i u w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    have hrev : RiStep R i _ _ := hstep.elim Or.inr Or.inl
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hrev) ih

theorem riPath_trans {n : ℕ} {R : Finset (Fin n × ℕ × ℕ)} {i : Fin n} {w u v : ℕ}
    (h₁ : RiPath R i w u) (h₂ : RiPath R i u v) : RiPath R i w v :=
  Relation.ReflTransGen.trans h₁ h₂

/-- `lem:ripath-equiv-rel` (`proofsearch_new.tex:23-25`): `~_i^R` is an equivalence relation
(on `ℕ` and hence on `Lab(Λ)`). -/
theorem riPath_equivalence {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (i : Fin n) :
    Equivalence (RiPath R i) where
  refl := riPath_refl R i
  symm h := riPath_symm h
  trans h₁ h₂ := riPath_trans h₁ h₂

/-- Restriction of `RiPath` to `Lab(Λ)` is an equivalence relation (`lem:ripath-equiv-rel`). -/
theorem riPath_equivalence_on_labels {n : ℕ} (Λ : Sequent n) (i : Fin n) :
    Equivalence (fun w u : {x // x ∈ Λ.labels} ↦ RiPath Λ.rel i w.1 u.1) where
  refl w := riPath_refl Λ.rel i w.1
  symm h := riPath_symm h
  trans h₁ h₂ := riPath_trans h₁ h₂

theorem riPath_mono {n : ℕ} {R₁ R₂ : Finset (Fin n × ℕ × ℕ)} (hR : R₁ ⊆ R₂)
    {i : Fin n} {w u : ℕ} (h : RiPath R₁ i w u) : RiPath R₂ i w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    exact hstep.elim (fun ha ↦ Or.inl (hR ha)) (fun ha ↦ Or.inr (hR ha))

theorem riPath_tail {n : ℕ} {R : Finset (Fin n × ℕ × ℕ)} {i : Fin n} {w u v : ℕ}
    (hprev : RiPath R i w u) (hstep : (i, u, v) ∈ R ∨ (i, v, u) ∈ R) : RiPath R i w v :=
  Relation.ReflTransGen.tail hprev hstep

@[elab_as_elim]
theorem riPath_ind {n : ℕ} {R : Finset (Fin n × ℕ × ℕ)} {i : Fin n} {w : ℕ}
    {motive : (u : ℕ) → RiPath R i w u → Prop}
    (refl : motive w (riPath_refl R i w))
    (tail : ∀ {u v : ℕ} (hprev : RiPath R i w u) (hstep : (i, u, v) ∈ R ∨ (i, v, u) ∈ R),
      motive u hprev → motive v (riPath_tail hprev hstep))
    {u : ℕ} (h : RiPath R i w u) : motive u h := by
  induction h with
  | refl => exact refl
  | tail hprev hstep ih => exact tail hprev hstep ih

/-- Sequent satisfaction `M, I ⊨ Λ` (`def:sequent-semantics-dsn`, `calculi.tex:222-238`):
if every relational and ideality atom in `Λ` holds under interpretation `I : ℕ → W`,
then some labeled formula `(w, φ) ∈ Λ.gamma` is satisfied at `I w`. -/
def SatSeq {W : Type*} {n k : ℕ} (M : DSModel W n k) (I : ℕ → W) (Λ : Sequent n) : Prop :=
  ((∀ (i : Fin n) (w u : ℕ), (i, w, u) ∈ Λ.rel → (I w, I u) ∈ M.frame.rel i) ∧
   (∀ (i : Fin n) (w : ℕ), (i, w) ∈ Λ.ideal → I w ∈ M.frame.ideal i)) →
  ∃ (w : ℕ) (φ : Formula n), (w, φ) ∈ Λ.gamma ∧ Satisfies M (I w) φ

theorem satSeq_iff {W : Type*} {n k : ℕ} (M : DSModel W n k) (I : ℕ → W) (Λ : Sequent n) :
    SatSeq M I Λ ↔
      ((∀ (i : Fin n) (w u : ℕ), (i, w, u) ∈ Λ.rel → (I w, I u) ∈ M.frame.rel i) ∧
       (∀ (i : Fin n) (w : ℕ), (i, w) ∈ Λ.ideal → I w ∈ M.frame.ideal i)) →
      ∃ (w : ℕ) (φ : Formula n), (w, φ) ∈ Λ.gamma ∧ Satisfies M (I w) φ := by
  rfl

/-- Sequent validity `⊨ Λ` over `DS_n^k`-models in universe `u`. -/
def ValidSeq.{u} (n k : ℕ) (Λ : Sequent n) : Prop :=
  ∀ (W : Type u) (M : DSModel W n k) (I : ℕ → W), SatSeq M I Λ

theorem validSeq_iff.{u} {n k : ℕ} {Λ : Sequent n} :
    ValidSeq.{u} n k Λ ↔ ∀ (W : Type u) (M : DSModel W n k) (I : ℕ → W), SatSeq M I Λ := by
  rfl

theorem validSeq_singleton_iff.{u} {n k : ℕ} (w : ℕ) (φ : Formula n) :
    ValidSeq.{u} n k (Sequent.singleton n w φ) ↔ DSValid.{u} n k φ := by
  rw [validSeq_iff, dsValid_iff]
  constructor
  · intro h W M x
    have hsat := (satSeq_iff M (fun _ ↦ x) (Sequent.singleton n w φ)).mp
      (h W M (fun _ ↦ x))
      ⟨fun _ _ _ h' ↦ by simp at h', fun _ _ h' ↦ by simp at h'⟩
    rcases hsat with ⟨u', ψ, hmem, hu⟩
    simp only [Sequent.singleton_gamma, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact hu
  · intro h W M I
    rw [satSeq_iff]
    intro _
    exact ⟨w, φ, by simp, h W M (I w)⟩

/-- Graph representation `G(Λ) = (V, E, L)` of a labeled sequent (`proofsearch_new.tex:898`). -/
structure SequentGraph (n : ℕ) where
  /-- Set of vertices `Lab(Λ)`. -/
  vertices : Finset ℕ
  /-- Set of directed agent-labeled edges `(w, u, i)`. -/
  edges : Finset (ℕ × ℕ × Fin n)
  /-- Node labeling function `L(w) = Γ ↾ w`. -/
  labelFn : ℕ → Finset (Formula n)

/-- Construct the graph `G(Λ)` of a labeled sequent `Λ` (`proofsearch_new.tex:898`). -/
def Sequent.toGraph {n : ℕ} (Λ : Sequent n) : SequentGraph n where
  vertices := Λ.labels
  edges := Λ.rel.image (fun p ↦ (p.2.1, p.2.2, p.1))
  labelFn := Λ.restrict

@[simp]
theorem Sequent.toGraph_vertices {n : ℕ} (Λ : Sequent n) :
    Λ.toGraph.vertices = Λ.labels := by rfl

@[simp]
theorem Sequent.mem_toGraph_edges_iff {n : ℕ} {Λ : Sequent n} {w u : ℕ} {i : Fin n} :
    (w, u, i) ∈ Λ.toGraph.edges ↔ (i, w, u) ∈ Λ.rel := by
  simp only [Sequent.toGraph, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨i', w', u', h, rfl, rfl, rfl⟩; exact h
  · intro h; exact ⟨i, w, u, h, rfl, rfl, rfl⟩

@[simp]
theorem Sequent.toGraph_labelFn {n : ℕ} (Λ : Sequent n) (w : ℕ) :
    Λ.toGraph.labelFn w = Λ.restrict w := by rfl

end

end Papers.arxiv_2402_03148
