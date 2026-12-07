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

public import Papers.arxiv_2402_03148.Sequent
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod

/-!
# Labeled Sequent Calculi `G3DS_n^k`

Formalizes Section 3 (`calculi.tex`) of Lyon and van Berkel (`arXiv:2402.03148v2`): the labeled
sequent calculi `G3DS_n^k`, the example derivation of `⊗_i p → ◊[i]p`, soundness
(`thm:soundness-gtdsn`), generalized identity (`thm:gtdsnk-properties` item 1), and
height-preserving admissibility of weakening and label substitution
(`thm:gtdsnk-properties` item 2).

## Main declarations
- `Papers.arxiv_2402_03148.Derives`: Height-indexed derivations in `G3DS_n^k`.
- `Papers.arxiv_2402_03148.Provable`: Derivability predicate `G3DS_n^k ⊢ Λ`.
- `Papers.arxiv_2402_03148.derives_sound`: Soundness (`thm:gtdsnk-properties` item 5).
- `Papers.arxiv_2402_03148.ought_implies_can_derivable`: Example derivation (`calculi.tex:185`).
- `Papers.arxiv_2402_03148.derives_generalized_id`: Generalized identity
  (`thm:gtdsnk-properties` item 1).
- `Papers.arxiv_2402_03148.derives_wk_hp`, `derives_sub_hp`: Height-preserving `Wk` and `Sub`.

## Source correspondence
- `calculi.tex` (`fig:calculus`, lines 185–210, `fig:structural-rules`, `thm:gtdsnk-properties`).
-/

namespace Papers.arxiv_2402_03148

public section

/-- The `IOA` relational extension adding `(i, w i, u)` for all `i : Fin n`. -/
def ioaAtoms {n : ℕ} (w : Fin n → ℕ) (u : ℕ) : Finset (Fin n × ℕ × ℕ) :=
  Finset.univ.image (fun i ↦ (i, w i, u))

@[simp]
theorem mem_ioaAtoms_iff {n : ℕ} {w : Fin n → ℕ} {u : ℕ} {p : Fin n × ℕ × ℕ} :
    p ∈ ioaAtoms w u ↔ p.2.1 = w p.1 ∧ p.2.2 = u := by
  simp only [ioaAtoms, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨p.1, Prod.ext rfl (Prod.ext h₁.symm h₂.symm)⟩

theorem subst_ioaAtoms {n : ℕ} (a b : ℕ) (w : Fin n → ℕ) (u : ℕ) :
    (ioaAtoms w u).image (fun p ↦ (p.1, Sequent.substLabel a b p.2.1,
      Sequent.substLabel a b p.2.2)) =
    ioaAtoms (fun i ↦ Sequent.substLabel a b (w i)) (Sequent.substLabel a b u) := by
  ext p
  simp only [Finset.mem_image, mem_ioaAtoms_iff, Prod.exists]
  constructor
  · rintro ⟨i, w', u', ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨p.1, w p.1, u, ⟨rfl, rfl⟩, Prod.ext rfl (Prod.ext h₁.symm h₂.symm)⟩

/-- Height-indexed derivation tree in `G3DS_n^k` (`fig:calculus`, `calculi.tex:39-177`).
The `ℕ` index is the height of the derivation tree. -/
inductive Derives (n k : ℕ) : Sequent n → ℕ → Type
  | id {Λ : Sequent n} (w : ℕ) (p : ℕ)
      (hp : (w, .var p) ∈ Λ.gamma) (hn : (w, .nvar p) ∈ Λ.gamma) :
      Derives n k Λ 0
  | conR {Λ : Sequent n} {h₁ h₂ : ℕ} (w : ℕ) (φ ψ : Formula n)
      (hmem : (w, .and φ ψ) ∈ Λ.gamma)
      (d₁ : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, φ) Λ.gamma⟩ h₁)
      (d₂ : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, ψ) Λ.gamma⟩ h₂) :
      Derives n k Λ (max h₁ h₂ + 1)
  | disR {Λ : Sequent n} {h : ℕ} (w : ℕ) (φ ψ : Formula n)
      (hmem : (w, .or φ ψ) ∈ Λ.gamma)
      (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, φ) (insert (w, ψ) Λ.gamma)⟩ h) :
      Derives n k Λ (h + 1)
  | boxR {Λ : Sequent n} {h : ℕ} (w u : ℕ) (φ : Formula n)
      (hmem : (w, .box φ) ∈ Λ.gamma) (hu : u ∉ Λ.labels)
      (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ h) :
      Derives n k Λ (h + 1)
  | diaR {Λ : Sequent n} {h : ℕ} (w u : ℕ) (φ : Formula n)
      (hmem : (w, .dia φ) ∈ Λ.gamma)
      (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ h) :
      Derives n k Λ (h + 1)
  | agBoxR {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ) (φ : Formula n)
      (hmem : (w, .agBox i φ) ∈ Λ.gamma) (hu : u ∉ Λ.labels)
      (d : Derives n k ⟨insert (i, w, u) Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ h) :
      Derives n k Λ (h + 1)
  | agDiaR {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ) (φ : Formula n)
      (hrel : (i, w, u) ∈ Λ.rel) (hmem : (w, .agDia i φ) ∈ Λ.gamma)
      (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ h) :
      Derives n k Λ (h + 1)
  | oughtR {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ) (φ : Formula n)
      (hmem : (w, .ought i φ) ∈ Λ.gamma) (hu : u ∉ Λ.labels)
      (d : Derives n k ⟨Λ.rel, insert (i, u) Λ.ideal, insert (u, φ) Λ.gamma⟩ h) :
      Derives n k Λ (h + 1)
  | permR {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ) (φ : Formula n)
      (hideal : (i, u) ∈ Λ.ideal) (hmem : (w, .perm i φ) ∈ Λ.gamma)
      (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ h) :
      Derives n k Λ (h + 1)
  | ref {Λ : Sequent n} {h : ℕ} (i : Fin n) (w : ℕ)
      (d : Derives n k ⟨insert (i, w, w) Λ.rel, Λ.ideal, Λ.gamma⟩ h) :
      Derives n k Λ (h + 1)
  | euc {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u v : ℕ)
      (hwu : (i, w, u) ∈ Λ.rel) (hwv : (i, w, v) ∈ Λ.rel)
      (d : Derives n k ⟨insert (i, u, v) Λ.rel, Λ.ideal, Λ.gamma⟩ h) :
      Derives n k Λ (h + 1)
  | d2 {Λ : Sequent n} {h : ℕ} (i : Fin n) (u : ℕ)
      (hu : u ∉ Λ.labels)
      (d : Derives n k ⟨Λ.rel, insert (i, u) Λ.ideal, Λ.gamma⟩ h) :
      Derives n k Λ (h + 1)
  | d3 {Λ : Sequent n} {h : ℕ} (i : Fin n) (w u : ℕ)
      (hrel : (i, w, u) ∈ Λ.rel) (hideal : (i, w) ∈ Λ.ideal)
      (d : Derives n k ⟨Λ.rel, insert (i, u) Λ.ideal, Λ.gamma⟩ h) :
      Derives n k Λ (h + 1)
  | ioa {Λ : Sequent n} {h : ℕ} (w : Fin n → ℕ) (u : ℕ)
      (hu : u ∉ Λ.labels)
      (d : Derives n k ⟨Λ.rel ∪ ioaAtoms w u, Λ.ideal, Λ.gamma⟩ h) :
      Derives n k Λ (h + 1)
  | apc {Λ : Sequent n} (hk : 0 < k) (i : Fin n) (w : Fin (k + 1) → ℕ)
      (hs : ∀ m j : Fin (k + 1), m < j → ℕ)
      (d : ∀ m j : Fin (k + 1), (hmj : m < j) →
        Derives n k ⟨insert (i, w m, w j) Λ.rel, Λ.ideal, Λ.gamma⟩ (hs m j hmj)) :
      Derives n k Λ ((Finset.univ.sup fun p : Fin (k + 1) × Fin (k + 1) ↦
        if hp : p.1 < p.2 then hs p.1 p.2 hp else 0) + 1)

/-- Provability `G3DS_n^k ⊢ Λ` (`calculi.tex:180`). -/
def Provable (n k : ℕ) (Λ : Sequent n) : Prop :=
  ∃ h : ℕ, Nonempty (Derives n k Λ h)

theorem provable_iff (n k : ℕ) (Λ : Sequent n) :
    Provable n k Λ ↔ ∃ h : ℕ, Nonempty (Derives n k Λ h) :=
  Iff.rfl

/-- Helper to cast derivation height along equality. -/
def Derives.castHeight {n k : ℕ} {Λ : Sequent n} {h₁ h₂ : ℕ} (heq : h₁ = h₂)
    (d : Derives n k Λ h₁) : Derives n k Λ h₂ :=
  heq ▸ d

/-- Helper to cast sequent along equality. -/
def Derives.castSeq {n k : ℕ} {Λ₁ Λ₂ : Sequent n} {h : ℕ} (heq : Λ₁ = Λ₂)
    (d : Derives n k Λ₁ h) : Derives n k Λ₂ h :=
  heq ▸ d

private theorem derives_sound_sat.{u} {n k : ℕ} {Λ : Sequent n} {h : ℕ}
    (d : Derives n k Λ h) {W : Type u} (M : DSModel W n k) (I : ℕ → W) :
    ((∀ (i : Fin n) (w u : ℕ), (i, w, u) ∈ Λ.rel → (I w, I u) ∈ M.frame.rel i) ∧
     (∀ (i : Fin n) (w : ℕ), (i, w) ∈ Λ.ideal → I w ∈ M.frame.ideal i)) →
    ∃ (w : ℕ) (φ : Formula n), (w, φ) ∈ Λ.gamma ∧ Satisfies M (I w) φ := by
  intro ⟨hrel, hideal⟩
  induction d generalizing I with
  | id w p hp hn =>
    by_cases hval : I w ∈ M.val p
    · exact ⟨w, .var p, hp, by simpa using hval⟩
    · exact ⟨w, .nvar p, hn, by simpa using hval⟩
  | @conR Λ h₁ h₂ w φ ψ hmem _ _ ih₁ ih₂ =>
    rcases ih₁ I hrel hideal with ⟨u, χ, hχ, hsat⟩
    simp only [Finset.mem_insert, Prod.mk.injEq] at hχ
    rcases hχ with ⟨huw, hχφ⟩ | hχ
    · rcases ih₂ I hrel hideal with ⟨u', χ', hχ', hsat'⟩
      simp only [Finset.mem_insert, Prod.mk.injEq] at hχ'
      rcases hχ' with ⟨huw', hχψ⟩ | hχ'
      · exact ⟨w, .and φ ψ, hmem,
          by simpa using And.intro (huw ▸ hχφ ▸ hsat) (huw' ▸ hχψ ▸ hsat')⟩
      · exact ⟨u', χ', hχ', hsat'⟩
    · exact ⟨u, χ, hχ, hsat⟩
  | @disR Λ h w φ ψ hmem _ ih =>
    rcases ih I hrel hideal with ⟨u, χ, hχ, hsat⟩
    simp only [Finset.mem_insert, Prod.mk.injEq] at hχ
    rcases hχ with ⟨huw, hχφ⟩ | ⟨huw, hχψ⟩ | hχ
    · exact ⟨w, .or φ ψ, hmem, by simpa using Or.inl (huw ▸ hχφ ▸ hsat)⟩
    · exact ⟨w, .or φ ψ, hmem, by simpa using Or.inr (huw ▸ hχψ ▸ hsat)⟩
    · exact ⟨u, χ, hχ, hsat⟩
  | @boxR Λ h w u φ hmem hu _ ih =>
    by_cases hbox : Satisfies M (I w) (.box φ)
    · exact ⟨w, .box φ, hmem, hbox⟩
    · simp only [satisfies_box, not_forall] at hbox
      rcases hbox with ⟨x, hx⟩
      let I' : ℕ → W := fun y ↦ if y = u then x else I y
      have hrel' : ∀ i a b, (i, a, b) ∈ Λ.rel → (I' a, I' b) ∈ M.frame.rel i := by
        intro i a b hab
        have ha : a ≠ u := fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inl ⟨i, b, hab⟩))
        have hb : b ≠ u :=
          fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, a, hab⟩)))
        simp [I', ha, hb, hrel i a b hab]
      have hideal' : ∀ i a, (i, a) ∈ Λ.ideal → I' a ∈ M.frame.ideal i := by
        intro i a ha_mem
        have ha : a ≠ u :=
          fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, ha_mem⟩))))
        simp [I', ha, hideal i a ha_mem]
      rcases ih I' hrel' hideal' with ⟨v, χ, hχ, hsat⟩
      simp only [Finset.mem_insert, Prod.mk.injEq] at hχ
      rcases hχ with ⟨hvu, hχφ⟩ | hχ
      · have hsat' : Satisfies M (I' u) φ := hvu ▸ hχφ ▸ hsat
        simp only [I', ↓reduceIte] at hsat'; exact absurd hsat' hx
      · have hv : v ≠ u :=
          fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨χ, hχ⟩))))
        simp only [I'] at hsat
        exact ⟨v, χ, hχ, by simpa [hv] using hsat⟩
  | @diaR Λ h w u φ hmem _ ih =>
    rcases ih I hrel hideal with ⟨v, χ, hχ, hsat⟩
    simp only [Finset.mem_insert, Prod.mk.injEq] at hχ
    rcases hχ with ⟨hvu, hχφ⟩ | hχ
    · exact ⟨w, .dia φ, hmem, by simpa using ⟨I u, hvu ▸ hχφ ▸ hsat⟩⟩
    · exact ⟨v, χ, hχ, hsat⟩
  | @agBoxR Λ h i w u φ hmem hu _ ih =>
    by_cases hag : Satisfies M (I w) (.agBox i φ)
    · exact ⟨w, .agBox i φ, hmem, hag⟩
    · simp only [satisfies_agBox, not_forall] at hag
      rcases hag with ⟨x, hwx, hx⟩
      have hwu : w ≠ u :=
        fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨.agBox i φ, hmem⟩))))
      let I' : ℕ → W := fun y ↦ if y = u then x else I y
      have hrel' : ∀ j a b, (j, a, b) ∈ insert (i, w, u) Λ.rel →
          (I' a, I' b) ∈ M.frame.rel j := by
        intro j a b hab
        simp only [Finset.mem_insert, Prod.mk.injEq] at hab
        rcases hab with ⟨hj, ha, hb⟩ | hab
        · rw [hj, ha, hb]; simpa [I', hwu] using hwx
        · have ha : a ≠ u := fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inl ⟨j, b, hab⟩))
          have hb : b ≠ u :=
            fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨j, a, hab⟩)))
          simp [I', ha, hb, hrel j a b hab]
      have hideal' : ∀ j a, (j, a) ∈ Λ.ideal → I' a ∈ M.frame.ideal j := by
        intro j a ha_mem
        have ha : a ≠ u :=
          fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨j, ha_mem⟩))))
        simp [I', ha, hideal j a ha_mem]
      rcases ih I' hrel' hideal' with ⟨v, χ, hχ, hsat⟩
      simp only [Finset.mem_insert, Prod.mk.injEq] at hχ
      rcases hχ with ⟨hvu, hχφ⟩ | hχ
      · have hsat' : Satisfies M (I' u) φ := hvu ▸ hχφ ▸ hsat
        simp only [I', ↓reduceIte] at hsat'; exact absurd hsat' hx
      · have hv : v ≠ u :=
          fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨χ, hχ⟩))))
        simp only [I'] at hsat
        exact ⟨v, χ, hχ, by simpa [hv] using hsat⟩
  | @agDiaR Λ h i w u φ hru hmem _ ih =>
    rcases ih I hrel hideal with ⟨v, χ, hχ, hsat⟩
    simp only [Finset.mem_insert, Prod.mk.injEq] at hχ
    rcases hχ with ⟨hvu, hχφ⟩ | hχ
    · exact ⟨w, .agDia i φ, hmem, by simpa using ⟨I u, hrel i w u hru, hvu ▸ hχφ ▸ hsat⟩⟩
    · exact ⟨v, χ, hχ, hsat⟩
  | @oughtR Λ h i w u φ hmem hu _ ih =>
    by_cases hought : Satisfies M (I w) (.ought i φ)
    · exact ⟨w, .ought i φ, hmem, hought⟩
    · simp only [satisfies_ought, not_forall] at hought
      rcases hought with ⟨x, hix, hx⟩
      let I' : ℕ → W := fun y ↦ if y = u then x else I y
      have hrel' : ∀ j a b, (j, a, b) ∈ Λ.rel → (I' a, I' b) ∈ M.frame.rel j := by
        intro j a b hab
        have ha : a ≠ u := fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inl ⟨j, b, hab⟩))
        have hb : b ≠ u :=
          fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨j, a, hab⟩)))
        simp [I', ha, hb, hrel j a b hab]
      have hideal' : ∀ j a, (j, a) ∈ insert (i, u) Λ.ideal → I' a ∈ M.frame.ideal j := by
        intro j a ha_mem
        simp only [Finset.mem_insert, Prod.mk.injEq] at ha_mem
        rcases ha_mem with ⟨hj, ha⟩ | ha_mem
        · rw [hj, ha]; simpa [I'] using hix
        · have ha : a ≠ u :=
            fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨j, ha_mem⟩))))
          simp [I', ha, hideal j a ha_mem]
      rcases ih I' hrel' hideal' with ⟨v, χ, hχ, hsat⟩
      simp only [Finset.mem_insert, Prod.mk.injEq] at hχ
      rcases hχ with ⟨hvu, hχφ⟩ | hχ
      · have hsat' : Satisfies M (I' u) φ := hvu ▸ hχφ ▸ hsat
        simp only [I', ↓reduceIte] at hsat'; exact absurd hsat' hx
      · have hv : v ≠ u :=
          fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨χ, hχ⟩))))
        simp only [I'] at hsat
        exact ⟨v, χ, hχ, by simpa [hv] using hsat⟩
  | @permR Λ h i w u φ hiu hmem _ ih =>
    rcases ih I hrel hideal with ⟨v, χ, hχ, hsat⟩
    simp only [Finset.mem_insert, Prod.mk.injEq] at hχ
    rcases hχ with ⟨hvu, hχφ⟩ | hχ
    · exact ⟨w, .perm i φ, hmem, by simpa using ⟨I u, hideal i u hiu, hvu ▸ hχφ ▸ hsat⟩⟩
    · exact ⟨v, χ, hχ, hsat⟩
  | @ref Λ h i w _ ih =>
    refine ih I ?_ hideal
    intro j a b hab
    simp only [Finset.mem_insert, Prod.mk.injEq] at hab
    rcases hab with ⟨hj, ha, hb⟩ | hab
    · rw [hj, ha, hb]; exact (M.frame.c1 i).refl (I w)
    · exact hrel j a b hab
  | @euc Λ h i w u v hwu hwv _ ih =>
    refine ih I ?_ hideal
    intro j a b hab
    simp only [Finset.mem_insert, Prod.mk.injEq] at hab
    rcases hab with ⟨hj, ha, hb⟩ | hab
    · rw [hj, ha, hb]
      exact (M.frame.c1 i).trans ((M.frame.c1 i).symm (hrel i w u hwu)) (hrel i w v hwv)
    · exact hrel j a b hab
  | @d2 Λ h i u hu _ ih =>
    rcases M.frame.d2 i with ⟨x, hix⟩
    let I' : ℕ → W := fun y ↦ if y = u then x else I y
    have hrel' : ∀ j a b, (j, a, b) ∈ Λ.rel → (I' a, I' b) ∈ M.frame.rel j := by
      intro j a b hab
      have ha : a ≠ u := fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inl ⟨j, b, hab⟩))
      have hb : b ≠ u :=
        fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨j, a, hab⟩)))
      simp [I', ha, hb, hrel j a b hab]
    have hideal' : ∀ j a, (j, a) ∈ insert (i, u) Λ.ideal → I' a ∈ M.frame.ideal j := by
      intro j a ha_mem
      simp only [Finset.mem_insert, Prod.mk.injEq] at ha_mem
      rcases ha_mem with ⟨hj, ha⟩ | ha_mem
      · rw [hj, ha]; simpa [I'] using hix
      · have ha : a ≠ u :=
          fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨j, ha_mem⟩))))
        simp [I', ha, hideal j a ha_mem]
    rcases ih I' hrel' hideal' with ⟨v, χ, hχ, hsat⟩
    have hv : v ≠ u :=
      fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨χ, hχ⟩))))
    simp only [I'] at hsat
    exact ⟨v, χ, hχ, by simpa [hv] using hsat⟩
  | @d3 Λ h i w u hwu hiw _ ih =>
    refine ih I hrel ?_
    intro j a ha
    simp only [Finset.mem_insert, Prod.mk.injEq] at ha
    rcases ha with ⟨hj, ha'⟩ | ha
    · rw [hj, ha']; exact M.frame.d3 i (hideal i w hiw) (hrel i w u hwu)
    · exact hideal j a ha
  | @ioa Λ h w u hu _ ih =>
    rcases M.frame.c2 (fun i ↦ I (w i)) with ⟨x, hx⟩
    let I' : ℕ → W := fun y ↦ if y = u then x else I y
    have hrel' : ∀ j a b, (j, a, b) ∈ Λ.rel ∪ ioaAtoms w u → (I' a, I' b) ∈ M.frame.rel j := by
      intro j a b hab
      simp only [Finset.mem_union, mem_ioaAtoms_iff] at hab
      rcases hab with hab | ⟨ha, hb⟩
      · have ha : a ≠ u := fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inl ⟨j, b, hab⟩))
        have hb : b ≠ u :=
          fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨j, a, hab⟩)))
        simp [I', ha, hb, hrel j a b hab]
      · rw [ha, hb]
        by_cases hwu : w j = u
        · simp only [I', hwu, ↓reduceIte]; exact (M.frame.c1 j).refl x
        · simp [I', hwu, hx j]
    have hideal' : ∀ j a, (j, a) ∈ Λ.ideal → I' a ∈ M.frame.ideal j := by
      intro j a ha_mem
      have ha : a ≠ u :=
        fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨j, ha_mem⟩))))
      simp [I', ha, hideal j a ha_mem]
    rcases ih I' hrel' hideal' with ⟨v, χ, hχ, hsat⟩
    have hv : v ≠ u :=
      fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨χ, hχ⟩))))
    simp only [I'] at hsat
    exact ⟨v, χ, hχ, by simpa [hv] using hsat⟩
  | @apc Λ hk i w hs _ ih =>
    rcases M.frame.c3 hk i (fun r ↦ I (w r)) with ⟨m, j, hmj, hij⟩
    refine ih m j hmj I ?_ hideal
    intro r a b hab
    simp only [Finset.mem_insert, Prod.mk.injEq] at hab
    rcases hab with ⟨hr, ha, hb⟩ | hab
    · rw [hr, ha, hb]; exact hij
    · exact hrel r a b hab

/-- `thm:gtdsnk-properties` item 5 (`calculi.tex:308`): Soundness of `G3DS_n^k`. -/
theorem derives_sound.{u} {n k : ℕ} {Λ : Sequent n} {h : ℕ} (d : Derives n k Λ h) :
    ValidSeq.{u} n k Λ := by
  rw [validSeq_iff]
  intro W M I
  rw [satSeq_iff]
  exact derives_sound_sat d M I

theorem provable_sound.{u} {n k : ℕ} {Λ : Sequent n} (h : Provable n k Λ) :
    ValidSeq.{u} n k Λ := by
  rcases h with ⟨ht, ⟨d⟩⟩
  exact derives_sound d

/-- Height-preserving weakening (`thm:gtdsnk-properties` item 2, `calculi.tex:302`):
any derivation of `Λ` yields a derivation of `Λ'` of the exact same height when `Λ ⊆ Λ'`.
(For eigenvariable rules, we first prove height-preserving substitution simultaneously or rename
via a height-bounded recursive helper.) -/
private def derives_wk_sub_aux (n k : ℕ) :
    ∀ (h : ℕ) (Λ Λ' : Sequent n) (a b : ℕ),
      Derives n k Λ h →
      (Λ.subst a b ⊆ Λ') →
      Derives n k Λ' h
  | _, Λ, Λ', a, b, .id w p hp hn, hsub =>
    .id (Sequent.substLabel a b w) p
      (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w, hp, rfl⟩))
      (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w, hn, rfl⟩))
  | _, Λ, Λ', a, b, .conR w φ ψ hmem d₁ d₂, hsub =>
    .conR (Sequent.substLabel a b w) φ ψ
      (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w, hmem, rfl⟩))
      (derives_wk_sub_aux n k _ _ _ a b d₁ (Sequent.subset_mk
        (Sequent.subst_rel_subset hsub rfl Finset.Subset.rfl)
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl)
        (by rintro ⟨x, χ⟩ hx
            rw [Sequent.mem_subst_gamma_iff] at hx
            rcases hx with ⟨w', hw', rfl⟩
            simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
            rcases hw' with ⟨rfl, rfl⟩ | hw'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w', hw', rfl⟩)))))
      (derives_wk_sub_aux n k _ _ _ a b d₂ (Sequent.subset_mk
        (Sequent.subst_rel_subset hsub rfl Finset.Subset.rfl)
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl)
        (by rintro ⟨x, χ⟩ hx
            rw [Sequent.mem_subst_gamma_iff] at hx
            rcases hx with ⟨w', hw', rfl⟩
            simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
            rcases hw' with ⟨rfl, rfl⟩ | hw'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w', hw', rfl⟩)))))
  | _, Λ, Λ', a, b, .disR w φ ψ hmem d, hsub =>
    .disR (Sequent.substLabel a b w) φ ψ
      (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w, hmem, rfl⟩))
      (derives_wk_sub_aux n k _ _ _ a b d (Sequent.subset_mk
        (Sequent.subst_rel_subset hsub rfl Finset.Subset.rfl)
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl)
        (by rintro ⟨x, χ⟩ hx
            rw [Sequent.mem_subst_gamma_iff] at hx
            rcases hx with ⟨w', hw', rfl⟩
            simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
            rcases hw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hw'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w', hw', rfl⟩))))))
  | _, Λ, Λ', a, b, .boxR w u φ hmem hu d, hsub =>
    let u' := max Λ'.fresh (max (a + 1) (b + 1))
    have hu'_not : u' ∉ Λ'.labels := Λ'.not_mem_labels_of_fresh_le (le_max_left _ _)
    have hu'_ne_b : u' ≠ b := by
      have : b + 1 ≤ u' := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    let Λ₁ : Sequent n := ⟨Λ.rel, Λ.ideal, insert (u', φ) Λ.gamma⟩
    have hsub₁ : Sequent.subst ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ u' u ⊆ Λ₁ := by
      refine Sequent.subset_mk
        (Sequent.subst_rel_subset_of_not_mem hu rfl Finset.Subset.rfl)
        (Sequent.subst_ideal_subset_of_not_mem hu rfl Finset.Subset.rfl) ?_
      rintro ⟨x, χ⟩ hp
      rw [Sequent.mem_subst_gamma_iff] at hp
      rcases hp with ⟨w', hw', rfl⟩
      simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
      rcases hw' with ⟨rfl, rfl⟩ | hw'
      · simp [Λ₁]
      · have hw'u : w' ≠ u :=
          fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨χ, hw'⟩))))
        simp [Λ₁, Sequent.substLabel_ne u' u w' hw'u, hw']
    let d₁ : Derives n k Λ₁ _ := derives_wk_sub_aux n k _ _ _ u' u d hsub₁
    have hsub₂ : Λ₁.subst a b ⊆ ⟨Λ'.rel, Λ'.ideal, insert (u', φ) Λ'.gamma⟩ := by
      refine Sequent.subset_mk
        (Sequent.subst_rel_subset hsub rfl Finset.Subset.rfl)
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl) ?_
      rintro ⟨x, χ⟩ hp
      rw [Sequent.mem_subst_gamma_iff] at hp
      rcases hp with ⟨w', hw', rfl⟩
      simp only [Λ₁, Finset.mem_insert, Prod.mk.injEq] at hw'
      rcases hw' with ⟨rfl, rfl⟩ | hw'
      · simp [Sequent.substLabel_ne a b u' hu'_ne_b]
      · exact Finset.mem_insert_of_mem
          (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w', hw', rfl⟩))
    .boxR (Sequent.substLabel a b w) u' φ
      (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w, hmem, rfl⟩))
      hu'_not (derives_wk_sub_aux n k _ _ _ a b d₁ hsub₂)
  | _, Λ, Λ', a, b, .diaR w u φ hmem d, hsub =>
    .diaR (Sequent.substLabel a b w) (Sequent.substLabel a b u) φ
      (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w, hmem, rfl⟩))
      (derives_wk_sub_aux n k _ _ _ a b d (Sequent.subset_mk
        (Sequent.subst_rel_subset hsub rfl Finset.Subset.rfl)
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl)
        (by rintro ⟨x, χ⟩ hx
            rw [Sequent.mem_subst_gamma_iff] at hx
            rcases hx with ⟨w', hw', rfl⟩
            simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
            rcases hw' with ⟨rfl, rfl⟩ | hw'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w', hw', rfl⟩)))))
  | _, Λ, Λ', a, b, .agBoxR i w u φ hmem hu d, hsub =>
    let u' := max Λ'.fresh (max (a + 1) (b + 1))
    have hu'_not : u' ∉ Λ'.labels := Λ'.not_mem_labels_of_fresh_le (le_max_left _ _)
    have hu'_ne_b : u' ≠ b := by
      have : b + 1 ≤ u' := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    let Λ₁ : Sequent n := ⟨insert (i, w, u') Λ.rel, Λ.ideal, insert (u', φ) Λ.gamma⟩
    have hsub₁ :
        Sequent.subst ⟨insert (i, w, u) Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩ u' u ⊆ Λ₁ := by
      refine Sequent.subset_mk ?_
        (Sequent.subst_ideal_subset_of_not_mem hu rfl Finset.Subset.rfl) ?_
      · rintro ⟨j, x, y⟩ hp
        rw [Sequent.mem_subst_rel_iff] at hp
        rcases hp with ⟨w', y', h', rfl, rfl⟩
        simp only [Finset.mem_insert, Prod.mk.injEq] at h'
        rcases h' with ⟨hj, hw', hy'⟩ | h'
        · have hwu : w ≠ u :=
            fun h'' ↦ hu (h'' ▸ Sequent.mem_labels_iff.mpr
              (Or.inr (Or.inr (Or.inr ⟨.agBox i φ, hmem⟩))))
          rw [hj, hw', hy']
          simp [Λ₁, Sequent.substLabel_ne u' u w hwu]
        · have hw'u : w' ≠ u :=
            fun h'' ↦ hu (h'' ▸ Sequent.mem_labels_iff.mpr (Or.inl ⟨j, y', h'⟩))
          have hy'u : y' ≠ u :=
            fun h'' ↦ hu (h'' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨j, w', h'⟩)))
          simp [Λ₁, Sequent.substLabel_ne u' u w' hw'u, Sequent.substLabel_ne u' u y' hy'u, h']
      · rintro ⟨x, χ⟩ hp
        rw [Sequent.mem_subst_gamma_iff] at hp
        rcases hp with ⟨w', hw', rfl⟩
        simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
        rcases hw' with ⟨rfl, rfl⟩ | hw'
        · simp [Λ₁]
        · have hw'u : w' ≠ u :=
            fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨χ, hw'⟩))))
          simp [Λ₁, Sequent.substLabel_ne u' u w' hw'u, hw']
    let d₁ := derives_wk_sub_aux n k _ _ _ u' u d hsub₁
    have hsub₂ : Λ₁.subst a b ⊆
        ⟨insert (i, Sequent.substLabel a b w, u') Λ'.rel, Λ'.ideal, insert (u', φ) Λ'.gamma⟩ := by
      refine Sequent.subset_mk ?_
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl) ?_
      · rintro ⟨j, x, y⟩ hp
        rw [Sequent.mem_subst_rel_iff] at hp
        rcases hp with ⟨w', y', h', rfl, rfl⟩
        simp only [Λ₁, Finset.mem_insert, Prod.mk.injEq] at h'
        rcases h' with ⟨rfl, rfl, rfl⟩ | h'
        · simp [Sequent.substLabel_ne a b u' hu'_ne_b]
        · exact Finset.mem_insert_of_mem
            (Sequent.subset_rel hsub (Sequent.mem_subst_rel_iff.mpr ⟨w', y', h', rfl, rfl⟩))
      · rintro ⟨x, χ⟩ hp
        rw [Sequent.mem_subst_gamma_iff] at hp
        rcases hp with ⟨w', hw', rfl⟩
        simp only [Λ₁, Finset.mem_insert, Prod.mk.injEq] at hw'
        rcases hw' with ⟨rfl, rfl⟩ | hw'
        · simp [Sequent.substLabel_ne a b u' hu'_ne_b]
        · exact Finset.mem_insert_of_mem
            (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w', hw', rfl⟩))
    .agBoxR i (Sequent.substLabel a b w) u' φ
      (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w, hmem, rfl⟩))
      hu'_not (derives_wk_sub_aux n k _ _ _ a b d₁ hsub₂)
  | _, Λ, Λ', a, b, .agDiaR i w u φ hrel hmem d, hsub =>
    .agDiaR i (Sequent.substLabel a b w) (Sequent.substLabel a b u) φ
      (Sequent.subset_rel hsub (Sequent.mem_subst_rel_iff.mpr ⟨w, u, hrel, rfl, rfl⟩))
      (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w, hmem, rfl⟩))
      (derives_wk_sub_aux n k _ _ _ a b d (Sequent.subset_mk
        (Sequent.subst_rel_subset hsub rfl Finset.Subset.rfl)
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl)
        (by rintro ⟨x, χ⟩ hx
            rw [Sequent.mem_subst_gamma_iff] at hx
            rcases hx with ⟨w', hw', rfl⟩
            simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
            rcases hw' with ⟨rfl, rfl⟩ | hw'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w', hw', rfl⟩)))))
  | _, Λ, Λ', a, b, .oughtR i w u φ hmem hu d, hsub =>
    let u' := max Λ'.fresh (max (a + 1) (b + 1))
    have hu'_not : u' ∉ Λ'.labels := Λ'.not_mem_labels_of_fresh_le (le_max_left _ _)
    have hu'_ne_b : u' ≠ b := by
      have : b + 1 ≤ u' := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    let Λ₁ : Sequent n := ⟨Λ.rel, insert (i, u') Λ.ideal, insert (u', φ) Λ.gamma⟩
    have hsub₁ :
        Sequent.subst ⟨Λ.rel, insert (i, u) Λ.ideal, insert (u, φ) Λ.gamma⟩ u' u ⊆ Λ₁ := by
      refine Sequent.subset_mk
        (Sequent.subst_rel_subset_of_not_mem hu rfl Finset.Subset.rfl) ?_ ?_
      · rintro ⟨j, x⟩ hp
        rw [Sequent.mem_subst_ideal_iff] at hp
        rcases hp with ⟨w', hw', rfl⟩
        simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
        rcases hw' with ⟨rfl, rfl⟩ | hw'
        · simp [Λ₁]
        · have hw'u : w' ≠ u :=
            fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨j, hw'⟩))))
          simp [Λ₁, Sequent.substLabel_ne u' u w' hw'u, hw']
      · rintro ⟨x, χ⟩ hp
        rw [Sequent.mem_subst_gamma_iff] at hp
        rcases hp with ⟨w', hw', rfl⟩
        simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
        rcases hw' with ⟨rfl, rfl⟩ | hw'
        · simp [Λ₁]
        · have hw'u : w' ≠ u :=
            fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨χ, hw'⟩))))
          simp [Λ₁, Sequent.substLabel_ne u' u w' hw'u, hw']
    let d₁ := derives_wk_sub_aux n k _ _ _ u' u d hsub₁
    have hsub₂ : Λ₁.subst a b ⊆ ⟨Λ'.rel, insert (i, u') Λ'.ideal, insert (u', φ) Λ'.gamma⟩ := by
      refine Sequent.subset_mk
        (Sequent.subst_rel_subset hsub rfl Finset.Subset.rfl) ?_ ?_
      · rintro ⟨j, x⟩ hp
        rw [Sequent.mem_subst_ideal_iff] at hp
        rcases hp with ⟨w', hw', rfl⟩
        simp only [Λ₁, Finset.mem_insert, Prod.mk.injEq] at hw'
        rcases hw' with ⟨rfl, rfl⟩ | hw'
        · simp [Sequent.substLabel_ne a b u' hu'_ne_b]
        · exact Finset.mem_insert_of_mem
            (Sequent.subset_ideal hsub (Sequent.mem_subst_ideal_iff.mpr ⟨w', hw', rfl⟩))
      · rintro ⟨x, χ⟩ hp
        rw [Sequent.mem_subst_gamma_iff] at hp
        rcases hp with ⟨w', hw', rfl⟩
        simp only [Λ₁, Finset.mem_insert, Prod.mk.injEq] at hw'
        rcases hw' with ⟨rfl, rfl⟩ | hw'
        · simp [Sequent.substLabel_ne a b u' hu'_ne_b]
        · exact Finset.mem_insert_of_mem
            (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w', hw', rfl⟩))
    .oughtR i (Sequent.substLabel a b w) u' φ
      (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w, hmem, rfl⟩))
      hu'_not (derives_wk_sub_aux n k _ _ _ a b d₁ hsub₂)
  | _, Λ, Λ', a, b, .permR i w u φ hideal hmem d, hsub =>
    .permR i (Sequent.substLabel a b w) (Sequent.substLabel a b u) φ
      (Sequent.subset_ideal hsub (Sequent.mem_subst_ideal_iff.mpr ⟨u, hideal, rfl⟩))
      (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w, hmem, rfl⟩))
      (derives_wk_sub_aux n k _ _ _ a b d (Sequent.subset_mk
        (Sequent.subst_rel_subset hsub rfl Finset.Subset.rfl)
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl)
        (by rintro ⟨x, χ⟩ hx
            rw [Sequent.mem_subst_gamma_iff] at hx
            rcases hx with ⟨w', hw', rfl⟩
            simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
            rcases hw' with ⟨rfl, rfl⟩ | hw'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Sequent.subset_gamma hsub (Sequent.mem_subst_gamma_iff.mpr ⟨w', hw', rfl⟩)))))
  | _, Λ, Λ', a, b, .ref i w d, hsub =>
    .ref i (Sequent.substLabel a b w)
      (derives_wk_sub_aux n k _ _ _ a b d (Sequent.subset_mk
        (by rintro ⟨j, x, y⟩ hx
            rw [Sequent.mem_subst_rel_iff] at hx
            rcases hx with ⟨w', u', h', rfl, rfl⟩
            simp only [Finset.mem_insert, Prod.mk.injEq] at h'
            rcases h' with ⟨rfl, rfl, rfl⟩ | h'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Sequent.subset_rel hsub (Sequent.mem_subst_rel_iff.mpr ⟨w', u', h', rfl, rfl⟩)))
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl)
        (Sequent.subst_gamma_subset hsub rfl Finset.Subset.rfl)))
  | _, Λ, Λ', a, b, .euc i w u v hwu hwv d, hsub =>
    .euc i (Sequent.substLabel a b w) (Sequent.substLabel a b u) (Sequent.substLabel a b v)
      (Sequent.subset_rel hsub (Sequent.mem_subst_rel_iff.mpr ⟨w, u, hwu, rfl, rfl⟩))
      (Sequent.subset_rel hsub (Sequent.mem_subst_rel_iff.mpr ⟨w, v, hwv, rfl, rfl⟩))
      (derives_wk_sub_aux n k _ _ _ a b d (Sequent.subset_mk
        (by rintro ⟨j, x, y⟩ hx
            rw [Sequent.mem_subst_rel_iff] at hx
            rcases hx with ⟨w', u', h', rfl, rfl⟩
            simp only [Finset.mem_insert, Prod.mk.injEq] at h'
            rcases h' with ⟨rfl, rfl, rfl⟩ | h'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Sequent.subset_rel hsub (Sequent.mem_subst_rel_iff.mpr ⟨w', u', h', rfl, rfl⟩)))
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl)
        (Sequent.subst_gamma_subset hsub rfl Finset.Subset.rfl)))
  | _, Λ, Λ', a, b, .d2 i u hu d, hsub =>
    let u' := max Λ'.fresh (max (a + 1) (b + 1))
    have hu'_not : u' ∉ Λ'.labels := Λ'.not_mem_labels_of_fresh_le (le_max_left _ _)
    have hu'_ne_b : u' ≠ b := by
      have : b + 1 ≤ u' := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    let Λ₁ : Sequent n := ⟨Λ.rel, insert (i, u') Λ.ideal, Λ.gamma⟩
    have hsub₁ : Sequent.subst ⟨Λ.rel, insert (i, u) Λ.ideal, Λ.gamma⟩ u' u ⊆ Λ₁ := by
      refine Sequent.subset_mk
        (Sequent.subst_rel_subset_of_not_mem hu rfl Finset.Subset.rfl) ?_
        (Sequent.subst_gamma_subset_of_not_mem hu rfl Finset.Subset.rfl)
      rintro ⟨j, x⟩ hp
      rw [Sequent.mem_subst_ideal_iff] at hp
      rcases hp with ⟨w', hw', rfl⟩
      simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
      rcases hw' with ⟨rfl, rfl⟩ | hw'
      · simp [Λ₁]
      · have hw'u : w' ≠ u :=
          fun h' ↦ hu (h' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨j, hw'⟩))))
        simp [Λ₁, Sequent.substLabel_ne u' u w' hw'u, hw']
    let d₁ := derives_wk_sub_aux n k _ _ _ u' u d hsub₁
    have hsub₂ : Λ₁.subst a b ⊆ ⟨Λ'.rel, insert (i, u') Λ'.ideal, Λ'.gamma⟩ := by
      refine Sequent.subset_mk
        (Sequent.subst_rel_subset hsub rfl Finset.Subset.rfl) ?_
        (Sequent.subst_gamma_subset hsub rfl Finset.Subset.rfl)
      rintro ⟨j, x⟩ hp
      rw [Sequent.mem_subst_ideal_iff] at hp
      rcases hp with ⟨w', hw', rfl⟩
      simp only [Λ₁, Finset.mem_insert, Prod.mk.injEq] at hw'
      rcases hw' with ⟨rfl, rfl⟩ | hw'
      · simp [Sequent.substLabel_ne a b u' hu'_ne_b]
      · exact Finset.mem_insert_of_mem
          (Sequent.subset_ideal hsub (Sequent.mem_subst_ideal_iff.mpr ⟨w', hw', rfl⟩))
    .d2 i u' hu'_not (derives_wk_sub_aux n k _ _ _ a b d₁ hsub₂)
  | _, Λ, Λ', a, b, .d3 i w u hrel hideal d, hsub =>
    .d3 i (Sequent.substLabel a b w) (Sequent.substLabel a b u)
      (Sequent.subset_rel hsub (Sequent.mem_subst_rel_iff.mpr ⟨w, u, hrel, rfl, rfl⟩))
      (Sequent.subset_ideal hsub (Sequent.mem_subst_ideal_iff.mpr ⟨w, hideal, rfl⟩))
      (derives_wk_sub_aux n k _ _ _ a b d (Sequent.subset_mk
        (Sequent.subst_rel_subset hsub rfl Finset.Subset.rfl)
        (by rintro ⟨j, x⟩ hx
            rw [Sequent.mem_subst_ideal_iff] at hx
            rcases hx with ⟨w', hw', rfl⟩
            simp only [Finset.mem_insert, Prod.mk.injEq] at hw'
            rcases hw' with ⟨rfl, rfl⟩ | hw'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Sequent.subset_ideal hsub (Sequent.mem_subst_ideal_iff.mpr ⟨w', hw', rfl⟩)))
        (Sequent.subst_gamma_subset hsub rfl Finset.Subset.rfl)))
  | _, Λ, Λ', a, b, .ioa w u hu d, hsub =>
    let u' := max Λ'.fresh (max (a + 1) (b + 1))
    have hu'_not : u' ∉ Λ'.labels := Λ'.not_mem_labels_of_fresh_le (le_max_left _ _)
    have hu'_ne_b : u' ≠ b := by
      have : b + 1 ≤ u' := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    let w' : Fin n → ℕ := fun i ↦ Sequent.substLabel u' u (w i)
    let Λ₁ : Sequent n := ⟨Λ.rel ∪ ioaAtoms w' u', Λ.ideal, Λ.gamma⟩
    have hsub₁ : Sequent.subst ⟨Λ.rel ∪ ioaAtoms w u, Λ.ideal, Λ.gamma⟩ u' u ⊆ Λ₁ := by
      refine Sequent.subset_mk ?_
        (Sequent.subst_ideal_subset_of_not_mem hu rfl Finset.Subset.rfl)
        (Sequent.subst_gamma_subset_of_not_mem hu rfl Finset.Subset.rfl)
      rintro ⟨j, x, y⟩ hp
      rw [Sequent.mem_subst_rel_iff] at hp
      rcases hp with ⟨w₁, y₁, h', rfl, rfl⟩
      simp only [Finset.mem_union, mem_ioaAtoms_iff] at h'
      rcases h' with h' | ⟨rfl, rfl⟩
      · have hw₁u : w₁ ≠ u :=
          fun h'' ↦ hu (h'' ▸ Sequent.mem_labels_iff.mpr (Or.inl ⟨j, y₁, h'⟩))
        have hy₁u : y₁ ≠ u :=
          fun h'' ↦ hu (h'' ▸ Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨j, w₁, h'⟩)))
        simp [Λ₁, Sequent.substLabel_ne u' u w₁ hw₁u, Sequent.substLabel_ne u' u y₁ hy₁u, h']
      · simp [Λ₁, w']
    let d₁ := derives_wk_sub_aux n k _ _ _ u' u d hsub₁
    let w'' : Fin n → ℕ := fun i ↦ Sequent.substLabel a b (w' i)
    have hsub₂ : Λ₁.subst a b ⊆ ⟨Λ'.rel ∪ ioaAtoms w'' u', Λ'.ideal, Λ'.gamma⟩ := by
      refine Sequent.subset_mk ?_
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl)
        (Sequent.subst_gamma_subset hsub rfl Finset.Subset.rfl)
      rintro ⟨j, x, y⟩ hp
      rw [Sequent.mem_subst_rel_iff] at hp
      rcases hp with ⟨w₁, y₁, h', rfl, rfl⟩
      simp only [Λ₁, Finset.mem_union, mem_ioaAtoms_iff] at h'
      rcases h' with h' | ⟨rfl, rfl⟩
      · exact Finset.mem_union_left _
          (Sequent.subset_rel hsub (Sequent.mem_subst_rel_iff.mpr ⟨w₁, y₁, h', rfl, rfl⟩))
      · simp [w'', Sequent.substLabel_ne a b u' hu'_ne_b]
    .ioa w'' u' hu'_not (derives_wk_sub_aux n k _ _ _ a b d₁ hsub₂)
  | _, Λ, Λ', a, b, .apc hk i w hs d, hsub =>
    .apc hk i (fun r ↦ Sequent.substLabel a b (w r)) hs fun m j hmj ↦
      derives_wk_sub_aux n k _ _ _ a b (d m j hmj) (Sequent.subset_mk
        (by rintro ⟨r, x, y⟩ hx
            rw [Sequent.mem_subst_rel_iff] at hx
            rcases hx with ⟨w', u', h', rfl, rfl⟩
            simp only [Finset.mem_insert, Prod.mk.injEq] at h'
            rcases h' with ⟨rfl, rfl, rfl⟩ | h'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Sequent.subset_rel hsub (Sequent.mem_subst_rel_iff.mpr ⟨w', u', h', rfl, rfl⟩)))
        (Sequent.subst_ideal_subset hsub rfl Finset.Subset.rfl)
        (Sequent.subst_gamma_subset hsub rfl Finset.Subset.rfl))
termination_by h => h
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_self _
    | exact Nat.lt_succ_of_le (le_max_left _ _)
    | exact Nat.lt_succ_of_le (le_max_right _ _)
    | (have hle := Finset.le_sup
        (f := fun p : Fin (k + 1) × Fin (k + 1) ↦ if hp : p.1 < p.2 then hs p.1 p.2 hp else 0)
        (Finset.mem_univ (m, j))
       simp only [hmj, ↓reduceDIte] at hle
       exact Nat.lt_succ_of_le hle)

/-- Height-preserving admissibility of weakening `Wk` (`thm:gtdsnk-properties` item 2). -/
def derives_wk_hp {n k : ℕ} {Λ Λ' : Sequent n} {h : ℕ}
    (d : Derives n k Λ h) (hsub : Λ ⊆ Λ') : Derives n k Λ' h :=
  derives_wk_sub_aux n k h Λ Λ' 0 0 d (by simpa [Sequent.subst_self] using hsub)

/-- Height-preserving admissibility of label substitution `Sub` (`thm:gtdsnk-properties` item 2). -/
def derives_sub_hp {n k : ℕ} {Λ : Sequent n} {h : ℕ} (a b : ℕ)
    (d : Derives n k Λ h) : Derives n k (Λ.subst a b) h :=
  derives_wk_sub_aux n k h Λ (Λ.subst a b) a b d (Sequent.subset_refl _)

theorem provable_wk {n k : ℕ} {Λ Λ' : Sequent n} (hp : Provable n k Λ) (hsub : Λ ⊆ Λ') :
    Provable n k Λ' := by
  rcases hp with ⟨h, ⟨d⟩⟩
  exact ⟨h, ⟨derives_wk_hp d hsub⟩⟩

theorem provable_sub {n k : ℕ} {Λ : Sequent n} (a b : ℕ) (hp : Provable n k Λ) :
    Provable n k (Λ.subst a b) := by
  rcases hp with ⟨h, ⟨d⟩⟩
  exact ⟨h, ⟨derives_sub_hp a b d⟩⟩

/-- `thm:gtdsnk-properties` item 1 (`calculi.tex:298`):
for every `φ : Formula n`, `G3DS_n^k ⊢ R ⇒ w : φ, w : ~φ, Γ`. -/
def derives_generalized_id (n k : ℕ) :
    ∀ (φ : Formula n) (Λ : Sequent n) (w : ℕ),
      (w, φ) ∈ Λ.gamma → (w, φ.neg) ∈ Λ.gamma → Σ h : ℕ, Derives n k Λ h
  | .var p, Λ, w, hp, hn => ⟨0, .id w p hp (by simpa using hn)⟩
  | .nvar p, Λ, w, hn, hp => ⟨0, .id w p (by simpa using hp) hn⟩
  | .or φ ψ, Λ, w, hor, hand =>
    let Λ₀ : Sequent n := ⟨Λ.rel, Λ.ideal, insert (w, φ) (insert (w, ψ) Λ.gamma)⟩
    let ⟨h₁, d₁⟩ := derives_generalized_id n k φ
      ⟨Λ₀.rel, Λ₀.ideal, insert (w, φ.neg) Λ₀.gamma⟩ w (by simp [Λ₀]) (by simp)
    let ⟨h₂, d₂⟩ := derives_generalized_id n k ψ
      ⟨Λ₀.rel, Λ₀.ideal, insert (w, ψ.neg) Λ₀.gamma⟩ w (by simp [Λ₀]) (by simp)
    ⟨max h₁ h₂ + 2, .disR w φ ψ hor
      (.conR w φ.neg ψ.neg (by simpa [Λ₀] using Or.inr (Or.inr hand)) d₁ d₂)⟩
  | .and φ ψ, Λ, w, hand, hor =>
    let Λ₀ : Sequent n := ⟨Λ.rel, Λ.ideal, insert (w, φ.neg) (insert (w, ψ.neg) Λ.gamma)⟩
    let ⟨h₁, d₁⟩ := derives_generalized_id n k φ
      ⟨Λ₀.rel, Λ₀.ideal, insert (w, φ) Λ₀.gamma⟩ w (by simp) (by simp [Λ₀])
    let ⟨h₂, d₂⟩ := derives_generalized_id n k ψ
      ⟨Λ₀.rel, Λ₀.ideal, insert (w, ψ) Λ₀.gamma⟩ w (by simp) (by simp [Λ₀])
    ⟨max h₁ h₂ + 2, .disR w φ.neg ψ.neg (by simpa using hor)
      (.conR w φ ψ (by simp [hand]) d₁ d₂)⟩
  | .box φ, Λ, w, hbox, hdia =>
    let u := Λ.fresh
    have hu : u ∉ Λ.labels := Λ.fresh_not_mem_labels
    let Λ₁ : Sequent n := ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩
    let ⟨h₁, d₁⟩ := derives_generalized_id n k φ
      ⟨Λ.rel, Λ.ideal, insert (u, φ.neg) Λ₁.gamma⟩ u (by simp [Λ₁]) (by simp)
    ⟨h₁ + 2, .boxR w u φ hbox hu
      (.diaR w u φ.neg (Finset.mem_insert_of_mem (by simpa using hdia)) d₁)⟩
  | .dia φ, Λ, w, hdia, hbox =>
    let u := Λ.fresh
    have hu : u ∉ Λ.labels := Λ.fresh_not_mem_labels
    let Λ₁ : Sequent n := ⟨Λ.rel, Λ.ideal, insert (u, φ.neg) Λ.gamma⟩
    let ⟨h₁, d₁⟩ := derives_generalized_id n k φ
      ⟨Λ.rel, Λ.ideal, insert (u, φ) Λ₁.gamma⟩ u (by simp) (by simp [Λ₁])
    ⟨h₁ + 2, .boxR w u φ.neg (by simpa using hbox) hu
      (.diaR w u φ (Finset.mem_insert_of_mem hdia) d₁)⟩
  | .agBox i φ, Λ, w, hbox, hdia =>
    let u := Λ.fresh
    have hu : u ∉ Λ.labels := Λ.fresh_not_mem_labels
    let Λ₁ : Sequent n := ⟨insert (i, w, u) Λ.rel, Λ.ideal, insert (u, φ) Λ.gamma⟩
    let ⟨h₁, d₁⟩ := derives_generalized_id n k φ
      ⟨Λ₁.rel, Λ₁.ideal, insert (u, φ.neg) Λ₁.gamma⟩ u (by simp [Λ₁]) (by simp)
    ⟨h₁ + 2, .agBoxR i w u φ hbox hu
      (.agDiaR i w u φ.neg (by simp) (Finset.mem_insert_of_mem (by simpa using hdia)) d₁)⟩
  | .agDia i φ, Λ, w, hdia, hbox =>
    let u := Λ.fresh
    have hu : u ∉ Λ.labels := Λ.fresh_not_mem_labels
    let Λ₁ : Sequent n := ⟨insert (i, w, u) Λ.rel, Λ.ideal, insert (u, φ.neg) Λ.gamma⟩
    let ⟨h₁, d₁⟩ := derives_generalized_id n k φ
      ⟨Λ₁.rel, Λ₁.ideal, insert (u, φ) Λ₁.gamma⟩ u (by simp) (by simp [Λ₁])
    ⟨h₁ + 2, .agBoxR i w u φ.neg (by simpa using hbox) hu
      (.agDiaR i w u φ (by simp) (Finset.mem_insert_of_mem hdia) d₁)⟩
  | .ought i φ, Λ, w, ho, hp =>
    let u := Λ.fresh
    have hu : u ∉ Λ.labels := Λ.fresh_not_mem_labels
    let Λ₁ : Sequent n := ⟨Λ.rel, insert (i, u) Λ.ideal, insert (u, φ) Λ.gamma⟩
    let ⟨h₁, d₁⟩ := derives_generalized_id n k φ
      ⟨Λ₁.rel, Λ₁.ideal, insert (u, φ.neg) Λ₁.gamma⟩ u (by simp [Λ₁]) (by simp)
    ⟨h₁ + 2, .oughtR i w u φ ho hu
      (.permR i w u φ.neg (by simp) (Finset.mem_insert_of_mem (by simpa using hp)) d₁)⟩
  | .perm i φ, Λ, w, hp, ho =>
    let u := Λ.fresh
    have hu : u ∉ Λ.labels := Λ.fresh_not_mem_labels
    let Λ₁ : Sequent n := ⟨Λ.rel, insert (i, u) Λ.ideal, insert (u, φ.neg) Λ.gamma⟩
    let ⟨h₁, d₁⟩ := derives_generalized_id n k φ
      ⟨Λ₁.rel, Λ₁.ideal, insert (u, φ) Λ₁.gamma⟩ u (by simp) (by simp [Λ₁])
    ⟨h₁ + 2, .oughtR i w u φ.neg (by simpa using ho) hu
      (.permR i w u φ (by simp) (Finset.mem_insert_of_mem hp) d₁)⟩

theorem provable_generalized_id {n k : ℕ} (φ : Formula n) (Λ : Sequent n) (w : ℕ)
    (hp : (w, φ) ∈ Λ.gamma) (hn : (w, φ.neg) ∈ Λ.gamma) : Provable n k Λ :=
  let ⟨h, d⟩ := derives_generalized_id n k φ Λ w hp hn
  ⟨h, ⟨d⟩⟩

/-- Example derivation (`calculi.tex:185-210`): `⊗_i p → ◇[i]p` is derivable in `G3DS_n^k`
(and hence `DS_n^k`-valid). -/
theorem ought_implies_can_derivable (n k : ℕ) (i : Fin n) (p : ℕ) (x : ℕ) :
    Provable n k
      (Sequent.singleton n x ((Formula.ought i (.var p)).imp (.dia (.agBox i (.var p))))) := by
  let φ : Formula n := (Formula.ought i (.var p)).imp (.dia (.agBox i (.var p)))
  let z := x + 1
  let u := x + 2
  have hz : z ∉ (Sequent.mk (n := n) ∅ ∅ {(x, .perm i (.nvar p)),
      (x, .dia (.agBox i (.var p))), (x, φ)}).labels := by
    rw [Sequent.mem_labels_iff]
    simp [z]
  have hu : u ∉ (Sequent.mk ∅ {(i, z)} {(z, .agBox i (.var p)),
      (x, .perm i (.nvar p)), (x, .dia (.agBox i (.var p))), (x, φ)}).labels := by
    rw [Sequent.mem_labels_iff]
    simp [z, u]
  have d_id : Derives n k
      ⟨{(i, z, u)}, {(i, u), (i, z)},
        {(u, .nvar p), (u, .var p), (z, .agBox i (.var p)),
          (x, .perm i (.nvar p)), (x, .dia (.agBox i (.var p))), (x, φ)}⟩ 0 :=
    .id u p (by simp) (by simp)
  have d_perm : Derives n k
      ⟨{(i, z, u)}, {(i, u), (i, z)},
        {(u, .var p), (z, .agBox i (.var p)),
          (x, .perm i (.nvar p)), (x, .dia (.agBox i (.var p))), (x, φ)}⟩ 1 :=
    .permR i x u (.nvar p) (by simp) (by simp) (derives_wk_hp d_id
      (Sequent.subset_mk (Finset.Subset.refl _) (Finset.Subset.refl _)
        fun q hq ↦ by simp_all))
  have d_d3 : Derives n k
      ⟨{(i, z, u)}, {(i, z)},
        {(u, .var p), (z, .agBox i (.var p)),
          (x, .perm i (.nvar p)), (x, .dia (.agBox i (.var p))), (x, φ)}⟩ 2 :=
    .d3 i z u (by simp) (by simp) (derives_wk_hp d_perm
      (Sequent.subset_mk (Finset.Subset.refl _) (fun q hq ↦ by simp_all)
        (Finset.Subset.refl _)))
  have d_ag : Derives n k
      ⟨∅, {(i, z)},
        {(z, .agBox i (.var p)),
          (x, .perm i (.nvar p)), (x, .dia (.agBox i (.var p))), (x, φ)}⟩ 3 :=
    .agBoxR i z u (.var p) (by simp) hu (derives_wk_hp d_d3
      (Sequent.subset_mk (fun q hq ↦ by simp_all) (Finset.Subset.refl _)
        (fun q hq ↦ by simp_all)))
  have d_dia : Derives n k
      ⟨∅, {(i, z)},
        {(x, .perm i (.nvar p)), (x, .dia (.agBox i (.var p))), (x, φ)}⟩ 4 :=
    .diaR x z (.agBox i (.var p)) (by simp) (derives_wk_hp d_ag
      (Sequent.subset_mk (Finset.Subset.refl _) (Finset.Subset.refl _)
        (fun q hq ↦ by simp_all)))
  have d_d2 : Derives n k
      ⟨∅, ∅, {(x, .perm i (.nvar p)), (x, .dia (.agBox i (.var p))), (x, φ)}⟩ 5 :=
    .d2 i z hz (derives_wk_hp d_dia
      (Sequent.subset_mk (Finset.Subset.refl _) (fun q hq ↦ by simp_all)
        (Finset.Subset.refl _)))
  have d_or : Derives n k (Sequent.singleton n x φ) 6 :=
    .disR x (.perm i (.nvar p)) (.dia (.agBox i (.var p)))
      (by simp [φ, Formula.imp_def])
      (derives_wk_hp d_d2
        (Sequent.subset_mk (by simp) (by simp) fun ⟨a, ψ⟩ hq ↦ by simp_all))
  exact ⟨6, ⟨d_or⟩⟩

end

end Papers.arxiv_2402_03148
