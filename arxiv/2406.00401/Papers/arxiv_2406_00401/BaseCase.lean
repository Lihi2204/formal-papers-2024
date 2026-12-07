module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Cooley, Johannes Machata, Matija
   Pasch, "Loose Hamilton paths in the 3-uniform cube hypergraph", arXiv:2406.00401,
   https://arxiv.org/abs/2406.00401v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00401.BaseCaseData

/-!
# Dimension 4 Base Case (`condA 4`) and Excluded Configurations

This module proves Proposition `\ref{dim4}` ($\mathcal{A}(4)$) from Section 3.2 and Appendix A
of *Loose Hamilton paths in the 3-uniform cube hypergraph* (`arXiv:2406.00401`) under standard
Lean axioms:

- `Papers.arxiv_2406_00401.cfgA`, `cfgB`, `cfgC`, `cfgD`: the four uncovered normalized
  configurations in $C_4 \setminus A_4$ (`main.tex:447-489`), together with proofs of their
  exact configuration types and non-membership in $A_4$.
- `Papers.arxiv_2406_00401.prop_dim4`: $\mathcal{A}(4)$ (`condA 4`), obtained by lifting the
  kernel-checked 242 witness paths (`witnessTree_valid`) and 1,067 monotone-tuple verifications
  (`allMonotone_ok`) in `BaseCaseData` to genuine `LoosePath` coverings in `Q3 4`.

## Source correspondence

- `main.tex`:
  - Section 3.2 (`\label{sec: base case}`, `main.tex:440-489`): `cfgA`–`cfgD`,
    `cfgA_inC`–`cfgD_inC`, `cfgA_not_inA`–`cfgD_not_inA`, `prop_dim4`.
  - Appendix A (`\label{app:code}`, `main.tex:851-910`): kernel soundness of the witness and
    monotone-configuration verification.

## Formalization Notes

None in Section 3.2 or Appendix A.
-/

public section

namespace Papers.arxiv_2406_00401

open Hypergraph

section FourExcludedConfigs

/-- Uncovered normalized `Config 4` matrix `A` from Section 3.2 (`main.tex:452-456`). -/
def cfgA : Config 4 where
  a := ![0, 0, 0, 0]
  b := ![1, 1, 1, 1]
  x := ![1, 1, 2, 2]
  y := ![2, 2, 1, 1]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

/-- Uncovered normalized `Config 4` matrix `B` from Section 3.2 (`main.tex:458-462`). -/
def cfgB : Config 4 where
  a := ![0, 0, 0, 0]
  b := ![1, 1, 1, 1]
  x := ![0, 0, 2, 2]
  y := ![2, 2, 0, 0]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

/-- Uncovered normalized `Config 4` matrix `C` from Section 3.2 (`main.tex:464-468`). -/
def cfgC : Config 4 where
  a := ![0, 0, 0, 0]
  b := ![0, 0, 0, 1]
  x := ![1, 1, 1, 0]
  y := ![2, 2, 2, 1]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

/-- Uncovered normalized `Config 4` matrix `D` from Section 3.2 (`main.tex:470-474`). -/
def cfgD : Config 4 where
  a := ![0, 0, 0, 0]
  b := ![0, 0, 1, 1]
  x := ![1, 1, 0, 0]
  y := ![1, 1, 1, 1]
  a_ne_b := by decide
  a_ne_x := by decide
  a_ne_y := by decide
  b_ne_x := by decide
  b_ne_y := by decide
  x_ne_y := by decide

private lemma not_phi0_branch {d : ℕ} {a b x y : Fin d → Fin 3} (i : Fin d)
    (h : a i = x i ∧ a i ≠ b i ∧ a i ≠ y i ∧ b i ≠ y i ∧
      (∃ j : Fin d, j ≠ i ∧ a j ≠ b j) ∧ (∃ j : Fin d, j ≠ i ∧ a j ≠ x j) ∧
      (∃ j : Fin d, j ≠ i ∧ a j ≠ y j) ∧
      (∃ j : Fin d, j ≠ i ∧ (b j = a j ∨ b j = x j ∨ b j = y j)))
    (hf : ¬ (a i = x i ∧ a i ≠ b i ∧ a i ≠ y i ∧ b i ≠ y i) ∨
      ¬ (∃ j : Fin d, j ≠ i ∧ (b j = a j ∨ b j = x j ∨ b j = y j))) : False := by
  rcases h with ⟨h1, h2, h3, h4, _, _, _, h8⟩
  rcases hf with h' | h' <;> [exact h' ⟨h1, h2, h3, h4⟩; exact h' h8]

private lemma not_phi1_branch {d : ℕ} {a b x y : Fin d → Fin 3} (i : Fin d)
    (h : a i = b i ∧ a i ≠ x i ∧ a i ≠ y i ∧ x i ≠ y i ∧
      (((∃ j : Fin d, j ≠ i ∧ a j ≠ b j) ∧ (∃ j : Fin d, j ≠ i ∧ a j ≠ x j) ∧
        (∃ j : Fin d, j ≠ i ∧ a j ≠ y j)) ∨
       ((∃ j : Fin d, j ≠ i ∧ b j ≠ a j) ∧ (∃ j : Fin d, j ≠ i ∧ b j ≠ x j) ∧
        (∃ j : Fin d, j ≠ i ∧ b j ≠ y j))) ∧
      (∃ j₁ j₂ : Fin d, j₁ ≠ j₂ ∧ j₁ ≠ i ∧ j₂ ≠ i ∧
        ((a j₁ = x j₁ ∧ a j₂ = x j₂) ∨ (a j₁ = y j₁ ∧ a j₂ = y j₂) ∨
         (b j₁ = x j₁ ∧ b j₂ = x j₂) ∨ (b j₁ = y j₁ ∧ b j₂ = y j₂))))
    (hf : ¬ (a i = b i ∧ a i ≠ x i ∧ a i ≠ y i ∧ x i ≠ y i) ∨
      ¬ (∃ j₁ j₂ : Fin d, j₁ ≠ j₂ ∧ j₁ ≠ i ∧ j₂ ≠ i ∧
        ((a j₁ = x j₁ ∧ a j₂ = x j₂) ∨ (a j₁ = y j₁ ∧ a j₂ = y j₂) ∨
         (b j₁ = x j₁ ∧ b j₂ = x j₂) ∨ (b j₁ = y j₁ ∧ b j₂ = y j₂)))) : False := by
  rcases h with ⟨h1, h2, h3, h4, _, h6⟩
  rcases hf with h' | h' <;> [exact h' ⟨h1, h2, h3, h4⟩; exact h' h6]

private lemma not_phi2_branch {d : ℕ} {a b x y : Fin d → Fin 3} (i : Fin d)
    (h : a i = x i ∧ b i = y i ∧ a i ≠ b i ∧
      (∃ j : Fin d, j ≠ i ∧ (a j = y j ∨ b j = x j)))
    (hf : ¬ (a i = x i ∧ b i = y i ∧ a i ≠ b i) ∨
      ¬ (∃ j : Fin d, j ≠ i ∧ (a j = y j ∨ b j = x j))) : False := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases hf with h' | h' <;> [exact h' ⟨h1, h2, h3⟩; exact h' h4]

private lemma not_phi3_branch {d : ℕ} {a b x y : Fin d → Fin 3} (i : Fin d)
    (h : b i = x i ∧ a i ≠ b i ∧ a i ≠ y i ∧ b i ≠ y i ∧
      (∃ j : Fin d, j ≠ i ∧ b j ≠ a j) ∧ (∃ j : Fin d, j ≠ i ∧ b j ≠ x j) ∧
      (∃ j : Fin d, j ≠ i ∧ b j ≠ y j) ∧
      (∃ j : Fin d, j ≠ i ∧ (a j = b j ∨ a j = x j ∨ a j = y j)))
    (hf : ¬ (b i = x i ∧ a i ≠ b i ∧ a i ≠ y i ∧ b i ≠ y i) ∨
      ¬ (∃ j : Fin d, j ≠ i ∧ (a j = b j ∨ a j = x j ∨ a j = y j))) : False := by
  rcases h with ⟨h1, h2, h3, h4, _, _, _, h8⟩
  rcases hf with h' | h' <;> [exact h' ⟨h1, h2, h3, h4⟩; exact h' h8]

private lemma not_isPhi_all (c : Config 4)
    (h0 : ∀ i : Fin 4, ∀ sw : Bool,
      let x' := if sw then c.y else c.x; let y' := if sw then c.x else c.y
      ¬ (c.a i = x' i ∧ c.a i ≠ c.b i ∧ c.a i ≠ y' i ∧ c.b i ≠ y' i) ∨
        ¬ (∃ j : Fin 4, j ≠ i ∧ (c.b j = c.a j ∨ c.b j = x' j ∨ c.b j = y' j)))
    (h1 : ∀ i : Fin 4, ∀ sw : Bool,
      let x' := if sw then c.y else c.x; let y' := if sw then c.x else c.y
      ¬ (c.a i = c.b i ∧ c.a i ≠ x' i ∧ c.a i ≠ y' i ∧ x' i ≠ y' i) ∨
        ¬ (∃ j₁ j₂ : Fin 4, j₁ ≠ j₂ ∧ j₁ ≠ i ∧ j₂ ≠ i ∧
          ((c.a j₁ = x' j₁ ∧ c.a j₂ = x' j₂) ∨ (c.a j₁ = y' j₁ ∧ c.a j₂ = y' j₂) ∨
           (c.b j₁ = x' j₁ ∧ c.b j₂ = x' j₂) ∨ (c.b j₁ = y' j₁ ∧ c.b j₂ = y' j₂))))
    (h2 : ∀ i : Fin 4, ∀ sw : Bool,
      let x' := if sw then c.y else c.x; let y' := if sw then c.x else c.y
      ¬ (c.a i = x' i ∧ c.b i = y' i ∧ c.a i ≠ c.b i) ∨
        ¬ (∃ j : Fin 4, j ≠ i ∧ (c.a j = y' j ∨ c.b j = x' j)))
    (h3 : ∀ i : Fin 4, ∀ sw : Bool,
      let x' := if sw then c.y else c.x; let y' := if sw then c.x else c.y
      ¬ (c.b i = x' i ∧ c.a i ≠ c.b i ∧ c.a i ≠ y' i ∧ c.b i ≠ y' i) ∨
        ¬ (∃ j : Fin 4, j ≠ i ∧ (c.a j = c.b j ∨ c.a j = x' j ∨ c.a j = y' j))) :
    ∀ p : Fin 4, ¬ IsPhi p c := by
  intro p hp
  rw [isPhi_iff_exists_split] at hp
  obtain ⟨i, sw, hsplit⟩ := hp
  dsimp only at hsplit
  fin_cases p
  · exact not_phi0_branch i hsplit (h0 i sw)
  · exact not_phi1_branch i hsplit (h1 i sw)
  · exact not_phi2_branch i hsplit (h2 i sw)
  · exact not_phi3_branch i hsplit (h3 i sw)

private lemma not_type_of_core_fail (c : Config 4) (t : Fin 5)
    (ht0 : t = 0 → ∀ i : Fin 4, ∀ sw : Bool,
      let x' := if sw then c.y else c.x; let y' := if sw then c.x else c.y
      ¬ (c.a i = x' i ∧ c.a i ≠ c.b i ∧ c.a i ≠ y' i ∧ c.b i ≠ y' i))
    (ht1 : t = 1 → ∀ i : Fin 4, ∀ sw : Bool,
      let x' := if sw then c.y else c.x; let y' := if sw then c.x else c.y
      ¬ (c.a i = c.b i ∧ c.a i ≠ x' i ∧ c.a i ≠ y' i ∧ x' i ≠ y' i))
    (ht2 : t = 2 → ∀ i : Fin 4, ∀ sw : Bool,
      let x' := if sw then c.y else c.x; let y' := if sw then c.x else c.y
      ¬ (c.a i = x' i ∧ c.b i = y' i ∧ c.a i ≠ c.b i))
    (ht3 : t = 3 → ∀ i : Fin 4, ∀ sw : Bool,
      let x' := if sw then c.y else c.x; let y' := if sw then c.x else c.y
      ¬ (c.b i = x' i ∧ c.a i ≠ c.b i ∧ c.a i ≠ y' i ∧ c.b i ≠ y' i))
    (ht4 : t = 4 → ∀ i : Fin 4, ∀ sw : Bool,
      let x' := if sw then c.y else c.x; let y' := if sw then c.x else c.y
      ¬ (c.a i = c.b i ∧ c.a i ≠ x' i ∧ c.a i ≠ y' i ∧ x' i ≠ y' i)) :
    ¬ IsType t c := by
  rw [isType_iff_exists_split]
  rintro ⟨i, sw, hsplit⟩
  dsimp only at hsplit
  fin_cases t
  · exact ht0 rfl i sw ⟨hsplit.1, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2.1⟩
  · exact ht1 rfl i sw ⟨hsplit.1, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2.1⟩
  · exact ht2 rfl i sw ⟨hsplit.1, hsplit.2.1, hsplit.2.2⟩
  · exact ht3 rfl i sw ⟨hsplit.1, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2.1⟩
  · exact ht4 rfl i sw ⟨hsplit.1, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2.1⟩

theorem cfgA_isType3 : IsType 3 cfgA := by
  rw [isType_iff_exists_split]
  refine ⟨0, false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgA]
  refine ⟨rfl, by decide, by decide, by decide,
    ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩⟩

theorem cfgA_only_type3 : ∀ t : Fin 5, IsType t cfgA → t = 3 := by
  intro t ht
  fin_cases t
  · exact absurd ht (not_type_of_core_fail cfgA 0 (fun _ ↦ by decide)
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h))
  · exact absurd ht (not_type_of_core_fail cfgA 1 (fun h ↦ by cases h)
      (fun _ ↦ by decide) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h))
  · exact absurd ht (not_type_of_core_fail cfgA 2 (fun h ↦ by cases h)
      (fun h ↦ by cases h) (fun _ ↦ by decide) (fun h ↦ by cases h) (fun h ↦ by cases h))
  · rfl
  · exact absurd ht (not_type_of_core_fail cfgA 4 (fun h ↦ by cases h)
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun _ ↦ by decide))

theorem cfgB_isType0 : IsType 0 cfgB := by
  rw [isType_iff_exists_split]
  refine ⟨0, false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgB]
  refine ⟨rfl, by decide, by decide, by decide,
    ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩⟩

theorem cfgB_only_type0 : ∀ t : Fin 5, IsType t cfgB → t = 0 := by
  intro t ht
  fin_cases t
  · rfl
  · exact absurd ht (not_type_of_core_fail cfgB 1 (fun h ↦ by cases h)
      (fun _ ↦ by decide) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h))
  · exact absurd ht (not_type_of_core_fail cfgB 2 (fun h ↦ by cases h)
      (fun h ↦ by cases h) (fun _ ↦ by decide) (fun h ↦ by cases h) (fun h ↦ by cases h))
  · exact absurd ht (not_type_of_core_fail cfgB 3 (fun h ↦ by cases h)
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun _ ↦ by decide) (fun h ↦ by cases h))
  · exact absurd ht (not_type_of_core_fail cfgB 4 (fun h ↦ by cases h)
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun _ ↦ by decide))

theorem cfgC_isType2 : IsType 2 cfgC := by
  rw [isType_iff_exists_split]
  refine ⟨3, false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgC]
  exact ⟨rfl, rfl, by decide⟩

theorem cfgC_isType1 : IsType 1 cfgC := by
  rw [isType_iff_exists_split]
  refine ⟨0, false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgC]
  refine ⟨rfl, by decide, by decide, by decide,
    ⟨3, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨1, by decide, by decide⟩⟩

theorem cfgC_isType4 : IsType 4 cfgC := by
  rw [isType_iff_exists_split]
  refine ⟨0, false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgC]
  refine ⟨rfl, by decide, by decide, by decide,
    ⟨3, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨1, by decide, by decide⟩⟩

theorem cfgD_isType2 : IsType 2 cfgD := by
  rw [isType_iff_exists_split]
  refine ⟨2, false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgD]
  exact ⟨rfl, rfl, by decide⟩

theorem cfgD_only_type2 : ∀ t : Fin 5, IsType t cfgD → t = 2 := by
  intro t ht
  fin_cases t
  · exact absurd ht (not_type_of_core_fail cfgD 0 (fun _ ↦ by decide)
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h))
  · exact absurd ht (not_type_of_core_fail cfgD 1 (fun h ↦ by cases h)
      (fun _ ↦ by decide) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h))
  · rfl
  · exact absurd ht (not_type_of_core_fail cfgD 3 (fun h ↦ by cases h)
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun _ ↦ by decide) (fun h ↦ by cases h))
  · exact absurd ht (not_type_of_core_fail cfgD 4 (fun h ↦ by cases h)
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun _ ↦ by decide))

theorem cfgA_not_inA : ¬ inA cfgA := by
  rw [inA_iff]; rintro ⟨_, p, hp⟩
  exact not_isPhi_all cfgA (by decide) (by decide) (by decide) (by decide) p hp

theorem cfgB_not_inA : ¬ inA cfgB := by
  rw [inA_iff]; rintro ⟨_, p, hp⟩
  exact not_isPhi_all cfgB (by decide) (by decide) (by decide) (by decide) p hp

theorem cfgC_not_inA : ¬ inA cfgC := by
  rw [inA_iff]; rintro ⟨_, p, hp⟩
  exact not_isPhi_all cfgC (by decide) (by decide) (by decide) (by decide) p hp

theorem cfgD_not_inA : ¬ inA cfgD := by
  rw [inA_iff]; rintro ⟨_, p, hp⟩
  exact not_isPhi_all cfgD (by decide) (by decide) (by decide) (by decide) p hp

end FourExcludedConfigs

section EncodingAndSteps

private def encode4 (v : Fin 4 → Fin 3) : Nat :=
  27 * (v 0).1 + 9 * (v 1).1 + 3 * (v 2).1 + (v 3).1

private def decode4 (n : Nat) : Fin 4 → Fin 3 :=
  ![⟨(n / 27) % 3, Nat.mod_lt _ (by decide)⟩,
    ⟨(n / 9) % 3, Nat.mod_lt _ (by decide)⟩,
    ⟨(n / 3) % 3, Nat.mod_lt _ (by decide)⟩,
    ⟨n % 3, Nat.mod_lt _ (by decide)⟩]

private lemma decode4_zero (n : Nat) :
    decode4 n 0 = ⟨(n / 27) % 3, Nat.mod_lt _ (by decide)⟩ := rfl

private lemma decode4_one (n : Nat) :
    decode4 n 1 = ⟨(n / 9) % 3, Nat.mod_lt _ (by decide)⟩ := rfl

private lemma decode4_two (n : Nat) :
    decode4 n 2 = ⟨(n / 3) % 3, Nat.mod_lt _ (by decide)⟩ := rfl

private lemma decode4_three (n : Nat) :
    decode4 n 3 = ⟨n % 3, Nat.mod_lt _ (by decide)⟩ := rfl

private lemma encode4_lt (v : Fin 4 → Fin 3) : encode4 v < 81 := by
  have h0 := (v 0).isLt; have h1 := (v 1).isLt
  have h2 := (v 2).isLt; have h3 := (v 3).isLt
  dsimp only [encode4]; omega

private lemma decode4_encode4 (v : Fin 4 → Fin 3) : decode4 (encode4 v) = v := by
  have h0 := (v 0).isLt; have h1 := (v 1).isLt
  have h2 := (v 2).isLt; have h3 := (v 3).isLt
  funext j
  match j with
  | 0 => exact Fin.ext (by rw [decode4_zero]; dsimp only [encode4]; omega)
  | 1 => exact Fin.ext (by rw [decode4_one]; dsimp only [encode4]; omega)
  | 2 => exact Fin.ext (by rw [decode4_two]; dsimp only [encode4]; omega)
  | 3 => exact Fin.ext (by rw [decode4_three]; dsimp only [encode4]; omega)

private lemma encode4_decode4 {n : Nat} (hn : n < 81) : encode4 (decode4 n) = n := by
  dsimp only [encode4]
  rw [decode4_zero, decode4_one, decode4_two, decode4_three]
  dsimp only
  omega

private lemma encode4_inj : Function.Injective encode4 := fun v₁ v₂ h ↦ by
  have := congrArg decode4 h
  rwa [decode4_encode4, decode4_encode4] at this

private lemma decode4_injOn : Set.InjOn decode4 {n : Nat | n < 81} := fun n₁ h₁ n₂ h₂ h ↦ by
  have := congrArg encode4 h
  rwa [encode4_decode4 h₁, encode4_decode4 h₂] at this

private def stepDir (m : Nat) : Fin 4 :=
  ⟨min (m / 2) 3, by omega⟩

private lemma stepEdge_zero (cur m : Nat) (hm : m % 2 = 0) :
    stepEdge cur m =
      let s := coordStride (m / 2)
      let digit := (cur / s) % 3
      let base := cur - digit * s
      (base + ((digit + 1) % 3) * s, base + ((digit + 2) % 3) * s) := by
  rw [stepEdge_def]; dsimp only; rw [hm]; rfl

private lemma stepEdge_one (cur m : Nat) (hm : m % 2 = 1) :
    stepEdge cur m =
      let s := coordStride (m / 2)
      let digit := (cur / s) % 3
      let base := cur - digit * s
      (base + ((digit + 2) % 3) * s, base + ((digit + 1) % 3) * s) := by
  rw [stepEdge_def]; dsimp only; rw [hm]; rfl

private lemma decode4_digits {c0 c1 c2 c3 : Nat}
    (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3) :
    decode4 (27 * c0 + 9 * c1 + 3 * c2 + c3) =
      ![⟨c0, h0⟩, ⟨c1, h1⟩, ⟨c2, h2⟩, ⟨c3, h3⟩] := by
  funext j
  match j with
  | 0 =>
    exact Fin.ext (by
      rw [decode4_zero]
      change ((27 * c0 + 9 * c1 + 3 * c2 + c3) / 27) % 3 = c0
      omega)
  | 1 =>
    exact Fin.ext (by
      rw [decode4_one]
      change ((27 * c0 + 9 * c1 + 3 * c2 + c3) / 9) % 3 = c1
      omega)
  | 2 =>
    exact Fin.ext (by
      rw [decode4_two]
      change ((27 * c0 + 9 * c1 + 3 * c2 + c3) / 3) % 3 = c2
      omega)
  | 3 =>
    exact Fin.ext (by
      rw [decode4_three]
      change (27 * c0 + 9 * c1 + 3 * c2 + c3) % 3 = c3
      omega)

private lemma stepEdge_pair_mod3 (cur m : Nat) :
    ∃ d1 d2 : Nat,
      let s := coordStride (m / 2)
      let digit := (cur / s) % 3
      d1 < 3 ∧ d2 < 3 ∧ (digit < 3 → digit ≠ d1 ∧ digit ≠ d2 ∧ d1 ≠ d2) ∧
      stepEdge cur m = (cur - digit * s + d1 * s, cur - digit * s + d2 * s) := by
  rcases Nat.mod_two_eq_zero_or_one m with hbit | hbit
  · refine ⟨_, _, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
      fun _ ↦ ⟨by omega, by omega, by omega⟩, stepEdge_zero cur m hbit⟩
  · refine ⟨_, _, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
      fun _ ↦ ⟨by omega, by omega, by omega⟩, stepEdge_one cur m hbit⟩

private lemma step_coord_zero {c0 c1 c2 c3 d1 d2 : Nat}
    (hc0 : c0 < 3) (hc1 : c1 < 3) (hc2 : c2 < 3) (hc3 : c3 < 3)
    (hd1 : d1 < 3) (hd2 : d2 < 3) (h01 : c0 ≠ d1) (h02 : c0 ≠ d2) (h12 : d1 ≠ d2) :
    let cur := 27 * c0 + 9 * c1 + 3 * c2 + c3
    let u1 := cur - c0 * 27 + d1 * 27
    let u2 := cur - c0 * 27 + d2 * 27
    cur ≠ u1 ∧ cur ≠ u2 ∧ u1 ≠ u2 ∧
      (∀ j : Fin 4, j ≠ 0 → decode4 u1 j = decode4 cur j ∧ decode4 u2 j = decode4 cur j) := by
  have hu1 : 27 * c0 + 9 * c1 + 3 * c2 + c3 - c0 * 27 + d1 * 27 =
      27 * d1 + 9 * c1 + 3 * c2 + c3 := by omega
  have hu2 : 27 * c0 + 9 * c1 + 3 * c2 + c3 - c0 * 27 + d2 * 27 =
      27 * d2 + 9 * c1 + 3 * c2 + c3 := by omega
  refine ⟨by omega, by omega, by omega, fun j hj ↦ ?_⟩
  rw [hu1, hu2, decode4_digits hc0 hc1 hc2 hc3, decode4_digits hd1 hc1 hc2 hc3,
    decode4_digits hd2 hc1 hc2 hc3]
  match j with
  | 0 => exact absurd rfl hj
  | 1 | 2 | 3 => exact ⟨rfl, rfl⟩

private lemma step_coord_one {c0 c1 c2 c3 d1 d2 : Nat}
    (hc0 : c0 < 3) (hc1 : c1 < 3) (hc2 : c2 < 3) (hc3 : c3 < 3)
    (hd1 : d1 < 3) (hd2 : d2 < 3) (h01 : c1 ≠ d1) (h02 : c1 ≠ d2) (h12 : d1 ≠ d2) :
    let cur := 27 * c0 + 9 * c1 + 3 * c2 + c3
    let u1 := cur - c1 * 9 + d1 * 9
    let u2 := cur - c1 * 9 + d2 * 9
    cur ≠ u1 ∧ cur ≠ u2 ∧ u1 ≠ u2 ∧
      (∀ j : Fin 4, j ≠ 1 → decode4 u1 j = decode4 cur j ∧ decode4 u2 j = decode4 cur j) := by
  have hu1 : 27 * c0 + 9 * c1 + 3 * c2 + c3 - c1 * 9 + d1 * 9 =
      27 * c0 + 9 * d1 + 3 * c2 + c3 := by omega
  have hu2 : 27 * c0 + 9 * c1 + 3 * c2 + c3 - c1 * 9 + d2 * 9 =
      27 * c0 + 9 * d2 + 3 * c2 + c3 := by omega
  refine ⟨by omega, by omega, by omega, fun j hj ↦ ?_⟩
  rw [hu1, hu2, decode4_digits hc0 hc1 hc2 hc3, decode4_digits hc0 hd1 hc2 hc3,
    decode4_digits hc0 hd2 hc2 hc3]
  match j with
  | 1 => exact absurd rfl hj
  | 0 | 2 | 3 => exact ⟨rfl, rfl⟩

private lemma step_coord_two {c0 c1 c2 c3 d1 d2 : Nat}
    (hc0 : c0 < 3) (hc1 : c1 < 3) (hc2 : c2 < 3) (hc3 : c3 < 3)
    (hd1 : d1 < 3) (hd2 : d2 < 3) (h01 : c2 ≠ d1) (h02 : c2 ≠ d2) (h12 : d1 ≠ d2) :
    let cur := 27 * c0 + 9 * c1 + 3 * c2 + c3
    let u1 := cur - c2 * 3 + d1 * 3
    let u2 := cur - c2 * 3 + d2 * 3
    cur ≠ u1 ∧ cur ≠ u2 ∧ u1 ≠ u2 ∧
      (∀ j : Fin 4, j ≠ 2 → decode4 u1 j = decode4 cur j ∧ decode4 u2 j = decode4 cur j) := by
  have hu1 : 27 * c0 + 9 * c1 + 3 * c2 + c3 - c2 * 3 + d1 * 3 =
      27 * c0 + 9 * c1 + 3 * d1 + c3 := by omega
  have hu2 : 27 * c0 + 9 * c1 + 3 * c2 + c3 - c2 * 3 + d2 * 3 =
      27 * c0 + 9 * c1 + 3 * d2 + c3 := by omega
  refine ⟨by omega, by omega, by omega, fun j hj ↦ ?_⟩
  rw [hu1, hu2, decode4_digits hc0 hc1 hc2 hc3, decode4_digits hc0 hc1 hd1 hc3,
    decode4_digits hc0 hc1 hd2 hc3]
  match j with
  | 2 => exact absurd rfl hj
  | 0 | 1 | 3 => exact ⟨rfl, rfl⟩

private lemma step_coord_three {c0 c1 c2 c3 d1 d2 : Nat}
    (hc0 : c0 < 3) (hc1 : c1 < 3) (hc2 : c2 < 3) (hc3 : c3 < 3)
    (hd1 : d1 < 3) (hd2 : d2 < 3) (h01 : c3 ≠ d1) (h02 : c3 ≠ d2) (h12 : d1 ≠ d2) :
    let cur := 27 * c0 + 9 * c1 + 3 * c2 + c3
    let u1 := cur - c3 * 1 + d1 * 1
    let u2 := cur - c3 * 1 + d2 * 1
    cur ≠ u1 ∧ cur ≠ u2 ∧ u1 ≠ u2 ∧
      (∀ j : Fin 4, j ≠ 3 → decode4 u1 j = decode4 cur j ∧ decode4 u2 j = decode4 cur j) := by
  have hu1 : 27 * c0 + 9 * c1 + 3 * c2 + c3 - c3 * 1 + d1 * 1 =
      27 * c0 + 9 * c1 + 3 * c2 + d1 := by omega
  have hu2 : 27 * c0 + 9 * c1 + 3 * c2 + c3 - c3 * 1 + d2 * 1 =
      27 * c0 + 9 * c1 + 3 * c2 + d2 := by omega
  refine ⟨by omega, by omega, by omega, fun j hj ↦ ?_⟩
  rw [hu1, hu2, decode4_digits hc0 hc1 hc2 hc3, decode4_digits hc0 hc1 hc2 hd1,
    decode4_digits hc0 hc1 hc2 hd2]
  match j with
  | 3 => exact absurd rfl hj
  | 0 | 1 | 2 => exact ⟨rfl, rfl⟩

private lemma stepEdge_coords_of_digits {c0 c1 c2 c3 m : Nat}
    (hc0 : c0 < 3) (hc1 : c1 < 3) (hc2 : c2 < 3) (hc3 : c3 < 3) :
    let cur := 27 * c0 + 9 * c1 + 3 * c2 + c3
    let u1 := (stepEdge cur m).1
    let u2 := (stepEdge cur m).2
    cur ≠ u1 ∧ cur ≠ u2 ∧ u1 ≠ u2 ∧
      (∀ j : Fin 4, j ≠ stepDir m →
        decode4 u1 j = decode4 cur j ∧ decode4 u2 j = decode4 cur j) := by
  have hdig0 : ((27 * c0 + 9 * c1 + 3 * c2 + c3) / 27) % 3 = c0 := by omega
  have hdig1 : ((27 * c0 + 9 * c1 + 3 * c2 + c3) / 9) % 3 = c1 := by omega
  have hdig2 : ((27 * c0 + 9 * c1 + 3 * c2 + c3) / 3) % 3 = c2 := by omega
  have hdig3 : ((27 * c0 + 9 * c1 + 3 * c2 + c3) / 1) % 3 = c3 := by
    rw [Nat.div_one]; omega
  obtain ⟨d1, d2, hd1, hd2, hne, hstep⟩ :=
    stepEdge_pair_mod3 (27 * c0 + 9 * c1 + 3 * c2 + c3) m
  dsimp only at hne hstep ⊢
  rcases Nat.lt_trichotomy (m / 2) 1 with h0 | h1 | hgt
  · have hm0 : m / 2 = 0 := by omega
    have hdir : stepDir m = 0 := Fin.ext (by simp [stepDir, hm0])
    rw [hm0, coordStride_zero, hdig0] at hne hstep
    obtain ⟨h01, h02, h12⟩ := hne hc0
    rw [hstep, hdir]
    exact step_coord_zero hc0 hc1 hc2 hc3 hd1 hd2 h01 h02 h12
  · have hdir : stepDir m = 1 := Fin.ext (by simp [stepDir, h1])
    rw [h1, coordStride_one, hdig1] at hne hstep
    obtain ⟨h01, h02, h12⟩ := hne hc1
    rw [hstep, hdir]
    exact step_coord_one hc0 hc1 hc2 hc3 hd1 hd2 h01 h02 h12
  · by_cases h2 : m / 2 = 2
    · have hdir : stepDir m = 2 := Fin.ext (by simp [stepDir, h2])
      rw [h2, coordStride_two, hdig2] at hne hstep
      obtain ⟨h01, h02, h12⟩ := hne hc2
      rw [hstep, hdir]
      exact step_coord_two hc0 hc1 hc2 hc3 hd1 hd2 h01 h02 h12
    · obtain ⟨k, hk⟩ : ∃ k, m / 2 = k + 3 := ⟨m / 2 - 3, by omega⟩
      have hdir : stepDir m = 3 := Fin.ext (by simp [stepDir, hk])
      rw [hk, coordStride_three_add, hdig3] at hne hstep
      obtain ⟨h01, h02, h12⟩ := hne hc3
      rw [hstep, hdir]
      exact step_coord_three hc0 hc1 hc2 hc3 hd1 hd2 h01 h02 h12

private lemma stepEdge_coords {cur m : Nat} (hcur : cur < 81) :
    let u1 := (stepEdge cur m).1
    let u2 := (stepEdge cur m).2
    u1 < 81 ∧ u2 < 81 ∧ cur ≠ u1 ∧ cur ≠ u2 ∧ u1 ≠ u2 ∧
      (∀ j : Fin 4, j ≠ stepDir m →
        decode4 u1 j = decode4 cur j ∧ decode4 u2 j = decode4 cur j) := by
  have hlt := stepEdge_lt (m := m) hcur
  refine ⟨hlt.1, hlt.2, ?_⟩
  let c0 := cur / 27
  let c1 := (cur / 9) % 3
  let c2 := (cur / 3) % 3
  let c3 := cur % 3
  have hc0 : c0 < 3 := by dsimp only [c0]; omega
  have hc1 : c1 < 3 := Nat.mod_lt _ (by decide)
  have hc2 : c2 < 3 := Nat.mod_lt _ (by decide)
  have hc3 : c3 < 3 := Nat.mod_lt _ (by decide)
  have hcur_eq : cur = 27 * c0 + 9 * c1 + 3 * c2 + c3 := by
    dsimp only [c0, c1, c2, c3]; omega
  have haux := stepEdge_coords_of_digits (m := m) hc0 hc1 hc2 hc3
  dsimp only at haux
  rwa [← hcur_eq] at haux

private lemma stepEdge_triple_range {cur m : Nat} (hcur : cur < 81) :
    let u1 := (stepEdge cur m).1
    let u2 := (stepEdge cur m).2
    Set.range ![decode4 cur, decode4 u1, decode4 u2] =
      cubeLineEdge 3 4 (stepDir m) (decode4 cur) := by
  obtain ⟨hlt1, hlt2, hc1, hc2, h12, hcoord⟩ := stepEdge_coords hcur
  let dir := stepDir m
  have h01 : decode4 cur ≠ decode4 (stepEdge cur m).1 :=
    fun h ↦ hc1 (decode4_injOn hcur hlt1 h)
  have h02 : decode4 cur ≠ decode4 (stepEdge cur m).2 :=
    fun h ↦ hc2 (decode4_injOn hcur hlt2 h)
  have h12' : decode4 (stepEdge cur m).1 ≠ decode4 (stepEdge cur m).2 :=
    fun h ↦ h12 (decode4_injOn hlt1 hlt2 h)
  have hdi01 : decode4 cur dir ≠ decode4 (stepEdge cur m).1 dir := fun h ↦ h01 (funext fun j ↦
    if hj : j = dir then hj ▸ h else (hcoord j hj).1.symm)
  have hdi02 : decode4 cur dir ≠ decode4 (stepEdge cur m).2 dir := fun h ↦ h02 (funext fun j ↦
    if hj : j = dir then hj ▸ h else (hcoord j hj).2.symm)
  have hdi12 : decode4 (stepEdge cur m).1 dir ≠ decode4 (stepEdge cur m).2 dir :=
    fun h ↦ h12' (funext fun j ↦
      if hj : j = dir then hj ▸ h else (hcoord j hj).1.trans (hcoord j hj).2.symm)
  ext w
  simp only [Set.mem_range, mem_cubeLineEdge_iff]
  constructor
  · rintro ⟨t, rfl⟩ j hj
    fin_cases t
    · rfl
    · exact (hcoord j hj).1
    · exact (hcoord j hj).2
  · intro hw
    have htri : ∀ z z0 z1 z2 : Fin 3,
        z0 ≠ z1 → z0 ≠ z2 → z1 ≠ z2 → z = z0 ∨ z = z1 ∨ z = z2 :=
      fun z z0 z1 z2 a b c ↦ by
        fin_cases z <;> fin_cases z0 <;> fin_cases z1 <;> fin_cases z2 <;>
          first | exact absurd rfl a | exact absurd rfl b | exact absurd rfl c | decide
    rcases htri (w dir) (decode4 cur dir) (decode4 (stepEdge cur m).1 dir)
        (decode4 (stepEdge cur m).2 dir) hdi01 hdi02 hdi12 with hz | hz | hz
    · refine ⟨0, funext fun j ↦ ?_⟩
      if hj : j = dir then exact hj ▸ hz.symm else exact (hw j hj).symm
    · refine ⟨1, funext fun j ↦ ?_⟩
      if hj : j = dir then exact hj ▸ hz.symm else exact (hcoord j hj).1.trans (hw j hj).symm
    · refine ⟨2, funext fun j ↦ ?_⟩
      if hj : j = dir then exact hj ▸ hz.symm else exact (hcoord j hj).2.trans (hw j hj).symm

end EncodingAndSteps

section WitnessSoundness

private def swapIdx4 (swStart swEnd : Bool) (i : Fin 79) : Fin 79 :=
  if swStart ∧ i.1 = 0 then ⟨1, by omega⟩
  else if swStart ∧ i.1 = 1 then ⟨0, by omega⟩
  else if swEnd ∧ i.1 = 77 then ⟨78, by omega⟩
  else if swEnd ∧ i.1 = 78 then ⟨77, by omega⟩
  else i

private lemma swapIdx4_invol (swStart swEnd : Bool) (i : Fin 79) :
    swapIdx4 swStart swEnd (swapIdx4 swStart swEnd i) = i := by
  apply Fin.ext
  dsimp only [swapIdx4]
  cases swStart <;> cases swEnd <;> split_ifs <;> simp_all

private lemma swapIdx4_inj (swStart swEnd : Bool) :
    Function.Injective (swapIdx4 swStart swEnd) := fun i₁ i₂ h ↦ by
  have := congrArg (swapIdx4 swStart swEnd) h
  rwa [swapIdx4_invol, swapIdx4_invol] at this

private lemma swapIdx4_val (swStart swEnd : Bool) (i : Fin 79) :
    (swapIdx4 swStart swEnd i).1 =
      if swStart ∧ i.1 = 0 then 1
      else if swStart ∧ i.1 = 1 then 0
      else if swEnd ∧ i.1 = 77 then 78
      else if swEnd ∧ i.1 = 78 then 77
      else i.1 := by
  dsimp only [swapIdx4]
  split_ifs <;> rfl

private def swapPath39 (P : (Q3 4).LoosePath 3 39) (swStart swEnd : Bool) :
    (Q3 4).LoosePath 3 39 where
  two_le_k := P.two_le_k
  vertices i := P.vertices (swapIdx4 swStart swEnd i)
  edges := P.edges
  vertices_injective' := P.vertices_injective.comp (swapIdx4_inj swStart swEnd)
  vertices_mem' i := P.vertices_mem _
  edges_injective' := P.edges_injective
  edges_mem' := P.edges_mem
  edge_eq' j := by
    rw [P.edge_eq j]
    by_cases hj0 : j.1 = 0
    · let τ : Equiv.Perm (Fin 3) := if swStart then Equiv.swap 0 1 else Equiv.refl (Fin 3)
      have hτ : ∀ t : Fin 3,
          swapIdx4 swStart swEnd (loosePathVertIdx 3 39 j t) =
            loosePathVertIdx 3 39 j (τ t) := fun t ↦ by
        apply Fin.ext
        simp only [swapIdx4_val, loosePathVertIdx_val, hj0, τ]
        fin_cases t <;> cases swStart <;> cases swEnd <;> decide
      ext x; simp only [Set.mem_range]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨τ.symm t, by rw [hτ, τ.apply_symm_apply, ← ht]⟩,
        fun ⟨t, ht⟩ ↦ ⟨τ t, by rw [← hτ, ht]⟩⟩
    · by_cases hj38 : j.1 = 38
      · let τ : Equiv.Perm (Fin 3) := if swEnd then Equiv.swap 1 2 else Equiv.refl (Fin 3)
        have hτ : ∀ t : Fin 3,
            swapIdx4 swStart swEnd (loosePathVertIdx 3 39 j t) =
              loosePathVertIdx 3 39 j (τ t) := fun t ↦ by
          apply Fin.ext
          simp only [swapIdx4_val, loosePathVertIdx_val, hj38, τ]
          fin_cases t <;> cases swStart <;> cases swEnd <;> decide
        ext x; simp only [Set.mem_range]
        exact ⟨fun ⟨t, ht⟩ ↦ ⟨τ.symm t, by rw [hτ, τ.apply_symm_apply, ← ht]⟩,
          fun ⟨t, ht⟩ ↦ ⟨τ t, by rw [← hτ, ht]⟩⟩
      · have hjlt := j.isLt
        have hfix : ∀ t : Fin 3,
            swapIdx4 swStart swEnd (loosePathVertIdx 3 39 j t) =
              loosePathVertIdx 3 39 j t := fun t ↦ by
          have ht := t.isLt
          have hlo : 2 ≤ (loosePathVertIdx 3 39 j t).1 := by
            rw [loosePathVertIdx_val]; omega
          have hhi : (loosePathVertIdx 3 39 j t).1 < 77 := by
            rw [loosePathVertIdx_val]; omega
          dsimp only [swapIdx4]
          split_ifs <;> first | rfl | omega
        ext x; simp only [Set.mem_range, hfix]

private lemma swapPath39_vertexSet (P : (Q3 4).LoosePath 3 39) (swStart swEnd : Bool) :
    (swapPath39 P swStart swEnd).vertexSet = P.vertexSet := by
  ext x; simp only [LoosePath.mem_vertexSet_iff, swapPath39]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨i, hi⟩ ↦
    ⟨swapIdx4 swStart swEnd i, by simp [swapIdx4_invol, hi]⟩⟩

private lemma witnessValid_base_path (w : WitnessEntry) (hw : witnessValid w = true) :
    let (v0, v1, v77, v78, x, y, _) := w
    v0 < 81 ∧ v1 < 81 ∧ v77 < 81 ∧ v78 < 81 ∧ x < 81 ∧ y < 81 ∧
      v0 ≠ v1 ∧ v0 ≠ v77 ∧ v0 ≠ v78 ∧ v1 ≠ v77 ∧ v1 ≠ v78 ∧ v77 ≠ v78 ∧
      v0 ≠ x ∧ v0 ≠ y ∧ v1 ≠ x ∧ v1 ≠ y ∧ v77 ≠ x ∧ v77 ≠ y ∧
      v78 ≠ x ∧ v78 ≠ y ∧ x ≠ y ∧
      ∃ P : (Q3 4).LoosePath 3 39,
        P.startVertex = decode4 v0 ∧
        P.vertices ⟨1, by omega⟩ = decode4 v1 ∧
        P.vertices ⟨77, by omega⟩ = decode4 v77 ∧
        P.endVertex = decode4 v78 ∧
        P.vertexSet = Set.univ \ {decode4 x, decode4 y} := by
  rcases w with ⟨v0, v1, v77, v78, x, y, moves⟩
  rw [witnessValid_def] at hw
  split_ifs at hw with h1 h2 h3
  · have hb1 : v0 < 81 ∧ x < 81 ∧ y < 81 ∧ x ≠ y := by
      simp only [Bool.not_eq_true, Bool.not_eq_false',
        Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
      exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
    have hv1_eq : v1 = (stepEdge v0 (moves % 8)).1 := by simpa [bne_iff_ne] using h2
    have hends : (v77, v78) = fastWalkEnds39 v0 moves := by simpa [bne_iff_ne] using h3
    cases hwc : walkCheck39 v0 moves (Trie4.empty.set v0) with
    | none => rw [hwc] at hw; simp at hw
    | some p =>
      rcases p with ⟨cEnd, t'⟩
      rw [hwc] at hw
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
      rcases hw with ⟨htx, hty⟩
      rw [walkCheck39_eq] at hwc
      obtain ⟨vs, hws, _⟩ := walkCheck_to_walkSpec 39 v0 moves (Trie4.empty.set v0) cEnd t' hwc
      have ht0 : (Trie4.empty.set v0).get v0 = true := by
        rw [Trie4.get_set _ hb1.1 hb1.1]; simp
      obtain ⟨hlen, hhead, ⟨tail, htail, htail_lt⟩, hnodup, ht'_iff⟩ :=
        walkSpec_props 39 v0 moves (Trie4.empty.set v0) vs t' hb1.1 ht0 hws
      have hlt_all : ∀ v ∈ vs, v < 81 := fun v hv ↦ by
        rw [htail, List.mem_cons] at hv
        rcases hv with rfl | hmem <;> [exact hb1.1; exact (htail_lt v hmem).1]
      have hlen' : vs.length = 79 := by omega
      have hvs_mem_iff : ∀ v < 81, v ∈ vs ↔ t'.get v = true := fun v hv ↦ by
        rw [ht'_iff v hv]
        refine ⟨fun h ↦ Or.inr h, ?_⟩
        rintro (ht0v | hmv)
        · rw [Trie4.get_set _ hb1.1 hv, Trie4.get_empty, Bool.or_false,
            decide_eq_true_eq] at ht0v
          subst ht0v; rw [htail]; exact List.mem_cons_self
        · exact hmv
      have hx_nin : x ∉ vs := fun hm ↦ by
        rw [hvs_mem_iff x hb1.2.1, htx] at hm; exact Bool.false_ne_true hm
      have hy_nin : y ∉ vs := fun hm ↦ by
        rw [hvs_mem_iff y hb1.2.2.1, hty] at hm; exact Bool.false_ne_true hm
      obtain ⟨hf1, hf77, hf78⟩ := walkSpec_fastEnds 39 0 v0 moves (Trie4.empty.set v0) vs t'
        (by decide) hws
      rw [← fastWalkEnds39_eq, ← hends] at hf77 hf78
      have h0_some : vs[0]? = some v0 := by
        cases hvs : vs with
        | nil => simp [hvs] at hlen'
        | cons u us =>
          rw [hvs, List.head?_cons, Option.some.injEq] at hhead
          simp [hhead]
      have hv0_get : vs[0]'(by omega) = v0 := by
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at h0_some
        exact h0_some
      have hv1_get : vs[1]'(by omega) = v1 := by
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hf1
        exact hf1.trans hv1_eq.symm
      have hv77_get : vs[77]'(by omega) = v77 := by
        rw [show 2 * 39 - 1 = 77 by rfl, List.getElem?_eq_getElem (by omega),
          Option.some.injEq] at hf77; exact hf77
      have hv78_get : vs[78]'(by omega) = v78 := by
        rw [show 2 * 39 = 78 by rfl, List.getElem?_eq_getElem (by omega),
          Option.some.injEq] at hf78; exact hf78
      have hget_lt : ∀ i : Fin 79, vs[i.1]'(by omega) < 81 := fun i ↦
        hlt_all _ (List.getElem_mem (by omega))
      have hget_inj : Function.Injective (fun i : Fin 79 ↦ vs[i.1]'(by omega)) :=
        fun i₁ i₂ h ↦ by
          have hv : (⟨i₁.1, by omega⟩ : Fin vs.length) = ⟨i₂.1, by omega⟩ :=
            (List.nodup_iff_injective_get.mp hnodup) (by simpa using h)
          exact Fin.ext (congrArg (Fin.val : Fin vs.length → ℕ) hv)
      have hverts_inj : Function.Injective (fun i : Fin (1 + (3 - 1) * 39) ↦
          decode4 (vs[i.1]'(by omega))) := fun i₁ i₂ h ↦ by
        have h1 := decode4_injOn (hget_lt ⟨i₁.1, i₁.isLt⟩) (hget_lt ⟨i₂.1, i₂.isLt⟩) h
        exact Fin.ext (congrArg Fin.val (@hget_inj ⟨i₁.1, i₁.isLt⟩ ⟨i₂.1, i₂.isLt⟩ h1))
      let verts : Fin (1 + (3 - 1) * 39) → (Fin 4 → Fin 3) :=
        fun i ↦ decode4 (vs[i.1]'(by omega))
      let edges : Fin 39 → Set (Fin 4 → Fin 3) := fun j ↦
        cubeLineEdge 3 4 (stepDir ((moves / 2 ^ (3 * j.1)) % 8))
          (decode4 (vs[2 * j.1]'(by omega)))
      have he_eq : ∀ j : Fin 39,
          edges j = Set.range (fun t : Fin 3 ↦ verts (loosePathVertIdx 3 39 j t)) := by
        intro j
        obtain ⟨u0, u1, u2, h0, h1', h2', hstep⟩ :=
          walkSpec_edge_step 39 v0 moves (Trie4.empty.set v0) vs t' j.1 j.isLt hws
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at h0 h1' h2'
        have hu0_lt : u0 < 81 := h0 ▸ hlt_all _ (List.getElem_mem (by omega))
        have htr := stepEdge_triple_range (m := (moves / 2 ^ (3 * j.1)) % 8) hu0_lt
        dsimp only at htr
        rw [← hstep] at htr
        have hfun : (fun t : Fin 3 ↦ verts (loosePathVertIdx 3 39 j t)) =
            ![decode4 u0, decode4 u1, decode4 u2] := by
          funext t
          match t with
          | 0 =>
            have hi : (loosePathVertIdx 3 39 j 0).1 = 2 * j.1 := by
              rw [loosePathVertIdx_val]; simp only [Fin.val_zero]; omega
            change decode4 (vs[(loosePathVertIdx 3 39 j 0).1]'(by omega)) = decode4 u0
            congr 1; simp only [hi, h0]
          | 1 =>
            have hi : (loosePathVertIdx 3 39 j 1).1 = 2 * j.1 + 1 := by
              rw [loosePathVertIdx_val]; simp only [Fin.val_one]
            change decode4 (vs[(loosePathVertIdx 3 39 j 1).1]'(by omega)) = decode4 u1
            congr 1; simp only [hi, h1']
          | 2 =>
            have hi : (loosePathVertIdx 3 39 j 2).1 = 2 * j.1 + 2 := by
              rw [loosePathVertIdx_val, Fin.val_two]
            change decode4 (vs[(loosePathVertIdx 3 39 j 2).1]'(by omega)) = decode4 u2
            congr 1; simp only [hi, h2']
        dsimp only [edges]
        rw [hfun, htr, h0]
      have hedges_inj : Function.Injective edges := by
        have hlt_abs : ∀ {a b : Fin 39}, a.1 < b.1 → edges a = edges b → False := by
          intro a b hab heq
          have hm : verts (loosePathVertIdx 3 39 b ⟨2, by decide⟩) ∈ edges a := by
            rw [heq, he_eq b]; exact ⟨⟨2, by decide⟩, rfl⟩
          rw [he_eq a] at hm
          obtain ⟨t, ht⟩ := hm
          have hidx := congrArg Fin.val (hverts_inj ht)
          simp only [loosePathVertIdx_val] at hidx
          have htlt := t.isLt
          omega
        intro a b heq
        rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
        · exact (hlt_abs h heq).elim
        · exact Fin.ext h
        · exact (hlt_abs h heq.symm).elim
      let P : (Q3 4).LoosePath 3 39 :=
        { two_le_k := by decide
          vertices := verts
          edges := edges
          vertices_injective' := hverts_inj
          vertices_mem' := fun _ ↦ mem_Q3_vertexSet 4 _
          edges_injective' := hedges_inj
          edges_mem' := fun j ↦ mem_edgeSet_Q3_iff.mpr ⟨_, _, rfl⟩
          edge_eq' := he_eq }
      have htoFin : vs.toFinset = (Finset.range 81) \ {x, y} := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          rw [List.mem_toFinset] at hv
          simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          exact ⟨hlt_all v hv, fun h ↦ hx_nin (h ▸ hv), fun h ↦ hy_nin (h ▸ hv)⟩
        · rw [List.toFinset_card_of_nodup hnodup, hlen']
          have hsub : ({x, y} : Finset Nat) ⊆ Finset.range 81 := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_pair hb1.2.2.2]
      have hPcov : P.vertexSet = Set.univ \ {decode4 x, decode4 y} := by
        ext w
        simp only [LoosePath.mem_vertexSet_iff, Set.mem_sdiff, Set.mem_univ,
          Set.mem_insert_iff, Set.mem_singleton_iff, true_and, not_or]
        constructor
        · rintro ⟨i, rfl⟩
          have hm := List.getElem_mem (by omega : i.1 < vs.length)
          have hl : vs[i.1] < 81 := hget_lt ⟨i.1, i.isLt⟩
          refine ⟨fun h ↦ hx_nin ?_, fun h ↦ hy_nin ?_⟩
          · rwa [decode4_injOn hl hb1.2.1 h] at hm
          · rwa [decode4_injOn hl hb1.2.2.1 h] at hm
        · intro ⟨hwx, hwy⟩
          have henc : encode4 w ∈ Finset.range 81 \ {x, y} := by
            simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            refine ⟨encode4_lt w, fun h ↦ hwx ?_, fun h ↦ hwy ?_⟩ <;>
              [rw [← decode4_encode4 w, h]; rw [← decode4_encode4 w, h]]
          rw [← htoFin, List.mem_toFinset, List.mem_iff_getElem] at henc
          obtain ⟨k, hk, hkv⟩ := henc
          exact ⟨⟨k, by omega⟩, by simp only [P, verts, hkv, decode4_encode4]⟩
      refine ⟨hb1.1, hv1_get ▸ hget_lt ⟨1, by omega⟩, hv77_get ▸ hget_lt ⟨77, by omega⟩,
        hv78_get ▸ hget_lt ⟨78, by omega⟩, hb1.2.1, hb1.2.2.1,
        hv0_get ▸ hv1_get ▸ hget_inj.ne (show (0 : Fin 79) ≠ 1 by decide),
        hv0_get ▸ hv77_get ▸ hget_inj.ne (show (0 : Fin 79) ≠ 77 by decide),
        hv0_get ▸ hv78_get ▸ hget_inj.ne (show (0 : Fin 79) ≠ 78 by decide),
        hv1_get ▸ hv77_get ▸ hget_inj.ne (show (1 : Fin 79) ≠ 77 by decide),
        hv1_get ▸ hv78_get ▸ hget_inj.ne (show (1 : Fin 79) ≠ 78 by decide),
        hv77_get ▸ hv78_get ▸ hget_inj.ne (show (77 : Fin 79) ≠ 78 by decide),
        fun h ↦ hx_nin (h ▸ hv0_get ▸ List.getElem_mem (by omega)),
        fun h ↦ hy_nin (h ▸ hv0_get ▸ List.getElem_mem (by omega)),
        fun h ↦ hx_nin (h ▸ hv1_get ▸ List.getElem_mem (by omega)),
        fun h ↦ hy_nin (h ▸ hv1_get ▸ List.getElem_mem (by omega)),
        fun h ↦ hx_nin (h ▸ hv77_get ▸ List.getElem_mem (by omega)),
        fun h ↦ hy_nin (h ▸ hv77_get ▸ List.getElem_mem (by omega)),
        fun h ↦ hx_nin (h ▸ hv78_get ▸ List.getElem_mem (by omega)),
        fun h ↦ hy_nin (h ▸ hv78_get ▸ List.getElem_mem (by omega)),
        hb1.2.2.2, P, ?_, ?_, ?_, ?_, hPcov⟩
      · simp [P, LoosePath.startVertex_def, verts, hv0_get]
      · simp [P, verts, hv1_get]
      · simp [P, verts, hv77_get]
      · simp [P, LoosePath.endVertex_def, verts, hv78_get]

private lemma covered_swap_ends (P : (Q3 4).LoosePath 3 39)
    {v0 v1 v77 v78 x y : Nat}
    (hv0 : v0 < 81) (hv1 : v1 < 81) (hv77 : v77 < 81) (hv78 : v78 < 81)
    (hx : x < 81) (hy : y < 81)
    (_h01 : v0 ≠ v1) (h077 : v0 ≠ v77) (h078 : v0 ≠ v78)
    (h177 : v1 ≠ v77) (h178 : v1 ≠ v78) (_h7778 : v77 ≠ v78)
    (h0x : v0 ≠ x) (h0y : v0 ≠ y) (h1x : v1 ≠ x) (h1y : v1 ≠ y)
    (h77x : v77 ≠ x) (h77y : v77 ≠ y) (h78x : v78 ≠ x) (h78y : v78 ≠ y) (hxy : x ≠ y)
    (hP0 : P.startVertex = decode4 v0) (hP1 : P.vertices ⟨1, by omega⟩ = decode4 v1)
    (hP77 : P.vertices ⟨77, by omega⟩ = decode4 v77) (hP78 : P.endVertex = decode4 v78)
    (hPcov : P.vertexSet = Set.univ \ {decode4 x, decode4 y})
    (swStart swEnd rev : Bool)
    {code : Nat}
    (hcode : fastNormCode
      (if rev then (if swEnd then v77 else v78) else (if swStart then v1 else v0))
      (if rev then (if swStart then v1 else v0) else (if swEnd then v77 else v78))
      x y = code) :
    ∃ c : Config 4, c.Covered ∧
      fastNormCode (encode4 c.a) (encode4 c.b) (encode4 c.x) (encode4 c.y) = code := by
  have hne : ∀ {u v : Nat}, u < 81 → v < 81 → u ≠ v → decode4 u ≠ decode4 v :=
    fun hu hv huv h ↦ huv (decode4_injOn hu hv h)
  let a0 := if swStart then v1 else v0
  let b0 := if swEnd then v77 else v78
  have ha0 : a0 < 81 := by cases swStart <;> assumption
  have hb0 : b0 < 81 := by cases swEnd <;> assumption
  have ha0b0 : a0 ≠ b0 := by cases swStart <;> cases swEnd <;> assumption
  have ha0x : a0 ≠ x := by cases swStart <;> assumption
  have ha0y : a0 ≠ y := by cases swStart <;> assumption
  have hb0x : b0 ≠ x := by cases swEnd <;> assumption
  have hb0y : b0 ≠ y := by cases swEnd <;> assumption
  let c0 : Config 4 :=
    { a := decode4 a0, b := decode4 b0, x := decode4 x, y := decode4 y
      a_ne_b := hne ha0 hb0 ha0b0, a_ne_x := hne ha0 hx ha0x, a_ne_y := hne ha0 hy ha0y
      b_ne_x := hne hb0 hx hb0x, b_ne_y := hne hb0 hy hb0y, x_ne_y := hne hx hy hxy }
  let Q := swapPath39 P swStart swEnd
  have hQa : Q.startVertex = decode4 a0 := by
    rw [LoosePath.startVertex_def]
    change P.vertices (swapIdx4 swStart swEnd ⟨0, by omega⟩) = decode4 a0
    cases swStart
    · have hi : swapIdx4 false swEnd ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Fin.ext (by simp [swapIdx4_val])
      rw [hi, ← LoosePath.startVertex_def]; exact hP0
    · have hi : swapIdx4 true swEnd ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
        Fin.ext (by simp [swapIdx4_val])
      rw [hi]; exact hP1
  have hQb : Q.endVertex = decode4 b0 := by
    rw [LoosePath.endVertex_def]
    change P.vertices (swapIdx4 swStart swEnd ⟨(3 - 1) * 39, by omega⟩) = decode4 b0
    cases swEnd
    · have hi : swapIdx4 swStart false ⟨(3 - 1) * 39, by omega⟩ =
          ⟨(3 - 1) * 39, by omega⟩ := Fin.ext (by simp [swapIdx4_val])
      rw [hi, ← LoosePath.endVertex_def]; exact hP78
    · have hi : swapIdx4 swStart true ⟨(3 - 1) * 39, by omega⟩ = ⟨77, by omega⟩ :=
        Fin.ext (by simp [swapIdx4_val])
      rw [hi]; exact hP77
  have hQcov : Q.vertexSet = Set.univ \ {decode4 x, decode4 y} :=
    (swapPath39_vertexSet P swStart swEnd).trans hPcov
  have hc0_cov : c0.Covered := (covered_def c0).mpr ⟨39, Q, hQa, hQb, hQcov⟩
  cases rev with
  | false =>
    refine ⟨c0, hc0_cov, ?_⟩
    have hca : encode4 c0.a = a0 := encode4_decode4 ha0
    have hcb : encode4 c0.b = b0 := encode4_decode4 hb0
    have hcx : encode4 c0.x = x := encode4_decode4 hx
    have hcy : encode4 c0.y = y := encode4_decode4 hy
    rw [hca, hcb, hcx, hcy]
    simpa [a0, b0] using hcode
  | true =>
    refine ⟨c0.swapAB, (covered_swapAB_iff c0).mpr hc0_cov, ?_⟩
    have hca : encode4 c0.swapAB.a = b0 := by rw [Config.swapAB_a]; exact encode4_decode4 hb0
    have hcb : encode4 c0.swapAB.b = a0 := by rw [Config.swapAB_b]; exact encode4_decode4 ha0
    have hcx : encode4 c0.swapAB.x = x := by rw [Config.swapAB_x]; exact encode4_decode4 hx
    have hcy : encode4 c0.swapAB.y = y := by rw [Config.swapAB_y]; exact encode4_decode4 hy
    rw [hca, hcb, hcx, hcy]
    simpa [a0, b0] using hcode

private lemma witnessValid_covers_code {w : WitnessEntry} (hw : witnessValid w = true)
    {code : Nat} (hc : witnessCoversCode w code = true) :
    ∃ c : Config 4, c.Covered ∧
      fastNormCode (encode4 c.a) (encode4 c.b) (encode4 c.x) (encode4 c.y) = code := by
  obtain ⟨hv0, hv1, hv77, hv78, hx, hy, h01, h077, h078, h177, h178, h7778,
    h0x, h0y, h1x, h1y, h77x, h77y, h78x, h78y, hxy, P, hP0, hP1, hP77, hP78, hPcov⟩ :=
    witnessValid_base_path w hw
  rcases w with ⟨v0, v1, v77, v78, x, y, moves⟩
  rw [witnessCoversCode_def] at hc
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact covered_swap_ends P hv0 hv1 hv77 hv78 hx hy h01 h077 h078 h177 h178 h7778
      h0x h0y h1x h1y h77x h77y h78x h78y hxy hP0 hP1 hP77 hP78 hPcov false false false h
  · exact covered_swap_ends P hv0 hv1 hv77 hv78 hx hy h01 h077 h078 h177 h178 h7778
      h0x h0y h1x h1y h77x h77y h78x h78y hxy hP0 hP1 hP77 hP78 hPcov true false false h
  · exact covered_swap_ends P hv0 hv1 hv77 hv78 hx hy h01 h077 h078 h177 h178 h7778
      h0x h0y h1x h1y h77x h77y h78x h78y hxy hP0 hP1 hP77 hP78 hPcov false true false h
  · exact covered_swap_ends P hv0 hv1 hv77 hv78 hx hy h01 h077 h078 h177 h178 h7778
      h0x h0y h1x h1y h77x h77y h78x h78y hxy hP0 hP1 hP77 hP78 hPcov true true false h
  · exact covered_swap_ends P hv0 hv1 hv77 hv78 hx hy h01 h077 h078 h177 h178 h7778
      h0x h0y h1x h1y h77x h77y h78x h78y hxy hP0 hP1 hP77 hP78 hPcov false false true h
  · exact covered_swap_ends P hv0 hv1 hv77 hv78 hx hy h01 h077 h078 h177 h178 h7778
      h0x h0y h1x h1y h77x h77y h78x h78y hxy hP0 hP1 hP77 hP78 hPcov true false true h
  · exact covered_swap_ends P hv0 hv1 hv77 hv78 hx hy h01 h077 h078 h177 h178 h7778
      h0x h0y h1x h1y h77x h77y h78x h78y hxy hP0 hP1 hP77 hP78 hPcov false true true h
  · exact covered_swap_ends P hv0 hv1 hv77 hv78 hx hy h01 h077 h078 h177 h178 h7778
      h0x h0y h1x h1y h77x h77y h78x h78y hxy hP0 hP1 hP77 hP78 hPcov true true true h

end WitnessSoundness

section NormCorrespondence

private def canonRowVec (idx : Nat) : Fin 4 → Fin 3 :=
  let (r0, r1, r2, r3) := canonRow idx
  ![Fin.ofNat 3 r0, Fin.ofNat 3 r1, Fin.ofNat 3 r2, Fin.ofNat 3 r3]

private def rowKey4 (r : Fin 4 → Fin 3) : Nat :=
  27 * (r 0).1 + 9 * (r 1).1 + 3 * (r 2).1 + (r 3).1

private lemma rowKey_eq_rowKey4 (r : Fin 4 → Fin 3) : rowKey r = rowKey4 r := by
  rw [rowKey_def]; rfl

private def tripleToPerm4 (v0 v1 : Fin 3) (h01 : v0 ≠ v1) : Equiv.Perm (Fin 3) :=
  let v2 : Fin 3 := -(v0 + v1)
  { toFun := fun x ↦ if x = v0 then 0 else if x = v1 then 1 else 2
    invFun := ![v0, v1, v2]
    left_inv := fun x ↦ by
      fin_cases v0 <;> fin_cases v1 <;> fin_cases x <;>
        first | exact absurd rfl h01 | decide
    right_inv := fun y ↦ by
      fin_cases v0 <;> fin_cases v1 <;> fin_cases y <;>
        first | exact absurd rfl h01 | decide }

private def ftPerm4 (a b x y : Fin 3) : Equiv.Perm (Fin 3) :=
  if h1 : b ≠ a then tripleToPerm4 a b h1.symm
  else if h2 : x ≠ a then tripleToPerm4 a x h2.symm
  else if h3 : y ≠ a then tripleToPerm4 a y h3.symm
  else tripleToPerm4 a (a + 1) (by fin_cases a <;> decide)

private lemma ftIdx_spec :
    ∀ a b x y : Fin 3,
      ftIdx a.1 b.1 x.1 y.1 < 14 ∧
        ∀ j : Fin 4, ftPerm4 a b x y (![a, b, x, y] j) = canonRowVec (ftIdx a.1 b.1 x.1 y.1) j := by
  decide

private lemma canonRowVec_min :
    ∀ idx : Fin 14, ∀ f0 f1 f2 : Fin 3,
      f0 ≠ f1 → f0 ≠ f2 → f1 ≠ f2 →
      rowKey4 (fun j ↦ ![f0, f1, f2] (canonRowVec idx.1 j)) ≤ rowKey4 (canonRowVec idx.1) →
      ∀ j : Fin 4, ![f0, f1, f2] (canonRowVec idx.1 j) = canonRowVec idx.1 j := by
  decide

private lemma fin3_perm_id (π : Equiv.Perm (Fin 3)) (x : Fin 3) : ![π 0, π 1, π 2] x = π x := by
  fin_cases x <;> rfl

private lemma firstTraversalRow_canonRowVec {idx : Nat} (hidx : idx < 14) :
    firstTraversalRow (canonRowVec idx) = canonRowVec idx := by
  let π := firstTraversalPerm (canonRowVec idx)
  have hle : rowKey4 (fun j ↦ ![π 0, π 1, π 2] (canonRowVec idx j)) ≤
      rowKey4 (canonRowVec idx) := by
    have hfun : (fun j ↦ ![π 0, π 1, π 2] (canonRowVec idx j)) =
        firstTraversalRow (canonRowVec idx) := by
      funext j; rw [firstTraversalRow_def, fin3_perm_id]
    rw [hfun, ← rowKey_eq_rowKey4, ← rowKey_eq_rowKey4]
    exact firstTraversalRow_le (canonRowVec idx) (Equiv.refl (Fin 3))
  have hmin := canonRowVec_min ⟨idx, hidx⟩ (π 0) (π 1) (π 2)
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide)) hle
  funext j
  rw [firstTraversalRow_def]
  exact (fin3_perm_id π (canonRowVec idx j)).symm.trans (hmin j)

private lemma firstTraversalRow_eq_canonRowVec (r : Fin 4 → Fin 3) :
    firstTraversalRow r = canonRowVec (ftIdx (r 0).1 (r 1).1 (r 2).1 (r 3).1) := by
  have ⟨hlt, hspec⟩ := ftIdx_spec (r 0) (r 1) (r 2) (r 3)
  have hr : r = ![r 0, r 1, r 2, r 3] := by funext j; fin_cases j <;> rfl
  have hfun : (fun j : Fin 4 ↦ ftPerm4 (r 0) (r 1) (r 2) (r 3) (r j)) =
      canonRowVec (ftIdx (r 0).1 (r 1).1 (r 2).1 (r 3).1) := by
    funext j; have hs := hspec j; rwa [← hr] at hs
  rw [← firstTraversalRow_perm r (ftPerm4 (r 0) (r 1) (r 2) (r 3)), hfun,
    firstTraversalRow_canonRowVec hlt]

private lemma rowKey4_canonRowVec_lt :
    ∀ i j : Fin 14, i.1 < j.1 → rowKey4 (canonRowVec i.1) < rowKey4 (canonRowVec j.1) := by
  decide

private lemma rowKey_canonRowVec_strictMono {i j : Nat} (hi : i < 14) (hj : j < 14)
    (hij : i < j) : rowKey (canonRowVec i) < rowKey (canonRowVec j) := by
  rw [rowKey_eq_rowKey4, rowKey_eq_rowKey4]
  exact rowKey4_canonRowVec_lt ⟨i, hi⟩ ⟨j, hj⟩ hij

private lemma sort4_lt14 {k0 k1 k2 k3 : Nat}
    (h0 : k0 < 14) (h1 : k1 < 14) (h2 : k2 < 14) (h3 : k3 < 14) :
    let (s0, s1, s2, s3) := sort4 k0 k1 k2 k3
    s0 < 14 ∧ s1 < 14 ∧ s2 < 14 ∧ s3 < 14 := by
  have hc := sort4_perm_count k0 k1 k2 k3 14
  dsimp only at hc ⊢
  simp only [h0, h1, h2, h3, ↓reduceIte] at hc
  split_ifs at hc <;> omega

private lemma monotone_fin4_eq_of_counts (m s : Fin 4 → Nat)
    (hm : Monotone m) (hs : Monotone s)
    (hcnt : ∀ v : Nat,
      (Finset.univ.filter (fun i : Fin 4 ↦ m i < v)).card =
        (Finset.univ.filter (fun i : Fin 4 ↦ s i < v)).card) :
    m = s := by
  funext i
  by_contra hne
  wlog hlt : m i < s i generalizing m s hm hs hcnt
  · exact this s m hs hm (fun v ↦ (hcnt v).symm) (Ne.symm hne) (by omega)
  have h1 : i.1 + 1 ≤ (Finset.univ.filter (fun j : Fin 4 ↦ m j < s i)).card := by
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin 4 ↦ m j < s i) := by
      intro j hj; simp only [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (hm hj) hlt
    simpa [Fin.card_Iic] using Finset.card_le_card hsub
  have h2 : (Finset.univ.filter (fun j : Fin 4 ↦ s j < s i)).card ≤ i.1 := by
    have hsub : Finset.univ.filter (fun j : Fin 4 ↦ s j < s i) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hge
      exact absurd (lt_of_le_of_lt (hs (not_lt.mp hge)) hj) (lt_irrefl _)
    simpa [Fin.card_Iio] using Finset.card_le_card hsub
  rw [hcnt (s i)] at h1
  omega

private lemma halfNormalize_row_eq_sort4 (c : Config 4) :
    let (s0, s1, s2, s3) := sort4
      (ftIdx (c.row 0 0).1 (c.row 0 1).1 (c.row 0 2).1 (c.row 0 3).1)
      (ftIdx (c.row 1 0).1 (c.row 1 1).1 (c.row 1 2).1 (c.row 1 3).1)
      (ftIdx (c.row 2 0).1 (c.row 2 1).1 (c.row 2 2).1 (c.row 2 3).1)
      (ftIdx (c.row 3 0).1 (c.row 3 1).1 (c.row 3 2).1 (c.row 3 3).1)
    s0 ≤ s1 ∧ s1 ≤ s2 ∧ s2 ≤ s3 ∧ s3 < 14 ∧
      (halfNormalize c).row =
        ![canonRowVec s0, canonRowVec s1, canonRowVec s2, canonRowVec s3] := by
  let k : Fin 4 → Nat := fun i ↦
    ftIdx (c.row i 0).1 (c.row i 1).1 (c.row i 2).1 (c.row i 3).1
  have hk_lt : ∀ i : Fin 4, k i < 14 := fun i ↦
    (ftIdx_spec (c.row i 0) (c.row i 1) (c.row i 2) (c.row i 3)).1
  have hmono_s := sort4_mono (k 0) (k 1) (k 2) (k 3)
  have hlt_s := sort4_lt14 (hk_lt 0) (hk_lt 1) (hk_lt 2) (hk_lt 3)
  rcases hsort : sort4 (k 0) (k 1) (k 2) (k 3) with ⟨s0, s1, s2, s3⟩
  rw [hsort] at hmono_s hlt_s
  dsimp only at hmono_s hlt_s
  refine ⟨hmono_s.1, hmono_s.2.1, hmono_s.2.2, hlt_s.2.2.2, ?_⟩
  obtain ⟨g, hg⟩ := exists_cubeSym_halfNormalize c
  let m : Fin 4 → Nat := fun i ↦ k (g.coordPerm.symm i)
  have hrow_eq : ∀ i : Fin 4, (halfNormalize c).row i = canonRowVec (m i) := fun i ↦ by
    have hft := (halfNormalize_row_firstTraversal c i).symm
    have hperm : firstTraversalRow ((halfNormalize c).row i) =
        firstTraversalRow (c.row (g.coordPerm.symm i)) := by
      rw [hg, CubeSym.applyConfig_row, firstTraversalRow_perm]
    rw [hft, hperm, firstTraversalRow_eq_canonRowVec]
  have hm_mono : Monotone m := fun i₁ i₂ hi ↦ by
    by_contra hlt
    have hgt : m i₂ < m i₁ := not_le.mp hlt
    have hrk := rowKey_canonRowVec_strictMono (hk_lt _) (hk_lt _) hgt
    rw [← hrow_eq i₁, ← hrow_eq i₂] at hrk
    exact absurd ((halfNormalize_row_monotone c) hi) (not_le_of_gt hrk)
  let s : Fin 4 → Nat := fun i ↦ match i with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have hs_mono : Monotone s := fun i₁ i₂ hi ↦ by
    have h01 := hmono_s.1; have h12 := hmono_s.2.1; have h23 := hmono_s.2.2
    match i₁, i₂ with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact le_rfl
    | 0, 1 => exact h01
    | 0, 2 => exact le_trans h01 h12
    | 0, 3 => exact le_trans h01 (le_trans h12 h23)
    | 1, 2 => exact h12
    | 1, 3 => exact le_trans h12 h23
    | 2, 3 => exact h23
    | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => exact absurd hi (by decide)
  have hcnt : ∀ v : Nat,
      (Finset.univ.filter (fun i : Fin 4 ↦ m i < v)).card =
        (Finset.univ.filter (fun i : Fin 4 ↦ s i < v)).card := fun v ↦ by
    have hbij : (Finset.univ.filter (fun i : Fin 4 ↦ m i < v)).card =
        (Finset.univ.filter (fun j : Fin 4 ↦ k j < v)).card :=
      Finset.card_bij (fun i _ ↦ g.coordPerm.symm i)
        (fun _ hi ↦ by simpa [m] using hi)
        (fun _ _ _ _ h ↦ g.coordPerm.symm.injective h)
        (fun j hj ↦ ⟨g.coordPerm j, by simpa [m] using hj, by simp⟩)
    rw [hbij]
    have hpc := sort4_perm_count (k 0) (k 1) (k 2) (k 3) v
    rw [hsort] at hpc; dsimp only at hpc
    have hsum_k : (Finset.univ.filter (fun j : Fin 4 ↦ k j < v)).card =
        (if k 0 < v then 1 else 0) + (if k 1 < v then 1 else 0) +
          (if k 2 < v then 1 else 0) + (if k 3 < v then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_four]
    have hsum_s : (Finset.univ.filter (fun j : Fin 4 ↦ s j < v)).card =
        (if s0 < v then 1 else 0) + (if s1 < v then 1 else 0) +
          (if s2 < v then 1 else 0) + (if s3 < v then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_four]
    rw [hsum_k, hsum_s, hpc]
  have hms := monotone_fin4_eq_of_counts m s hm_mono hs_mono hcnt
  funext i; rw [hrow_eq i, hms]
  match i with
  | 0 | 1 | 2 | 3 => rfl

private lemma ftIdx_row_eq (c : Config 4) (i : Fin 4) :
    let a := encode4 c.a; let b := encode4 c.b
    let x := encode4 c.x; let y := encode4 c.y
    ftIdx (c.row i 0).1 (c.row i 1).1 (c.row i 2).1 (c.row i 3).1 =
      match i with
      | 0 => ftIdx (a / 27) (b / 27) (x / 27) (y / 27)
      | 1 => ftIdx ((a / 9) % 3) ((b / 9) % 3) ((x / 9) % 3) ((y / 9) % 3)
      | 2 => ftIdx ((a / 3) % 3) ((b / 3) % 3) ((x / 3) % 3) ((y / 3) % 3)
      | 3 => ftIdx (a % 3) (b % 3) (x % 3) (y % 3) := by
  have ha0 := (c.a 0).isLt; have ha1 := (c.a 1).isLt
  have ha2 := (c.a 2).isLt; have ha3 := (c.a 3).isLt
  have hb0 := (c.b 0).isLt; have hb1 := (c.b 1).isLt
  have hb2 := (c.b 2).isLt; have hb3 := (c.b 3).isLt
  have hx0 := (c.x 0).isLt; have hx1 := (c.x 1).isLt
  have hx2 := (c.x 2).isLt; have hx3 := (c.x 3).isLt
  have hy0 := (c.y 0).isLt; have hy1 := (c.y 1).isLt
  have hy2 := (c.y 2).isLt; have hy3 := (c.y 3).isLt
  match i with
  | 0 => simp only [Config.row_zero, Config.row_one, Config.row_two, Config.row_three, encode4]
         congr 1 <;> omega
  | 1 => simp only [Config.row_zero, Config.row_one, Config.row_two, Config.row_three, encode4]
         congr 1 <;> omega
  | 2 => simp only [Config.row_zero, Config.row_one, Config.row_two, Config.row_three, encode4]
         congr 1 <;> omega
  | 3 => simp only [Config.row_zero, Config.row_one, Config.row_two, Config.row_three, encode4]
         congr 1 <;> omega

private lemma pack4_inj {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (_ha0 : a0 < 16) (ha1 : a1 < 16) (ha2 : a2 < 16) (ha3 : a3 < 16)
    (_hb0 : b0 < 16) (hb1 : b1 < 16) (hb2 : b2 < 16) (hb3 : b3 < 16)
    (heq : pack4 a0 a1 a2 a3 = pack4 b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  rw [pack4_def, pack4_def] at heq; omega

private lemma configLe_canonRows_iff {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 < 14) (ha1 : a1 < 14) (ha2 : a2 < 14) (ha3 : a3 < 14)
    (hb0 : b0 < 14) (hb1 : b1 < 14) (hb2 : b2 < 14) (hb3 : b3 < 14)
    {c₁ c₂ : Config 4}
    (hc1 : c₁.row = ![canonRowVec a0, canonRowVec a1, canonRowVec a2, canonRowVec a3])
    (hc2 : c₂.row = ![canonRowVec b0, canonRowVec b1, canonRowVec b2, canonRowVec b3]) :
    configLe c₁ c₂ = true ↔ pack4 a0 a1 a2 a3 ≤ pack4 b0 b1 b2 b3 := by
  have hrk : ∀ {u v : Nat}, u < 14 → v < 14 →
      (rowKey (canonRowVec u) ≤ rowKey (canonRowVec v) ↔ u ≤ v) := fun hu hv ↦ by
    constructor
    · intro h; by_contra hgt
      exact absurd h (not_le_of_gt (rowKey_canonRowVec_strictMono hv hu (by omega)))
    · intro h; rcases eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · exact (rowKey_canonRowVec_strictMono hu hv hlt).le
  have hneq : ∀ {u v : Nat}, u < 14 → v < 14 →
      (rowKey (canonRowVec u) != rowKey (canonRowVec v)) = decide (u ≠ v) :=
    fun {u v} hu hv ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · rcases lt_or_gt_of_ne huv with h | h
        · have := ne_of_lt (rowKey_canonRowVec_strictMono hu hv h); simp [this, huv]
        · have := ne_of_gt (rowKey_canonRowVec_strictMono hv hu h); simp [this, huv]
  have hfind : (List.finRange 4) = [0, 1, 2, 3] := by decide
  rw [configLe_def, hfind, hc1, hc2]
  simp only [List.find?_cons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hneq ha0 hb0, hneq ha1 hb1, hneq ha2 hb2, hneq ha3 hb3]
  by_cases e0 : a0 = b0
  · subst e0; simp only [ne_eq, not_true_eq_false, decide_false]
    by_cases e1 : a1 = b1
    · subst e1; simp only [not_true_eq_false, decide_false]
      by_cases e2 : a2 = b2
      · subst e2; simp only [not_true_eq_false, decide_false]
        by_cases e3 : a3 = b3
        · subst e3; simp [pack4_def]
        · simp [e3, hrk ha3 hb3, pack4_def]
      · simp [e2, hrk ha2 hb2, pack4_def]; omega
    · simp [e1, hrk ha1 hb1, pack4_def]; omega
  · simp [e0, hrk ha0 hb0, pack4_def]; omega

private lemma halfNormalize_code_spec (c : Config 4) {s0 s1 s2 s3 : Nat}
    (hsort : sort4
      (ftIdx (encode4 c.a / 27) (encode4 c.b / 27) (encode4 c.x / 27) (encode4 c.y / 27))
      (ftIdx ((encode4 c.a / 9) % 3) ((encode4 c.b / 9) % 3)
        ((encode4 c.x / 9) % 3) ((encode4 c.y / 9) % 3))
      (ftIdx ((encode4 c.a / 3) % 3) ((encode4 c.b / 3) % 3)
        ((encode4 c.x / 3) % 3) ((encode4 c.y / 3) % 3))
      (ftIdx (encode4 c.a % 3) (encode4 c.b % 3) (encode4 c.x % 3) (encode4 c.y % 3)) =
      (s0, s1, s2, s3)) :
    s0 ≤ s1 ∧ s1 ≤ s2 ∧ s2 ≤ s3 ∧ s3 < 14 ∧
      (halfNormalize c).row =
        ![canonRowVec s0, canonRowVec s1, canonRowVec s2, canonRowVec s3] ∧
      fastHalfCode (encode4 c.a) (encode4 c.b) (encode4 c.x) (encode4 c.y) =
        pack4 s0 s1 s2 s3 := by
  have hs := halfNormalize_row_eq_sort4 c
  dsimp only at hs
  rw [ftIdx_row_eq c 0, ftIdx_row_eq c 1, ftIdx_row_eq c 2, ftIdx_row_eq c 3, hsort] at hs
  rcases hs with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [fastHalfCode_def]
  dsimp only
  rw [hsort]

private lemma normalizeConfig_row_and_code (c : Config 4) :
    ∃ i0 i1 i2 i3 : Nat, i0 ≤ i1 ∧ i1 ≤ i2 ∧ i2 ≤ i3 ∧ i3 < 14 ∧
      (normalizeConfig c).row =
        ![canonRowVec i0, canonRowVec i1, canonRowVec i2, canonRowVec i3] ∧
      fastNormCode (encode4 c.a) (encode4 c.b) (encode4 c.x) (encode4 c.y) =
        pack4 i0 i1 i2 i3 := by
  rcases hsort1 : sort4
      (ftIdx (encode4 c.a / 27) (encode4 c.b / 27) (encode4 c.x / 27) (encode4 c.y / 27))
      (ftIdx ((encode4 c.a / 9) % 3) ((encode4 c.b / 9) % 3)
        ((encode4 c.x / 9) % 3) ((encode4 c.y / 9) % 3))
      (ftIdx ((encode4 c.a / 3) % 3) ((encode4 c.b / 3) % 3)
        ((encode4 c.x / 3) % 3) ((encode4 c.y / 3) % 3))
      (ftIdx (encode4 c.a % 3) (encode4 c.b % 3) (encode4 c.x % 3) (encode4 c.y % 3)) with
    ⟨s0, s1, s2, s3⟩
  rcases hsort2 : sort4
      (ftIdx (encode4 c.a / 27) (encode4 c.b / 27) (encode4 c.y / 27) (encode4 c.x / 27))
      (ftIdx ((encode4 c.a / 9) % 3) ((encode4 c.b / 9) % 3)
        ((encode4 c.y / 9) % 3) ((encode4 c.x / 9) % 3))
      (ftIdx ((encode4 c.a / 3) % 3) ((encode4 c.b / 3) % 3)
        ((encode4 c.y / 3) % 3) ((encode4 c.x / 3) % 3))
      (ftIdx (encode4 c.a % 3) (encode4 c.b % 3) (encode4 c.y % 3) (encode4 c.x % 3)) with
    ⟨t0, t1, t2, t3⟩
  obtain ⟨h1, h2, h3, h4, hrow1, hfc1⟩ := halfNormalize_code_spec c hsort1
  have hsort2' : sort4
      (ftIdx (encode4 c.swapXY.a / 27) (encode4 c.swapXY.b / 27)
        (encode4 c.swapXY.x / 27) (encode4 c.swapXY.y / 27))
      (ftIdx ((encode4 c.swapXY.a / 9) % 3) ((encode4 c.swapXY.b / 9) % 3)
        ((encode4 c.swapXY.x / 9) % 3) ((encode4 c.swapXY.y / 9) % 3))
      (ftIdx ((encode4 c.swapXY.a / 3) % 3) ((encode4 c.swapXY.b / 3) % 3)
        ((encode4 c.swapXY.x / 3) % 3) ((encode4 c.swapXY.y / 3) % 3))
      (ftIdx (encode4 c.swapXY.a % 3) (encode4 c.swapXY.b % 3)
        (encode4 c.swapXY.x % 3) (encode4 c.swapXY.y % 3)) = (t0, t1, t2, t3) := by
    simpa only [Config.swapXY_a, Config.swapXY_b, Config.swapXY_x, Config.swapXY_y] using hsort2
  obtain ⟨k1, k2, k3, k4, hrow2, hfc2⟩ := halfNormalize_code_spec c.swapXY hsort2'
  have hfc2' : fastHalfCode (encode4 c.a) (encode4 c.b) (encode4 c.y) (encode4 c.x) =
      pack4 t0 t1 t2 t3 := by
    simpa only [Config.swapXY_a, Config.swapXY_b, Config.swapXY_x, Config.swapXY_y] using hfc2
  have hle := configLe_canonRows_iff (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hrow1 hrow2
  rw [fastNormCode_def, hfc1, hfc2', normalizeConfig_def]
  dsimp only
  split_ifs with hcfg
  · have hp : pack4 s0 s1 s2 s3 ≤ pack4 t0 t1 t2 t3 := hle.mp hcfg
    exact ⟨s0, s1, s2, s3, h1, h2, h3, h4, hrow1, min_eq_left hp⟩
  · have hp : ¬ pack4 s0 s1 s2 s3 ≤ pack4 t0 t1 t2 t3 := fun h ↦ hcfg (hle.mpr h)
    exact ⟨t0, t1, t2, t3, k1, k2, k3, k4, hrow2, min_eq_right (le_of_not_ge hp)⟩

private lemma symEquiv_of_fastNormCode_eq {c₁ c₂ : Config 4}
    (h : fastNormCode (encode4 c₁.a) (encode4 c₁.b) (encode4 c₁.x) (encode4 c₁.y) =
      fastNormCode (encode4 c₂.a) (encode4 c₂.b) (encode4 c₂.x) (encode4 c₂.y)) :
    SymEquiv c₁ c₂ := by
  obtain ⟨i0, i1, i2, i3, _, _, _, hi3, hrow1, hc1⟩ := normalizeConfig_row_and_code c₁
  obtain ⟨j0, j1, j2, j3, _, _, _, hj3, hrow2, hc2⟩ := normalizeConfig_row_and_code c₂
  rw [hc1, hc2] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := pack4_inj (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) h
  exact (symEquiv_iff_normalizeConfig_eq c₁ c₂).mpr (Config.ext_row fun i ↦ by
    rw [hrow1, hrow2])

private lemma eq_of_fastNormCode_eq_canon {c : Config 4} (hc : c.Normalized)
    (i0 i1 i2 i3 : Nat) (hi0 : i0 < 14) (hi1 : i1 < 14) (hi2 : i2 < 14) (hi3 : i3 < 14)
    {cTarget : Config 4}
    (htRow : cTarget.row = ![canonRowVec i0, canonRowVec i1, canonRowVec i2, canonRowVec i3])
    (hcode : fastNormCode (encode4 c.a) (encode4 c.b) (encode4 c.x) (encode4 c.y) =
      pack4 i0 i1 i2 i3) :
    c = cTarget := by
  obtain ⟨j0, j1, j2, j3, _, _, _, hj3, hrow, hcode_norm⟩ := normalizeConfig_row_and_code c
  rw [hcode_norm] at hcode
  obtain ⟨rfl, rfl, rfl, rfl⟩ := pack4_inj (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hcode
  rw [← (normalized_iff_eq_normalize c).mp hc]
  exact Config.ext_row fun i ↦ by rw [hrow, htRow]

end NormCorrespondence

section MainBaseCase

private lemma canonRowVec_row_match (c : Config 4) (i0 i1 i2 i3 : Nat)
    (h : ∀ i : Fin 4, ∀ t : Fin 4,
      c.row i t = ![canonRowVec i0, canonRowVec i1, canonRowVec i2, canonRowVec i3] i t) :
    c.row = ![canonRowVec i0, canonRowVec i1, canonRowVec i2, canonRowVec i3] :=
  funext fun i ↦ funext (h i)

private lemma cfg_row_fin4 (c : Config 4) (i t : Fin 4) :
    c.row i t =
      match t with | 0 => c.a i | 1 => c.b i | 2 => c.x i | 3 => c.y i := by
  match t with
  | 0 => exact Config.row_zero c i
  | 1 => exact Config.row_one c i
  | 2 => exact Config.row_two c i
  | 3 => exact Config.row_three c i

private lemma cfgA_row_eq : cfgA.row =
    ![canonRowVec 10, canonRowVec 10, canonRowVec 12, canonRowVec 12] :=
  canonRowVec_row_match cfgA 10 10 12 12 fun i t ↦ by
    rw [cfg_row_fin4]
    fin_cases i <;> fin_cases t <;> decide

private lemma cfgB_row_eq : cfgB.row =
    ![canonRowVec 7, canonRowVec 7, canonRowVec 11, canonRowVec 11] :=
  canonRowVec_row_match cfgB 7 7 11 11 fun i t ↦ by
    rw [cfg_row_fin4]
    fin_cases i <;> fin_cases t <;> decide

private lemma cfgC_row_eq : cfgC.row =
    ![canonRowVec 4, canonRowVec 4, canonRowVec 4, canonRowVec 6] :=
  canonRowVec_row_match cfgC 4 4 4 6 fun i t ↦ by
    rw [cfg_row_fin4]
    fin_cases i <;> fin_cases t <;> decide

private lemma cfgD_row_eq : cfgD.row =
    ![canonRowVec 3, canonRowVec 3, canonRowVec 6, canonRowVec 6] :=
  canonRowVec_row_match cfgD 3 3 6 6 fun i t ↦ by
    rw [cfg_row_fin4]
    fin_cases i <;> fin_cases t <;> decide

private lemma normalized_of_code (c : Config 4) (i0 i1 i2 i3 : Nat)
    (hi0 : i0 < 14) (hi1 : i1 < 14) (hi2 : i2 < 14) (hi3 : i3 < 14)
    (hrow_eq : c.row = ![canonRowVec i0, canonRowVec i1, canonRowVec i2, canonRowVec i3])
    (hcode : fastNormCode (encode4 c.a) (encode4 c.b) (encode4 c.x) (encode4 c.y) =
      pack4 i0 i1 i2 i3) : c.Normalized := by
  obtain ⟨j0, j1, j2, j3, _, _, _, hj3, hrow, hc⟩ := normalizeConfig_row_and_code c
  rw [hc] at hcode
  obtain ⟨rfl, rfl, rfl, rfl⟩ := pack4_inj (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hcode
  exact (normalized_iff_eq_normalize c).mpr (Config.ext_row fun i ↦ by rw [hrow, hrow_eq])

theorem cfgA_normalized : cfgA.Normalized :=
  normalized_of_code cfgA 10 10 12 12 (by decide) (by decide) (by decide) (by decide)
    cfgA_row_eq (by decide)

theorem cfgB_normalized : cfgB.Normalized :=
  normalized_of_code cfgB 7 7 11 11 (by decide) (by decide) (by decide) (by decide)
    cfgB_row_eq (by decide)

theorem cfgC_normalized : cfgC.Normalized :=
  normalized_of_code cfgC 4 4 4 6 (by decide) (by decide) (by decide) (by decide)
    cfgC_row_eq (by decide)

theorem cfgD_normalized : cfgD.Normalized :=
  normalized_of_code cfgD 3 3 6 6 (by decide) (by decide) (by decide) (by decide)
    cfgD_row_eq (by decide)

theorem cfgA_inC : inC cfgA := (inC_iff cfgA).mpr ⟨cfgA_normalized, 3, cfgA_isType3⟩
theorem cfgB_inC : inC cfgB := (inC_iff cfgB).mpr ⟨cfgB_normalized, 0, cfgB_isType0⟩
theorem cfgC_inC : inC cfgC := (inC_iff cfgC).mpr ⟨cfgC_normalized, 2, cfgC_isType2⟩
theorem cfgD_inC : inC cfgD := (inC_iff cfgD).mpr ⟨cfgD_normalized, 2, cfgD_isType2⟩

private lemma encode4_from_canonRowVec {c : Config 4} {i0 i1 i2 i3 : Nat}
    (hcanon : c.row = ![canonRowVec i0, canonRowVec i1, canonRowVec i2, canonRowVec i3]) :
    encode4 c.a = 27 * (canonRow i0).1 + 9 * (canonRow i1).1 +
        3 * (canonRow i2).1 + (canonRow i3).1 ∧
      encode4 c.b = 27 * (canonRow i0).2.1 + 9 * (canonRow i1).2.1 +
        3 * (canonRow i2).2.1 + (canonRow i3).2.1 ∧
      encode4 c.x = 27 * (canonRow i0).2.2.1 + 9 * (canonRow i1).2.2.1 +
        3 * (canonRow i2).2.2.1 + (canonRow i3).2.2.1 ∧
      encode4 c.y = 27 * (canonRow i0).2.2.2 + 9 * (canonRow i1).2.2.2 +
        3 * (canonRow i2).2.2.2 + (canonRow i3).2.2.2 := by
  have hlt0 := canonRow_lt3 i0; have hlt1 := canonRow_lt3 i1
  have hlt2 := canonRow_lt3 i2; have hlt3 := canonRow_lt3 i3
  have ha : ∀ k : Fin 4, (c.a k).1 = (c.row k 0).1 := fun _ ↦ by rw [Config.row_zero]
  have hb : ∀ k : Fin 4, (c.b k).1 = (c.row k 1).1 := fun _ ↦ by rw [Config.row_one]
  have hx : ∀ k : Fin 4, (c.x k).1 = (c.row k 2).1 := fun _ ↦ by rw [Config.row_two]
  have hy : ∀ k : Fin 4, (c.y k).1 = (c.row k 3).1 := fun _ ↦ by rw [Config.row_three]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [encode4, ha, hcanon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      canonRowVec, Fin.ofNat, Nat.mod_eq_of_lt hlt0.1, Nat.mod_eq_of_lt hlt1.1,
      Nat.mod_eq_of_lt hlt2.1, Nat.mod_eq_of_lt hlt3.1]
  · simp only [encode4, hb, hcanon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      canonRowVec, Fin.ofNat, Nat.mod_eq_of_lt hlt0.2.1, Nat.mod_eq_of_lt hlt1.2.1,
      Nat.mod_eq_of_lt hlt2.2.1, Nat.mod_eq_of_lt hlt3.2.1]
  · simp only [encode4, hx, hcanon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      canonRowVec, Fin.ofNat, Nat.mod_eq_of_lt hlt0.2.2.1, Nat.mod_eq_of_lt hlt1.2.2.1,
      Nat.mod_eq_of_lt hlt2.2.2.1, Nat.mod_eq_of_lt hlt3.2.2.1]
  · simp only [encode4, hy, hcanon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      canonRowVec, Fin.ofNat, Nat.mod_eq_of_lt hlt0.2.2.2, Nat.mod_eq_of_lt hlt1.2.2.2,
      Nat.mod_eq_of_lt hlt2.2.2.2, Nat.mod_eq_of_lt hlt3.2.2.2]

/-- Proposition `\ref{dim4}` (`main.tex:224-226`, `440-489`): $\mathcal{A}(4)$ holds. -/
theorem prop_dim4 : condA 4 := by
  rw [condA_iff]
  intro c hc
  have hc_norm : c.Normalized := ((inA_iff c).mp hc).1
  obtain ⟨i0, i1, i2, i3, h01, h12, h23, hi3, hrow, hcode⟩ := normalizeConfig_row_and_code c
  have hcanon : c.row = ![canonRowVec i0, canonRowVec i1, canonRowVec i2, canonRowVec i3] := by
    rw [← (normalized_iff_eq_normalize c).mp hc_norm, hrow]
  obtain ⟨ha_eq, hb_eq, hx_eq, hy_eq⟩ := encode4_from_canonRowVec hcanon
  have hchk := checkMonoTuple_of_all witnessTree witnessHintTrie allMonotone_ok h01 h12 h23 hi3
  rw [checkMonoTuple_def] at hchk
  dsimp only at hchk
  rw [← ha_eq, ← hb_eq, ← hx_eq, ← hy_eq, hcode] at hchk
  have hcond : (encode4 c.a != encode4 c.b && encode4 c.a != encode4 c.x &&
      encode4 c.a != encode4 c.y && encode4 c.b != encode4 c.x &&
      encode4 c.b != encode4 c.y && encode4 c.x != encode4 c.y &&
      (pack4 i0 i1 i2 i3 == pack4 i0 i1 i2 i3)) = true := by
    simp [encode4_inj.ne c.a_ne_b, encode4_inj.ne c.a_ne_x, encode4_inj.ne c.a_ne_y,
      encode4_inj.ne c.b_ne_x, encode4_inj.ne c.b_ne_y, encode4_inj.ne c.x_ne_y]
  simp only [hcond, ↓reduceIte] at hchk
  split_ifs at hchk with hexcl
  · simp only [Bool.or_eq_true, beq_iff_eq, codeA_def, codeB_def, codeC_def, codeD_def] at hexcl
    rcases hexcl with ((hA | hB) | hC) | hD
    · exact absurd (eq_of_fastNormCode_eq_canon hc_norm 10 10 12 12
        (by omega) (by omega) (by omega) (by omega) cfgA_row_eq (hcode.trans hA) ▸ hc)
        cfgA_not_inA
    · exact absurd (eq_of_fastNormCode_eq_canon hc_norm 7 7 11 11
        (by omega) (by omega) (by omega) (by omega) cfgB_row_eq (hcode.trans hB) ▸ hc)
        cfgB_not_inA
    · exact absurd (eq_of_fastNormCode_eq_canon hc_norm 4 4 4 6
        (by omega) (by omega) (by omega) (by omega) cfgC_row_eq (hcode.trans hC) ▸ hc)
        cfgC_not_inA
    · exact absurd (eq_of_fastNormCode_eq_canon hc_norm 3 3 6 6
        (by omega) (by omega) (by omega) (by omega) cfgD_row_eq (hcode.trans hD) ▸ hc)
        cfgD_not_inA
  · cases hget : witnessTree.get (witnessHintTrie.get 16 (pack4 i0 i1 i2 i3)) with
    | none => rw [hget] at hchk; simp at hchk
    | some w =>
      rw [hget] at hchk
      have hwValid := WTree.all_get witnessTree_valid hget
      obtain ⟨c', hc'_cov, hc'_code⟩ := witnessValid_covers_code hwValid hchk
      exact hc'_cov.of_symEquiv (symEquiv_of_fastNormCode_eq (hc'_code.trans hcode.symm))

end MainBaseCase

end Papers.arxiv_2406_00401
