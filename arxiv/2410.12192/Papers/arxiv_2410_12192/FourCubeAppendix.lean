module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Zheng, "Rainbow Combinatorial Lines
   in Hypercubes", arXiv:2410.12192, https://arxiv.org/abs/2410.12192. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12192.ThreeCubeClassification

import Mathlib.Tactic.FinCases

/-!
# 4-Cube Coordinate Helpers and Appendix A Contraction

This module formalizes the 4-tuple coordinate API on `Fin 4 → Fin 3` and Appendix A of Michael
Zheng's preprint *"Rainbow Combinatorial Lines in Hypercubes"* (`arXiv:2410.12192`): in any
rainbow-free coloring of `[3]^4`, two distinct `[3]^3`-layers cannot carry Patterns 1 and 2
(`rf10Pattern1Set` and `rf10Pattern2Set`) with a shared dominant color `dom` and no other shared
colors.

## Main declarations

- `Papers.arxiv_2410_12192.vec4`: explicit constructor for points in `Fin 4 → Fin 3`.
- `Papers.arxiv_2410_12192.appendix_a_no_p1_p2_dominant_shared`: Appendix A elimination of all
  6 placements `(a ≠ b)` of Patterns 1 and 2 on two `[3]^3`-layers of `[3]^4` sharing only
  their dominant color, via the purple point `(c, c, c, c)` and two crossing lines.

## Source correspondence

Corresponds to `Anti_Hales_Jewett_Hypercubes.tex`
(`arXiv:2410.12192`):
- Appendix A (`Anti_Hales_Jewett_Hypercubes.tex:276-318`, Figures 8--13):
  `appendix_a_no_p1_p2_dominant_shared`.
-/

public section

namespace Papers.arxiv_2410_12192

open Combinatorics

/-- Construct a 4-tuple in `Fin 4 → Fin 3`. -/
def vec4 (x₀ x₁ x₂ x₃ : Fin 3) : Fin 4 → Fin 3 :=
  fun i ↦ match i with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃

/-- Definitional equality for `vec4`. -/
theorem vec4_def (x₀ x₁ x₂ x₃ : Fin 3) :
    vec4 x₀ x₁ x₂ x₃ = fun i ↦ match i with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ := by
  unfold vec4; rfl

@[simp]
theorem vec4_zero (x₀ x₁ x₂ x₃ : Fin 3) : vec4 x₀ x₁ x₂ x₃ 0 = x₀ := by
  rw [vec4_def]

@[simp]
theorem vec4_one (x₀ x₁ x₂ x₃ : Fin 3) : vec4 x₀ x₁ x₂ x₃ 1 = x₁ := by
  rw [vec4_def]

@[simp]
theorem vec4_two (x₀ x₁ x₂ x₃ : Fin 3) : vec4 x₀ x₁ x₂ x₃ 2 = x₂ := by
  rw [vec4_def]

@[simp]
theorem vec4_three (x₀ x₁ x₂ x₃ : Fin 3) : vec4 x₀ x₁ x₂ x₃ 3 = x₃ := by
  rw [vec4_def]

@[simp]
theorem vec4_eta (v : Fin 4 → Fin 3) : vec4 (v 0) (v 1) (v 2) (v 3) = v := by
  funext i; fin_cases i <;> rfl

theorem insertNth_zero_vec3 (x₀ x₁ x₂ x₃ : Fin 3) :
    Fin.insertNth (α := fun _ ↦ Fin 3) 0 x₀ (vec3 x₁ x₂ x₃) = vec4 x₀ x₁ x₂ x₃ := by
  funext i
  fin_cases i <;> dsimp
  · rfl
  · exact vec3_zero x₁ x₂ x₃
  · exact vec3_one x₁ x₂ x₃
  · exact vec3_two x₁ x₂ x₃

@[simp]
theorem vec4_eq_iff (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Fin 3) :
    vec4 a₀ a₁ a₂ a₃ = vec4 b₀ b₁ b₂ b₃ ↔ a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
      by simpa using congrFun h 2, by simpa using congrFun h 3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma fin3_or_three {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin 3) : x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

private lemma appendix_a_two_line_contradiction {κ : Type*} [DecidableEq κ]
    {C : (Fin 4 → Fin 3) → κ} (hCrf : IsRainbowFree C) {a b c : Fin 3} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {dom : κ}
    (ha_uniq : ∀ k ≠ dom, ∀ v₁ v₂,
      C (Fin.insertNth 0 a v₁) = k → C (Fin.insertNth 0 a v₂) = k → v₁ = v₂)
    (hb_uniq : ∀ k ≠ dom, ∀ v₁ v₂,
      C (Fin.insertNth 0 b v₁) = k → C (Fin.insertNth 0 b v₂) = k → v₁ = v₂)
    (hshare : layerColors C 0 a ∩ layerColors C 0 b ⊆ {dom})
    (l₁ l₂ : Line (Fin 3) (Fin 4))
    (hl1a : ∃ va : Fin 3 → Fin 3, l₁ a = Fin.insertNth 0 a va ∧ C (Fin.insertNth 0 a va) ≠ dom)
    (hl1b : ∃ vb : Fin 3 → Fin 3, l₁ b = Fin.insertNth 0 b vb ∧ C (Fin.insertNth 0 b vb) ≠ dom)
    (hl1c : l₁ c = vec4 c c c c)
    (hl2a : ∃ va : Fin 3 → Fin 3, l₂ a = Fin.insertNth 0 a va ∧ C (Fin.insertNth 0 a va) ≠ dom)
    (hl2b : ∃ vb : Fin 3 → Fin 3, l₂ b = Fin.insertNth 0 b vb ∧ C (Fin.insertNth 0 b vb) ≠ dom)
    (hl2c : l₂ c = vec4 c c c c)
    (hne_a : l₁ a ≠ l₂ a) (hne_b : l₁ b ≠ l₂ b) : False := by
  obtain ⟨va₁, h1a, hne1a⟩ := hl1a
  obtain ⟨vb₁, h1b, hne1b⟩ := hl1b
  obtain ⟨va₂, h2a, hne2a⟩ := hl2a
  obtain ⟨vb₂, h2b, hne2b⟩ := hl2b
  have hdisj : ∀ {x y : Fin 4 → Fin 3},
      (∃ u, x = Fin.insertNth 0 a u) → (∃ w, y = Fin.insertNth 0 b w) →
      C x ≠ dom → C x ≠ C y := by
    rintro x y ⟨u, rfl⟩ ⟨w, rfl⟩ hne heq
    have hin : C (Fin.insertNth 0 a u) ∈ layerColors C 0 a ∩ layerColors C 0 b :=
      Finset.mem_inter.mpr ⟨layerSlice_mem_layerColors C 0 a u,
        heq ▸ layerSlice_mem_layerColors C 0 b w⟩
    exact hne (Finset.mem_singleton.mp (hshare hin))
  have hmem_of_not_rainbow : ∀ l : Line (Fin 3) (Fin 4),
      C (l a) ≠ C (l b) → C (l c) = C (l a) ∨ C (l c) = C (l b) := by
    intro l hne_ab
    have hnot := hCrf l
    rw [Line.not_isRainbow_iff] at hnot
    obtain ⟨x₁, x₂, heq, hx⟩ := hnot
    rcases fin3_or_three hab hac hbc x₁ with h1 | h1 | h1 <;>
      rcases fin3_or_three hab hac hbc x₂ with h2 | h2 | h2
    · rw [h1, h2] at hx; exact absurd rfl hx
    · rw [h1, h2] at heq; exact absurd heq hne_ab
    · rw [h1, h2] at heq; exact Or.inl heq.symm
    · rw [h1, h2] at heq; exact absurd heq.symm hne_ab
    · rw [h1, h2] at hx; exact absurd rfl hx
    · rw [h1, h2] at heq; exact Or.inr heq.symm
    · rw [h1, h2] at heq; exact Or.inl heq
    · rw [h1, h2] at heq; exact Or.inr heq
    · rw [h1, h2] at hx; exact absurd rfl hx
  have h1ab : C (l₁ a) ≠ C (l₁ b) :=
    hdisj ⟨va₁, h1a⟩ ⟨vb₁, h1b⟩ (h1a ▸ hne1a)
  have h2ab : C (l₂ a) ≠ C (l₂ b) :=
    hdisj ⟨va₂, h2a⟩ ⟨vb₂, h2b⟩ (h2a ▸ hne2a)
  have h1c := hmem_of_not_rainbow l₁ h1ab
  have h2c := hmem_of_not_rainbow l₂ h2ab
  rw [hl1c] at h1c
  rw [hl2c] at h2c
  rcases h1c with h1c | h1c <;> rcases h2c with h2c | h2c
  · have heqa : C (Fin.insertNth 0 a va₁) = C (Fin.insertNth 0 a va₂) := by
      rw [← h1a, ← h2a, ← h1c, ← h2c]
    have hva : va₁ = va₂ := ha_uniq _ hne1a va₁ va₂ rfl heqa.symm
    exact hne_a (by rw [h1a, h2a, hva])
  · exact hdisj ⟨va₁, h1a⟩ ⟨vb₂, h2b⟩ (h1a ▸ hne1a) (h1c.symm.trans h2c)
  · exact hdisj ⟨va₂, h2a⟩ ⟨vb₁, h1b⟩ (h2a ▸ hne2a) (h2c.symm.trans h1c)
  · have heqb : C (Fin.insertNth 0 b vb₁) = C (Fin.insertNth 0 b vb₂) := by
      rw [← h1b, ← h2b, ← h1c, ← h2c]
    have hvb : vb₁ = vb₂ := hb_uniq _ hne1b vb₁ vb₂ rfl heqb.symm
    exact hne_b (by rw [h1b, h2b, hvb])

/-- Appendix A: For any two distinct layers `a ≠ b` carrying Pattern 1 (`rf10Pattern1Set`) and
Pattern 2 (`rf10Pattern2Set`) whose only shared color is the common dominant color `dom`, any
rainbow-free coloring of `[3]^4` leads to a contradiction at `(c, c, c, c)` for the third index
`c ∉ {a, b}`. -/
theorem appendix_a_no_p1_p2_dominant_shared {κ : Type*} [DecidableEq κ]
    {C : (Fin 4 → Fin 3) → κ} (hCrf : IsRainbowFree C) {a b : Fin 3} (hab : a ≠ b) {dom : κ}
    (hPa : Finset.univ.filter (fun v : Fin 3 → Fin 3 ↦ C (Fin.insertNth 0 a v) ≠ dom) =
      rf10Pattern1Set)
    (hPb : Finset.univ.filter (fun v : Fin 3 → Fin 3 ↦ C (Fin.insertNth 0 b v) ≠ dom) =
      rf10Pattern2Set)
    (ha_uniq : ∀ k ≠ dom, ∀ v₁ v₂,
      C (Fin.insertNth 0 a v₁) = k → C (Fin.insertNth 0 a v₂) = k → v₁ = v₂)
    (hb_uniq : ∀ k ≠ dom, ∀ v₁ v₂,
      C (Fin.insertNth 0 b v₁) = k → C (Fin.insertNth 0 b v₂) = k → v₁ = v₂)
    (hshare : layerColors C 0 a ∩ layerColors C 0 b ⊆ {dom}) : False := by
  let c : Fin 3 := if 0 ≠ a ∧ 0 ≠ b then 0 else if 1 ≠ a ∧ 1 ≠ b then 1 else 2
  have hac : a ≠ c := by fin_cases a <;> fin_cases b <;> simp_all [c]
  have hbc : b ≠ c := by fin_cases a <;> fin_cases b <;> simp_all [c]
  have ha_mem : ∀ v : Fin 3 → Fin 3, v ∈ rf10Pattern1Set → C (Fin.insertNth 0 a v) ≠ dom :=
    fun v hv ↦ by
      rw [← hPa, Finset.mem_filter] at hv
      exact hv.2
  have hb_mem : ∀ v : Fin 3 → Fin 3, v ∈ rf10Pattern2Set → C (Fin.insertNth 0 b v) ≠ dom :=
    fun v hv ↦ by
      rw [← hPb, Finset.mem_filter] at hv
      exact hv.2
  have hcases : (a.1 + 2 * c.1) % 3 = 2 ∧ (b.1 + 2 * c.1) % 3 = 1 ∨
      (2 * a.1 + c.1) % 3 = 2 ∧ (2 * b.1 + c.1) % 3 = 1 := by
    fin_cases a <;> fin_cases b <;> simp_all [c]
  rcases hcases with ⟨ha2, hb1⟩ | ⟨ha2, hb1⟩
  · let l₁ : Line (Fin 3) (Fin 4) :=
      ⟨fun i ↦ match i with | 0 => none | 1 => none | 2 => some c | 3 => some c, ⟨0, rfl⟩⟩
    let l₂ : Line (Fin 3) (Fin 4) :=
      ⟨fun i ↦ match i with | 0 => none | 1 => some c | 2 => none | 3 => some c, ⟨0, rfl⟩⟩
    refine appendix_a_two_line_contradiction hCrf hab hac hbc ha_uniq hb_uniq hshare l₁ l₂
      ⟨vec3 a c c, ?_, ha_mem _ (by
        rw [mem_rf10Pattern1Set]; simp only [vec3_zero, vec3_one, vec3_two]; omega)⟩
      ⟨vec3 b c c, ?_, hb_mem _ (by
        rw [mem_rf10Pattern2Set]; simp only [vec3_zero, vec3_one, vec3_two]; omega)⟩ ?_
      ⟨vec3 c a c, ?_, ha_mem _ (by
        rw [mem_rf10Pattern1Set]; simp only [vec3_zero, vec3_one, vec3_two]; omega)⟩
      ⟨vec3 c b c, ?_, hb_mem _ (by
        rw [mem_rf10Pattern2Set]; simp only [vec3_zero, vec3_one, vec3_two]; omega)⟩ ?_
      ?_ ?_
    · rw [insertNth_zero_vec3]; ext i; fin_cases i <;> rfl
    · rw [insertNth_zero_vec3]; ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
    · rw [insertNth_zero_vec3]; ext i; fin_cases i <;> rfl
    · rw [insertNth_zero_vec3]; ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
    · intro h
      have h1 := congrFun h 1
      simp only [l₁, l₂, Line.coe_apply] at h1
      exact hac h1
    · intro h
      have h1 := congrFun h 1
      simp only [l₁, l₂, Line.coe_apply] at h1
      exact hbc h1
  · let l₁ : Line (Fin 3) (Fin 4) :=
      ⟨fun i ↦ match i with | 0 => none | 1 => none | 2 => none | 3 => some c, ⟨0, rfl⟩⟩
    let l₂ : Line (Fin 3) (Fin 4) :=
      ⟨fun i ↦ match i with | 0 => none | 1 => none | 2 => some c | 3 => none, ⟨0, rfl⟩⟩
    refine appendix_a_two_line_contradiction hCrf hab hac hbc ha_uniq hb_uniq hshare l₁ l₂
      ⟨vec3 a a c, ?_, ha_mem _ (by
        rw [mem_rf10Pattern1Set]; simp only [vec3_zero, vec3_one, vec3_two]; omega)⟩
      ⟨vec3 b b c, ?_, hb_mem _ (by
        rw [mem_rf10Pattern2Set]; simp only [vec3_zero, vec3_one, vec3_two]; omega)⟩ ?_
      ⟨vec3 a c a, ?_, ha_mem _ (by
        rw [mem_rf10Pattern1Set]; simp only [vec3_zero, vec3_one, vec3_two]; omega)⟩
      ⟨vec3 b c b, ?_, hb_mem _ (by
        rw [mem_rf10Pattern2Set]; simp only [vec3_zero, vec3_one, vec3_two]; omega)⟩ ?_
      ?_ ?_
    · rw [insertNth_zero_vec3]; ext i; fin_cases i <;> rfl
    · rw [insertNth_zero_vec3]; ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
    · rw [insertNth_zero_vec3]; ext i; fin_cases i <;> rfl
    · rw [insertNth_zero_vec3]; ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
    · intro h
      have h2 := congrFun h 2
      simp only [l₁, l₂, Line.coe_apply] at h2
      exact hac h2
    · intro h
      have h2 := congrFun h 2
      simp only [l₁, l₂, Line.coe_apply] at h2
      exact hbc h2

end Papers.arxiv_2410_12192
