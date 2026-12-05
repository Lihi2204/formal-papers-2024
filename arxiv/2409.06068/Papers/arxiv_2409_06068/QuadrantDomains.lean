module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "The nerd
   snipers problem", arXiv:2409.06068, https://arxiv.org/abs/2409.06068. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06068.IntegrationBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Quadrant Domains, Non-Degeneracy, and CAD Decomposition

Explicit iterated integration domains for the twelve canonical quadrant tuples appearing in the
decomposition of `c_2, c_3, c_4, c_5`, equivalence with `XQuadDomain`, strict positive-length
non-degeneracy of every downstream integration interval, witness configurations in each domain, and
the cylindrical algebraic decomposition (CAD) split of `(I, II, I, II)`.

## Main declarations

* `Papers.«arxiv-2409.06068».quadI_IV` through `Papers.«arxiv-2409.06068».quadI_I_I_I_II`: the
  twelve canonical quadrant tuples for `n = 2, 3, 4, 5`.
* `Papers.«arxiv-2409.06068».boundsI_IV` through `Papers.«arxiv-2409.06068».boundsI_I_I_I_II`:
  the explicit iterated `(θs, ts)` integration domains.
* `Papers.«arxiv-2409.06068».XQuadDomain_I_IV_eq` through
  `Papers.«arxiv-2409.06068».XQuadDomain_I_I_I_I_II_eq`: exact domain identifications.
* `Papers.«arxiv-2409.06068».boundsI_II_I_II_part1`,
  `Papers.«arxiv-2409.06068».boundsI_II_I_II_part2`,
  `Papers.«arxiv-2409.06068».volume_CAD_hyperplane_eq_zero`: CAD split of `(I, II, I, II)`.
* `Papers.«arxiv-2409.06068».boundsI_IV_nondeg` through
  `Papers.«arxiv-2409.06068».boundsI_I_I_I_II_nondeg` and
  `Papers.«arxiv-2409.06068».witness_I_IV` through
  `Papers.«arxiv-2409.06068».witness_I_I_I_I_II`: non-degeneracy and concrete witnesses.

## Source correspondence

* `main.tex`, Section 3 (twelve explicit quadrant integrals,
  lines 410–518) and Section 4 (CAD decomposition, lines 651–666, and non-degeneracy, lines
  685–686).

-/

@[expose] public section

namespace Papers.arxiv_2409_06068

open scoped BigOperators

noncomputable section

section TwelveDomains

private lemma forall_fin1 {P : Fin 1 → Prop} : (∀ i, P i) ↔ P 0 :=
  ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

private lemma forall_fin2 {P : Fin 2 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma vec2_0 {α : Type*} (a b : α) : ![a, b] (Fin.castSucc 0) = a := rfl
private lemma vec2_1 {α : Type*} (a b : α) : ![a, b] (Fin.last 1) = b := rfl
private lemma vec3_0 {α : Type*} (a b c : α) : ![a, b, c] (Fin.castSucc 0) = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : ![a, b, c] (Fin.castSucc 1) = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : ![a, b, c] (Fin.last 2) = c := rfl
private lemma vec3_e0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_e1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_e2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private lemma vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] (Fin.castSucc 0) = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] (Fin.castSucc 1) = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] (Fin.castSucc 2) = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] (Fin.last 3) = d := rfl
private lemma vec5_0 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] (Fin.castSucc 0) = a := rfl
private lemma vec5_1 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] (Fin.castSucc 1) = b := rfl
private lemma vec5_2 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] (Fin.castSucc 2) = c := rfl
private lemma vec5_3 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] (Fin.castSucc 3) = d := rfl
private lemma vec5_4 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] (Fin.last 4) = e := rfl

private lemma cos_inv_bounds_I {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    0 < 2 * Real.cos θ ∧ 2 * Real.cos θ < 1 / (2 * Real.cos θ) :=
  two_cos_lt_inv_two_cos (two_cos_bounds_I hθ).1 (two_cos_bounds_I hθ).2

private lemma inv_mem_Ioo_inv_iff {c t : ℝ} (hc0 : 0 < c) (ht0 : 0 < t) :
    t⁻¹ ∈ Set.Ioo c (1 / c) ↔ t ∈ Set.Ioo c (1 / c) := by
  simp only [Set.mem_Ioo, one_div]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(inv_lt_inv₀ ht0 hc0).mp h2,
      (inv_lt_inv₀ (inv_pos.mpr hc0) ht0).mp (by simpa using h1)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by simpa using (inv_lt_inv₀ (inv_pos.mpr hc0) ht0).mpr h2,
      (inv_lt_inv₀ ht0 hc0).mpr h1⟩⟩

private lemma mul_mem_Ioo_inv {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Ioo a (1 / a)) (hy : y ∈ Set.Ioo b (1 / b)) :
    x * y ∈ Set.Ioo (a * b) (1 / (a * b)) := by
  refine ⟨mul_lt_mul' hx.1.le hy.1 hb.le (ha.trans hx.1), (lt_div_iff₀ (mul_pos ha hb)).mpr ?_⟩
  have h1 : x * a < 1 := (lt_div_iff₀ ha).mp hx.2
  have h2 : y * b < 1 := (lt_div_iff₀ hb).mp hy.2
  calc (x * y) * (a * b) = (x * a) * (y * b) := by ring
    _ < 1 * 1 := mul_lt_mul'' h1 h2 (mul_pos (ha.trans hx.1) ha).le
      (mul_pos (hb.trans hy.1) hb).le
    _ = 1 := one_mul 1

private lemma div_mem_Ioo_inv {P T t : ℝ} (hT : 0 < T) (hP : 0 < P) (ht : 0 < t)
    (h : (T * t)⁻¹ ∈ Set.Ioo P (1 / P)) : t ∈ Set.Ioo (P / T) (1 / (T * P)) := by
  have hm := (inv_mem_Ioo_inv_iff hP (mul_pos hT ht)).mp h
  simpa [one_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (⟨(div_lt_iff₀' hT).mpr hm.1, (lt_div_iff₀' hT).mpr hm.2⟩ : t ∈ Set.Ioo (P / T) ((1 / P) / T))

private lemma t_bounds_five_I_iff {c₁ c₂ c₃ c₄ c₅ t₁ t₂ t₃ t₄ : ℝ}
    (hc₁ : 0 < c₁ ∧ c₁ < 1) (hc₂ : 0 < c₂ ∧ c₂ < 1) (hc₃ : 0 < c₃ ∧ c₃ < 1)
    (hc₄ : 0 < c₄ ∧ c₄ < 1) (hc₅ : 0 < c₅ ∧ c₅ < 1) :
    ((0 < t₁ ∧ 0 < t₂ ∧ 0 < t₃ ∧ 0 < t₄) ∧
      t₁ ∈ Set.Ioo c₁ (1 / c₁) ∧ t₂ ∈ Set.Ioo c₂ (1 / c₂) ∧
      t₃ ∈ Set.Ioo c₃ (1 / c₃) ∧ t₄ ∈ Set.Ioo c₄ (1 / c₄) ∧
      (t₁ * t₂ * t₃ * t₄)⁻¹ ∈ Set.Ioo c₅ (1 / c₅)) ↔
    (t₁ ∈ Set.Ioo (max c₁ (c₂ * c₃ * c₄ * c₅)) (min (1 / c₁) (1 / (c₂ * c₃ * c₄ * c₅))) ∧
      t₂ ∈ Set.Ioo (max c₂ (c₃ * c₄ * c₅ / t₁)) (min (1 / c₂) (1 / (t₁ * c₃ * c₄ * c₅))) ∧
      t₃ ∈ Set.Ioo (max c₃ (c₄ * c₅ / (t₁ * t₂)))
        (min (1 / c₃) (1 / (t₁ * t₂ * c₄ * c₅))) ∧
      t₄ ∈ Set.Ioo (max c₄ (c₅ / (t₁ * t₂ * t₃)))
        (min (1 / c₄) (1 / (t₁ * t₂ * t₃ * c₅)))) := by
  constructor
  · rintro ⟨⟨ht₁, ht₂, ht₃, ht₄⟩, h1, h2, h3, h4, h5⟩
    set t₅ : ℝ := (t₁ * t₂ * t₃ * t₄)⁻¹
    have ht₅ : 0 < t₅ := by dsimp [t₅]; positivity
    have h45 := mul_mem_Ioo_inv hc₄.1 hc₅.1 h4 h5
    have h345 := mul_mem_Ioo_inv hc₃.1 (mul_pos hc₄.1 hc₅.1) h3 h45
    have h2345 := mul_mem_Ioo_inv hc₂.1 (mul_pos hc₃.1 (mul_pos hc₄.1 hc₅.1)) h2 h345
    have h1' : t₁ ∈ Set.Ioo (c₂ * c₃ * c₄ * c₅) (1 / (c₂ * c₃ * c₄ * c₅)) := by
      have heq : t₁ = (t₂ * (t₃ * (t₄ * t₅)))⁻¹ := by
        dsimp [t₅]; field_simp [ht₁.ne', ht₂.ne', ht₃.ne', ht₄.ne']
      rw [heq]; simpa [mul_assoc] using (inv_mem_Ioo_inv_iff
        (mul_pos hc₂.1 (mul_pos hc₃.1 (mul_pos hc₄.1 hc₅.1)))
        (mul_pos ht₂ (mul_pos ht₃ (mul_pos ht₄ ht₅)))).mpr h2345
    have h2' : t₂ ∈ Set.Ioo (c₃ * c₄ * c₅ / t₁) (1 / (t₁ * c₃ * c₄ * c₅)) := by
      simpa [mul_assoc] using div_mem_Ioo_inv ht₁ (mul_pos hc₃.1 (mul_pos hc₄.1 hc₅.1)) ht₂
        (by convert h345 using 2; dsimp [t₅]; field_simp [ht₁.ne', ht₂.ne', ht₃.ne', ht₄.ne'])
    have h3' : t₃ ∈ Set.Ioo (c₄ * c₅ / (t₁ * t₂)) (1 / (t₁ * t₂ * c₄ * c₅)) := by
      simpa [mul_assoc] using div_mem_Ioo_inv (mul_pos ht₁ ht₂) (mul_pos hc₄.1 hc₅.1) ht₃
        (by convert h45 using 2; dsimp [t₅]; field_simp [ht₁.ne', ht₂.ne', ht₃.ne', ht₄.ne'])
    have h4' : t₄ ∈ Set.Ioo (c₅ / (t₁ * t₂ * t₃)) (1 / (t₁ * t₂ * t₃ * c₅)) := by
      simpa [mul_assoc] using div_mem_Ioo_inv (mul_pos (mul_pos ht₁ ht₂) ht₃) hc₅.1 ht₄
        (by convert h5 using 2)
    exact ⟨⟨max_lt h1.1 h1'.1, lt_min h1.2 h1'.2⟩, ⟨max_lt h2.1 h2'.1, lt_min h2.2 h2'.2⟩,
      ⟨max_lt h3.1 h3'.1, lt_min h3.2 h3'.2⟩, ⟨max_lt h4.1 h4'.1, lt_min h4.2 h4'.2⟩⟩
  · rintro ⟨hb1, hb2, hb3, hb4⟩
    have h1 : t₁ ∈ Set.Ioo c₁ (1 / c₁) :=
      ⟨(le_max_left _ _).trans_lt hb1.1, hb1.2.trans_le (min_le_left _ _)⟩
    have h2 : t₂ ∈ Set.Ioo c₂ (1 / c₂) :=
      ⟨(le_max_left _ _).trans_lt hb2.1, hb2.2.trans_le (min_le_left _ _)⟩
    have h3 : t₃ ∈ Set.Ioo c₃ (1 / c₃) :=
      ⟨(le_max_left _ _).trans_lt hb3.1, hb3.2.trans_le (min_le_left _ _)⟩
    have h4 : t₄ ∈ Set.Ioo c₄ (1 / c₄) :=
      ⟨(le_max_left _ _).trans_lt hb4.1, hb4.2.trans_le (min_le_left _ _)⟩
    have ht₁ := hc₁.1.trans h1.1; have ht₂ := hc₂.1.trans h2.1
    have ht₃ := hc₃.1.trans h3.1; have ht₄ := hc₄.1.trans h4.1
    have hp3 : 0 < t₁ * t₂ * t₃ := mul_pos (mul_pos ht₁ ht₂) ht₃
    have h5' : (t₁ * t₂ * t₃) * t₄ ∈ Set.Ioo c₅ (1 / c₅) :=
      ⟨(div_lt_iff₀' hp3).mp ((le_max_right _ _).trans_lt hb4.1),
        (lt_div_iff₀ hc₅.1).mpr <| by
          have := (lt_div_iff₀ (mul_pos hp3 hc₅.1)).mp (hb4.2.trans_le (min_le_right _ _))
          linarith⟩
    have h5 : (t₁ * t₂ * t₃ * t₄)⁻¹ ∈ Set.Ioo c₅ (1 / c₅) :=
      (inv_mem_Ioo_inv_iff hc₅.1 (mul_pos hp3 ht₄)).mpr (by simpa [mul_assoc] using h5')
    exact ⟨⟨ht₁, ht₂, ht₃, ht₄⟩, h1, h2, h3, h4, h5⟩

/-- Canonical quadrant tuple `(I, IV)` for `n = 2`. -/
def quadI_IV : Fin 2 → Quadrant := ![.I, .IV]

/-- Canonical quadrant tuple `(II, III)` for `n = 2`. -/
def quadII_III : Fin 2 → Quadrant := ![.II, .III]

/-- Canonical quadrant tuple `(I, I, III)` for `n = 3`. -/
def quadI_I_III : Fin 3 → Quadrant := ![.I, .I, .III]

/-- Canonical quadrant tuple `(I, II, II)` for `n = 3`. -/
def quadI_II_II : Fin 3 → Quadrant := ![.I, .II, .II]

/-- Canonical quadrant tuple `(I, II, III)` for `n = 3`. -/
def quadI_II_III : Fin 3 → Quadrant := ![.I, .II, .III]

/-- Canonical quadrant tuple `(II, II, II)` for `n = 3`. -/
def quadII_II_II : Fin 3 → Quadrant := ![.II, .II, .II]

/-- Canonical quadrant tuple `(I, I, I, II)` for `n = 4`. -/
def quadI_I_I_II : Fin 4 → Quadrant := ![.I, .I, .I, .II]

/-- Canonical quadrant tuple `(I, I, II, II)` for `n = 4`. -/
def quadI_I_II_II : Fin 4 → Quadrant := ![.I, .I, .II, .II]

/-- Canonical quadrant tuple `(I, II, I, II)` for `n = 4`. -/
def quadI_II_I_II : Fin 4 → Quadrant := ![.I, .II, .I, .II]

/-- Canonical quadrant tuple `(I, II, II, II)` for `n = 4`. -/
def quadI_II_II_II : Fin 4 → Quadrant := ![.I, .II, .II, .II]

/-- Canonical quadrant tuple `(I, I, I, I, I)` for `n = 5`. -/
def quadI_I_I_I_I : Fin 5 → Quadrant := ![.I, .I, .I, .I, .I]

/-- Canonical quadrant tuple `(I, I, I, I, II)` for `n = 5`. -/
def quadI_I_I_I_II : Fin 5 → Quadrant := ![.I, .I, .I, .I, .II]

/-- Explicit iterated parameter domain for `quadI_IV`. -/
def boundsI_IV : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.2 0 ∈ Set.Ioo (2 * Real.cos (p.1 0)) (1 / (2 * Real.cos (p.1 0)))}

/-- Explicit iterated parameter domain for `quadII_III`. -/
def boundsII_III : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ p.2 0 ∈ Set.Ioi 0}

/-- Explicit iterated parameter domain for `quadI_I_III`. -/
def boundsI_I_III : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧ p.1 1 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.2 0 ∈ Set.Ioo (2 * Real.cos (p.1 0)) (1 / (2 * Real.cos (p.1 0))) ∧
    p.2 1 ∈ Set.Ioo (2 * Real.cos (p.1 1)) (1 / (2 * Real.cos (p.1 1)))}

/-- Explicit iterated parameter domain for `quadI_II_II`. -/
def boundsI_II_II : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧ p.1 1 ∈ Set.Ioo (Real.pi - p.1 0) Real.pi ∧
    p.2 0 ∈ Set.Ioo (2 * Real.cos (p.1 0)) (1 / (2 * Real.cos (p.1 0))) ∧ p.2 1 ∈ Set.Ioi 0}

/-- Explicit iterated parameter domain for `quadI_II_III`. -/
def boundsI_II_III : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.1 1 ∈ Set.Ioo (Real.pi / 2) (Real.pi - p.1 0) ∧
    p.2 0 ∈ Set.Ioo (2 * Real.cos (p.1 0)) (1 / (2 * Real.cos (p.1 0))) ∧ p.2 1 ∈ Set.Ioi 0}

/-- Explicit iterated parameter domain for `quadII_II_II`. -/
def boundsII_II_II : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 2) Real.pi ∧
    p.1 1 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2 - p.1 0) ∧ p.2 0 ∈ Set.Ioi 0 ∧ p.2 1 ∈ Set.Ioi 0}

/-- Explicit iterated parameter domain for `quadI_I_I_II`. -/
def boundsI_I_I_II : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.1 1 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧ p.1 2 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.2 0 ∈ Set.Ioo (2 * Real.cos (p.1 0)) (1 / (2 * Real.cos (p.1 0))) ∧
    p.2 1 ∈ Set.Ioo (2 * Real.cos (p.1 1)) (1 / (2 * Real.cos (p.1 1))) ∧
    p.2 2 ∈ Set.Ioo (2 * Real.cos (p.1 2)) (1 / (2 * Real.cos (p.1 2)))}

/-- Explicit iterated parameter domain for `quadI_I_II_II`. -/
def boundsI_I_II_II : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧ p.1 1 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.1 2 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2 - p.1 0 - p.1 1) ∧
    p.2 0 ∈ Set.Ioo (2 * Real.cos (p.1 0)) (1 / (2 * Real.cos (p.1 0))) ∧
    p.2 1 ∈ Set.Ioo (2 * Real.cos (p.1 1)) (1 / (2 * Real.cos (p.1 1))) ∧ p.2 2 ∈ Set.Ioi 0}

/-- Explicit iterated parameter domain for `quadI_II_I_II`. -/
def boundsI_II_I_II : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.1 1 ∈ Set.Ioo (Real.pi / 2) (7 * Real.pi / 6 - p.1 0) ∧
    p.1 2 ∈ Set.Ioo (Real.pi / 3) (min (Real.pi / 2) (3 * Real.pi / 2 - p.1 0 - p.1 1)) ∧
    p.2 0 ∈ Set.Ioo (2 * Real.cos (p.1 0)) (1 / (2 * Real.cos (p.1 0))) ∧ p.2 1 ∈ Set.Ioi 0 ∧
    p.2 2 ∈ Set.Ioo (2 * Real.cos (p.1 2)) (1 / (2 * Real.cos (p.1 2)))}

/-- First CAD sub-domain (`θ₂ < π - θ₁`) of `boundsI_II_I_II`. -/
def boundsI_II_I_II_part1 : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.1 1 ∈ Set.Ioo (Real.pi / 2) (Real.pi - p.1 0) ∧
    p.1 2 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.2 0 ∈ Set.Ioo (2 * Real.cos (p.1 0)) (1 / (2 * Real.cos (p.1 0))) ∧ p.2 1 ∈ Set.Ioi 0 ∧
    p.2 2 ∈ Set.Ioo (2 * Real.cos (p.1 2)) (1 / (2 * Real.cos (p.1 2)))}

/-- Second CAD sub-domain (`π - θ₁ < θ₂`) of `boundsI_II_I_II`. -/
def boundsI_II_I_II_part2 : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.1 1 ∈ Set.Ioo (Real.pi - p.1 0) (7 * Real.pi / 6 - p.1 0) ∧
    p.1 2 ∈ Set.Ioo (Real.pi / 3) (3 * Real.pi / 2 - p.1 0 - p.1 1) ∧
    p.2 0 ∈ Set.Ioo (2 * Real.cos (p.1 0)) (1 / (2 * Real.cos (p.1 0))) ∧ p.2 1 ∈ Set.Ioi 0 ∧
    p.2 2 ∈ Set.Ioo (2 * Real.cos (p.1 2)) (1 / (2 * Real.cos (p.1 2)))}

/-- Explicit iterated parameter domain for `quadI_II_II_II`. -/
def boundsI_II_II_II : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.1 1 ∈ Set.Ioo (Real.pi / 2) (Real.pi - p.1 0) ∧
    p.1 2 ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2 - p.1 0 - p.1 1) ∧
    p.2 0 ∈ Set.Ioo (2 * Real.cos (p.1 0)) (1 / (2 * Real.cos (p.1 0))) ∧
    p.2 1 ∈ Set.Ioi 0 ∧ p.2 2 ∈ Set.Ioi 0}

/-- Explicit iterated parameter domain for `quadI_I_I_I_I`. -/
def boundsI_I_I_I_I : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  {p |
    let c₁ := 2 * Real.cos (p.1 0); let c₂ := 2 * Real.cos (p.1 1)
    let c₃ := 2 * Real.cos (p.1 2); let c₄ := 2 * Real.cos (p.1 3)
    let c₅ := 2 * Real.cos (2 * Real.pi - p.1 0 - p.1 1 - p.1 2 - p.1 3)
    p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧ p.1 1 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.1 2 ∈ Set.Ioo (Real.pi / 3) (min (Real.pi / 2) (4 * Real.pi / 3 - p.1 0 - p.1 1)) ∧
    p.1 3 ∈ Set.Ioo (max (Real.pi / 3) (3 * Real.pi / 2 - p.1 0 - p.1 1 - p.1 2))
      (min (Real.pi / 2) (5 * Real.pi / 3 - p.1 0 - p.1 1 - p.1 2)) ∧
    p.2 0 ∈ Set.Ioo (max c₁ (c₂ * c₃ * c₄ * c₅)) (min (1 / c₁) (1 / (c₂ * c₃ * c₄ * c₅))) ∧
    p.2 1 ∈ Set.Ioo (max c₂ (c₃ * c₄ * c₅ / p.2 0)) (min (1 / c₂) (1 / (p.2 0 * c₃ * c₄ * c₅))) ∧
    p.2 2 ∈ Set.Ioo (max c₃ (c₄ * c₅ / (p.2 0 * p.2 1)))
      (min (1 / c₃) (1 / (p.2 0 * p.2 1 * c₄ * c₅))) ∧
    p.2 3 ∈ Set.Ioo (max c₄ (c₅ / (p.2 0 * p.2 1 * p.2 2)))
      (min (1 / c₄) (1 / (p.2 0 * p.2 1 * p.2 2 * c₅)))}

/-- Explicit iterated parameter domain for `quadI_I_I_I_II`. -/
def boundsI_I_I_I_II : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  {p | p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.1 1 ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 6 - p.1 0) ∧
    p.1 2 ∈ Set.Ioo (Real.pi / 3) (7 * Real.pi / 6 - p.1 0 - p.1 1) ∧
    p.1 3 ∈ Set.Ioo (Real.pi / 3) (3 * Real.pi / 2 - p.1 0 - p.1 1 - p.1 2) ∧
    p.2 0 ∈ Set.Ioo (2 * Real.cos (p.1 0)) (1 / (2 * Real.cos (p.1 0))) ∧
    p.2 1 ∈ Set.Ioo (2 * Real.cos (p.1 1)) (1 / (2 * Real.cos (p.1 1))) ∧
    p.2 2 ∈ Set.Ioo (2 * Real.cos (p.1 2)) (1 / (2 * Real.cos (p.1 2))) ∧
    p.2 3 ∈ Set.Ioo (2 * Real.cos (p.1 3)) (1 / (2 * Real.cos (p.1 3)))}

/-- Characterization of `XQuadDomain 2 quadI_IV` as `boundsI_IV`. -/
theorem XQuadDomain_I_IV_eq : XQuadDomain 2 quadI_IV = boundsI_IV := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadI_IV, forall_fin1, Fin.sum_univ_one, Fin.prod_univ_one, vec2_0, vec2_1,
    Quadrant.validLower_I, Quadrant.validUpper_I, Quadrant.validLower_IV, Quadrant.validUpper_IV,
    boundsI_IV, Set.mem_ofPred_eq, Set.mem_Ioo]
  refine ⟨fun ⟨hθ, _, _, ht, _⟩ ↦ ⟨hθ, ht (Or.inl trivial)⟩, fun ⟨hθ, ht⟩ ↦ ?_⟩
  have hc := two_cos_bounds_I hθ
  exact ⟨hθ, ⟨by linarith, by linarith⟩, hc.1.trans ht.1, fun _ ↦ ht, fun _ ↦ by
    simpa [Real.cos_two_pi_sub] using (inv_mem_Ioo_inv_iff hc.1 (hc.1.trans ht.1)).mpr ht⟩

/-- Characterization of `XQuadDomain 2 quadII_III` as `boundsII_III`. -/
theorem XQuadDomain_II_III_eq : XQuadDomain 2 quadII_III = boundsII_III := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadII_III, forall_fin1, Fin.sum_univ_one, vec2_0, vec2_1, Quadrant.validLower_II,
    Quadrant.validUpper_II, Quadrant.validLower_III, Quadrant.validUpper_III, boundsII_III,
    Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi]
  exact ⟨fun ⟨hθ, _, ht, _, _⟩ ↦ ⟨hθ, ht⟩, fun ⟨hθ, ht⟩ ↦
    ⟨hθ, ⟨by linarith, by linarith⟩, ht, (by rintro (h | h) <;> cases h),
      (by rintro (h | h) <;> cases h)⟩⟩

/-- Characterization of `XQuadDomain 3 quadI_I_III` as `boundsI_I_III`. -/
theorem XQuadDomain_I_I_III_eq : XQuadDomain 3 quadI_I_III = boundsI_I_III := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadI_I_III, forall_fin2, Fin.sum_univ_two, vec3_0, vec3_1, vec3_2,
    Quadrant.validLower_I, Quadrant.validUpper_I, Quadrant.validLower_III, Quadrant.validUpper_III,
    boundsI_I_III, Set.mem_ofPred_eq, Set.mem_Ioo]
  exact ⟨fun ⟨⟨h0, h1⟩, _, _, ⟨t0, t1⟩, _⟩ ↦ ⟨h0, h1, t0 (Or.inl trivial), t1 (Or.inl trivial)⟩,
    fun ⟨h0, h1, t0, t1⟩ ↦ ⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩,
      ⟨(two_cos_bounds_I h0).1.trans t0.1, (two_cos_bounds_I h1).1.trans t1.1⟩,
      ⟨fun _ ↦ t0, fun _ ↦ t1⟩, (by rintro (h | h) <;> cases h)⟩⟩

/-- Characterization of `XQuadDomain 3 quadI_II_II` as `boundsI_II_II`. -/
theorem XQuadDomain_I_II_II_eq : XQuadDomain 3 quadI_II_II = boundsI_II_II := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadI_II_II, forall_fin2, Fin.sum_univ_two, vec3_0, vec3_1, vec3_2,
    Quadrant.validLower_I, Quadrant.validUpper_I, Quadrant.validLower_II, Quadrant.validUpper_II,
    boundsI_II_II, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi]
  exact ⟨fun ⟨⟨h0, h1⟩, h2, ⟨_, t1⟩, ⟨tc0, _⟩, _⟩ ↦
      ⟨h0, ⟨by linarith, h1.2⟩, tc0 (Or.inl trivial), t1⟩,
    fun ⟨h0, h1, t0, t1⟩ ↦ ⟨⟨h0, ⟨by linarith, h1.2⟩⟩, ⟨by linarith, by linarith⟩,
      ⟨(two_cos_bounds_I h0).1.trans t0.1, t1⟩, ⟨fun _ ↦ t0, (by rintro (h | h) <;> cases h)⟩,
      (by rintro (h | h) <;> cases h)⟩⟩

/-- Characterization of `XQuadDomain 3 quadI_II_III` as `boundsI_II_III`. -/
theorem XQuadDomain_I_II_III_eq : XQuadDomain 3 quadI_II_III = boundsI_II_III := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadI_II_III, forall_fin2, Fin.sum_univ_two, vec3_0, vec3_1, vec3_2,
    Quadrant.validLower_I, Quadrant.validUpper_I, Quadrant.validLower_II, Quadrant.validUpper_II,
    Quadrant.validLower_III, Quadrant.validUpper_III, boundsI_II_III, Set.mem_ofPred_eq,
    Set.mem_Ioo, Set.mem_Ioi]
  exact ⟨fun ⟨⟨h0, h1⟩, h2, ⟨_, t1⟩, ⟨tc0, _⟩, _⟩ ↦
      ⟨h0, ⟨h1.1, by linarith⟩, tc0 (Or.inl trivial), t1⟩,
    fun ⟨h0, h1, t0, t1⟩ ↦ ⟨⟨h0, ⟨h1.1, by linarith⟩⟩, ⟨by linarith, by linarith⟩,
      ⟨(two_cos_bounds_I h0).1.trans t0.1, t1⟩, ⟨fun _ ↦ t0, (by rintro (h | h) <;> cases h)⟩,
      (by rintro (h | h) <;> cases h)⟩⟩

/-- Characterization of `XQuadDomain 3 quadII_II_II` as `boundsII_II_II`. -/
theorem XQuadDomain_II_II_II_eq : XQuadDomain 3 quadII_II_II = boundsII_II_II := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadII_II_II, forall_fin2, Fin.sum_univ_two, vec3_0, vec3_1, vec3_2,
    Quadrant.validLower_II, Quadrant.validUpper_II, boundsII_II_II, Set.mem_ofPred_eq,
    Set.mem_Ioo, Set.mem_Ioi]
  exact ⟨fun ⟨⟨h0, h1⟩, h2, ⟨t0, t1⟩, _, _⟩ ↦ ⟨h0, ⟨h1.1, by linarith⟩, t0, t1⟩,
    fun ⟨h0, h1, t0, t1⟩ ↦ ⟨⟨h0, ⟨h1.1, by linarith⟩⟩, ⟨by linarith, by linarith⟩, ⟨t0, t1⟩,
      ⟨(by rintro (h | h) <;> cases h), (by rintro (h | h) <;> cases h)⟩,
      (by rintro (h | h) <;> cases h)⟩⟩

/-- Characterization of `XQuadDomain 4 quadI_I_I_II` as `boundsI_I_I_II`. -/
theorem XQuadDomain_I_I_I_II_eq : XQuadDomain 4 quadI_I_I_II = boundsI_I_I_II := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadI_I_I_II, forall_fin3, Fin.sum_univ_three, vec4_0, vec4_1, vec4_2, vec4_3,
    Quadrant.validLower_I, Quadrant.validUpper_I, Quadrant.validLower_II, Quadrant.validUpper_II,
    boundsI_I_I_II, Set.mem_ofPred_eq, Set.mem_Ioo]
  exact ⟨fun ⟨⟨h0, h1, h2⟩, _, _, ⟨tc0, tc1, tc2⟩, _⟩ ↦
      ⟨h0, h1, h2, tc0 (Or.inl trivial), tc1 (Or.inl trivial), tc2 (Or.inl trivial)⟩,
    fun ⟨h0, h1, h2, t0, t1, t2⟩ ↦ ⟨⟨h0, h1, h2⟩, ⟨by linarith, by linarith⟩,
      ⟨(two_cos_bounds_I h0).1.trans t0.1, (two_cos_bounds_I h1).1.trans t1.1,
        (two_cos_bounds_I h2).1.trans t2.1⟩,
      ⟨fun _ ↦ t0, fun _ ↦ t1, fun _ ↦ t2⟩, (by rintro (h | h) <;> cases h)⟩⟩

/-- Characterization of `XQuadDomain 4 quadI_I_II_II` as `boundsI_I_II_II`. -/
theorem XQuadDomain_I_I_II_II_eq : XQuadDomain 4 quadI_I_II_II = boundsI_I_II_II := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadI_I_II_II, forall_fin3, Fin.sum_univ_three, vec4_0, vec4_1, vec4_2, vec4_3,
    Quadrant.validLower_I, Quadrant.validUpper_I, Quadrant.validLower_II, Quadrant.validUpper_II,
    boundsI_I_II_II, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi]
  exact ⟨fun ⟨⟨h0, h1, h2⟩, h3, ⟨_, _, t2⟩, ⟨tc0, tc1, _⟩, _⟩ ↦
      ⟨h0, h1, ⟨h2.1, by linarith⟩, tc0 (Or.inl trivial), tc1 (Or.inl trivial), t2⟩,
    fun ⟨h0, h1, h2, t0, t1, t2⟩ ↦ ⟨⟨h0, h1, ⟨h2.1, by linarith⟩⟩, ⟨by linarith, by linarith⟩,
      ⟨(two_cos_bounds_I h0).1.trans t0.1, (two_cos_bounds_I h1).1.trans t1.1, t2⟩,
      ⟨fun _ ↦ t0, fun _ ↦ t1, (by rintro (h | h) <;> cases h)⟩,
      (by rintro (h | h) <;> cases h)⟩⟩

/-- Characterization of `XQuadDomain 4 quadI_II_I_II` as `boundsI_II_I_II`. -/
theorem XQuadDomain_I_II_I_II_eq : XQuadDomain 4 quadI_II_I_II = boundsI_II_I_II := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadI_II_I_II, forall_fin3, Fin.sum_univ_three, vec4_0, vec4_1, vec4_2, vec4_3,
    Quadrant.validLower_I, Quadrant.validUpper_I, Quadrant.validLower_II, Quadrant.validUpper_II,
    boundsI_II_I_II, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi]
  refine ⟨fun ⟨⟨h0, h1, h2⟩, h3, ⟨_, t1, _⟩, ⟨tc0, _, tc2⟩, _⟩ ↦
      ⟨h0, ⟨h1.1, by linarith⟩, ⟨h2.1, lt_min h2.2 (by linarith)⟩,
        tc0 (Or.inl trivial), t1, tc2 (Or.inl trivial)⟩,
    fun ⟨h0, h1, h2, t0, t1, t2⟩ ↦ ?_⟩
  have h2_le : p.1 2 < Real.pi / 2 := h2.2.trans_le (min_le_left _ _)
  have h2_sum : p.1 2 < 3 * Real.pi / 2 - p.1 0 - p.1 1 := h2.2.trans_le (min_le_right _ _)
  exact ⟨⟨h0, ⟨h1.1, by linarith⟩, ⟨h2.1, h2_le⟩⟩, ⟨by linarith, by linarith⟩,
    ⟨(two_cos_bounds_I h0).1.trans t0.1, t1, (two_cos_bounds_I ⟨h2.1, h2_le⟩).1.trans t2.1⟩,
    ⟨fun _ ↦ t0, (by rintro (h | h) <;> cases h), fun _ ↦ t2⟩,
    (by rintro (h | h) <;> cases h)⟩

/-- Characterization of `XQuadDomain 4 quadI_II_II_II` as `boundsI_II_II_II`. -/
theorem XQuadDomain_I_II_II_II_eq : XQuadDomain 4 quadI_II_II_II = boundsI_II_II_II := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadI_II_II_II, forall_fin3, Fin.sum_univ_three, vec4_0, vec4_1, vec4_2, vec4_3,
    Quadrant.validLower_I, Quadrant.validUpper_I, Quadrant.validLower_II, Quadrant.validUpper_II,
    boundsI_II_II_II, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi]
  exact ⟨fun ⟨⟨h0, h1, h2⟩, h3, ⟨_, t1, t2⟩, ⟨tc0, _, _⟩, _⟩ ↦
      ⟨h0, ⟨h1.1, by linarith⟩, ⟨h2.1, by linarith⟩, tc0 (Or.inl trivial), t1, t2⟩,
    fun ⟨h0, h1, h2, t0, t1, t2⟩ ↦ ⟨⟨h0, ⟨h1.1, by linarith⟩, ⟨h2.1, by linarith⟩⟩,
      ⟨by linarith, by linarith⟩, ⟨(two_cos_bounds_I h0).1.trans t0.1, t1, t2⟩,
      ⟨fun _ ↦ t0, (by rintro (h | h) <;> cases h), (by rintro (h | h) <;> cases h)⟩,
      (by rintro (h | h) <;> cases h)⟩⟩

/-- Characterization of `XQuadDomain 5 quadI_I_I_I_I` as `boundsI_I_I_I_I`. -/
theorem XQuadDomain_I_I_I_I_I_eq : XQuadDomain 5 quadI_I_I_I_I = boundsI_I_I_I_I := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadI_I_I_I_I, forall_fin4, Fin.sum_univ_four, Fin.prod_univ_four,
    vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, Quadrant.validLower_I, Quadrant.validUpper_I,
    boundsI_I_I_I_I, Set.mem_ofPred_eq, Set.mem_Ioo]
  have hsum : 2 * Real.pi - (p.1 0 + p.1 1 + p.1 2 + p.1 3) =
      2 * Real.pi - p.1 0 - p.1 1 - p.1 2 - p.1 3 := by ring
  have hθ_iff : ((p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
        p.1 1 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧ p.1 2 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
        p.1 3 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) ∧
       2 * Real.pi - (p.1 0 + p.1 1 + p.1 2 + p.1 3) ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) ↔
      (p.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧ p.1 1 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) ∧
       p.1 2 ∈ Set.Ioo (Real.pi / 3) (min (Real.pi / 2) (4 * Real.pi / 3 - p.1 0 - p.1 1)) ∧
       p.1 3 ∈ Set.Ioo (max (Real.pi / 3) (3 * Real.pi / 2 - p.1 0 - p.1 1 - p.1 2))
         (min (Real.pi / 2) (5 * Real.pi / 3 - p.1 0 - p.1 1 - p.1 2))) := by
    simp only [Set.mem_Ioo, lt_min_iff, max_lt_iff]
    exact ⟨fun ⟨⟨h0, h1, h2, h3⟩, h4⟩ ↦
        ⟨h0, h1, ⟨h2.1, h2.2, by linarith⟩, ⟨⟨h3.1, by linarith⟩, h3.2, by linarith⟩⟩,
      fun ⟨h0, h1, ⟨h2l, h2r, _⟩, ⟨⟨h3l, h3l2⟩, h3r, h3r2⟩⟩ ↦
        ⟨⟨h0, h1, ⟨h2l, h2r⟩, ⟨h3l, h3r⟩⟩, ⟨by linarith, by linarith⟩⟩⟩
  constructor
  · rintro ⟨hθj, hθ4, htj, htcj, htc4⟩
    have ho := hθ_iff.mp ⟨hθj, hθ4⟩
    exact ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, (t_bounds_five_I_iff (two_cos_bounds_I hθj.1)
      (two_cos_bounds_I hθj.2.1) (two_cos_bounds_I hθj.2.2.1) (two_cos_bounds_I hθj.2.2.2)
      (two_cos_bounds_I (hsum ▸ hθ4))).mp ⟨htj, htcj.1 (Or.inl trivial), htcj.2.1 (Or.inl trivial),
        htcj.2.2.1 (Or.inl trivial), htcj.2.2.2 (Or.inl trivial),
        by simpa [hsum, mul_assoc] using htc4 (Or.inl trivial)⟩⟩
  · rintro ⟨h0, h1, h2, h3, ht_in⟩
    obtain ⟨hθj, hθ4⟩ := hθ_iff.mpr ⟨h0, h1, h2, h3⟩
    obtain ⟨htj, ht0, ht1, ht2, ht3, ht4⟩ := (t_bounds_five_I_iff (two_cos_bounds_I hθj.1)
      (two_cos_bounds_I hθj.2.1) (two_cos_bounds_I hθj.2.2.1) (two_cos_bounds_I hθj.2.2.2)
      (two_cos_bounds_I (hsum ▸ hθ4))).mpr ht_in
    exact ⟨hθj, hθ4, htj, ⟨fun _ ↦ ht0, fun _ ↦ ht1, fun _ ↦ ht2, fun _ ↦ ht3⟩,
      fun _ ↦ by simpa [hsum, mul_assoc] using ht4⟩

/-- Characterization of `XQuadDomain 5 quadI_I_I_I_II` as `boundsI_I_I_I_II`. -/
theorem XQuadDomain_I_I_I_I_II_eq : XQuadDomain 5 quadI_I_I_I_II = boundsI_I_I_I_II := by
  ext p; rw [mem_XQuadDomain_succ_iff]
  simp only [quadI_I_I_I_II, forall_fin4, Fin.sum_univ_four, vec5_0, vec5_1, vec5_2, vec5_3,
    vec5_4, Quadrant.validLower_I, Quadrant.validUpper_I, Quadrant.validLower_II,
    Quadrant.validUpper_II, boundsI_I_I_I_II, Set.mem_ofPred_eq, Set.mem_Ioo]
  refine ⟨fun ⟨⟨h0, h1, h2, h3⟩, h4, _, ⟨tc0, tc1, tc2, tc3⟩, _⟩ ↦
      ⟨h0, ⟨h1.1, by linarith⟩, ⟨h2.1, by linarith⟩, ⟨h3.1, by linarith⟩,
        tc0 (Or.inl trivial), tc1 (Or.inl trivial), tc2 (Or.inl trivial), tc3 (Or.inl trivial)⟩,
    fun ⟨h0, h1, h2, h3, t0, t1, t2, t3⟩ ↦ ?_⟩
  have h1' : p.1 1 < Real.pi / 2 := by linarith [h0.1, h1.2]
  have h2' : p.1 2 < Real.pi / 2 := by linarith [h0.1, h1.1, h2.2]
  have h3' : p.1 3 < Real.pi / 2 := by linarith [h0.1, h1.1, h2.1, h3.2]
  exact ⟨⟨h0, ⟨h1.1, h1'⟩, ⟨h2.1, h2'⟩, ⟨h3.1, h3'⟩⟩, ⟨by linarith, by linarith⟩,
    ⟨(two_cos_bounds_I h0).1.trans t0.1, (two_cos_bounds_I ⟨h1.1, h1'⟩).1.trans t1.1,
      (two_cos_bounds_I ⟨h2.1, h2'⟩).1.trans t2.1, (two_cos_bounds_I ⟨h3.1, h3'⟩).1.trans t3.1⟩,
    ⟨fun _ ↦ t0, fun _ ↦ t1, fun _ ↦ t2, fun _ ↦ t3⟩, (by rintro (h | h) <;> cases h)⟩

/-- Disjointness of the two CAD pieces of `boundsI_II_I_II`. -/
theorem boundsI_II_I_II_part1_disjoint_part2 :
    Disjoint boundsI_II_I_II_part1 boundsI_II_I_II_part2 := by
  rw [Set.disjoint_left]; intro p hp1 hp2
  dsimp only [boundsI_II_I_II_part1, boundsI_II_I_II_part2, Set.mem_ofPred_eq,
    Set.mem_Ioo] at hp1 hp2
  linarith [hp1.2.1.2, hp2.2.1.1]

/-- Both CAD pieces lie inside `boundsI_II_I_II`. -/
theorem boundsI_II_I_II_parts_subset :
    boundsI_II_I_II_part1 ∪ boundsI_II_I_II_part2 ⊆ boundsI_II_I_II := by
  rintro p (hp1 | hp2)
  · dsimp only [boundsI_II_I_II_part1, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi] at hp1
    exact ⟨hp1.1, ⟨hp1.2.1.1, by linarith [hp1.1.1, hp1.2.1.2, Real.pi_pos]⟩,
      ⟨hp1.2.2.1.1, lt_min hp1.2.2.1.2 (by linarith [hp1.2.1.2, hp1.2.2.1.2])⟩, hp1.2.2.2⟩
  · dsimp only [boundsI_II_I_II_part2, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi] at hp2
    exact ⟨hp2.1, ⟨by linarith [hp2.1.2, hp2.2.1.1], hp2.2.1.2⟩,
      ⟨hp2.2.2.1.1, lt_min (by linarith [hp2.2.1.1, hp2.2.2.1.2]) hp2.2.2.1.2⟩, hp2.2.2.2⟩

/-- Complement of the CAD union in `boundsI_II_I_II` lies on the hyperplane `θ₁ + θ₂ = π`. -/
theorem boundsI_II_I_II_diff_parts_subset :
    boundsI_II_I_II \ (boundsI_II_I_II_part1 ∪ boundsI_II_I_II_part2) ⊆
      {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | p.1 1 = Real.pi - p.1 0} := by
  intro p ⟨hp, hnot⟩; simp only [Set.mem_union, not_or] at hnot
  rcases lt_trichotomy (p.1 1) (Real.pi - p.1 0) with hlt | heq | hgt
  · exact absurd ⟨hp.1, ⟨hp.2.1.1, hlt⟩,
      ⟨hp.2.2.1.1, hp.2.2.1.2.trans_le (min_le_left _ _)⟩, hp.2.2.2⟩ hnot.1
  · exact heq
  · exact absurd ⟨hp.1, ⟨hgt, hp.2.1.2⟩,
      ⟨hp.2.2.1.1, hp.2.2.1.2.trans_le (min_le_right _ _)⟩, hp.2.2.2⟩ hnot.2

/-- The CAD splitting hyperplane `θ₁ + θ₂ = π` has zero Lebesgue measure. -/
theorem volume_CAD_hyperplane_eq_zero :
    MeasureTheory.volume {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | p.1 1 = Real.pi - p.1 0} = 0 := by
  let p0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let p1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := p0 + p1
  have hf : f ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun g ↦ g (Pi.single 0 1)) h0; simp [f, p0, p1] at hev
  have heq : {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | p.1 1 = Real.pi - p.1 0} =
      {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | f p.1 = Real.pi} := by
    ext p; simp only [Set.mem_ofPred_eq, f, p0, p1, LinearMap.add_apply, LinearMap.proj_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq]; exact volume_linear_eq_const_prod_zero f hf Real.pi

end TwelveDomains

section NonDegeneracyAndWitnesses

/-- Positive-length non-degeneracy of every integration interval in `boundsI_IV`. -/
theorem boundsI_IV_nondeg {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    Real.pi / 3 < Real.pi / 2 ∧
      0 < 2 * Real.cos θ₁ ∧ 2 * Real.cos θ₁ < 1 / (2 * Real.cos θ₁) :=
  ⟨by linarith [Real.pi_pos], cos_inv_bounds_I hθ₁⟩

/-- Positive-length non-degeneracy of the integration intervals in `boundsII_III`. -/
theorem boundsII_III_nondeg : Real.pi / 2 < Real.pi ∧ (0 : ℝ) < 1 :=
  ⟨by linarith [Real.pi_pos], zero_lt_one⟩

/-- Positive-length non-degeneracy of every integration interval in `boundsI_I_III`. -/
theorem boundsI_I_III_nondeg {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    Real.pi / 3 < Real.pi / 2 ∧ 0 < 2 * Real.cos θ₁ ∧ 2 * Real.cos θ₁ < 1 / (2 * Real.cos θ₁) ∧
      0 < 2 * Real.cos θ₂ ∧ 2 * Real.cos θ₂ < 1 / (2 * Real.cos θ₂) :=
  ⟨by linarith [Real.pi_pos], (cos_inv_bounds_I hθ₁).1,
    (cos_inv_bounds_I hθ₁).2, cos_inv_bounds_I hθ₂⟩

/-- Positive-length non-degeneracy of every integration interval in `boundsI_II_II`. -/
theorem boundsI_II_II_nondeg {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    Real.pi / 3 < Real.pi / 2 ∧ Real.pi - θ₁ < Real.pi ∧
      0 < 2 * Real.cos θ₁ ∧ 2 * Real.cos θ₁ < 1 / (2 * Real.cos θ₁) :=
  ⟨by linarith [Real.pi_pos], by linarith [hθ₁.1, Real.pi_pos], cos_inv_bounds_I hθ₁⟩

/-- Positive-length non-degeneracy of every integration interval in `boundsI_II_III`. -/
theorem boundsI_II_III_nondeg {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    Real.pi / 3 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi - θ₁ ∧
      0 < 2 * Real.cos θ₁ ∧ 2 * Real.cos θ₁ < 1 / (2 * Real.cos θ₁) :=
  ⟨by linarith [Real.pi_pos], by linarith [hθ₁.2], cos_inv_bounds_I hθ₁⟩

/-- Positive-length non-degeneracy of every integration interval in `boundsII_II_II`. -/
theorem boundsII_II_II_nondeg {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    Real.pi / 2 < Real.pi ∧ Real.pi / 2 < 3 * Real.pi / 2 - θ₁ :=
  ⟨by linarith [Real.pi_pos], by linarith [hθ₁.2]⟩

/-- Positive-length non-degeneracy of every integration interval in `boundsI_I_I_II`. -/
theorem boundsI_I_I_II_nondeg {θ₁ θ₂ θ₃ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (hθ₃ : θ₃ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    Real.pi / 3 < Real.pi / 2 ∧ 0 < 2 * Real.cos θ₁ ∧ 2 * Real.cos θ₁ < 1 / (2 * Real.cos θ₁) ∧
      0 < 2 * Real.cos θ₂ ∧ 2 * Real.cos θ₂ < 1 / (2 * Real.cos θ₂) ∧
      0 < 2 * Real.cos θ₃ ∧ 2 * Real.cos θ₃ < 1 / (2 * Real.cos θ₃) :=
  ⟨by linarith [Real.pi_pos], (cos_inv_bounds_I hθ₁).1, (cos_inv_bounds_I hθ₁).2,
    (cos_inv_bounds_I hθ₂).1, (cos_inv_bounds_I hθ₂).2, cos_inv_bounds_I hθ₃⟩

/-- Positive-length non-degeneracy of every integration interval in `boundsI_I_II_II`. -/
theorem boundsI_I_II_II_nondeg {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    Real.pi / 3 < Real.pi / 2 ∧ Real.pi / 2 < 3 * Real.pi / 2 - θ₁ - θ₂ ∧
      0 < 2 * Real.cos θ₁ ∧ 2 * Real.cos θ₁ < 1 / (2 * Real.cos θ₁) ∧
      0 < 2 * Real.cos θ₂ ∧ 2 * Real.cos θ₂ < 1 / (2 * Real.cos θ₂) :=
  ⟨by linarith [Real.pi_pos], by linarith [hθ₁.2, hθ₂.2],
    (cos_inv_bounds_I hθ₁).1, (cos_inv_bounds_I hθ₁).2, cos_inv_bounds_I hθ₂⟩

/-- Positive-length non-degeneracy of every integration interval in `boundsI_II_I_II`. -/
theorem boundsI_II_I_II_nondeg {θ₁ θ₂ θ₃ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Ioo (Real.pi / 2) (7 * Real.pi / 6 - θ₁))
    (hθ₃ : θ₃ ∈ Set.Ioo (Real.pi / 3) (min (Real.pi / 2) (3 * Real.pi / 2 - θ₁ - θ₂))) :
    Real.pi / 3 < Real.pi / 2 ∧ Real.pi / 2 < 7 * Real.pi / 6 - θ₁ ∧
      Real.pi / 3 < min (Real.pi / 2) (3 * Real.pi / 2 - θ₁ - θ₂) ∧
      0 < 2 * Real.cos θ₁ ∧ 2 * Real.cos θ₁ < 1 / (2 * Real.cos θ₁) ∧
      0 < 2 * Real.cos θ₃ ∧ 2 * Real.cos θ₃ < 1 / (2 * Real.cos θ₃) :=
  ⟨by linarith [Real.pi_pos], by linarith [hθ₁.2, Real.pi_pos],
    lt_min (by linarith [Real.pi_pos]) (by linarith [hθ₂.2]),
    (cos_inv_bounds_I hθ₁).1, (cos_inv_bounds_I hθ₁).2,
    cos_inv_bounds_I ⟨hθ₃.1, hθ₃.2.trans_le (min_le_left _ _)⟩⟩

/-- Positive-length non-degeneracy of both CAD sub-domains of `boundsI_II_I_II`. -/
theorem boundsI_II_I_II_parts_nondeg {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    (Real.pi / 2 < Real.pi - θ₁ ∧ Real.pi / 3 < Real.pi / 2) ∧
      (Real.pi - θ₁ < 7 * Real.pi / 6 - θ₁ ∧
        (θ₂ ∈ Set.Ioo (Real.pi - θ₁) (7 * Real.pi / 6 - θ₁) →
          Real.pi / 3 < 3 * Real.pi / 2 - θ₁ - θ₂)) :=
  ⟨⟨by linarith [hθ₁.2], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], fun hθ₂ ↦ by linarith [hθ₂.2]⟩⟩

/-- Positive-length non-degeneracy of every integration interval in `boundsI_II_II_II`. -/
theorem boundsI_II_II_II_nondeg {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Ioo (Real.pi / 2) (Real.pi - θ₁)) :
    Real.pi / 3 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi - θ₁ ∧
      Real.pi / 2 < 3 * Real.pi / 2 - θ₁ - θ₂ ∧
      0 < 2 * Real.cos θ₁ ∧ 2 * Real.cos θ₁ < 1 / (2 * Real.cos θ₁) :=
  ⟨by linarith [Real.pi_pos], by linarith [hθ₁.2], by linarith [hθ₂.2], cos_inv_bounds_I hθ₁⟩

/-- Positive-length non-degeneracy of every angular integration interval in `boundsI_I_I_I_I`. -/
theorem boundsI_I_I_I_I_theta_nondeg {θ₁ θ₂ θ₃ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (hθ₃ : θ₃ ∈ Set.Ioo (Real.pi / 3) (min (Real.pi / 2) (4 * Real.pi / 3 - θ₁ - θ₂))) :
    Real.pi / 3 < Real.pi / 2 ∧ Real.pi / 3 < min (Real.pi / 2) (4 * Real.pi / 3 - θ₁ - θ₂) ∧
      max (Real.pi / 3) (3 * Real.pi / 2 - θ₁ - θ₂ - θ₃) <
        min (Real.pi / 2) (5 * Real.pi / 3 - θ₁ - θ₂ - θ₃) := by
  have hθ₃_sum : θ₃ < 4 * Real.pi / 3 - θ₁ - θ₂ := hθ₃.2.trans_le (min_le_right _ _)
  exact ⟨by linarith [Real.pi_pos], lt_min (by linarith [Real.pi_pos]) (by linarith [hθ₁.2, hθ₂.2]),
    max_lt (lt_min (by linarith [Real.pi_pos]) (by linarith))
      (lt_min (by linarith [hθ₁.1, hθ₂.1, hθ₃.1]) (by linarith [Real.pi_pos]))⟩

private lemma prod_lt_one_two {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : b < 1) : a * b < 1 := by
  nlinarith

private lemma ratio_max_lt_min {c P T : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hP0 : 0 < P) (hP1 : P < 1) (hT0 : 0 < T) (hlo : c * P < T) (hhi : T < 1 / (c * P)) :
    max c (P / T) < min (1 / c) (1 / (T * P)) := by
  refine max_lt (lt_min (two_cos_lt_inv_two_cos hc0 hc1).2 ?_) (lt_min ?_ ?_)
  · rw [lt_div_iff₀ (mul_pos hT0 hP0)]
    calc c * (T * P) = T * (c * P) := by ring
      _ < 1 := (lt_div_iff₀ (mul_pos hc0 hP0)).mp hhi
  · rw [div_lt_div_iff₀ hT0 hc0]; nlinarith
  · rw [div_lt_div_iff₀ hT0 (mul_pos hT0 hP0)]
    calc P * (T * P) = T * (P * P) := by ring
      _ < T * 1 := mul_lt_mul_of_pos_left (by nlinarith) hT0
      _ = 1 * T := by ring

/-- Positive-length non-degeneracy of all downstream `t_k` intervals in `boundsI_I_I_I_I`. -/
theorem boundsI_I_I_I_I_t_nondeg {θ₁ θ₂ θ₃ θ₄ t₁ t₂ t₃ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (hθ₃ : θ₃ ∈ Set.Ioo (Real.pi / 3) (min (Real.pi / 2) (4 * Real.pi / 3 - θ₁ - θ₂)))
    (hθ₄ : θ₄ ∈ Set.Ioo (max (Real.pi / 3) (3 * Real.pi / 2 - θ₁ - θ₂ - θ₃))
      (min (Real.pi / 2) (5 * Real.pi / 3 - θ₁ - θ₂ - θ₃)))
    (ht₁ : t₁ ∈ Set.Ioo
      (max (2 * Real.cos θ₁) (2 * Real.cos θ₂ * (2 * Real.cos θ₃) * (2 * Real.cos θ₄) *
        (2 * Real.cos (2 * Real.pi - θ₁ - θ₂ - θ₃ - θ₄))))
      (min (1 / (2 * Real.cos θ₁)) (1 / (2 * Real.cos θ₂ * (2 * Real.cos θ₃) *
        (2 * Real.cos θ₄) * (2 * Real.cos (2 * Real.pi - θ₁ - θ₂ - θ₃ - θ₄))))))
    (ht₂ : t₂ ∈ Set.Ioo
      (max (2 * Real.cos θ₂) (2 * Real.cos θ₃ * (2 * Real.cos θ₄) *
        (2 * Real.cos (2 * Real.pi - θ₁ - θ₂ - θ₃ - θ₄)) / t₁))
      (min (1 / (2 * Real.cos θ₂)) (1 / (t₁ * (2 * Real.cos θ₃) * (2 * Real.cos θ₄) *
        (2 * Real.cos (2 * Real.pi - θ₁ - θ₂ - θ₃ - θ₄))))))
    (ht₃ : t₃ ∈ Set.Ioo
      (max (2 * Real.cos θ₃) (2 * Real.cos θ₄ *
        (2 * Real.cos (2 * Real.pi - θ₁ - θ₂ - θ₃ - θ₄)) / (t₁ * t₂)))
      (min (1 / (2 * Real.cos θ₃)) (1 / (t₁ * t₂ * (2 * Real.cos θ₄) *
        (2 * Real.cos (2 * Real.pi - θ₁ - θ₂ - θ₃ - θ₄)))))) :
    let c₁ := 2 * Real.cos θ₁; let c₂ := 2 * Real.cos θ₂; let c₃ := 2 * Real.cos θ₃
    let c₄ := 2 * Real.cos θ₄; let c₅ := 2 * Real.cos (2 * Real.pi - θ₁ - θ₂ - θ₃ - θ₄)
    (0 < max c₁ (c₂ * c₃ * c₄ * c₅) ∧
      max c₁ (c₂ * c₃ * c₄ * c₅) < min (1 / c₁) (1 / (c₂ * c₃ * c₄ * c₅))) ∧
    (0 < max c₂ (c₃ * c₄ * c₅ / t₁) ∧
      max c₂ (c₃ * c₄ * c₅ / t₁) < min (1 / c₂) (1 / (t₁ * c₃ * c₄ * c₅))) ∧
    (0 < max c₃ (c₄ * c₅ / (t₁ * t₂)) ∧
      max c₃ (c₄ * c₅ / (t₁ * t₂)) < min (1 / c₃) (1 / (t₁ * t₂ * c₄ * c₅))) ∧
    (0 < max c₄ (c₅ / (t₁ * t₂ * t₃)) ∧
      max c₄ (c₅ / (t₁ * t₂ * t₃)) < min (1 / c₄) (1 / (t₁ * t₂ * t₃ * c₅))) := by
  dsimp only
  have hθ₅ : 2 * Real.pi - θ₁ - θ₂ - θ₃ - θ₄ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) :=
    ⟨by linarith [hθ₄.2.trans_le (min_le_right _ _)],
      by linarith [(le_max_right _ _).trans_lt hθ₄.1]⟩
  obtain ⟨hc₁0, hc₁1⟩ := two_cos_bounds_I hθ₁; obtain ⟨hc₂0, hc₂1⟩ := two_cos_bounds_I hθ₂
  obtain ⟨hc₃0, hc₃1⟩ := two_cos_bounds_I ⟨hθ₃.1, hθ₃.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hc₄0, hc₄1⟩ := two_cos_bounds_I
    ⟨(le_max_left _ _).trans_lt hθ₄.1, hθ₄.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hc₅0, hc₅1⟩ := two_cos_bounds_I hθ₅
  set c₁ := 2 * Real.cos θ₁; set c₂ := 2 * Real.cos θ₂; set c₃ := 2 * Real.cos θ₃
  set c₄ := 2 * Real.cos θ₄; set c₅ := 2 * Real.cos (2 * Real.pi - θ₁ - θ₂ - θ₃ - θ₄)
  have hp23 : c₂ * c₃ < 1 := prod_lt_one_two hc₂0 hc₂1 hc₃1
  have hp45 : c₄ * c₅ < 1 := prod_lt_one_two hc₄0 hc₄1 hc₅1
  have hp3' : c₃ * c₄ * c₅ < 1 := by simpa [mul_assoc] using prod_lt_one_two hc₃0 hc₃1 hp45
  have hp4 : c₂ * c₃ * c₄ * c₅ < 1 := by
    simpa [mul_assoc] using prod_lt_one_two (mul_pos hc₂0 hc₃0) hp23 hp45
  have h1_lt : max c₁ (c₂ * c₃ * c₄ * c₅) < min (1 / c₁) (1 / (c₂ * c₃ * c₄ * c₅)) :=
    max_lt (lt_min (two_cos_lt_inv_two_cos hc₁0 hc₁1).2
        (hc₁1.trans ((lt_div_iff₀ (by positivity)).mpr (by linarith))))
      (lt_min (hp4.trans ((lt_div_iff₀ hc₁0).mpr (by linarith)))
        (two_cos_lt_inv_two_cos (by positivity) hp4).2)
  have ht₁_pos : 0 < t₁ := (lt_max_of_lt_left hc₁0).trans ht₁.1
  have ht₂_pos : 0 < t₂ := (lt_max_of_lt_left hc₂0).trans ht₂.1
  have ht₃_pos : 0 < t₃ := (lt_max_of_lt_left hc₃0).trans ht₃.1
  have h2_lt : max c₂ (c₃ * c₄ * c₅ / t₁) < min (1 / c₂) (1 / (t₁ * c₃ * c₄ * c₅)) := by
    simpa [mul_assoc] using ratio_max_lt_min hc₂0 hc₂1 (by positivity) hp3' ht₁_pos
      (by simpa [mul_assoc] using (le_max_right _ _).trans_lt ht₁.1)
      (by simpa [mul_assoc] using ht₁.2.trans_le (min_le_right _ _))
  have h3_lt : max c₃ (c₄ * c₅ / (t₁ * t₂)) < min (1 / c₃) (1 / (t₁ * t₂ * c₄ * c₅)) := by
    have hlo : c₃ * (c₄ * c₅) < t₁ * t₂ := by
      simpa [mul_assoc] using (div_lt_iff₀' ht₁_pos).mp ((le_max_right _ _).trans_lt ht₂.1)
    have hhi : t₁ * t₂ < 1 / (c₃ * (c₄ * c₅)) := by
      have := (lt_div_iff₀ (by positivity)).mp (ht₂.2.trans_le (min_le_right _ _))
      exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
    simpa [mul_assoc] using ratio_max_lt_min hc₃0 hc₃1 (mul_pos hc₄0 hc₅0) hp45
      (mul_pos ht₁_pos ht₂_pos) hlo hhi
  have h4_lt : max c₄ (c₅ / (t₁ * t₂ * t₃)) < min (1 / c₄) (1 / (t₁ * t₂ * t₃ * c₅)) := by
    have hp12 : 0 < t₁ * t₂ := mul_pos ht₁_pos ht₂_pos
    have hlo : c₄ * c₅ < t₁ * t₂ * t₃ := (div_lt_iff₀' hp12).mp ((le_max_right _ _).trans_lt ht₃.1)
    have hhi : t₁ * t₂ * t₃ < 1 / (c₄ * c₅) := by
      have := (lt_div_iff₀ (by positivity)).mp (ht₃.2.trans_le (min_le_right _ _))
      exact (lt_div_iff₀ (mul_pos hc₄0 hc₅0)).mpr (by linarith)
    simpa [mul_assoc] using ratio_max_lt_min hc₄0 hc₄1 hc₅0 hc₅1 (mul_pos hp12 ht₃_pos) hlo hhi
  exact ⟨⟨lt_max_of_lt_left hc₁0, h1_lt⟩, ⟨lt_max_of_lt_left hc₂0, h2_lt⟩,
    ⟨lt_max_of_lt_left hc₃0, h3_lt⟩, ⟨lt_max_of_lt_left hc₄0, h4_lt⟩⟩

/-- Positive-length non-degeneracy of every integration interval in `boundsI_I_I_I_II`. -/
theorem boundsI_I_I_I_II_nondeg {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 6 - θ₁))
    (hθ₃ : θ₃ ∈ Set.Ioo (Real.pi / 3) (7 * Real.pi / 6 - θ₁ - θ₂))
    (hθ₄ : θ₄ ∈ Set.Ioo (Real.pi / 3) (3 * Real.pi / 2 - θ₁ - θ₂ - θ₃)) :
    Real.pi / 3 < Real.pi / 2 ∧ Real.pi / 3 < 5 * Real.pi / 6 - θ₁ ∧
      Real.pi / 3 < 7 * Real.pi / 6 - θ₁ - θ₂ ∧ Real.pi / 3 < 3 * Real.pi / 2 - θ₁ - θ₂ - θ₃ ∧
      0 < 2 * Real.cos θ₁ ∧ 2 * Real.cos θ₁ < 1 / (2 * Real.cos θ₁) ∧
      0 < 2 * Real.cos θ₂ ∧ 2 * Real.cos θ₂ < 1 / (2 * Real.cos θ₂) ∧
      0 < 2 * Real.cos θ₃ ∧ 2 * Real.cos θ₃ < 1 / (2 * Real.cos θ₃) ∧
      0 < 2 * Real.cos θ₄ ∧ 2 * Real.cos θ₄ < 1 / (2 * Real.cos θ₄) := by
  have h2 := cos_inv_bounds_I ⟨hθ₂.1, by linarith [hθ₁.1, hθ₂.2]⟩
  have h3 := cos_inv_bounds_I ⟨hθ₃.1, by linarith [hθ₁.1, hθ₂.1, hθ₃.2]⟩
  have h4 := cos_inv_bounds_I ⟨hθ₄.1, by linarith [hθ₁.1, hθ₂.1, hθ₃.1, hθ₄.2]⟩
  exact ⟨by linarith [Real.pi_pos], by linarith [hθ₁.2], by linarith [hθ₂.2], by linarith [hθ₃.2],
    (cos_inv_bounds_I hθ₁).1, (cos_inv_bounds_I hθ₁).2, h2.1, h2.2, h3.1, h3.2, h4⟩

private lemma five_pi_twelve_mem : 5 * Real.pi / 12 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma one_cos512 :
    (1 : ℝ) ∈ Set.Ioo (2 * Real.cos (5 * Real.pi / 12)) (1 / (2 * Real.cos (5 * Real.pi / 12))) :=
  one_mem_Ioo_two_cos (Or.inl five_pi_twelve_mem)

/-- Non-vacuity witness in `XQuadDomain 2 quadI_IV`. -/
theorem witness_I_IV :
    (fun _ ↦ 5 * Real.pi / 12, fun _ ↦ 1) ∈ XQuadDomain 2 quadI_IV := by
  rw [XQuadDomain_I_IV_eq]; exact ⟨five_pi_twelve_mem, one_cos512⟩

/-- Non-vacuity witness in `XQuadDomain 2 quadII_III`. -/
theorem witness_II_III :
    (fun _ ↦ 3 * Real.pi / 4, fun _ ↦ 1) ∈ XQuadDomain 2 quadII_III := by
  rw [XQuadDomain_II_III_eq]
  exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, zero_lt_one⟩

/-- Non-vacuity witness in `XQuadDomain 3 quadI_I_III`. -/
theorem witness_I_I_III :
    (fun _ ↦ 5 * Real.pi / 12, fun _ ↦ 1) ∈ XQuadDomain 3 quadI_I_III := by
  rw [XQuadDomain_I_I_III_eq]
  exact ⟨five_pi_twelve_mem, five_pi_twelve_mem, one_cos512, one_cos512⟩

/-- Non-vacuity witness in `XQuadDomain 3 quadI_II_II`. -/
theorem witness_I_II_II :
    (![5 * Real.pi / 12, 3 * Real.pi / 4], fun _ ↦ 1) ∈ XQuadDomain 3 quadI_II_II := by
  rw [XQuadDomain_I_II_II_eq]
  simp only [boundsI_II_II, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨five_pi_twelve_mem, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    one_cos512, zero_lt_one⟩

/-- Non-vacuity witness in `XQuadDomain 3 quadI_II_III`. -/
theorem witness_I_II_III :
    (![5 * Real.pi / 12, 13 * Real.pi / 24], fun _ ↦ 1) ∈ XQuadDomain 3 quadI_II_III := by
  rw [XQuadDomain_I_II_III_eq]
  simp only [boundsI_II_III, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨five_pi_twelve_mem, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    one_cos512, zero_lt_one⟩

/-- Non-vacuity witness in `XQuadDomain 3 quadII_II_II`. -/
theorem witness_II_II_II :
    (fun _ ↦ 2 * Real.pi / 3, fun _ ↦ 1) ∈ XQuadDomain 3 quadII_II_II := by
  rw [XQuadDomain_II_II_II_eq]
  exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, zero_lt_one, zero_lt_one⟩

/-- Non-vacuity witness in `XQuadDomain 4 quadI_I_I_II`. -/
theorem witness_I_I_I_II :
    (fun _ ↦ 5 * Real.pi / 12, fun _ ↦ 1) ∈ XQuadDomain 4 quadI_I_I_II := by
  rw [XQuadDomain_I_I_I_II_eq]
  exact ⟨five_pi_twelve_mem, five_pi_twelve_mem, five_pi_twelve_mem,
    one_cos512, one_cos512, one_cos512⟩

/-- Non-vacuity witness in `XQuadDomain 4 quadI_I_II_II`. -/
theorem witness_I_I_II_II :
    (![5 * Real.pi / 12, 5 * Real.pi / 12, 7 * Real.pi / 12], fun _ ↦ 1) ∈
      XQuadDomain 4 quadI_I_II_II := by
  rw [XQuadDomain_I_I_II_II_eq]
  simp only [boundsI_I_II_II, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi,
    vec3_e0, vec3_e1, vec3_e2]
  exact ⟨five_pi_twelve_mem, five_pi_twelve_mem,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, one_cos512, one_cos512, zero_lt_one⟩

/-- Non-vacuity witness in `boundsI_II_I_II_part1`. -/
theorem witness_I_II_I_II_part1 :
    (![5 * Real.pi / 12, 13 * Real.pi / 24, 5 * Real.pi / 12], fun _ ↦ 1) ∈
      boundsI_II_I_II_part1 := by
  simp only [boundsI_II_I_II_part1, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi,
    vec3_e0, vec3_e1, vec3_e2]
  exact ⟨five_pi_twelve_mem, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    five_pi_twelve_mem, one_cos512, zero_lt_one, one_cos512⟩

/-- Non-vacuity witness in `boundsI_II_I_II_part2`. -/
theorem witness_I_II_I_II_part2 :
    (![5 * Real.pi / 12, 2 * Real.pi / 3, 3 * Real.pi / 8], fun _ ↦ 1) ∈
      boundsI_II_I_II_part2 := by
  simp only [boundsI_II_I_II_part2, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi,
    vec3_e0, vec3_e1, vec3_e2]
  have hθ3 : 3 * Real.pi / 8 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨five_pi_twelve_mem, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    one_cos512, zero_lt_one, one_mem_Ioo_two_cos (Or.inl hθ3)⟩

/-- Non-vacuity witness in `XQuadDomain 4 quadI_II_I_II`. -/
theorem witness_I_II_I_II :
    (![5 * Real.pi / 12, 13 * Real.pi / 24, 5 * Real.pi / 12], fun _ ↦ 1) ∈
      XQuadDomain 4 quadI_II_I_II := by
  rw [XQuadDomain_I_II_I_II_eq]
  exact boundsI_II_I_II_parts_subset (Or.inl witness_I_II_I_II_part1)

/-- Non-vacuity witness in `XQuadDomain 4 quadI_II_II_II`. -/
theorem witness_I_II_II_II :
    (![5 * Real.pi / 12, 25 * Real.pi / 48, 25 * Real.pi / 48], fun _ ↦ 1) ∈
      XQuadDomain 4 quadI_II_II_II := by
  rw [XQuadDomain_I_II_II_II_eq]
  simp only [boundsI_II_II_II, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi,
    vec3_e0, vec3_e1, vec3_e2]
  exact ⟨five_pi_twelve_mem, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, one_cos512, zero_lt_one, zero_lt_one⟩

/-- Non-vacuity witness in `XQuadDomain 5 quadI_I_I_I_I`. -/
theorem witness_I_I_I_I_I :
    (fun _ ↦ 2 * Real.pi / 5, fun _ ↦ 1) ∈ XQuadDomain 5 quadI_I_I_I_I := by
  rw [mem_XQuadDomain_succ_iff]
  simp only [quadI_I_I_I_I, forall_fin4, Fin.sum_univ_four, Fin.prod_univ_four,
    vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, Quadrant.validLower_I, Quadrant.validUpper_I]
  have hθ : 2 * Real.pi / 5 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h1 := one_mem_Ioo_two_cos (Or.inl hθ)
  refine ⟨⟨hθ, hθ, hθ, hθ⟩, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩,
    ⟨fun _ ↦ h1, fun _ ↦ h1, fun _ ↦ h1, fun _ ↦ h1⟩, fun _ ↦ ?_⟩
  have heq : 2 * Real.pi - (2 * Real.pi / 5 + 2 * Real.pi / 5 + 2 * Real.pi / 5 +
      2 * Real.pi / 5) = 2 * Real.pi / 5 := by ring
  simpa [heq] using h1

/-- Non-vacuity witness in `XQuadDomain 5 quadI_I_I_I_II`. -/
theorem witness_I_I_I_I_II :
    (fun _ ↦ 11 * Real.pi / 30, fun _ ↦ 1) ∈ XQuadDomain 5 quadI_I_I_I_II := by
  rw [XQuadDomain_I_I_I_I_II_eq]
  have hθ : 11 * Real.pi / 30 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h1 := one_mem_Ioo_two_cos (Or.inl hθ)
  exact ⟨hθ, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, h1, h1, h1, h1⟩

end NonDegeneracyAndWitnesses

end

end Papers.arxiv_2409_06068
