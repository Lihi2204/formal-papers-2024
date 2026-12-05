module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Kontorovich, Xin Zhang, "On the
   Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the Regular
   Pentagon", arXiv:2409.10682, https://arxiv.org/abs/2409.10682, DOI:
   https://doi.org/10.1093/imrn/rnaf227. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2409_10682.GoldenRing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Golden L Translation Surface, Veech Automorphisms, and Closed Geodesics

Geometric translation-surface engine for Kontorovich and Zhang, *On the Local–Global Conjecture
for Combinatorial Period Lengths of Closed Billiards on the Regular Pentagon* (`arXiv:2409.10682`,
`Submit.tex:172–202`, Figure `fig2`): the half-open Golden L domain and local charts,
piecewise-affine Veech automorphisms `autA`, `autB`, `autS`, `autC`, `autD`, and primitive closed
geodesics for `γ ∈ Γ⁺`.

## Main declarations

* `GoldenLDomain`, `IsGoldenLSingularity`, `GoldenLRegular`, `GoldenLInterior`, `goldenExp`,
  `mem_goldenLRegular_cases`: domain, regular locus, local charts, and case split.
* `applyGoldenSL`, `autA`, `autB`, `autS`, `autC`, `autD`, `IsUnitVelocityGeodesic`,
  `baseGeodesicCurve`, `exists_geodesic_of_mem_heckeSemigroup`: Veech automorphisms and primitive
  closed geodesics on the Golden L.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10682

/-! ### Golden ratio and modular-wrapping helpers -/

private lemma phi_gt_one : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
private lemma phi_pos : (0 : ℝ) < Real.goldenRatio := by linarith [phi_gt_one]
private lemma phi_sub_one_pos : 0 < Real.goldenRatio - 1 := by linarith [phi_gt_one]
private lemma phi_lt_two : Real.goldenRatio < 2 := by nlinarith [Real.goldenRatio_sq, phi_gt_one]
private lemma phi_mul_sub_one : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by
  nlinarith [Real.goldenRatio_sq]

private noncomputable def modWrap (L x : ℝ) : ℝ := Int.fract (x / L) * L

private lemma modWrap_bounds {L : ℝ} (hL : 0 < L) (x : ℝ) :
    0 ≤ modWrap L x ∧ modWrap L x < L :=
  ⟨mul_nonneg (Int.fract_nonneg _) (le_of_lt hL),
   (mul_lt_iff_lt_one_left hL).mpr (Int.fract_lt_one _)⟩

private lemma modWrap_of_Ico {L x : ℝ} (hL : 0 < L) (h0 : 0 ≤ x) (h1 : x < L) :
    modWrap L x = x := by
  rw [modWrap, Int.fract_eq_self.mpr ⟨div_nonneg h0 (le_of_lt hL), (div_lt_one hL).mpr h1⟩,
    div_mul_cancel₀ _ (ne_of_gt hL)]

private lemma modWrap_add_self {L : ℝ} (hL : 0 < L) (x : ℝ) : modWrap L (x + L) = modWrap L x := by
  rw [modWrap, modWrap, add_div, div_self (ne_of_gt hL),
    show x / L + 1 = x / L + (1 : ℤ) by push_cast; rfl, Int.fract_add_intCast]

private lemma modWrap_sub_self_cancel {L x y : ℝ} (hL : 0 < L) (h0 : 0 ≤ x) (h1 : x < L) :
    modWrap L (modWrap L (x + y) - y) = x := by
  have hLne := ne_of_gt hL
  rw [modWrap, modWrap, sub_div, mul_div_cancel_right₀ _ hLne,
    show Int.fract ((x + y) / L) - y / L = x / L - (⌊(x + y) / L⌋ : ℤ) by
      rw [Int.fract, add_div]; ring,
    Int.fract_sub_intCast,
    Int.fract_eq_self.mpr ⟨div_nonneg h0 (le_of_lt hL), (div_lt_one hL).mpr h1⟩,
    div_mul_cancel₀ _ hLne]

private lemma modWrap_local_ne {L a : ℝ} (hL : 0 < L)
    (ha0 : 0 < a) (ha2 : a < 2 * L) (haL : a ≠ L) :
    0 < modWrap L a ∧ ∃ ε > 0, ∀ d : ℝ, |d| < ε → modWrap L (a + d) = modWrap L a + d := by
  rcases lt_or_gt_of_ne haL with h | h
  · refine ⟨by rwa [modWrap_of_Ico hL (le_of_lt ha0) h],
      min a (L - a), by positivity, fun d hd ↦ ?_⟩
    rw [abs_lt] at hd
    rw [modWrap_of_Ico hL (le_of_lt ha0) h, modWrap_of_Ico hL
      (by linarith [min_le_left a (L - a)]) (by linarith [min_le_right a (L - a)])]
  · have ha : modWrap L a = a - L := by
      conv_lhs => rw [show a = (a - L) + L by ring]
      rw [modWrap_add_self hL, modWrap_of_Ico hL (by linarith) (by linarith)]
    refine ⟨by linarith, min (a - L) (2 * L - a), by positivity, fun d hd ↦ ?_⟩
    rw [abs_lt] at hd; conv_lhs => rw [show a + d = (a + d - L) + L by ring]
    rw [ha, modWrap_add_self hL, modWrap_of_Ico hL (by linarith [min_le_left (a - L) (2 * L - a)])
      (by linarith [min_le_right (a - L) (2 * L - a)])]; ring

private lemma modWrap_local_eq {L d : ℝ} (hL : 0 < L) (hd : |d| < L) :
    modWrap L (L + d) = if 0 ≤ d then d else L + d := by
  rw [abs_lt] at hd; split_ifs with h
  · rw [add_comm, modWrap_add_self hL, modWrap_of_Ico hL h hd.2]
  · exact modWrap_of_Ico hL (by linarith) (by linarith)

/-! ### Section 1: Golden L fundamental domain, singularities, and local charts -/

/-- The half-open fundamental domain `([0, 1) × [0, φ)) ∪ ([1, φ) × [0, 1))` of the Golden L. -/
def GoldenLDomain : Set (ℝ × ℝ) :=
  {p | (0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < Real.goldenRatio) ∨
       (1 ≤ p.1 ∧ p.1 < Real.goldenRatio ∧ 0 ≤ p.2 ∧ p.2 < 1)}

/-- Representatives in `GoldenLDomain` of the unique cone singularity `★` of angle `6π`. -/
def IsGoldenLSingularity (p : ℝ × ℝ) : Prop := p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1)

/-- The regular locus `GoldenLDomain \ {O, C, B}` of the Golden L translation surface. -/
def GoldenLRegular : Set (ℝ × ℝ) := {p | p ∈ GoldenLDomain ∧ ¬ IsGoldenLSingularity p}

/-- The open interior `((0, 1) × (0, φ)) ∪ ((0, φ) × (0, 1))` of the Golden L fundamental domain. -/
def GoldenLInterior : Set (ℝ × ℝ) :=
  {p | (0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < Real.goldenRatio) ∨
       (0 < p.1 ∧ p.1 < Real.goldenRatio ∧ 0 < p.2 ∧ p.2 < 1)}

/-- Equivalent characterization of `GoldenLInterior` by bounding box and non-corner condition. -/
theorem mem_goldenLInterior_iff (p : ℝ × ℝ) :
    p ∈ GoldenLInterior ↔
      0 < p.1 ∧ p.1 < Real.goldenRatio ∧ 0 < p.2 ∧ p.2 < Real.goldenRatio ∧
      (p.1 < 1 ∨ p.2 < 1) := by
  have hφ := phi_gt_one
  refine ⟨?_, fun ⟨h1, h2, h3, h4, h5⟩ ↦ h5.elim (fun h ↦ Or.inl ⟨h1, h, h3, h4⟩)
    (fun h ↦ Or.inr ⟨h1, h2, h3, h⟩)⟩
  rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · exact ⟨h1, by linarith, h3, h4, Or.inl h2⟩
  · exact ⟨h1, h2, h3, by linarith, Or.inr h4⟩

/-- Every point in `GoldenLInterior` lies in `GoldenLRegular`. -/
theorem goldenLInterior_subset_regular : GoldenLInterior ⊆ GoldenLRegular := fun p hp ↦ by
  rcases (mem_goldenLInterior_iff p).mp hp with ⟨h1, h2, h3, h4, h5 | h5⟩
  · exact ⟨Or.inl ⟨le_of_lt h1, h5, le_of_lt h3, h4⟩, by rintro (rfl | rfl | rfl) <;> linarith⟩
  · exact ⟨by by_cases hx : p.1 < 1
              · exact Or.inl ⟨le_of_lt h1, hx, le_of_lt h3, h4⟩
              · exact Or.inr ⟨le_of_not_gt hx, h2, le_of_lt h3, h5⟩,
      by rintro (rfl | rfl | rfl) <;> linarith⟩

/-- Coordinate bounds satisfied by every point of `GoldenLDomain`. -/
theorem goldenLDomain_bounds {p : ℝ × ℝ} (hp : p ∈ GoldenLDomain) :
    0 ≤ p.1 ∧ p.1 < Real.goldenRatio ∧ 0 ≤ p.2 ∧ p.2 < Real.goldenRatio ∧
    (p.1 < 1 ∨ p.2 < 1) := by
  have hφ := phi_gt_one
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨h1, by linarith, h3, h4, Or.inl h2⟩
  · exact ⟨by linarith, h2, h3, by linarith, Or.inr h4⟩

/-- Coordinate swap preserves `GoldenLDomain`. -/
theorem swap_mem_goldenLDomain {p : ℝ × ℝ} (hp : p ∈ GoldenLDomain) : p.swap ∈ GoldenLDomain := by
  rcases goldenLDomain_bounds hp with ⟨h1, h2, h3, h4, h5 | h5⟩
  · by_cases hy : p.2 < 1
    · exact Or.inl ⟨h3, hy, h1, h2⟩
    · exact Or.inr ⟨le_of_not_gt hy, h4, h1, h5⟩
  · exact Or.inl ⟨h3, h5, h1, h2⟩

/-- Coordinate swap preserves `GoldenLRegular`. -/
theorem swap_mem_goldenLRegular {p : ℝ × ℝ} (hp : p ∈ GoldenLRegular) :
    p.swap ∈ GoldenLRegular := by
  refine ⟨swap_mem_goldenLDomain hp.1, ?_⟩
  rintro (h | h | h)
  · exact hp.2 (Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
  · exact hp.2 (Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))))
  · exact hp.2 (Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))))

/-- Local translation-surface exponential map on `GoldenLRegular` encoding the four boundary
identifications `EF ↔ BA` (`(1, 0)`), `DG ↔ OB` (`(φ, 0)`), `EG ↔ CD` (`(0, 1)`), and
`AF ↔ OC` (`(0, φ)`). -/
noncomputable def goldenExp (p w : ℝ × ℝ) : ℝ × ℝ :=
  if p.1 = 0 then
    if 1 < p.2 then if 0 ≤ w.1 then (w.1, p.2 + w.2) else (1 + w.1, p.2 + w.2)
    else if 0 ≤ w.1 then (w.1, p.2 + w.2) else (Real.goldenRatio + w.1, p.2 + w.2)
  else if p.2 = 0 then
    if 1 < p.1 then if 0 ≤ w.2 then (p.1 + w.1, w.2) else (p.1 + w.1, 1 + w.2)
    else if 0 ≤ w.2 then (p.1 + w.1, w.2) else (p.1 + w.1, Real.goldenRatio + w.2)
  else (p.1 + w.1, p.2 + w.2)

/-- Explicit piecewise unfolding identity for `goldenExp`. -/
theorem goldenExp_def (p w : ℝ × ℝ) :
    goldenExp p w =
      if p.1 = 0 then
        if 1 < p.2 then if 0 ≤ w.1 then (w.1, p.2 + w.2) else (1 + w.1, p.2 + w.2)
        else if 0 ≤ w.1 then (w.1, p.2 + w.2) else (Real.goldenRatio + w.1, p.2 + w.2)
      else if p.2 = 0 then
        if 1 < p.1 then if 0 ≤ w.2 then (p.1 + w.1, w.2) else (p.1 + w.1, 1 + w.2)
        else if 0 ≤ w.2 then (p.1 + w.1, w.2) else (p.1 + w.1, Real.goldenRatio + w.2)
      else (p.1 + w.1, p.2 + w.2) := rfl

/-- For `w` in the closed first quadrant, `goldenExp p w = p + w`. -/
theorem goldenExp_of_nonneg {p w : ℝ × ℝ} (hw1 : 0 ≤ w.1) (hw2 : 0 ≤ w.2) :
    goldenExp p w = (p.1 + w.1, p.2 + w.2) := by
  unfold goldenExp; split_ifs with h1 _ h2 _ <;> simp [*]

/-- On `GoldenLInterior`, `goldenExp p w = p + w` for every `w`. -/
theorem goldenExp_of_interior {p : ℝ × ℝ} (hp : p ∈ GoldenLInterior) (w : ℝ × ℝ) :
    goldenExp p w = (p.1 + w.1, p.2 + w.2) := by
  rw [mem_goldenLInterior_iff] at hp; simp [goldenExp, ne_of_gt hp.1, ne_of_gt hp.2.2.1]

/-- Coordinate swap is equivariant with respect to `goldenExp` on `GoldenLRegular`. -/
theorem goldenExp_swap {p : ℝ × ℝ} (hp : p ∈ GoldenLRegular) (w : ℝ × ℝ) :
    goldenExp p.swap w.swap = (goldenExp p w).swap := by
  have h00 : ¬ (p.1 = 0 ∧ p.2 = 0) := fun ⟨h1, h2⟩ ↦ hp.2 (Or.inl (Prod.ext h1 h2))
  unfold goldenExp; by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h ↦ h00 ⟨h1, h⟩
    simp only [Prod.fst_swap, Prod.snd_swap, h1, h2, ↓reduceIte]; split_ifs <;> rfl
  · by_cases h2 : p.2 = 0
    · simp only [Prod.fst_swap, Prod.snd_swap, h1, h2, ↓reduceIte]; split_ifs <;> rfl
    · simp [h1, h2]

/-- Five-way case split of `GoldenLRegular` into `GoldenLInterior` and the four open boundary
segments (`BA`, `OB`, `CD`, `OC`). -/
theorem mem_goldenLRegular_cases {p : ℝ × ℝ} (hp : p ∈ GoldenLRegular) :
    p ∈ GoldenLInterior ∨ (p.1 = 0 ∧ 1 < p.2 ∧ p.2 < Real.goldenRatio) ∨
    (p.1 = 0 ∧ 0 < p.2 ∧ p.2 < 1) ∨ (1 < p.1 ∧ p.1 < Real.goldenRatio ∧ p.2 = 0) ∨
    (0 < p.1 ∧ p.1 < 1 ∧ p.2 = 0) := by
  rcases goldenLDomain_bounds hp.1 with ⟨hx0, hxφ, hy0, hyφ, hlt⟩
  by_cases hx : p.1 = 0
  · have hy0' : p.2 ≠ 0 := fun h ↦ hp.2 (Or.inl (Prod.ext hx h))
    have hy1' : p.2 ≠ 1 := fun h ↦ hp.2 (Or.inr (Or.inr (Prod.ext hx h)))
    rcases lt_or_gt_of_ne hy1' with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨hx, lt_of_le_of_ne hy0 hy0'.symm, h⟩))
    · exact Or.inr (Or.inl ⟨hx, h, hyφ⟩)
  · by_cases hy : p.2 = 0
    · have hx1' : p.1 ≠ 1 := fun h ↦ hp.2 (Or.inr (Or.inl (Prod.ext h hy)))
      rcases lt_or_gt_of_ne hx1' with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨lt_of_le_of_ne hx0 (Ne.symm hx), h, hy⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hxφ, hy⟩)))
    · left; rw [mem_goldenLInterior_iff]
      exact ⟨lt_of_le_of_ne hx0 (Ne.symm hx), hxφ, lt_of_le_of_ne hy0 (Ne.symm hy), hyφ, hlt⟩

/-! ### Section 2: Matrix action, affine automorphisms, and closed geodesics -/

/-- The linear action of `SL₂(ℤ[φ])` on `ℝ × ℝ` via the real embedding `goldenToReal`. -/
noncomputable def applyGoldenSL (M : GoldenSL) (v : ℝ × ℝ) : ℝ × ℝ :=
  (goldenToReal (M.1 0 0) * v.1 + goldenToReal (M.1 0 1) * v.2,
   goldenToReal (M.1 1 0) * v.1 + goldenToReal (M.1 1 1) * v.2)

@[simp] theorem applyGoldenSL_one (v : ℝ × ℝ) : applyGoldenSL 1 v = v := by simp [applyGoldenSL]

/-- `applyGoldenSL` is a left action of `SL₂(ℤ[φ])` on `ℝ × ℝ`. -/
theorem applyGoldenSL_mul (M N : GoldenSL) (v : ℝ × ℝ) :
    applyGoldenSL (M * N) v = applyGoldenSL M (applyGoldenSL N v) := by
  ext <;> simp only [applyGoldenSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, map_add, map_mul] <;> ring

/-- `applyGoldenSL` is homogeneous under real scalar multiplication. -/
theorem applyGoldenSL_smul (M : GoldenSL) (c : ℝ) (v : ℝ × ℝ) :
    applyGoldenSL M (c * v.1, c * v.2) =
      (c * (applyGoldenSL M v).1, c * (applyGoldenSL M v).2) := by
  ext <;> simp only [applyGoldenSL] <;> ring

/-- Applying `γ ∈ SL₂(ℤ[φ])` to `(0, 1)` gives the real embedding of `orbitVec γ`. -/
theorem applyGoldenSL_orbitVec (γ : GoldenSL) :
    applyGoldenSL γ (0, 1) = (goldenToReal (orbitVec γ 0), goldenToReal (orbitVec γ 1)) := by
  simp [applyGoldenSL]

/-- Explicit action of `matA = [[1, φ], [0, 1]]` on `ℝ × ℝ`. -/
theorem applyGoldenSL_matA (v : ℝ × ℝ) :
    applyGoldenSL matA v = (v.1 + Real.goldenRatio * v.2, v.2) := by
  simp [applyGoldenSL, goldenToReal_phiInt]

/-- Explicit action of `matB = [[1, 0], [φ, 1]]` on `ℝ × ℝ`. -/
theorem applyGoldenSL_matB (v : ℝ × ℝ) :
    applyGoldenSL matB v = (v.1, Real.goldenRatio * v.1 + v.2) := by
  simp [applyGoldenSL, goldenToReal_phiInt]

/-- Explicit action of `matS = [[0, -1], [1, 0]]` on `ℝ × ℝ`. -/
theorem applyGoldenSL_matS (v : ℝ × ℝ) : applyGoldenSL matS v = (-v.2, v.1) := by
  simp [applyGoldenSL]

/-- Horizontal Dehn-twist affine automorphism of the Golden L with derivative `matA`. -/
noncomputable def autA (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.2 < 1 then (Int.fract (p.1 / Real.goldenRatio + p.2) * Real.goldenRatio, p.2)
  else (Int.fract (p.1 + Real.goldenRatio * (p.2 - 1)), p.2)

private lemma autA_eq_modWrap (p : ℝ × ℝ) :
    autA p = if p.2 < 1 then (modWrap Real.goldenRatio (p.1 + Real.goldenRatio * p.2), p.2)
      else (modWrap 1 (p.1 + Real.goldenRatio * (p.2 - 1)), p.2) := by
  unfold autA modWrap; split_ifs
  · rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt phi_pos)]
  · simp

private noncomputable def autAInv (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.2 < 1 then (modWrap Real.goldenRatio (p.1 - Real.goldenRatio * p.2), p.2)
  else (modWrap 1 (p.1 - Real.goldenRatio * (p.2 - 1)), p.2)

/-- Vertical Dehn-twist affine automorphism of the Golden L with derivative `matB`. -/
noncomputable def autB (p : ℝ × ℝ) : ℝ × ℝ := (autA p.swap).swap

/-- Quarter-turn affine automorphism of the Golden L with derivative `matS`. -/
noncomputable def autS (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.2 = 0 then if p.1 < 1 then (1, p.1) else (0, p.1)
  else if p.2 < 1 then (1 - p.2, p.1)
  else if p.2 = 1 then (0, p.1)
  else (Real.goldenRatio + 1 - p.2, p.1)

/-- Affine automorphism `autA ∘ autS ∘ autA` of the Golden L with derivative `matC`. -/
noncomputable def autC (p : ℝ × ℝ) : ℝ × ℝ := autA (autS (autA p))

/-- Affine automorphism `autB ∘ autS³ ∘ autB` of the Golden L with derivative `matD`. -/
noncomputable def autD (p : ℝ × ℝ) : ℝ × ℝ := autB (autS (autS (autS (autB p))))

private lemma autA_mem_domain {p : ℝ × ℝ} (hp : p ∈ GoldenLDomain) : autA p ∈ GoldenLDomain := by
  rcases goldenLDomain_bounds hp with ⟨_, _, hy0, hyφ, _⟩; rw [autA_eq_modWrap]; split_ifs with hy
  · obtain ⟨h0, h1⟩ := modWrap_bounds phi_pos (p.1 + Real.goldenRatio * p.2)
    by_cases hx1 : modWrap Real.goldenRatio (p.1 + Real.goldenRatio * p.2) < 1
    · exact Or.inl ⟨h0, hx1, hy0, hyφ⟩
    · exact Or.inr ⟨le_of_not_gt hx1, h1, hy0, hy⟩
  · obtain ⟨h0, h1⟩ := modWrap_bounds zero_lt_one (p.1 + Real.goldenRatio * (p.2 - 1))
    exact Or.inl ⟨h0, h1, hy0, hyφ⟩

private lemma autAInv_autA {p : ℝ × ℝ} (hp : p ∈ GoldenLDomain) : autAInv (autA p) = p := by
  rcases goldenLDomain_bounds hp with ⟨hx0, hxφ, _, _, hlt⟩
  rw [autA_eq_modWrap]; unfold autAInv; split_ifs with hy
  · exact Prod.ext (modWrap_sub_self_cancel phi_pos hx0 hxφ) rfl
  · exact Prod.ext (modWrap_sub_self_cancel zero_lt_one hx0 (hlt.resolve_right hy)) rfl

private lemma autA_fixes_singularity {p : ℝ × ℝ} (hp : IsGoldenLSingularity p) : autA p = p := by
  rw [autA_eq_modWrap]; rcases hp with rfl | rfl | rfl
  · simp [modWrap]
  · simp [modWrap_of_Ico phi_pos zero_le_one phi_gt_one]
  · simp [modWrap]

/-- `autA` maps `GoldenLRegular` into itself. -/
theorem autA_mapsTo : Set.MapsTo autA GoldenLRegular GoldenLRegular := fun p hp ↦ by
  refine ⟨autA_mem_domain hp.1, fun hsing ↦ hp.2 ?_⟩
  have h2 := congrArg autAInv (autA_fixes_singularity hsing).symm
  rw [autAInv_autA hp.1, autAInv_autA (autA_mem_domain hp.1)] at h2; rwa [h2]

/-- `autA` is injective on `GoldenLRegular`. -/
theorem autA_injOn : Set.InjOn autA GoldenLRegular := fun p hp q hq h ↦ by
  have := congrArg autAInv h; rwa [autAInv_autA hp.1, autAInv_autA hq.1] at this

private lemma autA_local_strip {p : ℝ × ℝ} {L c : ℝ} (hL : 0 < L)
    (hL_eq : (p.2 < 1 ∧ L = Real.goldenRatio ∧ c = 0) ∨ (1 < p.2 ∧ L = 1 ∧ c = 1))
    (hp : p ∈ GoldenLInterior) (ha0 : 0 < p.1 + Real.goldenRatio * (p.2 - c))
    (ha2 : p.1 + Real.goldenRatio * (p.2 - c) < 2 * L) :
    ∃ δ > 0, ∀ w : ℝ × ℝ, |w.1| < δ → |w.2| < δ →
      autA (goldenExp p w) = goldenExp (autA p) (applyGoldenSL matA w) := by
  have hφ1 := phi_gt_one; have hφ2 := phi_lt_two
  have hint := hp; rw [mem_goldenLInterior_iff] at hp; rcases hp with ⟨_, _, hy0, hyφ, _⟩
  set a := p.1 + Real.goldenRatio * (p.2 - c)
  have hδy : ∃ δy > 0, ∀ dy : ℝ, |dy| < δy → (p.2 < 1 ↔ p.2 + dy < 1) := by
    rcases hL_eq with ⟨hy, _, _⟩ | ⟨hy, _, _⟩
    · exact ⟨1 - p.2, by linarith, fun dy hdy ↦ by
        rw [abs_lt] at hdy; exact ⟨fun _ ↦ by linarith, fun _ ↦ hy⟩⟩
    · exact ⟨p.2 - 1, by linarith, fun dy hdy ↦ by
        rw [abs_lt] at hdy; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  obtain ⟨δy, hδy0, hstrip⟩ := hδy
  have haut_eq : ∀ q : ℝ × ℝ, (p.2 < 1 ↔ q.2 < 1) →
      autA q = (modWrap L (q.1 + Real.goldenRatio * (q.2 - c)), q.2) := by
    intro q hq; rw [autA_eq_modWrap]
    rcases hL_eq with ⟨hy, rfl, rfl⟩ | ⟨hy, rfl, rfl⟩
    · simp [hq.mp hy]
    · simp [show ¬ q.2 < 1 from fun h ↦ not_lt.mpr (le_of_lt hy) (hq.mpr h)]
  by_cases haL : a = L
  · have haut : autA p = (0, p.2) := by
      rw [haut_eq p Iff.rfl]; simp [a, haL, modWrap, div_self (ne_of_gt hL)]
    refine ⟨min δy (L / 4), by positivity, fun w hw1 hw2 ↦ ?_⟩
    have h1 := abs_lt.mp (lt_of_lt_of_le hw1 (min_le_right _ _))
    have h2 := abs_lt.mp (lt_of_lt_of_le hw2 (min_le_right _ _))
    have hd : |w.1 + Real.goldenRatio * w.2| < L := by rw [abs_lt]; constructor <;> nlinarith
    rw [goldenExp_of_interior hint, haut, applyGoldenSL_matA,
      haut_eq _ (hstrip w.2 (lt_of_lt_of_le hw2 (min_le_left _ _)))]
    have harg : p.1 + w.1 + Real.goldenRatio * (p.2 + w.2 - c) =
        L + (w.1 + Real.goldenRatio * w.2) := by
      change p.1 + Real.goldenRatio * (p.2 - c) = L at haL; linarith
    rw [harg, modWrap_local_eq hL hd]
    rcases hL_eq with ⟨hy, rfl, rfl⟩ | ⟨hy, rfl, rfl⟩
    · simp only [goldenExp, not_lt.mpr (le_of_lt hy), ↓reduceIte]; split_ifs <;> rfl
    · simp only [goldenExp, hy, ↓reduceIte]; split_ifs <;> rfl
  · obtain ⟨hm0, ε, hε, hmw⟩ := modWrap_local_ne hL ha0 ha2 haL
    have haut_int : autA p ∈ GoldenLInterior := by
      rw [haut_eq p Iff.rfl, mem_goldenLInterior_iff]; obtain ⟨_, hmL⟩ := modWrap_bounds hL a
      rcases hL_eq with ⟨hy, rfl, rfl⟩ | ⟨hy, rfl, rfl⟩
      · exact ⟨hm0, hmL, hy0, hyφ, Or.inr hy⟩
      · exact ⟨hm0, by linarith, hy0, hyφ, Or.inl hmL⟩
    refine ⟨min δy (ε / 4), by positivity, fun w hw1 hw2 ↦ ?_⟩
    have h1 := abs_lt.mp (lt_of_lt_of_le hw1 (min_le_right _ _))
    have h2 := abs_lt.mp (lt_of_lt_of_le hw2 (min_le_right _ _))
    have hd : |w.1 + Real.goldenRatio * w.2| < ε := by rw [abs_lt]; constructor <;> nlinarith
    rw [goldenExp_of_interior hint, goldenExp_of_interior haut_int, applyGoldenSL_matA,
      haut_eq _ (hstrip w.2 (lt_of_lt_of_le hw2 (min_le_left _ _))), haut_eq p Iff.rfl,
      show p.1 + w.1 + Real.goldenRatio * (p.2 + w.2 - c) =
        a + (w.1 + Real.goldenRatio * w.2) by simp only [a]; ring, hmw _ hd]

private lemma autA_local_left {p : ℝ × ℝ} {L c : ℝ} (hx0 : p.1 = 0) (hL : 0 < L)
    (hcase : (1 < p.2 ∧ p.2 < Real.goldenRatio ∧ L = 1 ∧ c = 1) ∨
             (0 < p.2 ∧ p.2 < 1 ∧ L = Real.goldenRatio ∧ c = 0)) :
    ∃ δ > 0, ∀ w : ℝ × ℝ, |w.1| < δ → |w.2| < δ →
      autA (goldenExp p w) = goldenExp (autA p) (applyGoldenSL matA w) := by
  have hφ1 := phi_gt_one; have hφmul := phi_mul_sub_one; have hφ2 := phi_lt_two
  set u := Real.goldenRatio * (p.2 - c)
  have hu0 : 0 < u := by rcases hcase with ⟨h1, _, _, rfl⟩ | ⟨h1, _, _, rfl⟩ <;> nlinarith
  have huL : u < L := by rcases hcase with ⟨_, h2, rfl, rfl⟩ | ⟨_, h2, rfl, rfl⟩ <;> nlinarith
  have haut : autA p = (u, p.2) := by
    rw [autA_eq_modWrap]
    rcases hcase with ⟨h1, _, rfl, rfl⟩ | ⟨_, h2, rfl, rfl⟩
    · simp [hx0, not_lt.mpr (le_of_lt h1), u, modWrap_of_Ico zero_lt_one (le_of_lt hu0) huL]
    · have hu' : u = Real.goldenRatio * p.2 := by simp [u]
      rw [hu'] at hu0 huL; simp [hx0, h2, hu', modWrap_of_Ico hL (le_of_lt hu0) huL]
  have haut_int : autA p ∈ GoldenLInterior := by
    rw [haut, mem_goldenLInterior_iff]
    rcases hcase with ⟨h1, h2, rfl, _⟩ | ⟨h1, h2, rfl, _⟩
    · exact ⟨hu0, by linarith, by linarith, h2, Or.inl huL⟩
    · exact ⟨hu0, huL, h1, by linarith, Or.inr h2⟩
  set δy := if p.2 < 1 then 1 - p.2 else p.2 - 1
  have hδy : 0 < δy := by
    rcases hcase with ⟨h1, _, _, _⟩ | ⟨_, h2, _, _⟩ <;> simp [δy, not_lt.mpr, le_of_lt, *]
  refine ⟨min δy (min u (L - u) / 4), by positivity, fun w hw1 hw2 ↦ ?_⟩
  have hwy := abs_lt.mp (lt_of_lt_of_le hw2 (min_le_left _ _))
  have h1 := abs_lt.mp (lt_of_lt_of_le hw1 (min_le_right _ _))
  have h2 := abs_lt.mp (lt_of_lt_of_le hw2 (min_le_right _ _))
  have hwu : 0 < u + (w.1 + Real.goldenRatio * w.2) ∧
      u + (w.1 + Real.goldenRatio * w.2) < L := by
    constructor <;> nlinarith [min_le_left u (L - u), min_le_right u (L - u)]
  rw [goldenExp_of_interior haut_int, haut, applyGoldenSL_matA]
  rcases hcase with ⟨hy1, _, rfl, rfl⟩ | ⟨_, hy1, rfl, rfl⟩
  · have hny : ¬ p.2 + w.2 < 1 := by
      simp only [δy, not_lt.mpr (le_of_lt hy1), ↓reduceIte] at hwy; linarith
    simp only [goldenExp, hx0, hy1, ↓reduceIte]
    split_ifs <;> ext <;> simp only [autA_eq_modWrap, hny, ↓reduceIte]
    · rw [show w.1 + Real.goldenRatio * (p.2 + w.2 - 1) = u + (w.1 + Real.goldenRatio * w.2) by
        simp only [u]; ring, modWrap_of_Ico zero_lt_one (le_of_lt hwu.1) hwu.2]
    · rw [show 1 + w.1 + Real.goldenRatio * (p.2 + w.2 - 1) =
        (u + (w.1 + Real.goldenRatio * w.2)) + 1 by simp only [u]; ring,
        modWrap_add_self zero_lt_one, modWrap_of_Ico zero_lt_one (le_of_lt hwu.1) hwu.2]
  · have hy' : p.2 + w.2 < 1 := by simp only [δy, hy1, ↓reduceIte] at hwy; linarith
    simp only [goldenExp, hx0, not_lt.mpr (le_of_lt hy1), ↓reduceIte]
    split_ifs <;> ext <;> simp only [autA_eq_modWrap, hy', ↓reduceIte]
    · rw [show w.1 + Real.goldenRatio * (p.2 + w.2) = u + (w.1 + Real.goldenRatio * w.2) by
        simp only [u]; ring, modWrap_of_Ico hL (le_of_lt hwu.1) hwu.2]
    · rw [show Real.goldenRatio + w.1 + Real.goldenRatio * (p.2 + w.2) =
        (u + (w.1 + Real.goldenRatio * w.2)) + Real.goldenRatio by simp only [u]; ring,
        modWrap_add_self hL, modWrap_of_Ico hL (le_of_lt hwu.1) hwu.2]

/-- Local equivariance of `autA` with derivative `matA` in `goldenExp` charts. -/
theorem autA_local_exp {p : ℝ × ℝ} (hp : p ∈ GoldenLRegular) :
    ∃ δ > 0, ∀ w : ℝ × ℝ, |w.1| < δ → |w.2| < δ →
      autA (goldenExp p w) = goldenExp (autA p) (applyGoldenSL matA w) := by
  have hφ1 := phi_gt_one; have hφ0 := phi_pos; have hφmul := phi_mul_sub_one; have hφ2 := phi_lt_two
  rcases mem_goldenLRegular_cases hp with hint | ⟨hx0, hy1, hyφ⟩ | ⟨hx0, hy0, hy1⟩ |
      ⟨hx1, hxφ, hy0⟩ | ⟨hx0, hx1, hy0⟩
  · have hint' := hint; rw [mem_goldenLInterior_iff] at hint
    rcases hint with ⟨hx0, hxφ, hy0, hyφ, hlt⟩
    rcases lt_trichotomy p.2 1 with hy1 | hy1 | hy1
    · exact autA_local_strip hφ0 (Or.inl ⟨hy1, rfl, rfl⟩) hint' (by nlinarith) (by nlinarith)
    · have hx1 : p.1 < 1 := hlt.resolve_right (by linarith)
      have haut : autA p = (p.1, 1) := by
        simp [autA_eq_modWrap, hy1, modWrap_of_Ico zero_lt_one (le_of_lt hx0) hx1]
      have haut_int : autA p ∈ GoldenLInterior := by
        rw [haut, mem_goldenLInterior_iff]; exact ⟨hx0, hxφ, zero_lt_one, hφ1, Or.inl hx1⟩
      refine ⟨min p.1 (1 - p.1) / 4, by positivity, fun w hw1 hw2 ↦ ?_⟩
      rw [abs_lt] at hw1 hw2
      have hsum : 0 < p.1 + w.1 + Real.goldenRatio * w.2 ∧
          p.1 + w.1 + Real.goldenRatio * w.2 < 1 := by
        constructor <;> nlinarith [min_le_left p.1 (1 - p.1), min_le_right p.1 (1 - p.1)]
      rw [goldenExp_of_interior hint', goldenExp_of_interior haut_int, haut, applyGoldenSL_matA]
      simp only [autA_eq_modWrap, hy1]
      split_ifs <;> ext
      · rw [show p.1 + w.1 + Real.goldenRatio * (1 + w.2) =
          (p.1 + (w.1 + Real.goldenRatio * w.2)) + Real.goldenRatio by ring,
          modWrap_add_self hφ0, modWrap_of_Ico hφ0 (by linarith) (by linarith)]
      · rfl
      · rw [show p.1 + w.1 + Real.goldenRatio * (1 + w.2 - 1) =
          p.1 + (w.1 + Real.goldenRatio * w.2) by ring,
          modWrap_of_Ico zero_lt_one (by linarith) (by linarith)]
      · rfl
    · have hx1 : p.1 < 1 := hlt.resolve_right (by linarith)
      exact autA_local_strip zero_lt_one (Or.inr ⟨hy1, rfl, rfl⟩) hint'
        (by nlinarith) (by nlinarith)
  · exact autA_local_left hx0 zero_lt_one (Or.inl ⟨hy1, hyφ, rfl, rfl⟩)
  · exact autA_local_left hx0 hφ0 (Or.inr ⟨hy0, hy1, rfl, rfl⟩)
  · have haut : autA p = p := by
      ext <;> simp [autA_eq_modWrap, hy0, modWrap_of_Ico hφ0 (by linarith) hxφ]
    refine ⟨min (min (p.1 - 1) (Real.goldenRatio - p.1)) 1 / 4, by positivity, fun w hw1 hw2 ↦ ?_⟩
    rw [abs_lt] at hw1 hw2
    have hm1 := min_le_left (min (p.1 - 1) (Real.goldenRatio - p.1)) 1
    have hm2 := min_le_right (min (p.1 - 1) (Real.goldenRatio - p.1)) 1
    have hwu : 0 < p.1 + (w.1 + Real.goldenRatio * w.2) ∧
        p.1 + (w.1 + Real.goldenRatio * w.2) < Real.goldenRatio := by
      constructor <;> nlinarith [min_le_left (p.1 - 1) (Real.goldenRatio - p.1),
        min_le_right (p.1 - 1) (Real.goldenRatio - p.1)]
    rw [haut, applyGoldenSL_matA]
    simp only [goldenExp, show p.1 ≠ 0 by linarith, hy0, hx1, ↓reduceIte]
    split_ifs with hw
    · ext <;> simp only [autA_eq_modWrap, show w.2 < 1 by linarith, ↓reduceIte]
      rw [show p.1 + w.1 + Real.goldenRatio * w.2 = p.1 + (w.1 + Real.goldenRatio * w.2) by ring,
        modWrap_of_Ico hφ0 (le_of_lt hwu.1) hwu.2]
    · ext <;> simp only [autA_eq_modWrap, show 1 + w.2 < 1 by linarith, ↓reduceIte]
      rw [show p.1 + w.1 + Real.goldenRatio * (1 + w.2) =
        (p.1 + (w.1 + Real.goldenRatio * w.2)) + Real.goldenRatio by ring,
        modWrap_add_self hφ0, modWrap_of_Ico hφ0 (le_of_lt hwu.1) hwu.2]
  · have haut : autA p = p := by
      ext <;> simp [autA_eq_modWrap, hy0, modWrap_of_Ico hφ0 (le_of_lt hx0) (by linarith)]
    refine ⟨min (min p.1 (1 - p.1)) (Real.goldenRatio - 1) / 4, by positivity, fun w hw1 hw2 ↦ ?_⟩
    rw [abs_lt] at hw1 hw2
    have hm1 := min_le_left (min p.1 (1 - p.1)) (Real.goldenRatio - 1)
    have hm2 := min_le_right (min p.1 (1 - p.1)) (Real.goldenRatio - 1)
    have hsum : 0 < p.1 + (w.1 + Real.goldenRatio * w.2) ∧
        p.1 + (w.1 + Real.goldenRatio * w.2) < 1 := by
      constructor <;> nlinarith [min_le_left p.1 (1 - p.1), min_le_right p.1 (1 - p.1)]
    rw [haut, applyGoldenSL_matA]
    simp only [goldenExp, ne_of_gt hx0, hy0, not_lt.mpr (le_of_lt hx1), ↓reduceIte]
    split_ifs with hw
    · ext <;> simp only [autA_eq_modWrap, show w.2 < 1 by linarith, ↓reduceIte]
      rw [show p.1 + w.1 + Real.goldenRatio * w.2 = p.1 + (w.1 + Real.goldenRatio * w.2) by ring,
        modWrap_of_Ico hφ0 (le_of_lt hsum.1) (by linarith)]
    · ext <;> simp only [autA_eq_modWrap, show ¬ Real.goldenRatio + w.2 < 1 by linarith, ↓reduceIte]
      rw [show p.1 + w.1 + Real.goldenRatio * (Real.goldenRatio + w.2 - 1) =
        (p.1 + (w.1 + Real.goldenRatio * w.2)) + 1 by nlinarith,
        modWrap_add_self zero_lt_one, modWrap_of_Ico zero_lt_one (le_of_lt hsum.1) hsum.2]

/-- `autB` maps `GoldenLRegular` into itself. -/
theorem autB_mapsTo : Set.MapsTo autB GoldenLRegular GoldenLRegular :=
  fun _ hp ↦ swap_mem_goldenLRegular (autA_mapsTo (swap_mem_goldenLRegular hp))

/-- `autB` is injective on `GoldenLRegular`. -/
theorem autB_injOn : Set.InjOn autB GoldenLRegular := fun p hp q hq h ↦ by
  simpa using congrArg Prod.swap (autA_injOn (swap_mem_goldenLRegular hp)
    (swap_mem_goldenLRegular hq) (by simpa [autB] using congrArg Prod.swap h))

/-- Local equivariance of `autB` with derivative `matB` in `goldenExp` charts. -/
theorem autB_local_exp {p : ℝ × ℝ} (hp : p ∈ GoldenLRegular) :
    ∃ δ > 0, ∀ w : ℝ × ℝ, |w.1| < δ → |w.2| < δ →
      autB (goldenExp p w) = goldenExp (autB p) (applyGoldenSL matB w) := by
  obtain ⟨δ, hδ, hloc⟩ := autA_local_exp (swap_mem_goldenLRegular hp)
  refine ⟨δ, hδ, fun w hw1 hw2 ↦ ?_⟩
  have hswap : (applyGoldenSL matA w.swap).swap = applyGoldenSL matB w := by
    ext <;> simp [applyGoldenSL_matA, applyGoldenSL_matB, add_comm]
  rw [autB, ← goldenExp_swap hp w, hloc w.swap hw2 hw1,
    ← goldenExp_swap (autA_mapsTo (swap_mem_goldenLRegular hp)), hswap]; rfl

private lemma autS_snd (p : ℝ × ℝ) : (autS p).2 = p.1 := by unfold autS; split_ifs <;> rfl

/-- `autS` maps `GoldenLRegular` into itself. -/
theorem autS_mapsTo : Set.MapsTo autS GoldenLRegular GoldenLRegular := fun p hp ↦ by
  have hφ1 := phi_gt_one
  rcases goldenLDomain_bounds hp.1 with ⟨hx0, hxφ, hy0, hyφ, hlt⟩
  unfold autS; split_ifs with h0 h1 h2 h3
  · have hx_ne0 : p.1 ≠ 0 := fun h ↦ hp.2 (Or.inl (Prod.ext h h0))
    refine ⟨Or.inr ⟨le_rfl, hφ1, hx0, h1⟩, ?_⟩
    rintro (h | h | h) <;>
      first | linarith [congrArg Prod.fst h] | exact hx_ne0 (congrArg Prod.snd h)
  · have hx1 : 1 < p.1 := lt_of_le_of_ne (le_of_not_gt h1)
      fun h ↦ hp.2 (Or.inr (Or.inl (Prod.ext h.symm h0)))
    refine ⟨Or.inl ⟨le_rfl, zero_lt_one, hx0, hxφ⟩, ?_⟩
    rintro (h | h | h) <;> linarith [congrArg Prod.fst h, congrArg Prod.snd h]
  · have hy_pos : 0 < p.2 := lt_of_le_of_ne hy0 (Ne.symm h0)
    refine ⟨Or.inl ⟨by linarith, by linarith, hx0, hxφ⟩, ?_⟩
    rintro (h | h | h) <;> linarith [congrArg Prod.fst h, congrArg Prod.snd h]
  · have hx_pos : 0 < p.1 := lt_of_le_of_ne hx0 fun h ↦ hp.2 (Or.inr (Or.inr (Prod.ext h.symm h3)))
    have hx1 : p.1 < 1 := hlt.resolve_right (by linarith)
    refine ⟨Or.inl ⟨le_rfl, zero_lt_one, hx0, by linarith⟩, ?_⟩
    rintro (h | h | h) <;> linarith [congrArg Prod.fst h, congrArg Prod.snd h]
  · have hy1 : 1 < p.2 := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h3)
    have hx1 : p.1 < 1 := hlt.resolve_right h2
    refine ⟨Or.inr ⟨by linarith, by linarith, hx0, hx1⟩, ?_⟩
    rintro (h | h | h) <;> linarith [congrArg Prod.fst h, congrArg Prod.snd h]

/-- `autS` is injective on `GoldenLRegular`. -/
theorem autS_injOn : Set.InjOn autS GoldenLRegular := fun p hp q hq h ↦ by
  have hx : p.1 = q.1 := by rw [← autS_snd p, ← autS_snd q, h]
  have hf := congrArg Prod.fst h
  rcases goldenLDomain_bounds hp.1 with ⟨_, _, hpy0, hpyφ, hplt⟩
  rcases goldenLDomain_bounds hq.1 with ⟨_, _, hqy0, hqyφ, hqlt⟩
  refine Prod.ext hx ?_; unfold autS at hf
  split_ifs at hf <;> simp only at hf <;> (try linarith) <;>
    (try (have := hplt.resolve_right (by linarith); linarith));
    (have := hqlt.resolve_right (by linarith); linarith)

private lemma autS_of_Ioo {x y : ℝ} (h0 : 0 < y) (h1 : y < 1) : autS (x, y) = (1 - y, x) := by
  simp [autS, ne_of_gt h0, h1]

private lemma autS_of_Ioo_hi {x y : ℝ} (h1 : 1 < y) :
    autS (x, y) = (Real.goldenRatio + 1 - y, x) := by
  simp [autS, show y ≠ 0 by linarith, not_lt.mpr (le_of_lt h1), ne_of_gt h1]

/-- Local equivariance of `autS` with derivative `matS` in `goldenExp` charts. -/
theorem autS_local_exp {p : ℝ × ℝ} (hp : p ∈ GoldenLRegular) :
    ∃ δ > 0, ∀ w : ℝ × ℝ, |w.1| < δ → |w.2| < δ →
      autS (goldenExp p w) = goldenExp (autS p) (applyGoldenSL matS w) := by
  have hφ1 := phi_gt_one
  rcases mem_goldenLRegular_cases hp with hint | ⟨hx0, hy1, hyφ⟩ | ⟨hx0, hy0, hy1⟩ |
      ⟨hx1, hxφ, hy0⟩ | ⟨hx0, hx1, hy0⟩
  · have hint' := hint; rw [mem_goldenLInterior_iff] at hint
    rcases hint with ⟨hx0, hxφ, hy0, hyφ, hlt⟩
    rcases lt_trichotomy p.2 1 with hy1 | hy1 | hy1
    · have haut : autS p = (1 - p.2, p.1) := autS_of_Ioo hy0 hy1
      have haut_int : autS p ∈ GoldenLInterior := by
        rw [haut, mem_goldenLInterior_iff]
        exact ⟨by linarith, by linarith, hx0, hxφ, Or.inl (by linarith)⟩
      refine ⟨min p.2 (1 - p.2), by positivity, fun w _ hw2 ↦ ?_⟩
      rw [abs_lt] at hw2; rw [goldenExp_of_interior hint', goldenExp_of_interior haut_int, haut,
        applyGoldenSL_matS, autS_of_Ioo (by linarith [min_le_left p.2 (1 - p.2)])
          (by linarith [min_le_right p.2 (1 - p.2)])]; ext <;> ring
    · have hx1 : p.1 < 1 := hlt.resolve_right (by linarith)
      have haut : autS p = (0, p.1) := by simp [autS, hy1]
      refine ⟨min (Real.goldenRatio - 1) 1 / 2, by positivity, fun w _ hw2 ↦ ?_⟩
      rw [abs_lt] at hw2; rw [goldenExp_of_interior hint', haut, applyGoldenSL_matS]
      simp only [goldenExp, not_lt.mpr (le_of_lt hx1), ↓reduceIte, hy1]
      rcases lt_trichotomy w.2 0 with hw | hw | hw
      · rw [autS_of_Ioo (by linarith [min_le_right (Real.goldenRatio - 1) 1]) (by linarith)]
        simp only [show 0 ≤ -w.2 by linarith, ↓reduceIte]; ext <;> ring
      · simp [autS, hw]
      · rw [autS_of_Ioo_hi (by linarith)]
        simp only [show ¬ 0 ≤ -w.2 by linarith, ↓reduceIte]; ext <;> ring
    · have hx1 : p.1 < 1 := hlt.resolve_right (by linarith)
      have haut : autS p = (Real.goldenRatio + 1 - p.2, p.1) := autS_of_Ioo_hi hy1
      have haut_int : autS p ∈ GoldenLInterior := by
        rw [haut, mem_goldenLInterior_iff]
        exact ⟨by linarith, by linarith, hx0, by linarith, Or.inr hx1⟩
      refine ⟨min (p.2 - 1) (Real.goldenRatio - p.2), by positivity, fun w _ hw2 ↦ ?_⟩
      rw [abs_lt] at hw2; rw [goldenExp_of_interior hint', goldenExp_of_interior haut_int, haut,
        applyGoldenSL_matS,
        autS_of_Ioo_hi (by linarith [min_le_left (p.2 - 1) (Real.goldenRatio - p.2)])]
      ext <;> ring
  · have haut : autS p = (Real.goldenRatio + 1 - p.2, 0) := by rw [← hx0]; exact autS_of_Ioo_hi hy1
    refine ⟨min (p.2 - 1) (Real.goldenRatio - p.2), by positivity, fun w _ hw2 ↦ ?_⟩
    rw [abs_lt] at hw2; rw [haut, applyGoldenSL_matS]
    simp only [goldenExp, hx0, hy1, show Real.goldenRatio + 1 - p.2 ≠ 0 by linarith,
      show 1 < Real.goldenRatio + 1 - p.2 by linarith, ↓reduceIte]
    have hgt1 : 1 < p.2 + w.2 := by linarith [min_le_left (p.2 - 1) (Real.goldenRatio - p.2)]
    split_ifs <;> rw [autS_of_Ioo_hi hgt1] <;> ext <;> ring
  · have haut : autS p = (1 - p.2, 0) := by rw [← hx0]; exact autS_of_Ioo hy0 hy1
    refine ⟨min p.2 (1 - p.2), by positivity, fun w _ hw2 ↦ ?_⟩
    rw [abs_lt] at hw2; rw [haut, applyGoldenSL_matS]
    simp only [goldenExp, hx0, not_lt.mpr (le_of_lt hy1), show 1 - p.2 ≠ 0 by linarith,
      show ¬ 1 < 1 - p.2 by linarith, ↓reduceIte]
    split_ifs <;> rw [autS_of_Ioo (by linarith [min_le_left p.2 (1 - p.2)])
      (by linarith [min_le_right p.2 (1 - p.2)])] <;> ext <;> ring
  · have haut : autS p = (0, p.1) := by simp [autS, hy0, not_lt.mpr (le_of_lt hx1)]
    refine ⟨min (p.1 - 1) (1 / 2), by positivity, fun w hw1 hw2 ↦ ?_⟩
    rw [abs_lt] at hw1 hw2; rw [haut, applyGoldenSL_matS]
    simp only [goldenExp, show p.1 ≠ 0 by linarith, hy0, hx1, ↓reduceIte]
    have hwx : 1 < p.1 + w.1 := by linarith [min_le_left (p.1 - 1) (1 / 2)]
    rcases lt_trichotomy w.2 0 with hw | hw | hw
    · simp only [show ¬ 0 ≤ w.2 by linarith, show 0 ≤ -w.2 by linarith, ↓reduceIte]
      rw [autS_of_Ioo (by linarith [min_le_right (p.1 - 1) (1 / 2)]) (by linarith)]; ext <;> ring
    · simp [autS, hw, not_lt.mpr (le_of_lt hwx)]
    · simp only [show 0 ≤ w.2 by linarith, show ¬ 0 ≤ -w.2 by linarith, ↓reduceIte]
      rw [autS_of_Ioo hw (by linarith [min_le_right (p.1 - 1) (1 / 2)])]; ext <;> ring
  · have haut : autS p = (1, p.1) := by simp [autS, hy0, hx1]
    have haut_int : autS p ∈ GoldenLInterior := by
      rw [haut, mem_goldenLInterior_iff]; exact ⟨zero_lt_one, hφ1, hx0, by linarith, Or.inr hx1⟩
    refine ⟨min (min p.1 (1 - p.1)) (Real.goldenRatio - 1) / 2, by positivity, fun w hw1 hw2 ↦ ?_⟩
    rw [abs_lt] at hw1 hw2; have hm2 := min_le_right (min p.1 (1 - p.1)) (Real.goldenRatio - 1)
    have hwx : p.1 + w.1 < 1 := by
      linarith [min_le_right p.1 (1 - p.1), min_le_left (min p.1 (1 - p.1)) (Real.goldenRatio - 1)]
    rw [goldenExp_of_interior haut_int, haut, applyGoldenSL_matS]
    simp only [goldenExp, ne_of_gt hx0, hy0, not_lt.mpr (le_of_lt hx1), ↓reduceIte]
    rcases lt_trichotomy w.2 0 with hw | hw | hw
    · simp only [show ¬ 0 ≤ w.2 by linarith, ↓reduceIte]
      rw [autS_of_Ioo_hi (by linarith)]; ext <;> ring
    · simp [autS, hw, hwx]
    · simp only [show 0 ≤ w.2 by linarith, ↓reduceIte]
      rw [autS_of_Ioo hw (by linarith [phi_lt_two])]; ext <;> ring

/-- A primitive period-`1` unit-velocity closed geodesic on the Golden L with velocity `v`. -/
def IsUnitVelocityGeodesic (v : ℝ × ℝ) (curve : ℝ → ℝ × ℝ) : Prop :=
  (∀ t, curve t ∈ GoldenLRegular) ∧ (∀ t, curve (t + 1) = curve t) ∧
  Set.InjOn curve (Set.Ico 0 1) ∧
  (∀ t, ∃ δ > 0, ∀ h : ℝ, |h| < δ → curve (t + h) = goldenExp (curve t) (h * v.1, h * v.2))

/-- The base vertical closed geodesic on the Golden L with velocity `(0, 1)`. -/
noncomputable def baseGeodesicCurve (t : ℝ) : ℝ × ℝ := ((1 + Real.goldenRatio) / 2, Int.fract t)

/-- `baseGeodesicCurve` is a primitive period-`1` unit-velocity geodesic with velocity `(0, 1)`. -/
theorem baseGeodesicCurve_isUnitVelocityGeodesic :
    IsUnitVelocityGeodesic (0, 1) baseGeodesicCurve := by
  have hφ1 := phi_gt_one
  have hx1 : 1 < (1 + Real.goldenRatio) / 2 := by linarith
  have hxφ : (1 + Real.goldenRatio) / 2 < Real.goldenRatio := by linarith
  refine ⟨fun t ↦ ⟨Or.inr ⟨le_of_lt hx1, hxφ, Int.fract_nonneg t, Int.fract_lt_one t⟩,
      by rintro (h | h | h) <;> simp [baseGeodesicCurve] at h <;> linarith⟩,
    fun t ↦ by simp [baseGeodesicCurve],
    fun t₁ ht₁ t₂ ht₂ h ↦ by
      simpa [baseGeodesicCurve, Int.fract_eq_self.mpr ht₁, Int.fract_eq_self.mpr ht₂] using
        congrArg Prod.snd h,
    fun t ↦ ?_⟩
  by_cases hy0 : Int.fract t = 0
  · refine ⟨1 / 2, by norm_num, fun h hh ↦ ?_⟩
    rw [abs_lt] at hh
    have hfr : Int.fract (t + h) = Int.fract h := by
      rw [show t = (⌊t⌋ : ℝ) by linarith [Int.fract_add_floor t], add_comm, Int.fract_add_intCast]
    simp only [baseGeodesicCurve, hfr, hy0, goldenExp, show (1 + Real.goldenRatio) / 2 ≠ 0 by
      linarith, hx1, ↓reduceIte, mul_zero, mul_one, add_zero]
    split_ifs with h0
    · rw [Int.fract_eq_self.mpr ⟨h0, by linarith⟩]
    · conv_lhs => rw [show h = (1 + h) + (-1 : ℤ) by push_cast; ring]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  · have hypos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm hy0)
    have hy1 : Int.fract t < 1 := Int.fract_lt_one t
    refine ⟨min (Int.fract t) (1 - Int.fract t), by positivity, fun h hh ↦ ?_⟩
    rw [abs_lt] at hh
    have hfr : Int.fract (t + h) = Int.fract t + h := by
      rw [show t + h = (Int.fract t + h) + (⌊t⌋ : ℤ) by linarith [Int.fract_add_floor t],
        Int.fract_add_intCast, Int.fract_eq_self.mpr
          ⟨by linarith [min_le_left (Int.fract t) (1 - Int.fract t)],
           by linarith [min_le_right (Int.fract t) (1 - Int.fract t)]⟩]
    simp [baseGeodesicCurve, hfr, goldenExp, show (1 + Real.goldenRatio) / 2 ≠ 0 by linarith, hy0]

/-- Any regular injective piecewise-affine map with constant local derivative `M ∈ SL₂(ℤ[φ])`
transports unit-velocity geodesics of velocity `v` to velocity `applyGoldenSL M v`. -/
theorem IsUnitVelocityGeodesic.comp_affine {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) {f : ℝ × ℝ → ℝ × ℝ} {M : GoldenSL}
    (hf_mem : Set.MapsTo f GoldenLRegular GoldenLRegular) (hf_inj : Set.InjOn f GoldenLRegular)
    (hf_loc : ∀ p ∈ GoldenLRegular, ∃ δ > 0, ∀ w : ℝ × ℝ, |w.1| < δ → |w.2| < δ →
      f (goldenExp p w) = goldenExp (f p) (applyGoldenSL M w)) :
    IsUnitVelocityGeodesic (applyGoldenSL M v) (f ∘ curve) := by
  rcases hc with ⟨hmem, hper, hinj, hloc⟩
  refine ⟨fun t ↦ hf_mem (hmem t), fun t ↦ by simp [hper t],
    fun t₁ ht₁ t₂ ht₂ h ↦ hinj ht₁ ht₂ (hf_inj (hmem t₁) (hmem t₂) h), fun t ↦ ?_⟩
  obtain ⟨ε, hε, hcurve⟩ := hloc t; obtain ⟨δ, hδ, hf⟩ := hf_loc (curve t) (hmem t)
  set Mv := |v.1| + |v.2| + 1
  refine ⟨min ε (δ / Mv), by positivity, fun h hh ↦ ?_⟩
  have hhδ : |h| * Mv < δ := (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hh (min_le_right _ _))
  simp only [Function.comp_apply]
  rw [hcurve h (lt_of_lt_of_le hh (min_le_left _ _)),
    hf _ (by rw [abs_mul]; nlinarith [abs_nonneg h, abs_nonneg v.1, abs_nonneg v.2])
      (by rw [abs_mul]; nlinarith [abs_nonneg h, abs_nonneg v.1, abs_nonneg v.2]),
    applyGoldenSL_smul]

/-- `autA` transports geodesics of velocity `v` to velocity `matA · v`. -/
theorem autA_preserves_geodesic {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) :
    IsUnitVelocityGeodesic (applyGoldenSL matA v) (autA ∘ curve) :=
  hc.comp_affine autA_mapsTo autA_injOn (fun _ hp ↦ autA_local_exp hp)

/-- `autB` transports geodesics of velocity `v` to velocity `matB · v`. -/
theorem autB_preserves_geodesic {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) :
    IsUnitVelocityGeodesic (applyGoldenSL matB v) (autB ∘ curve) :=
  hc.comp_affine autB_mapsTo autB_injOn (fun _ hp ↦ autB_local_exp hp)

/-- `autS` transports geodesics of velocity `v` to velocity `matS · v`. -/
theorem autS_preserves_geodesic {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) :
    IsUnitVelocityGeodesic (applyGoldenSL matS v) (autS ∘ curve) :=
  hc.comp_affine autS_mapsTo autS_injOn (fun _ hp ↦ autS_local_exp hp)

/-- `autC` transports geodesics of velocity `v` to velocity `matC · v`. -/
theorem autC_preserves_geodesic {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) :
    IsUnitVelocityGeodesic (applyGoldenSL matC v) (autC ∘ curve) := by
  have h := autA_preserves_geodesic (autS_preserves_geodesic (autA_preserves_geodesic hc))
  rwa [← applyGoldenSL_mul, ← applyGoldenSL_mul, matA_mul_matS_mul_matA] at h

private lemma matS_cube_eq_inv : matS * matS * matS = matS⁻¹ := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two]

/-- `autD` transports geodesics of velocity `v` to velocity `matD · v`. -/
theorem autD_preserves_geodesic {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) :
    IsUnitVelocityGeodesic (applyGoldenSL matD v) (autD ∘ curve) := by
  have h := autB_preserves_geodesic (autS_preserves_geodesic
    (autS_preserves_geodesic (autS_preserves_geodesic (autB_preserves_geodesic hc))))
  have hm : matB * matS * matS * matS * matB = matD := by
    rw [show matB * matS * matS * matS * matB = matB * (matS * matS * matS) * matB by group,
      matS_cube_eq_inv, matB_mul_matS_inv_mul_matB]
  rwa [← applyGoldenSL_mul, ← applyGoldenSL_mul, ← applyGoldenSL_mul, ← applyGoldenSL_mul, hm] at h

/-- Every `γ ∈ heckeSemigroup` produces a primitive closed geodesic on the Golden L with velocity
vector `γ · (0, 1)ᵀ`. -/
theorem exists_geodesic_of_mem_heckeSemigroup {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup) :
    ∃ curve : ℝ → ℝ × ℝ,
      IsUnitVelocityGeodesic (goldenToReal (orbitVec γ 0), goldenToReal (orbitVec γ 1)) curve := by
  rw [← applyGoldenSL_orbitVec]
  suffices ∀ {v : ℝ × ℝ} {c : ℝ → ℝ × ℝ}, IsUnitVelocityGeodesic v c →
      ∃ c', IsUnitVelocityGeodesic (applyGoldenSL γ v) c' from
    this baseGeodesicCurve_isUnitVelocityGeodesic
  induction hγ using Submonoid.closure_induction with
  | mem x hx =>
    intro _ c hc; rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨autA ∘ c, autA_preserves_geodesic hc⟩
    · exact ⟨autB ∘ c, autB_preserves_geodesic hc⟩
    · exact ⟨autC ∘ c, autC_preserves_geodesic hc⟩
    · exact ⟨autD ∘ c, autD_preserves_geodesic hc⟩
  | one => exact fun hc ↦ ⟨_, by simpa using hc⟩
  | mul x y _ _ ihx ihy =>
    intro _ _ hc; obtain ⟨_, hc₁⟩ := ihy hc; obtain ⟨c₂, hc₂⟩ := ihx hc₁
    exact ⟨c₂, by rwa [applyGoldenSL_mul]⟩

end Papers.arxiv_2409_10682
