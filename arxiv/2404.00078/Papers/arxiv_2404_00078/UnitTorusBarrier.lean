module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unit Torus with an Internal One-Sided Vertical Barrier

This module formalizes the unit torus `[0, 1)²` modified by a single internal one-sided vertical
barrier `B ⊆ [0, 1)` at horizontal coordinate `barrierX ∈ (0, 1)` jumping to `{0} × B` on the
left vertical edge (Section 3, Figure 13 of `arXiv:2404.00078`, J. Beck, W. W. L. Chen, Y. Yang):

- `UnitTorusBarrierSystem`: system structure on `[0, 1)²` with `barrierX ∈ (0, 1)` and
  `IsFiniteIntervalUnion barrierSet`.
- `UnitTorusBarrierSystem.flowFromZero`, `UnitTorusBarrierSystem.flowHoriz`,
  `UnitTorusBarrierSystem.flow`: horizontal and arc-length dissipative semiflows satisfying the
  exact semigroup law (`flowHoriz_add`, `flow_add`), barrier avoidance (`flowHoriz_ne_barrier`),
  and backward-strip exclusion (`flowHoriz_ne_strip_of_gt`).
- `UnitTorusBarrierSystem.unitTorusBall`, `UnitTorusBarrierSystem.IsOpenSet`,
  `UnitTorusBarrierSystem.IsWanderingPoint`, `UnitTorusBarrierSystem.transientSet`,
  `UnitTorusBarrierSystem.recurrentSet`: flat-torus surface topology and Birkhoff wandering /
  recurrent partition, including the Euclidean open-subset criterion
  `UnitTorusBarrierSystem.isOpenSet_of_isOpen_Ioo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00078

open Set

/-- Unit torus `[0, 1)²` modified by a vertical one-sided barrier `B ⊆ [0, 1)` at horizontal
coordinate `barrierX ∈ (0, 1)` jumping to `A = {0} × B` on the left vertical edge (Figure 13). -/
structure UnitTorusBarrierSystem where
  /-- Horizontal coordinate `x_B ∈ (0, 1)` of the internal one-sided vertical barrier. -/
  barrierX : ℝ
  /-- `0 < barrierX`. -/
  barrierX_pos : 0 < barrierX
  /-- `barrierX < 1`. -/
  barrierX_lt_one : barrierX < 1
  /-- Vertical cross-section `B ⊆ [0, 1)` of the one-sided barrier. -/
  barrierSet : Set ℝ
  /-- `B` is a finite union of vertical intervals in `[0, 1)`. -/
  barrierFiniteUnion : IsFiniteIntervalUnion barrierSet

namespace UnitTorusBarrierSystem

lemma fract_fract_add_local {a b : ℝ} :
    Int.fract (Int.fract a + b) = Int.fract (a + b) := by
  have h : Int.fract a + b = a + b + ((-⌊a⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
  rw [h, Int.fract_add_intCast]

/-- Fuel-bounded horizontal semiflow starting from `(0, y)` on the left vertical edge of `[0, 1)²`.
Each recursive step reduces the remaining horizontal displacement `h` by at least `U.barrierX`. -/
@[expose]
noncomputable def flowFromZeroAux (U : UnitTorusBarrierSystem) (α : ℝ) : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, h, y => (Int.fract h, Int.fract (y + α * h))
  | fuel + 1, h, y =>
    if h < U.barrierX then
      (h, Int.fract (y + α * h))
    else if @ite _ (Int.fract (y + α * U.barrierX) ∈ U.barrierSet) (Classical.propDecidable _)
        true false then
      flowFromZeroAux U α fuel (h - U.barrierX) (Int.fract (y + α * U.barrierX))
    else if h < 1 then
      (h, Int.fract (y + α * h))
    else
      flowFromZeroAux U α fuel (h - 1) (Int.fract (y + α))

lemma flowFromZeroAux_succ (U : UnitTorusBarrierSystem) (α : ℝ) (fuel : ℕ) (h y : ℝ) :
    U.flowFromZeroAux α (fuel + 1) h y =
      if h < U.barrierX then
        (h, Int.fract (y + α * h))
      else by
        classical
        exact
          if Int.fract (y + α * U.barrierX) ∈ U.barrierSet then
            U.flowFromZeroAux α fuel (h - U.barrierX) (Int.fract (y + α * U.barrierX))
          else if h < 1 then
            (h, Int.fract (y + α * h))
          else
            U.flowFromZeroAux α fuel (h - 1) (Int.fract (y + α)) := by
  classical
  dsimp only [flowFromZeroAux]
  by_cases h1 : h < U.barrierX
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    split_ifs with h2 h3 <;> simp_all

private lemma flowFromZeroAux_congr_fuel (U : UnitTorusBarrierSystem) (α : ℝ) :
    ∀ (m₁ m₂ : ℕ) {h y : ℝ}, 0 ≤ h → h < (m₁ : ℝ) * U.barrierX → h < (m₂ : ℝ) * U.barrierX →
      U.flowFromZeroAux α m₁ h y = U.flowFromZeroAux α m₂ h y
  | 0, _, _, _, _, hm1, _ => by simp only [Nat.cast_zero, zero_mul] at hm1; linarith
  | _, 0, _, _, _, _, hm2 => by simp only [Nat.cast_zero, zero_mul] at hm2; linarith
  | m₁ + 1, m₂ + 1, h, y, _, hm1, hm2 => by
    classical
    rw [flowFromZeroAux_succ, flowFromZeroAux_succ]
    split_ifs with hlt hmem hlt1
    · rfl
    · exact flowFromZeroAux_congr_fuel U α m₁ m₂ (by linarith)
        (by push_cast at hm1; linarith) (by push_cast at hm2; linarith)
    · rfl
    · exact flowFromZeroAux_congr_fuel U α m₁ m₂ (by linarith)
        (by push_cast at hm1; linarith [U.barrierX_lt_one])
        (by push_cast at hm2; linarith [U.barrierX_lt_one])

/-- Left-edge horizontal semiflow on `U` starting from `(0, y)` for horizontal displacement `h ≥ 0`.
-/
@[expose]
noncomputable def flowFromZero (U : UnitTorusBarrierSystem) (α h y : ℝ) : ℝ × ℝ :=
  U.flowFromZeroAux α (⌊h / U.barrierX⌋₊ + 1) h y

lemma lt_fuel_mul_barrierX (U : UnitTorusBarrierSystem) (h : ℝ) :
    h < ((⌊h / U.barrierX⌋₊ + 1 : ℕ) : ℝ) * U.barrierX :=
  (div_lt_iff₀ U.barrierX_pos).mp (by push_cast; exact Nat.lt_floor_add_one _)

lemma flowFromZero_eq_aux (U : UnitTorusBarrierSystem) (α : ℝ) {m : ℕ} {h y : ℝ}
    (hh : 0 ≤ h) (hm : h < (m : ℝ) * U.barrierX) :
    U.flowFromZero α h y = U.flowFromZeroAux α m h y :=
  flowFromZeroAux_congr_fuel U α _ m hh (lt_fuel_mul_barrierX U h) hm

lemma flowFromZero_unfold (U : UnitTorusBarrierSystem) (α : ℝ) {h : ℝ} (_hh : 0 ≤ h) (y : ℝ) :
    U.flowFromZero α h y =
      if h < U.barrierX then
        (h, Int.fract (y + α * h))
      else by
        classical
        exact
          if Int.fract (y + α * U.barrierX) ∈ U.barrierSet then
            U.flowFromZero α (h - U.barrierX) (Int.fract (y + α * U.barrierX))
          else if h < 1 then
            (h, Int.fract (y + α * h))
          else
            U.flowFromZero α (h - 1) (Int.fract (y + α)) := by
  classical
  have hm := lt_fuel_mul_barrierX U h
  rw [flowFromZero, flowFromZeroAux_succ]
  split_ifs with hltB hmem hlt1
  · rfl
  · exact (flowFromZero_eq_aux U α (by linarith) (by push_cast at hm; linarith)).symm
  · rfl
  · exact (flowFromZero_eq_aux U α (by linarith)
      (by push_cast at hm; linarith [U.barrierX_lt_one])).symm

/-- Horizontal semiflow on `[0, 1)²` for `U : UnitTorusBarrierSystem` with slope `α` and
horizontal displacement `h ≥ 0`. -/
@[expose]
noncomputable def flowHoriz (U : UnitTorusBarrierSystem) (α h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  by classical
     exact
       if p.1 < U.barrierX then
         if p.1 + h < U.barrierX then
           (p.1 + h, Int.fract (p.2 + α * h))
         else if Int.fract (p.2 + α * (U.barrierX - p.1)) ∈ U.barrierSet then
           U.flowFromZero α (h - (U.barrierX - p.1)) (Int.fract (p.2 + α * (U.barrierX - p.1)))
         else if p.1 + h < 1 then
           (p.1 + h, Int.fract (p.2 + α * h))
         else
           U.flowFromZero α (h - (1 - p.1)) (Int.fract (p.2 + α * (1 - p.1)))
       else
         if p.1 + h < 1 then
           (p.1 + h, Int.fract (p.2 + α * h))
         else
           U.flowFromZero α (h - (1 - p.1)) (Int.fract (p.2 + α * (1 - p.1)))

lemma flowHoriz_def (U : UnitTorusBarrierSystem) (α h : ℝ) (p : ℝ × ℝ) :
    U.flowHoriz α h p =
      by classical
         exact
           if p.1 < U.barrierX then
             if p.1 + h < U.barrierX then
               (p.1 + h, Int.fract (p.2 + α * h))
             else if Int.fract (p.2 + α * (U.barrierX - p.1)) ∈ U.barrierSet then
               U.flowFromZero α (h - (U.barrierX - p.1))
                 (Int.fract (p.2 + α * (U.barrierX - p.1)))
             else if p.1 + h < 1 then
               (p.1 + h, Int.fract (p.2 + α * h))
             else
               U.flowFromZero α (h - (1 - p.1)) (Int.fract (p.2 + α * (1 - p.1)))
           else
             if p.1 + h < 1 then
               (p.1 + h, Int.fract (p.2 + α * h))
             else
               U.flowFromZero α (h - (1 - p.1)) (Int.fract (p.2 + α * (1 - p.1))) := rfl

/-- Unit-speed continuous-time dissipative semiflow `T_α^{(t)}` on `U` at Euclidean arc-length
time `t ≥ 0` (horizontal displacement `t / √(1 + α²)`). -/
@[expose]
noncomputable def flow (U : UnitTorusBarrierSystem) (α t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  U.flowHoriz α (t / √(1 + α ^ 2)) p

lemma flow_def (U : UnitTorusBarrierSystem) (α t : ℝ) (p : ℝ × ℝ) :
    U.flow α t p = U.flowHoriz α (t / √(1 + α ^ 2)) p := rfl

lemma flowHoriz_zero_fst (U : UnitTorusBarrierSystem) (α : ℝ) {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    U.flowHoriz α h (0, y) = U.flowFromZero α h y := by
  classical
  rw [flowHoriz_def, flowFromZero_unfold U α hh y]
  simp only [U.barrierX_pos, ↓reduceIte, zero_add, sub_zero, mul_one]

lemma flowFromZero_mem_unitSquare (U : UnitTorusBarrierSystem) (α : ℝ) :
    ∀ (m : ℕ) {h y : ℝ}, 0 ≤ h → h < (m : ℝ) * U.barrierX →
      U.flowFromZeroAux α m h y ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
  intro m
  induction m with
  | zero =>
    intro h y hh hm
    simp only [Nat.cast_zero, zero_mul] at hm
    linarith
  | succ m ih =>
    intro h y hh hm
    classical
    rw [flowFromZeroAux_succ]
    split_ifs with hlt _ hlt1
    · exact ⟨⟨hh, hlt.trans U.barrierX_lt_one⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
    · exact ih (by linarith) (by push_cast at hm; linarith)
    · exact ⟨⟨hh, hlt1⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
    · exact ih (by linarith) (by push_cast at hm; linarith [U.barrierX_lt_one])

lemma flowHoriz_mem_unitSquare (U : UnitTorusBarrierSystem) (α : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {p : ℝ × ℝ} (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :
    U.flowHoriz α h p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
  classical
  have haux : ∀ {s y : ℝ}, 0 ≤ s → U.flowFromZero α s y ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
    fun {s y} hs ↦ flowFromZero_mem_unitSquare U α _ hs (lt_fuel_mul_barrierX U s)
  rw [flowHoriz_def]
  split_ifs with hu h1 hmem h2 h3
  · exact ⟨⟨by linarith [hp.1.1], h1.trans U.barrierX_lt_one⟩,
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  · exact haux (by linarith)
  · exact ⟨⟨by linarith [hp.1.1], h2⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  · exact haux (by linarith)
  · exact ⟨⟨by linarith [hp.1.1], h3⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  · exact haux (by linarith)

private lemma flowHoriz_add_fromZero (U : UnitTorusBarrierSystem) (α : ℝ) :
    ∀ (m : ℕ) {h₁ h₂ y : ℝ}, 0 ≤ h₁ → 0 ≤ h₂ → h₁ < (m : ℝ) * U.barrierX →
      U.flowHoriz α h₂ (U.flowFromZeroAux α m h₁ y) = U.flowFromZero α (h₁ + h₂) y
  | 0, _, _, _, _, _, hm => by simp only [Nat.cast_zero, zero_mul] at hm; linarith
  | m + 1, h₁, h₂, y, hh₁, hh₂, hm => by
    classical
    rw [flowFromZeroAux_succ]
    split_ifs with hltB hmem hlt1
    · rw [flowHoriz_def, flowFromZero_unfold U α (add_nonneg hh₁ hh₂) y]
      dsimp only
      have hringB : y + α * h₁ + α * (U.barrierX - h₁) = y + α * U.barrierX := by ring
      have hring1 : y + α * h₁ + α * (1 - h₁) = y + α := by ring
      have hringH : y + α * h₁ + α * h₂ = y + α * (h₁ + h₂) := by ring
      simp only [hltB, ↓reduceIte, fract_fract_add_local, hringB, hring1, hringH]
      split_ifs <;> first | rfl | (congr 1; ring)
    · rw [flowHoriz_add_fromZero U α m (by linarith) hh₂ (by push_cast at hm; linarith),
        flowFromZero_unfold U α (add_nonneg hh₁ hh₂) y]
      simp only [show ¬ (h₁ + h₂ < U.barrierX) by linarith, ↓reduceIte, hmem]
      congr 1; ring
    · rw [flowHoriz_def, flowFromZero_unfold U α (add_nonneg hh₁ hh₂) y]
      dsimp only
      have hring1 : y + α * h₁ + α * (1 - h₁) = y + α := by ring
      have hringH : y + α * h₁ + α * h₂ = y + α * (h₁ + h₂) := by ring
      simp only [hltB, ↓reduceIte, show ¬ (h₁ + h₂ < U.barrierX) by linarith, hmem,
        fract_fract_add_local, hring1, hringH]
      split_ifs <;> first | rfl | (congr 1; ring)
    · rw [flowHoriz_add_fromZero U α m (by linarith) hh₂
        (by push_cast at hm; linarith [U.barrierX_lt_one]),
        flowFromZero_unfold U α (add_nonneg hh₁ hh₂) y]
      simp only [show ¬ (h₁ + h₂ < U.barrierX) by linarith [U.barrierX_lt_one], ↓reduceIte, hmem,
        show ¬ (h₁ + h₂ < 1) by linarith]
      congr 1; ring

/-- Exact semigroup property for `U.flowHoriz α` on `[0, 1)²` for `h₁, h₂ ≥ 0`. -/
theorem flowHoriz_add (U : UnitTorusBarrierSystem) (α : ℝ) {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁)
    (hh₂ : 0 ≤ h₂) {p : ℝ × ℝ} :
    U.flowHoriz α h₂ (U.flowHoriz α h₁ p) = U.flowHoriz α (h₁ + h₂) p := by
  classical
  have hfz : ∀ {s y : ℝ}, 0 ≤ s → U.flowHoriz α h₂ (U.flowFromZero α s y) =
      U.flowFromZero α (s + h₂) y := fun {s y} hs ↦
    flowHoriz_add_fromZero U α _ hs hh₂ (lt_fuel_mul_barrierX U s)
  rcases p with ⟨u, v⟩
  conv_lhs => rw [flowHoriz_def (p := (u, v))]
  conv_rhs => rw [flowHoriz_def (p := (u, v))]
  dsimp only
  by_cases hu : u < U.barrierX
  · simp only [hu, ↓reduceIte]
    by_cases h1 : u + h₁ < U.barrierX
    · simp only [h1, ↓reduceIte, flowHoriz_def]
      have hringB : v + α * h₁ + α * (U.barrierX - (u + h₁)) = v + α * (U.barrierX - u) := by
        ring
      have hring1 : v + α * h₁ + α * (1 - (u + h₁)) = v + α * (1 - u) := by ring
      have hringH : v + α * h₁ + α * h₂ = v + α * (h₁ + h₂) := by ring
      have hadd_eq : u + h₁ + h₂ = u + (h₁ + h₂) := by ring
      simp only [fract_fract_add_local, hringB, hring1, hringH, hadd_eq]
      split_ifs <;> first | rfl | (congr 1; ring)
    · simp only [h1, ↓reduceIte, show ¬ (u + (h₁ + h₂) < U.barrierX) by linarith]
      by_cases hmem : Int.fract (v + α * (U.barrierX - u)) ∈ U.barrierSet
      · simp only [hmem, ↓reduceIte]
        rw [hfz (by linarith)]
        congr 1; ring
      · simp only [hmem, ↓reduceIte]
        by_cases h2 : u + h₁ < 1
        · simp only [h2, ↓reduceIte, flowHoriz_def, h1]
          have hring1 : v + α * h₁ + α * (1 - (u + h₁)) = v + α * (1 - u) := by ring
          have hringH : v + α * h₁ + α * h₂ = v + α * (h₁ + h₂) := by ring
          have hadd_eq : u + h₁ + h₂ = u + (h₁ + h₂) := by ring
          simp only [fract_fract_add_local, hring1, hringH, hadd_eq]
          split_ifs <;> first | rfl | (congr 1; ring)
        · simp only [h2, ↓reduceIte, show ¬ (u + (h₁ + h₂) < 1) by linarith]
          rw [hfz (by linarith)]
          congr 1; ring
  · simp only [hu, ↓reduceIte]
    by_cases h3 : u + h₁ < 1
    · simp only [h3, ↓reduceIte, flowHoriz_def,
        show ¬ (u + h₁ < U.barrierX) by linarith]
      have hring1 : v + α * h₁ + α * (1 - (u + h₁)) = v + α * (1 - u) := by ring
      have hringH : v + α * h₁ + α * h₂ = v + α * (h₁ + h₂) := by ring
      have hadd_eq : u + h₁ + h₂ = u + (h₁ + h₂) := by ring
      simp only [fract_fract_add_local, hring1, hringH, hadd_eq]
      split_ifs <;> first | rfl | (congr 1; ring)
    · simp only [h3, ↓reduceIte, show ¬ (u + (h₁ + h₂) < 1) by linarith]
      rw [hfz (by linarith)]
      congr 1; ring

/-- Exact semigroup property for `U.flow α` on `[0, 1)²` for `t₁, t₂ ≥ 0`. -/
theorem flow_add (U : UnitTorusBarrierSystem) (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (p : ℝ × ℝ) : U.flow α t₂ (U.flow α t₁ p) = U.flow α (t₁ + t₂) p := by
  have hdiv : t₁ / √(1 + α ^ 2) + t₂ / √(1 + α ^ 2) = (t₁ + t₂) / √(1 + α ^ 2) := by ring
  rw [flow_def, flow_def, flow_def, ← hdiv]
  exact U.flowHoriz_add α (div_nonneg ht₁ (Real.sqrt_nonneg _))
    (div_nonneg ht₂ (Real.sqrt_nonneg _))

/-- No positive-time trajectory of `U.flowHoriz α` ever lands on `{x_B} × B`. -/
lemma flowFromZero_ne_barrier (U : UnitTorusBarrierSystem) (α : ℝ) :
    ∀ (m : ℕ) {h y w : ℝ}, 0 ≤ h → h < (m : ℝ) * U.barrierX → w ∈ U.barrierSet →
      U.flowFromZeroAux α m h y ≠ (U.barrierX, w)
  | 0, _, _, _, _, hm, _ => by simp only [Nat.cast_zero, zero_mul] at hm; linarith
  | m + 1, h, y, w, _, hm, hw => by
    classical
    rw [flowFromZeroAux_succ]
    split_ifs with hltB hmem _
    · exact fun heq ↦ hltB.ne (congrArg Prod.fst heq)
    · exact flowFromZero_ne_barrier U α m (by linarith) (by push_cast at hm; linarith) hw
    · intro heq
      have hfst : h = U.barrierX := congrArg Prod.fst heq
      have hyw : Int.fract (y + α * h) = w := congrArg Prod.snd heq
      rw [hfst] at hyw
      exact hmem (hyw.symm ▸ hw)
    · exact flowFromZero_ne_barrier U α m (by linarith)
        (by push_cast at hm; linarith [U.barrierX_lt_one]) hw

/-- For `h > 0`, `U.flowHoriz α h p` never lands at `(U.barrierX, w)` with `w ∈ U.barrierSet`. -/
theorem flowHoriz_ne_barrier (U : UnitTorusBarrierSystem) (α : ℝ) {h : ℝ} (hh : 0 < h)
    {p : ℝ × ℝ} {w : ℝ} (hw : w ∈ U.barrierSet) :
    U.flowHoriz α h p ≠ (U.barrierX, w) := by
  classical
  have hfz : ∀ {s y : ℝ}, 0 ≤ s → U.flowFromZero α s y ≠ (U.barrierX, w) := fun {s y} hs ↦
    flowFromZero_ne_barrier U α _ hs (lt_fuel_mul_barrierX U s) hw
  rw [flowHoriz_def]
  split_ifs with hu h1 hmem h2 h3
  · exact fun heq ↦ h1.ne (congrArg Prod.fst heq)
  · exact hfz (by linarith)
  · intro heq
    have hfst : p.1 + h = U.barrierX := congrArg Prod.fst heq
    have hyw : Int.fract (p.2 + α * h) = w := congrArg Prod.snd heq
    rw [show h = U.barrierX - p.1 by linarith] at hyw
    exact hmem (hyw.symm ▸ hw)
  · exact hfz (by linarith)
  · intro heq; linarith [congrArg Prod.fst heq]
  · exact hfz (by linarith)

/-- Trichotomy of `flowFromZero`: either ordinary geodesic flow, or a jump at `s ∈ (0, h]` into
`{0} × B`. -/
lemma flowFromZero_eq_geodesic_or_jump (U : UnitTorusBarrierSystem) (α : ℝ) :
    ∀ (m : ℕ) {h y : ℝ}, 0 ≤ h → h < (m : ℝ) * U.barrierX →
      U.flowFromZeroAux α m h y = (Int.fract h, Int.fract (y + α * h)) ∨
        ∃ s : ℝ, 0 < s ∧ s ≤ h ∧ ∃ w : ℝ, w ∈ U.barrierSet ∧
          U.flowFromZeroAux α m h y = (Int.fract (h - s), Int.fract (w + α * (h - s)))
  | 0, _, _, _, hm => by simp only [Nat.cast_zero, zero_mul] at hm; linarith
  | m + 1, h, y, hh, hm => by
    classical
    rw [flowFromZeroAux_succ]
    split_ifs with hltB hmem hlt1
    · exact Or.inl (by rw [Int.fract_eq_self.mpr ⟨hh, hltB.trans U.barrierX_lt_one⟩])
    · rcases flowFromZero_eq_geodesic_or_jump U α m (h := h - U.barrierX) (by linarith)
        (by push_cast at hm; linarith) with hord | ⟨s, hs0, hsh, w, hw, hres⟩
      · exact Or.inr ⟨U.barrierX, U.barrierX_pos, not_lt.mp hltB,
          Int.fract (y + α * U.barrierX), hmem, hord⟩
      · exact Or.inr ⟨U.barrierX + s, by linarith [U.barrierX_pos], by linarith, w, hw,
          by rw [hres, show h - (U.barrierX + s) = h - U.barrierX - s by ring]⟩
    · exact Or.inl (by rw [Int.fract_eq_self.mpr ⟨hh, hlt1⟩])
    · rcases flowFromZero_eq_geodesic_or_jump U α m (h := h - 1) (by linarith)
        (by push_cast at hm; linarith [U.barrierX_lt_one]) with
          hord | ⟨s, hs0, hsh, w, hw, hres⟩
      · exact Or.inl (by rw [hord, Int.fract_sub_one, fract_fract_add_local,
          show y + α + α * (h - 1) = y + α * h by ring])
      · exact Or.inr ⟨1 + s, by linarith, by linarith, w, hw,
          by rw [hres, show h - (1 + s) = h - 1 - s by ring]⟩

/-- Dichotomy of `U.flowHoriz α h p` for `p ∈ [0, 1)²` and `h ≥ 0`. -/
theorem flowHoriz_eq_geodesic_or_jump (U : UnitTorusBarrierSystem) (α : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {p : ℝ × ℝ} (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :
    U.flowHoriz α h p = (Int.fract (p.1 + h), Int.fract (p.2 + α * h)) ∨
      ∃ s : ℝ, 0 < s ∧ s ≤ h ∧ ∃ w : ℝ, w ∈ U.barrierSet ∧
        U.flowHoriz α h p = (Int.fract (h - s), Int.fract (w + α * (h - s))) := by
  classical
  have hfz : ∀ {r y : ℝ}, 0 ≤ r →
      U.flowFromZero α r y = (Int.fract r, Int.fract (y + α * r)) ∨
        ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∃ w : ℝ, w ∈ U.barrierSet ∧
          U.flowFromZero α r y = (Int.fract (r - s), Int.fract (w + α * (r - s))) :=
    fun {r y} hr ↦ flowFromZero_eq_geodesic_or_jump U α _ hr (lt_fuel_mul_barrierX U r)
  rw [flowHoriz_def]
  split_ifs with hu h1 hmem h2 h3
  · exact Or.inl (by
      rw [Int.fract_eq_self.mpr ⟨by linarith [hp.1.1], h1.trans U.barrierX_lt_one⟩])
  · rcases hfz (r := h - (U.barrierX - p.1)) (by linarith) with
        hord | ⟨s, hs0, hsh, w, hw, hres⟩
    · exact Or.inr ⟨U.barrierX - p.1, by linarith, by linarith [not_lt.mp h1],
        Int.fract (p.2 + α * (U.barrierX - p.1)), hmem, hord⟩
    · exact Or.inr ⟨(U.barrierX - p.1) + s, by linarith, by linarith, w, hw,
        by rw [hres, show h - (U.barrierX - p.1 + s) = h - (U.barrierX - p.1) - s by ring]⟩
  · exact Or.inl (by rw [Int.fract_eq_self.mpr ⟨by linarith [hp.1.1], h2⟩])
  · rcases hfz (r := h - (1 - p.1)) (by linarith) with hord | ⟨s, hs0, hsh, w, hw, hres⟩
    · exact Or.inl (by rw [hord, fract_fract_add_local, show h - (1 - p.1) = p.1 + h - 1 by ring,
        Int.fract_sub_one, show p.2 + α * (1 - p.1) + α * (p.1 + h - 1) = p.2 + α * h by ring])
    · exact Or.inr ⟨(1 - p.1) + s, by linarith [hp.1.2], by linarith, w, hw,
        by rw [hres, show h - (1 - p.1 + s) = h - (1 - p.1) - s by ring]⟩
  · exact Or.inl (by rw [Int.fract_eq_self.mpr ⟨by linarith [hp.1.1], h3⟩])
  · rcases hfz (r := h - (1 - p.1)) (by linarith) with hord | ⟨s, hs0, hsh, w, hw, hres⟩
    · exact Or.inl (by rw [hord, fract_fract_add_local, show h - (1 - p.1) = p.1 + h - 1 by ring,
        Int.fract_sub_one, show p.2 + α * (1 - p.1) + α * (p.1 + h - 1) = p.2 + α * h by ring])
    · exact Or.inr ⟨(1 - p.1) + s, by linarith [hp.1.2], by linarith, w, hw,
        by rw [hres, show h - (1 - p.1 + s) = h - (1 - p.1) - s by ring]⟩

private lemma eq_of_fract_eq_of_mem_Ico {a b c : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hb : b ∈ Ico (0 : ℝ) 1) (hfr : Int.fract (b + c) = Int.fract (a + c)) : a = b := by
  have hk : a - b = ((⌊a + c⌋ - ⌊b + c⌋ : ℤ) : ℝ) := by
    rw [Int.fract, Int.fract] at hfr; push_cast; linarith
  have hk0 : ⌊a + c⌋ - ⌊b + c⌋ = 0 := by
    have h1 : (-1 : ℝ) < ((⌊a + c⌋ - ⌊b + c⌋ : ℤ) : ℝ) := by linarith [ha.1, hb.2]
    have h2 : ((⌊a + c⌋ - ⌊b + c⌋ : ℤ) : ℝ) < 1 := by linarith [ha.2, hb.1]
    exact_mod_cast (by
      have : (-1 : ℤ) < ⌊a + c⌋ - ⌊b + c⌋ := by exact_mod_cast h1
      have : ⌊a + c⌋ - ⌊b + c⌋ < (1 : ℤ) := by exact_mod_cast h2
      omega : ⌊a + c⌋ - ⌊b + c⌋ = 0)
  rw [hk0, Int.cast_zero] at hk; linarith

/-- **Backward-strip exclusion**: if the forward geodesic segment `s ↦ (Int.fract (x_B + s),
Int.fract (w' + α * s))` (`0 < s ≤ h'`) never hits `{0} × B` (with `w' ∈ B`), then its endpoint
is unreachable by `U.flowHoriz α H` from any point in `[0, 1)²` for every `H > h'`. -/
theorem flowHoriz_ne_strip_of_gt (U : UnitTorusBarrierSystem) (α : ℝ) {h' w' H : ℝ}
    (hh' : 0 < h') (hH : h' < H) (hw' : w' ∈ U.barrierSet)
    (hnoA : ∀ s : ℝ, 0 < s → s ≤ h' → Int.fract (U.barrierX + s) = 0 →
      Int.fract (w' + α * s) ∉ U.barrierSet)
    {p : ℝ × ℝ} (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :
    U.flowHoriz α H p ≠ (Int.fract (U.barrierX + h'), Int.fract (w' + α * h')) := by
  intro heq
  have hsub : 0 < H - h' := by linarith
  let q := U.flowHoriz α (H - h') p
  have hq_mem : q ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := U.flowHoriz_mem_unitSquare α hsub.le hp
  have hflow_q : U.flowHoriz α h' q = (Int.fract (U.barrierX + h'), Int.fract (w' + α * h')) := by
    dsimp only [q]; rw [U.flowHoriz_add α hsub.le hh'.le, sub_add_cancel]; exact heq
  rcases U.flowHoriz_eq_geodesic_or_jump α hh'.le hq_mem with hord | ⟨s, hs0, hsh, w, hw, hres⟩
  · rw [hflow_q] at hord
    have hq1 := eq_of_fract_eq_of_mem_Ico hq_mem.1 ⟨U.barrierX_pos.le, U.barrierX_lt_one⟩
      (congrArg Prod.fst hord)
    have hq2 := eq_of_fract_eq_of_mem_Ico hq_mem.2 (U.barrierFiniteUnion.subset_Ico hw')
      (congrArg Prod.snd hord)
    exact U.flowHoriz_ne_barrier α hsub hw' (Prod.ext hq1 hq2)
  · rw [hflow_q] at hres
    have hx_eq : Int.fract (U.barrierX + h') = Int.fract (h' - s) := congrArg Prod.fst hres
    have hy_eq : Int.fract (w' + α * h') = Int.fract (w + α * (h' - s)) := congrArg Prod.snd hres
    have hx0 : Int.fract (U.barrierX + s) = 0 := by
      rw [Int.fract_eq_zero_iff]
      refine ⟨⌊U.barrierX + h'⌋ - ⌊h' - s⌋, ?_⟩
      rw [Int.fract, Int.fract] at hx_eq; push_cast; linarith
    have hyw : Int.fract (w' + α * s) = w := by
      have hsub_int : w' + α * s = w + ((⌊w' + α * h'⌋ - ⌊w + α * (h' - s)⌋ : ℤ) : ℝ) := by
        rw [Int.fract, Int.fract] at hy_eq; push_cast; linarith
      rw [hsub_int, Int.fract_add_intCast,
        Int.fract_eq_self.mpr (U.barrierFiniteUnion.subset_Ico hw)]
    exact hnoA s hs0 hsh hx0 (hyw.symm ▸ hw)

/-- Flat-torus local `r`-ball on `[0, 1)²` away from the one-sided barrier `{x_B} × closure B`. -/
@[expose]
def unitTorusBall (U : UnitTorusBarrierSystem) (p : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  { q ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 |
    (dist q p < r ∧ (p.1 = U.barrierX ∧ p.2 ∈ closure U.barrierSet → U.barrierX ≤ q.1)) ∨
    (0 < p.1 ∧ p.2 = 0 ∧ dist q (p.1, 1) < r ∧
      (p.1 = U.barrierX ∧ (1 : ℝ) ∈ closure U.barrierSet → U.barrierX ≤ q.1)) ∨
    (p.1 = 0 ∧ 0 < p.2 ∧ dist q (1, p.2) < r) }

lemma unitTorusBall_def (U : UnitTorusBarrierSystem) (p : ℝ × ℝ) (r : ℝ) :
    U.unitTorusBall p r =
      { q ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 |
        (dist q p < r ∧ (p.1 = U.barrierX ∧ p.2 ∈ closure U.barrierSet → U.barrierX ≤ q.1)) ∨
        (0 < p.1 ∧ p.2 = 0 ∧ dist q (p.1, 1) < r ∧
          (p.1 = U.barrierX ∧ (1 : ℝ) ∈ closure U.barrierSet → U.barrierX ≤ q.1)) ∨
        (p.1 = 0 ∧ 0 < p.2 ∧ dist q (1, p.2) < r) } := rfl

lemma mem_unitTorusBall_iff (U : UnitTorusBarrierSystem) {p q : ℝ × ℝ} {r : ℝ} :
    q ∈ U.unitTorusBall p r ↔
      q ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧
        ((dist q p < r ∧ (p.1 = U.barrierX ∧ p.2 ∈ closure U.barrierSet → U.barrierX ≤ q.1)) ∨
        (0 < p.1 ∧ p.2 = 0 ∧ dist q (p.1, 1) < r ∧
          (p.1 = U.barrierX ∧ (1 : ℝ) ∈ closure U.barrierSet → U.barrierX ≤ q.1)) ∨
        (p.1 = 0 ∧ 0 < p.2 ∧ dist q (1, p.2) < r)) := by rfl

/-- Open subsets of `[0, 1)²` in the flat-torus topology of `U`. -/
@[expose]
def IsOpenSet (U : UnitTorusBarrierSystem) (D : Set (ℝ × ℝ)) : Prop :=
  D ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧ ∀ p ∈ D, ∃ r > 0, U.unitTorusBall p r ⊆ D

lemma isOpenSet_def (U : UnitTorusBarrierSystem) (D : Set (ℝ × ℝ)) :
    U.IsOpenSet D =
      (D ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧ ∀ p ∈ D, ∃ r > 0, U.unitTorusBall p r ⊆ D) := rfl

@[simp]
lemma isOpenSet_iff (U : UnitTorusBarrierSystem) (D : Set (ℝ × ℝ)) :
    U.IsOpenSet D ↔
      D ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧ ∀ p ∈ D, ∃ r > 0, U.unitTorusBall p r ⊆ D := by rfl

/-- Any Euclidean open subset of `(0, 1)²` is open in the flat-torus topology of `U`. -/
lemma isOpenSet_of_isOpen_Ioo (U : UnitTorusBarrierSystem) {W : Set (ℝ × ℝ)}
    (hW_open : IsOpen W) (hW_sub : W ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) : U.IsOpenSet W := by
  refine ⟨hW_sub.trans (prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self), fun p hp ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open p hp
  have hp_ioo := hW_sub hp
  refine ⟨r, hr, fun q hq ↦ hball ?_⟩
  rcases (mem_unitTorusBall_iff U).mp hq with ⟨_, ⟨hdist, _⟩ | ⟨_, hp2, _⟩ | ⟨hp1, _⟩⟩
  · exact hdist
  · exact absurd hp2 hp_ioo.2.1.ne'
  · exact absurd hp1 hp_ioo.1.1.ne'

/-- Birkhoff wandering-point predicate on `U : UnitTorusBarrierSystem` under slope `α`. -/
@[expose]
def IsWanderingPoint (U : UnitTorusBarrierSystem) (α : ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ D : Set (ℝ × ℝ), U.IsOpenSet D ∧ p ∈ D ∧
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ < t → Disjoint D (U.flow α t '' D)

lemma isWanderingPoint_def (U : UnitTorusBarrierSystem) (α : ℝ) (p : ℝ × ℝ) :
    U.IsWanderingPoint α p =
      (∃ D : Set (ℝ × ℝ), U.IsOpenSet D ∧ p ∈ D ∧
        ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ < t → Disjoint D (U.flow α t '' D)) := rfl

@[simp]
lemma isWanderingPoint_iff (U : UnitTorusBarrierSystem) (α : ℝ) (p : ℝ × ℝ) :
    U.IsWanderingPoint α p ↔
      ∃ D : Set (ℝ × ℝ), U.IsOpenSet D ∧ p ∈ D ∧
        ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ < t → Disjoint D (U.flow α t '' D) := by rfl

/-- The transient set `W(U; α)` of wandering points in `[0, 1)²`. -/
@[expose]
def transientSet (U : UnitTorusBarrierSystem) (α : ℝ) : Set (ℝ × ℝ) :=
  { p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 | U.IsWanderingPoint α p }

lemma transientSet_def (U : UnitTorusBarrierSystem) (α : ℝ) :
    U.transientSet α = { p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 | U.IsWanderingPoint α p } := rfl

@[simp]
lemma mem_transientSet_iff (U : UnitTorusBarrierSystem) (α : ℝ) (p : ℝ × ℝ) :
    p ∈ U.transientSet α ↔ p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧ U.IsWanderingPoint α p := by rfl

/-- The recurrent set `R(U; α) = [0, 1)² \ W(U; α)` of non-wandering points in `[0, 1)²`. -/
@[expose]
def recurrentSet (U : UnitTorusBarrierSystem) (α : ℝ) : Set (ℝ × ℝ) :=
  (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) \ U.transientSet α

lemma recurrentSet_def (U : UnitTorusBarrierSystem) (α : ℝ) :
    U.recurrentSet α = (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) \ U.transientSet α := rfl

@[simp]
lemma mem_recurrentSet_iff (U : UnitTorusBarrierSystem) (α : ℝ) (p : ℝ × ℝ) :
    p ∈ U.recurrentSet α ↔ p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧ ¬ U.IsWanderingPoint α p := by
  rw [recurrentSet_def, Set.mem_sdiff, mem_transientSet_iff]
  exact ⟨fun ⟨hp, hnot⟩ ↦ ⟨hp, fun hw ↦ hnot ⟨hp, hw⟩⟩, fun ⟨hp, hnot⟩ ↦ ⟨hp, fun h ↦ hnot h.2⟩⟩

lemma recurrentSet_subset_unitSquare (U : UnitTorusBarrierSystem) (α : ℝ) :
    U.recurrentSet α ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
  Set.sdiff_subset (t := U.transientSet α)

/-- Any Euclidean open set `W ⊆ (0, 1)²` that is wandering under `U.flow α` after some `t₀ ≥ 0`
is contained in `U.transientSet α`, so `U.recurrentSet α ⊆ [0, 1)² \ W`. -/
lemma recurrentSet_subset_sdiff_of_wandering (U : UnitTorusBarrierSystem) (α : ℝ)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hdisj : ∀ t : ℝ, t₀ < t → Disjoint W (U.flow α t '' W)) :
    U.recurrentSet α ⊆ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) \ W := by
  have hW_Ico := hW_sub.trans (prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self)
  have hW_openU := U.isOpenSet_of_isOpen_Ioo hW_open hW_sub
  intro p hp
  rw [mem_recurrentSet_iff] at hp
  refine ⟨hp.1, fun hpW ↦ hp.2 ⟨W, hW_openU, hpW, t₀, ht₀, hdisj⟩⟩

end UnitTorusBarrierSystem

end Papers.arxiv_2404_00078
