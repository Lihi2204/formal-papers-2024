module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "The Camel-Banana
   Problem", arXiv:2403.19667 (v1), https://arxiv.org/abs/2403.19667v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19667.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Half-Walk Variation Bounds in `[β, ∞)`

Formalizes the piecewise-linear walk variation estimates used in Michiel de Bondt's February 10,
2024 proof of Lemma B in *The Camel-Banana Problem* (`arXiv:2403.19667v1`, compiled source
`cbt.tex` lines 655–660):
- During the `1/2` mile before eating a banana at `e'_i` and the `1/2` mile after eating it, the
  camel walks at most `max (e'_i + 1/2) β - max e'_i β` miles in `[β, ∞)`.
- Combining consecutive meal intervals yields the total `[β, ∞)` walk-variation upper bound across
  an arbitrary execution segment starting with a full stomach (`fuel = 1`).

## Main declarations

- `Papers.arxiv_2403_19667.walkVar_append`: additivity of `walkVar` along valid executions.
- `Papers.arxiv_2403_19667.walkVar_no_eat_le`: single-meal-interval `[β, ∞)` variation bound
  when no banana is eaten during an execution segment.
- `Papers.arxiv_2403_19667.walkVar_bound_of_fuel_one`: multi-meal `[β, ∞)` variation bound for
  an execution segment starting at `fuel = 1`.

## Source correspondence

- `cbt.tex` lines 655–660 (half-mile `[β, ∞)` variation estimates before and after each meal)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_19667

public section

/-- Set of bananas already eaten in stage `s`. -/
def eatenSet {N : ℕ} (s : CamelStage N) : Finset (Fin N) :=
  Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)

/-- Definitional equation for `eatenSet`. -/
theorem eatenSet_def {N : ℕ} (s : CamelStage N) :
    eatenSet s = Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true) := by rfl

@[simp]
theorem mem_eatenSet_iff {N : ℕ} (s : CamelStage N) (b : Fin N) :
    b ∈ eatenSet s ↔ s.eaten b = true := by
  simp [eatenSet]

@[simp]
theorem eatenSet_initStage (N : ℕ) : (eatenSet (initStage N)).card = 0 := by
  have : eatenSet (initStage N) = ∅ := by ext b; simp [eatenSet]
  rw [this, Finset.card_empty]

/-- Eating banana `b` inserts `b` into `eatenSet s`. -/
theorem eatenSet_eat {N : ℕ} (s : CamelStage N) (b : Fin N) :
    eatenSet (applyAction s (.eat b)) = insert b (eatenSet s) := by
  ext c
  simp only [eatenSet, applyAction_eat, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  by_cases hcb : c = b <;> simp [hcb]

/-- Picking up a banana leaves `eatenSet` unchanged. -/
theorem eatenSet_pickUp {N : ℕ} (s : CamelStage N) (b : Fin N) :
    eatenSet (applyAction s (.pickUp b)) = eatenSet s := by
  ext c; simp [eatenSet, applyAction_pickUp]

/-- Putting down a banana leaves `eatenSet` unchanged. -/
theorem eatenSet_putDown {N : ℕ} (s : CamelStage N) :
    eatenSet (applyAction s .putDown) = eatenSet s := by
  ext c; simp [eatenSet, applyAction_putDown]

/-- Walking leaves `eatenSet` unchanged. -/
theorem eatenSet_walk {N : ℕ} (s : CamelStage N) (dest : ℝ) :
    eatenSet (applyAction s (.walk dest)) = eatenSet s := by
  ext c; simp [eatenSet, applyAction_walk]

/-- Additivity of `walkVar` along concatenated valid executions. -/
theorem walkVar_append {N : ℕ} (β : ℝ) {s₁ s₂ : CamelStage N} {as bs : List (Action N)}
    (hex : ValidExec s₁ as s₂) :
    walkVar β s₁ (as ++ bs) = walkVar β s₁ as + walkVar β s₂ bs := by
  induction hex with
  | nil _ => simp
  | @cons s s' s₃ a rest hv ha _ ih =>
      subst ha
      cases a <;> simp only [List.cons_append, walkVar_eat, walkVar_pickUp,
        walkVar_putDown, walkVar_walk] <;>
        [exact ih; exact ih; exact ih; rw [ih, add_assoc]]

private def pathLen : List ℝ → ℝ
  | [] | [_] => 0
  | x :: y :: rest => |y - x| + pathLen (y :: rest)

private def pathVar (β : ℝ) : List ℝ → ℝ
  | [] | [_] => 0
  | x :: y :: rest => |max y β - max x β| + pathVar β (y :: rest)

private theorem pathLen_nonneg : ∀ (w : List ℝ), 0 ≤ pathLen w
  | [] | [_] => le_rfl
  | x :: y :: rest => add_nonneg (abs_nonneg (y - x)) (pathLen_nonneg (y :: rest))

private theorem pathVar_nonneg (β : ℝ) : ∀ (w : List ℝ), 0 ≤ pathVar β w
  | [] | [_] => le_rfl
  | _ :: y :: rest => add_nonneg (abs_nonneg _) (pathVar_nonneg β (y :: rest))

private theorem step_var_bound (β x y rem : ℝ) (hd : |y - x| ≤ rem) :
    |max y β - max x β| + (max (y + (rem - |y - x|)) β - max y β) ≤
      max (x + rem) β - max x β := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (max_le_max_right β hxy)),
      show y + (rem - (y - x)) = x + rem by ring]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub] at hd
    rw [abs_of_nonpos (sub_nonpos.mpr hyx),
      abs_of_nonpos (sub_nonpos.mpr (max_le_max_right β hyx)), neg_sub, neg_sub]
    rcases le_total x β with hxβ | hβx
    · rw [max_eq_right hxβ, max_eq_right (le_trans hyx hxβ)]
      have hm2 := max_le_max_right β (show y + (rem - (x - y)) ≤ x + rem by linarith)
      linarith
    · have hxrem : β ≤ x + rem := by
        have : 0 ≤ x - y := sub_nonneg.mpr hyx
        linarith
      rw [max_eq_left hβx, max_eq_left hxrem]
      have h1 : x - max y β ≤ x - y := by have := le_max_left y β; linarith
      have h2 : max (y + (rem - (x - y))) β ≤ max y β + (rem - (x - y)) :=
        max_le (by have := le_max_left y β; linarith) (by have := le_max_right y β; linarith)
      linarith

private theorem pathVar_le_start_add (β : ℝ) :
    ∀ (w : List ℝ) (a : ℝ), w.head? = some a → ∀ (rem : ℝ), pathLen w ≤ rem →
      pathVar β w ≤ max (a + rem) β - max a β
  | [], _, ha, _, _ => by simp at ha
  | [x], a, ha, rem, hlen => by
      simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
      simp only [pathLen, pathVar] at hlen ⊢
      have := max_le_max_right β (show x ≤ x + rem by linarith)
      linarith
  | x :: y :: rest, a, ha, rem, hlen => by
      simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
      simp only [pathLen, pathVar] at hlen ⊢
      have := pathLen_nonneg (y :: rest)
      have ih := pathVar_le_start_add β (y :: rest) y rfl (rem - |y - x|) (by linarith)
      have hstep := step_var_bound β x y rem (by linarith)
      linarith

private theorem pathLen_append_singleton :
    ∀ (w : List ℝ) (b z : ℝ), w.getLast? = some b → pathLen (w ++ [z]) = pathLen w + |z - b|
  | [], _, _, hb => by simp at hb
  | [x], b, z, hb => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hb; subst hb; simp [pathLen]
  | x :: y :: rest, b, z, hb => by
      have hb' : (y :: rest).getLast? = some b := by simpa [List.getLast?_cons_cons] using hb
      have ih := pathLen_append_singleton (y :: rest) b z hb'
      simp only [List.cons_append, pathLen] at ih ⊢
      linarith

private theorem pathVar_append_singleton (β : ℝ) :
    ∀ (w : List ℝ) (b z : ℝ), w.getLast? = some b →
      pathVar β (w ++ [z]) = pathVar β w + |max z β - max b β|
  | [], _, _, hb => by simp at hb
  | [x], b, z, hb => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hb; subst hb; simp [pathVar]
  | x :: y :: rest, b, z, hb => by
      have hb' : (y :: rest).getLast? = some b := by simpa [List.getLast?_cons_cons] using hb
      have ih := pathVar_append_singleton β (y :: rest) b z hb'
      simp only [List.cons_append, pathVar] at ih ⊢
      linarith

private theorem pathLen_reverse : ∀ (w : List ℝ), pathLen w.reverse = pathLen w
  | [] | [_] => rfl
  | x :: y :: rest => by
      rw [List.reverse_cons, pathLen_append_singleton _ y x (by simp [List.getLast?_reverse]),
        pathLen_reverse (y :: rest)]
      simp only [pathLen, abs_sub_comm x y]
      ring

private theorem pathVar_reverse (β : ℝ) : ∀ (w : List ℝ), pathVar β w.reverse = pathVar β w
  | [] | [_] => rfl
  | x :: y :: rest => by
      rw [List.reverse_cons, pathVar_append_singleton β _ y x (by simp [List.getLast?_reverse]),
        pathVar_reverse β (y :: rest)]
      simp only [pathVar, abs_sub_comm (max x β) (max y β)]
      ring

private theorem pathVar_le_end_add (β : ℝ) (w : List ℝ) (b : ℝ) (hb : w.getLast? = some b)
    (rem : ℝ) (hlen : pathLen w ≤ rem) :
    pathVar β w ≤ max (b + rem) β - max b β := by
  rw [← pathVar_reverse β w]
  exact pathVar_le_start_add β w.reverse b (by rw [List.head?_reverse]; exact hb) rem
    (by rw [pathLen_reverse]; exact hlen)

private noncomputable def splitWalk : ℝ → List ℝ → List ℝ × List ℝ
  | _, [] => ([], [])
  | _, [x] => ([x], [x])
  | r₁, x :: y :: rest =>
      if |y - x| ≤ r₁ then
        let p := splitWalk (r₁ - |y - x|) (y :: rest); (x :: p.1, p.2)
      else
        let z := x + (r₁ / |y - x|) * (y - x); ([x, z], z :: y :: rest)

private theorem splitWalk_props (β : ℝ) :
    ∀ (w : List ℝ) (a b : ℝ), w.head? = some a → w.getLast? = some b →
      ∀ (r₁ r₂ : ℝ), 0 ≤ r₁ → 0 ≤ r₂ → pathLen w ≤ r₁ + r₂ →
        let p := splitWalk r₁ w
        p.1.head? = some a ∧ p.2.getLast? = some b ∧
        pathLen p.1 ≤ r₁ ∧ pathLen p.2 ≤ r₂ ∧
        pathVar β p.1 + pathVar β p.2 = pathVar β w
  | [], _, _, ha, _, _, _, _, _, _ => by simp at ha
  | [x], a, b, ha, hb, r₁, r₂, hr₁, hr₂, _ => by
      simp only [List.head?_cons, Option.some.injEq] at ha
      simp only [List.getLast?_singleton, Option.some.injEq] at hb
      subst ha; subst hb; simp [splitWalk, pathLen, pathVar, hr₁, hr₂]
  | x :: y :: rest, a, b, ha, hb, r₁, r₂, hr₁, hr₂, hlen => by
      simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
      have hlast : (y :: rest).getLast? = some b := by simpa [List.getLast?_cons_cons] using hb
      simp only [pathLen, pathVar] at hlen ⊢
      by_cases hd : |y - x| ≤ r₁
      · simp only [splitWalk, hd, ↓reduceIte]
        rcases splitWalk_props β (y :: rest) y b rfl hlast (r₁ - |y - x|) r₂
          (sub_nonneg.mpr hd) hr₂ (by linarith) with ⟨h1, h2, hl1, hl2, hv⟩
        refine ⟨rfl, h2, ?_, hl2, ?_⟩
        · cases h1eq : (splitWalk (r₁ - |y - x|) (y :: rest)).1 with
          | nil => simp [h1eq] at h1
          | cons u us =>
              rw [h1eq] at h1 hl1
              simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
              simp only [pathLen]; linarith
        · cases h1eq : (splitWalk (r₁ - |y - x|) (y :: rest)).1 with
          | nil => simp [h1eq] at h1
          | cons u us =>
              rw [h1eq] at h1 hv
              simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
              simp only [pathVar]; linarith
      · simp only [splitWalk, hd, ↓reduceIte]
        have hd_pos : 0 < |y - x| := lt_of_le_of_lt hr₁ (not_le.mp hd)
        have hd_ne : |y - x| ≠ 0 := ne_of_gt hd_pos
        set t := r₁ / |y - x|
        set z := x + t * (y - x)
        have ht0 : 0 ≤ t := div_nonneg hr₁ (le_of_lt hd_pos)
        have ht1 : t ≤ 1 := (div_le_one hd_pos).mpr (le_of_not_ge hd)
        have hzx : |z - x| = r₁ := by
          rw [show z - x = t * (y - x) by simp [z], abs_mul, abs_of_nonneg ht0]
          simp [t, div_mul_cancel₀ _ hd_ne]
        have hyz : |y - z| = |y - x| - r₁ := by
          rw [show y - z = (1 - t) * (y - x) by simp [z]; ring,
            abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), sub_mul, one_mul]
          simp [t, div_mul_cancel₀ _ hd_ne]
        have hmid : |max z β - max x β| + |max y β - max z β| = |max y β - max x β| := by
          rcases le_total x y with hxy | hyx
          · have hxz : x ≤ z := by
              have := mul_nonneg ht0 (sub_nonneg.mpr hxy); simp [z]; linarith
            have hzy : z ≤ y := by
              have := mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr hxy); simp [z]; linarith
            have m1 := max_le_max_right β hxz; have m2 := max_le_max_right β hzy
            rw [abs_of_nonneg (sub_nonneg.mpr m1), abs_of_nonneg (sub_nonneg.mpr m2),
              abs_of_nonneg (sub_nonneg.mpr (le_trans m1 m2))]
            ring
          · have hzy : y ≤ z := by
              have := mul_le_mul_of_nonpos_right ht1 (sub_nonpos.mpr hyx); simp [z]; linarith
            have hxz : z ≤ x := by
              have := mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr hyx); simp [z]; linarith
            have m1 := max_le_max_right β hxz; have m2 := max_le_max_right β hzy
            rw [abs_of_nonpos (sub_nonpos.mpr m1), abs_of_nonpos (sub_nonpos.mpr m2),
              abs_of_nonpos (sub_nonpos.mpr (le_trans m2 m1))]
            ring
        have hlast' : (z :: y :: rest).getLast? = some b := by
          simpa [List.getLast?_cons_cons] using hlast
        refine ⟨rfl, hlast', by simp [pathLen, hzx], ?_, ?_⟩
        · simp only [pathLen]; linarith
        · simp only [pathVar]; linarith

private theorem pathVar_le_one_endpoints (β : ℝ) (w : List ℝ) (a b : ℝ)
    (ha : w.head? = some a) (hb : w.getLast? = some b) (hlen : pathLen w ≤ 1) :
    pathVar β w ≤ (max (a + 1 / 2) β - max a β) + (max (b + 1 / 2) β - max b β) := by
  rcases splitWalk_props β w a b ha hb (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by linarith) with ⟨hhead, hlast, hl1, hl2, hv⟩
  have hb1 := pathVar_le_start_add β (splitWalk (1 / 2) w).1 a hhead (1 / 2) hl1
  have hb2 := pathVar_le_end_add β (splitWalk (1 / 2) w).2 b hlast (1 / 2) hl2
  linarith

private def walkPoints {N : ℕ} (s : CamelStage N) : List (Action N) → List ℝ
  | [] => [s.camelPos]
  | .walk dest :: rest => s.camelPos :: walkPoints (applyAction s (.walk dest)) rest
  | a :: rest => walkPoints (applyAction s a) rest

private theorem walkPoints_no_eat_props {N : ℕ} (β : ℝ) {s₁ s₂ : CamelStage N}
    {as : List (Action N)} (hs₁ : StageInv s₁) (hex : ValidExec s₁ as s₂)
    (hno : ∀ a ∈ as, ∀ b, a ≠ .eat b) :
    (walkPoints s₁ as).head? = some s₁.camelPos ∧
    (walkPoints s₁ as).getLast? = some s₂.camelPos ∧
    pathLen (walkPoints s₁ as) ≤ s₁.fuel - s₂.fuel ∧
    pathVar β (walkPoints s₁ as) = walkVar β s₁ as := by
  induction hex with
  | nil _ => simp [walkPoints, pathLen, pathVar]
  | @cons s s' s₃ a rest hv ha _ ih =>
      subst ha
      rcases ih (stageInv_applyAction hs₁ hv)
        (fun a' ha' ↦ hno a' (List.mem_cons_of_mem a ha')) with ⟨hh, hl, hlen, hvar⟩
      cases a with
      | eat b => exact False.elim (hno (.eat b) List.mem_cons_self b rfl)
      | pickUp b =>
          refine ⟨hh.trans ?_, hl, le_trans hlen ?_, hvar.trans ?_⟩ <;>
            simp [applyAction_pickUp]
      | putDown =>
          refine ⟨hh.trans ?_, hl, le_trans hlen ?_, hvar.trans ?_⟩ <;>
            simp [applyAction_putDown]
      | walk dest =>
          simp only [validStep_walk_iff] at hv; simp only [walkPoints, walkVar_walk]
          cases hwp : walkPoints (applyAction s (.walk dest)) rest with
          | nil => rw [hwp] at hh; simp at hh
          | cons u us =>
              rw [hwp] at hh hl hlen hvar
              simp only [List.head?_cons, Option.some.injEq] at hh
              subst hh
              have hl' : (s.camelPos :: (applyAction s (.walk dest)).camelPos :: us).getLast? =
                  some s₃.camelPos := by
                simpa [List.getLast?_cons_cons] using hl
              have hlen' : pathLen (s.camelPos :: (applyAction s (.walk dest)).camelPos :: us) ≤
                  s.fuel - s₃.fuel := by
                simp only [pathLen, applyAction_walk] at hlen ⊢
                linarith
              refine ⟨rfl, hl', hlen', ?_⟩
              simp only [pathVar, applyAction_walk] at hvar ⊢
              linarith

/-- Eat-free executions starting and ending with equal fuel have zero `[β, ∞)` walk variation. -/
theorem walkVar_no_eat_eq_zero_of_fuel_eq {N : ℕ} (β : ℝ) {s₁ s₂ : CamelStage N}
    {as : List (Action N)} (hs₁ : StageInv s₁) (hf_eq : s₁.fuel = s₂.fuel)
    (hex : ValidExec s₁ as s₂) (hno : ∀ a ∈ as, ∀ b, a ≠ .eat b) :
    walkVar β s₁ as = 0 := by
  rcases walkPoints_no_eat_props β hs₁ hex hno with ⟨hh, _, hlen, hvar⟩
  have hle0 := pathVar_le_start_add β (walkPoints s₁ as) s₁.camelPos hh 0 (by linarith)
  simp only [add_zero, sub_self] at hle0
  have hnn := pathVar_nonneg β (walkPoints s₁ as)
  linarith

/-- Zero-fuel eat-free executions have zero `[β, ∞)` walk variation. -/
theorem walkVar_no_eat_eq_zero {N : ℕ} (β : ℝ) {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hs₁ : StageInv s₁) (hf0 : s₁.fuel = 0) (hex : ValidExec s₁ as s₂)
    (hno : ∀ a ∈ as, ∀ b, a ≠ .eat b) :
    walkVar β s₁ as = 0 := by
  rcases walkPoints_no_eat_props β hs₁ hex hno with ⟨hh, _, hlen, hvar⟩
  have hs₂ := validExec_stageInv_from hs₁ hex
  have := hs₂.fuel_nonneg
  have hle0 := pathVar_le_start_add β (walkPoints s₁ as) s₁.camelPos hh 0 (by linarith)
  simp only [add_zero, sub_self] at hle0
  have hnn := pathVar_nonneg β (walkPoints s₁ as)
  linarith

/-- Single-meal-interval `[β, ∞)` variation bound: when no banana is eaten between `s₁` and `s₂`,
`walkVar β s₁ as` is bounded by the sum of the two half-mile endpoint variations. -/
theorem walkVar_no_eat_le {N : ℕ} (β : ℝ) {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hs₁ : StageInv s₁) (hex : ValidExec s₁ as s₂) (hno : ∀ a ∈ as, ∀ b, a ≠ .eat b) :
    walkVar β s₁ as ≤
      (max (s₁.camelPos + 1 / 2) β - max s₁.camelPos β) +
        (max (s₂.camelPos + 1 / 2) β - max s₂.camelPos β) := by
  rcases walkPoints_no_eat_props β hs₁ hex hno with ⟨hh, hl, hlen, hvar⟩
  rw [← hvar]
  have hs₂ := validExec_stageInv_from hs₁ hex
  have := hs₁.fuel_le_one; have := hs₂.fuel_nonneg
  exact pathVar_le_one_endpoints β (walkPoints s₁ as) s₁.camelPos s₂.camelPos hh hl (by linarith)

/-- Helper preserving `eaten` and `eatPos` after a banana has been eaten. -/
theorem eatPos_eq_of_eaten {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hex : ValidExec s₁ as s₂) {b : Fin N} (hb : s₁.eaten b = true) :
    s₂.eaten b = true ∧ s₂.eatPos b = s₁.eatPos b := by
  induction hex with
  | nil _ => exact ⟨hb, rfl⟩
  | @cons s s' s₃ a rest hv ha _ ih =>
      subst ha
      cases a with
      | eat c =>
          simp only [validStep_eat_iff] at hv
          have hcb : b ≠ c := fun h ↦ by subst h; simp [hb] at hv
          rcases ih (by simp [applyAction_eat, hcb, hb]) with ⟨he, hp⟩
          exact ⟨he, hp.trans (by simp [applyAction_eat, hcb])⟩
      | pickUp c =>
          rcases ih (by simp [applyAction_pickUp, hb]) with ⟨he, hp⟩
          exact ⟨he, hp.trans (by simp [applyAction_pickUp])⟩
      | putDown =>
          rcases ih (by simp [applyAction_putDown, hb]) with ⟨he, hp⟩
          exact ⟨he, hp.trans (by simp [applyAction_putDown])⟩
      | walk dest =>
          rcases ih (by simp [applyAction_walk, hb]) with ⟨he, hp⟩
          exact ⟨he, hp.trans (by simp [applyAction_walk])⟩

private theorem eaten_eq_of_no_eat {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hex : ValidExec s₁ as s₂) (hno : ∀ a ∈ as, ∀ c, a ≠ .eat c) :
    s₂.eaten = s₁.eaten := by
  induction hex with
  | nil _ => rfl
  | @cons s s' s₃ a rest hv ha _ ih =>
      subst ha
      have ih' := ih (fun a' ha' ↦ hno a' (List.mem_cons_of_mem a ha'))
      cases a with
      | eat c => exact False.elim (hno (.eat c) List.mem_cons_self c rfl)
      | pickUp c => exact ih'.trans (by simp [applyAction_pickUp])
      | putDown => exact ih'.trans (by simp [applyAction_putDown])
      | walk dest => exact ih'.trans (by simp [applyAction_walk])

private theorem eatenSet_card_lt_of_eat_mem' {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hex : ValidExec s₁ as s₂) {b : Fin N} (ha : .eat b ∈ as) :
    (eatenSet s₁).card < (eatenSet s₂).card := by
  induction hex with
  | nil _ => simp at ha
  | @cons s s' s₃ a rest hv hact hrest ih =>
      subst hact
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp only [validStep_eat_iff] at hv
        have hle : (eatenSet (applyAction s (.eat b))).card ≤ (eatenSet s₃).card := by
          refine Finset.card_le_card (fun x hx ↦ ?_)
          have hx' : (applyAction s (.eat b)).eaten x = true := by simpa [eatenSet] using hx
          simpa [eatenSet] using (eatPos_eq_of_eaten hrest hx').1
        rw [eatenSet_eat, Finset.card_insert_of_notMem (by simp [eatenSet, hv.1])] at hle
        omega
      · have hsub1 : eatenSet s ⊆ eatenSet (applyAction s a) := by
          cases a with
          | eat c => rw [eatenSet_eat]; exact Finset.subset_insert _ _
          | pickUp c => rw [eatenSet_pickUp]
          | putDown => rw [eatenSet_putDown]
          | walk dest => rw [eatenSet_walk]
        exact lt_of_le_of_lt (Finset.card_le_card hsub1) (ih ha')

/-- Along an eat-free valid execution, `|s₂.camelPos - s₁.camelPos| ≤ s₁.fuel - s₂.fuel`. -/
theorem validExec_no_eat_dist_le {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hs₁ : StageInv s₁) (hex : ValidExec s₁ as s₂) (hno : ∀ a ∈ as, ∀ b, a ≠ .eat b) :
    |s₂.camelPos - s₁.camelPos| ≤ s₁.fuel - s₂.fuel := by
  induction hex with
  | nil _ => simp
  | @cons s s' s₃ a rest hv ha _ ih =>
      subst ha
      have ih' := ih (stageInv_applyAction hs₁ hv)
        (fun a' ha' ↦ hno a' (List.mem_cons_of_mem a ha'))
      cases a with
      | eat b => exact False.elim (hno (.eat b) List.mem_cons_self b rfl)
      | pickUp b => simpa [applyAction_pickUp] using ih'
      | putDown => simpa [applyAction_putDown] using ih'
      | walk dest =>
          simp only [validStep_walk_iff] at hv
          simp only [applyAction_walk] at ih' ⊢
          have htri := abs_add_le (s₃.camelPos - dest) (dest - s.camelPos)
          have heq : s₃.camelPos - dest + (dest - s.camelPos) = s₃.camelPos - s.camelPos := by ring
          rw [heq] at htri
          linarith

/-- Split a valid execution with strictly increasing eaten-banana count at its last `.eat` step. -/
theorem exists_split_last_eat {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hex : ValidExec s₁ as s₂) (hlt : (eatenSet s₁).card < (eatenSet s₂).card) :
    ∃ (as₁ : List (Action N)) (s_pre : CamelStage N) (b : Fin N) (s_mid : CamelStage N)
      (as₂ : List (Action N)),
      as = as₁ ++ (.eat b :: as₂) ∧
      ValidExec s₁ as₁ s_pre ∧ validStep s_pre (.eat b) ∧ applyAction s_pre (.eat b) = s_mid ∧
      ValidExec s_mid as₂ s₂ ∧ (∀ a ∈ as₂, ∀ c, a ≠ .eat c) := by
  induction hex with
  | nil _ => omega
  | @cons s s' s₃ a rest hv ha hrest ih =>
      subst ha
      by_cases hlt' : (eatenSet (applyAction s a)).card < (eatenSet s₃).card
      · rcases ih hlt' with ⟨as₁, s_pre, b, s_mid, as₂, rfl, h1, h2, h3, h4, hno⟩
        exact ⟨a :: as₁, s_pre, b, s_mid, as₂, rfl, .cons hv rfl h1, h2, h3, h4, hno⟩
      · cases a with
        | eat b =>
            refine ⟨[], s, b, applyAction s (.eat b), rest, rfl, .nil s, hv, rfl, hrest, ?_⟩
            intro a' ha' c hceq
            subst hceq
            exact hlt' (eatenSet_card_lt_of_eat_mem' hrest ha')
        | pickUp b => rw [eatenSet_pickUp] at hlt'; omega
        | putDown => rw [eatenSet_putDown] at hlt'; omega
        | walk dest => rw [eatenSet_walk] at hlt'; omega

/-- Split a valid execution with strictly increasing eaten-banana count at its first `.eat` step. -/
theorem exists_split_first_eat {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hex : ValidExec s₁ as s₂) (hlt : (eatenSet s₁).card < (eatenSet s₂).card) :
    ∃ (as₁ : List (Action N)) (s_pre : CamelStage N) (b : Fin N) (s_mid : CamelStage N)
      (as₂ : List (Action N)),
      as = as₁ ++ (.eat b :: as₂) ∧
      ValidExec s₁ as₁ s_pre ∧ (∀ a ∈ as₁, ∀ c, a ≠ .eat c) ∧
      validStep s_pre (.eat b) ∧ applyAction s_pre (.eat b) = s_mid ∧
      ValidExec s_mid as₂ s₂ := by
  induction hex with
  | nil _ => omega
  | @cons s s' s₃ a rest hv ha hrest ih =>
      subst ha
      cases a with
      | eat b =>
          exact ⟨[], s, b, applyAction s (.eat b), rest, rfl, .nil s, by simp, hv, rfl, hrest⟩
      | pickUp b =>
          rcases ih (by rwa [eatenSet_pickUp]) with
            ⟨as₁, s_pre, c, s_mid, as₂, rfl, h1, hno, h2, h3, h4⟩
          refine ⟨.pickUp b :: as₁, s_pre, c, s_mid, as₂, rfl, .cons hv rfl h1, ?_, h2, h3, h4⟩
          intro a' ha' d
          exact (List.mem_cons.mp ha').elim (by rintro rfl; simp) (fun h ↦ hno a' h d)
      | putDown =>
          rcases ih (by rwa [eatenSet_putDown]) with
            ⟨as₁, s_pre, c, s_mid, as₂, rfl, h1, hno, h2, h3, h4⟩
          refine ⟨.putDown :: as₁, s_pre, c, s_mid, as₂, rfl, .cons hv rfl h1, ?_, h2, h3, h4⟩
          intro a' ha' d
          exact (List.mem_cons.mp ha').elim (by rintro rfl; simp) (fun h ↦ hno a' h d)
      | walk dest =>
          rcases ih (by rwa [eatenSet_walk]) with
            ⟨as₁, s_pre, c, s_mid, as₂, rfl, h1, hno, h2, h3, h4⟩
          refine ⟨.walk dest :: as₁, s_pre, c, s_mid, as₂, rfl, .cons hv rfl h1, ?_, h2, h3, h4⟩
          intro a' ha' d
          exact (List.mem_cons.mp ha').elim (by rintro rfl; simp) (fun h ↦ hno a' h d)

/-- Multi-meal `[β, ∞)` walk variation bound starting from a full stomach (`s₁.fuel = 1`). -/
theorem walkVar_bound_of_fuel_one {N : ℕ} (β : ℝ) :
    ∀ (m : ℕ) {s₁ s₂ : CamelStage N} {as : List (Action N)},
      StageInv s₁ → s₁.fuel = 1 →
      ValidExec s₁ as s₂ → eatenSet s₁ ⊆ eatenSet s₂ →
      (eatenSet s₂ \ eatenSet s₁).card = m →
      walkVar β s₁ as ≤
        (max (s₁.camelPos + 1 / 2) β - max s₁.camelPos β) +
          (max (s₂.camelPos + 1 / 2) β - max s₂.camelPos β) +
          2 * ∑ b ∈ eatenSet s₂ \ eatenSet s₁,
            (max (s₂.eatPos b + 1 / 2) β - max (s₂.eatPos b) β)
  | 0, s₁, s₂, as, hs₁, _, hex, hsub, hcard => by
      have hempty : eatenSet s₂ \ eatenSet s₁ = ∅ := Finset.card_eq_zero.mp hcard
      rw [hempty, Finset.sum_empty, mul_zero, add_zero]
      refine walkVar_no_eat_le β hs₁ hex (fun a ha b hceq ↦ ?_)
      subst hceq
      have hcard_lt := eatenSet_card_lt_of_eat_mem' hex ha
      rw [Finset.card_sdiff_of_subset hsub] at hcard
      omega
  | m + 1, s₁, s₂, as, hs₁, hf1, hex, hsub, hcard => by
      have hlt : (eatenSet s₁).card < (eatenSet s₂).card := by
        rw [Finset.card_sdiff_of_subset hsub] at hcard; omega
      rcases exists_split_first_eat hex hlt with
        ⟨as₁, s_pre, b, s_mid, as₂, rfl, hex₁, hno₁, hv_eat, ha_eat, hex₂⟩
      rw [walkVar_append β hex₁]; simp only [walkVar_eat]
      have hs_pre := validExec_stageInv_from hs₁ hex₁
      have he_pre_eq : s_pre.eaten = s₁.eaten := eaten_eq_of_no_eat hex₁ hno₁
      have hb_not : b ∉ eatenSet s₁ := by
        simp only [validStep_eat_iff] at hv_eat; simp [eatenSet, ← he_pre_eq, hv_eat.1]
      have hb_mem : b ∈ eatenSet s₂ := by
        have hb_mid : s_mid.eaten b = true := by
          rw [← ha_eat, applyAction_eat]; dsimp only; rw [Function.update_self]
        simpa [eatenSet] using (eatPos_eq_of_eaten hex₂ hb_mid).1
      have hs_mid : StageInv s_mid := ha_eat ▸ stageInv_applyAction hs_pre hv_eat
      have hf_mid : s_mid.fuel = 1 := by rw [← ha_eat, applyAction_eat]
      have hc_mid : s_mid.camelPos = s_pre.camelPos := by rw [← ha_eat, applyAction_eat]
      have hsub_mid : eatenSet s_mid ⊆ eatenSet s₂ := by
        intro c hc
        have hc' : s_mid.eaten c = true := by simpa [eatenSet] using hc
        simpa [eatenSet] using (eatPos_eq_of_eaten hex₂ hc').1
      have hsdiff_eq : eatenSet s₂ \ eatenSet s₁ = insert b (eatenSet s₂ \ eatenSet s_mid) := by
        have hmid_set : eatenSet s_mid = insert b (eatenSet s₁) := by
          rw [← ha_eat, eatenSet_eat]; congr 1; ext x; simp [eatenSet, he_pre_eq]
        ext c; rw [hmid_set]; simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hcb : c = b
        · subst hcb; simp [hb_mem, hb_not]
        · simp [hcb]
      have hb_not_mid : b ∉ eatenSet s₂ \ eatenSet s_mid := by
        simp only [Finset.mem_sdiff, not_and, Decidable.not_not]
        intro _; rw [← ha_eat, eatenSet_eat]; exact Finset.mem_insert_self b _
      have hcard_mid : (eatenSet s₂ \ eatenSet s_mid).card = m := by
        rw [hsdiff_eq, Finset.card_insert_of_notMem hb_not_mid] at hcard; omega
      have heat_b : s₂.eatPos b = s_pre.camelPos := by
        have hb_mid : s_mid.eaten b = true := by
          rw [← ha_eat, applyAction_eat]; dsimp only; rw [Function.update_self]
        have hp_mid : s_mid.eatPos b = s_pre.camelPos := by
          rw [← ha_eat, applyAction_eat]; dsimp only; rw [Function.update_self]
        rw [(eatPos_eq_of_eaten hex₂ hb_mid).2, hp_mid]
      have hwalk1 := walkVar_no_eat_le β hs₁ hex₁ hno₁
      have hwalk2 := walkVar_bound_of_fuel_one β m hs_mid hf_mid hex₂ hsub_mid hcard_mid
      rw [hc_mid] at hwalk2
      rw [hsdiff_eq, Finset.sum_insert hb_not_mid, heat_b]
      have hsimp : applyAction s_pre (.eat b) = s_mid := ha_eat
      rw [hsimp]
      linarith

end

end Papers.arxiv_2403_19667
