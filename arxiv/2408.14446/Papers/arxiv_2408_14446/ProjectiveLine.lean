module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Projective Line `OnePoint ℝ`, Möbius Action, Cross-Ratios, and Liouville Ansatz Invariance

This module formalizes in Lean with standard axioms the projective-line and `PGL(2, ℝ)` foundations
for Section 4 (`6v_perm4.tex:672-702, 868-875, 1068-1076`) of Gorin–Kenyon (`arXiv:2408.14446`):

1. **Projective line `OnePoint ℝ` and cross-ratios**: `projHom`, `projDet`, `projCrossRatio`,
   inversion/complement identities, and standard gauge evaluation `(0, z, ∞, 1) ↦ 1 / (1 - z)`.
2. **`PGL(2, ℝ)` Möbius transformations**: `MoebiusCoeff`, action on `OnePoint ℝ`, composition,
   inversion, continuity, unconditional cross-ratio invariance (`projCrossRatio_act`), and sharp
   3-transitivity (`exists_moebius_triple`, `act_eq_of_fix_zero_infty_one`).
3. **Remark 4.2 & Remark 4.3 (`Remark_Liouville`, `Remark_Moebius`, `eq_Ansatz_trigonometric`)**:
   Liouville mixed-derivative identity, Möbius invariance of the rational ansatz, and both
   same-orientation (`-1 / r`) and opposite-orientation (`+1 / r`) trigonometric circle forms.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped OnePoint

namespace Papers.arxiv_2408_14446

/-! ### 1. Projective Line `OnePoint ℝ`, `PGL(2, ℝ)` Möbius Action, and Cross-Ratios -/

/-- Standard homogeneous lift `OnePoint ℝ → ℝ × ℝ` sending `∞ ↦ (1, 0)` and `(x : ℝ) ↦ (x, 1)`. -/
def projHom : OnePoint ℝ → ℝ × ℝ
  | ∞ => (1, 0)
  | (x : ℝ) => (x, 1)

@[simp] theorem projHom_infty : projHom ∞ = (1, 0) := rfl
@[simp] theorem projHom_coe (x : ℝ) : projHom (x : OnePoint ℝ) = (x, 1) := rfl

theorem projHom_ne_zero (z : OnePoint ℝ) : projHom z ≠ (0, 0) := by
  induction z using OnePoint.rec <;> simp

/-- Homogeneous `2 × 2` determinant pairing on `OnePoint ℝ`, extending `u - v` on `ℝ`. -/
def projDet (u v : OnePoint ℝ) : ℝ :=
  (projHom u).1 * (projHom v).2 - (projHom u).2 * (projHom v).1

@[simp] theorem projDet_coe_coe (x y : ℝ) : projDet x y = x - y := by simp [projDet]
@[simp] theorem projDet_infty_coe (y : ℝ) : projDet ∞ y = 1 := by simp [projDet]
@[simp] theorem projDet_coe_infty (x : ℝ) : projDet x ∞ = -1 := by simp [projDet]
@[simp] theorem projDet_infty_infty : projDet ∞ ∞ = 0 := by simp [projDet]

theorem projDet_antisymm (u v : OnePoint ℝ) : projDet u v = -projDet v u := by
  dsimp only [projDet]; ring

@[simp]
theorem projDet_eq_zero_iff {u v : OnePoint ℝ} : projDet u v = 0 ↔ u = v := by
  induction u using OnePoint.rec <;> induction v using OnePoint.rec <;>
    simp [projDet, sub_eq_zero]

theorem projDet_ne_zero_iff {u v : OnePoint ℝ} : projDet u v ≠ 0 ↔ u ≠ v :=
  projDet_eq_zero_iff.not

/-- Projective cross-ratio `((q₁ - p₀) / (q₀ - p₀)) * ((q₀ - p₁) / (q₁ - p₁))` on `OnePoint ℝ`
(`6v_perm4.tex:871-872, 1071`). -/
def projCrossRatio (p₀ p₁ q₀ q₁ : OnePoint ℝ) : ℝ :=
  (projDet q₁ p₀ * projDet q₀ p₁) / (projDet q₀ p₀ * projDet q₁ p₁)

/-- On finite real arguments, `projCrossRatio` agrees with the rational cross-ratio in
`eq_poly_1` and `eq_poly_2`. -/
theorem projCrossRatio_coe (x₀ x₁ y₀ y₁ : ℝ) :
    projCrossRatio x₀ x₁ y₀ y₁ =
      ((y₁ - x₀) * (y₀ - x₁)) / ((y₀ - x₀) * (y₁ - x₁)) := by
  simp [projCrossRatio]

/-- Standard gauge evaluation `(p₀, q₀, q₁) = (0, ∞, 1)` (`6v_perm4.tex:1075, 1137`):
`projCrossRatio 0 z ∞ 1 = 1 / (1 - z)`. -/
@[simp]
theorem projCrossRatio_zero_coe_infty_one (z : ℝ) :
    projCrossRatio (0 : ℝ) z ∞ (1 : ℝ) = 1 / (1 - z) := by
  simp [projCrossRatio]

theorem projCrossRatio_def (p₀ p₁ q₀ q₁ : OnePoint ℝ) :
    projCrossRatio p₀ p₁ q₀ q₁ =
      (projDet q₁ p₀ * projDet q₀ p₁) / (projDet q₀ p₀ * projDet q₁ p₁) := rfl

@[simp]
theorem projCrossRatio_infty_mid (p₀ q₁ : OnePoint ℝ) :
    projCrossRatio p₀ ∞ ∞ q₁ = 0 := by
  simp [projCrossRatio]

theorem projCrossRatio_swap_pairs (p₀ p₁ q₀ q₁ : OnePoint ℝ) :
    projCrossRatio p₀ p₁ q₀ q₁ = projCrossRatio q₀ q₁ p₀ p₁ := by
  dsimp only [projCrossRatio]
  rw [projDet_antisymm p₁ q₀, projDet_antisymm p₀ q₁,
    projDet_antisymm p₀ q₀, projDet_antisymm p₁ q₁]
  ring

/-- Real `2 × 2` matrix representative `(a, b; c, d)` of an invertible Möbius transformation with
`a * d - b * c ≠ 0`. -/
structure MoebiusCoeff where
  /-- Upper-left matrix entry `a`. -/
  a : ℝ
  /-- Upper-right matrix entry `b`. -/
  b : ℝ
  /-- Lower-left matrix entry `c`. -/
  c : ℝ
  /-- Lower-right matrix entry `d`. -/
  d : ℝ
  /-- Non-vanishing determinant condition `a * d - b * c ≠ 0`. -/
  det_ne_zero : a * d - b * c ≠ 0

namespace MoebiusCoeff

/-- Determinant `a * d - b * c` of `M : MoebiusCoeff`. -/
def det (M : MoebiusCoeff) : ℝ := M.a * M.d - M.b * M.c

theorem det_def (M : MoebiusCoeff) : M.det = M.a * M.d - M.b * M.c := rfl

/-- Identity Möbius transformation `z ↦ z`. -/
def id : MoebiusCoeff := ⟨1, 0, 0, 1, by norm_num⟩

@[simp] theorem id_a : MoebiusCoeff.id.a = 1 := rfl
@[simp] theorem id_b : MoebiusCoeff.id.b = 0 := rfl
@[simp] theorem id_c : MoebiusCoeff.id.c = 0 := rfl
@[simp] theorem id_d : MoebiusCoeff.id.d = 1 := rfl
@[simp] theorem det_id : MoebiusCoeff.id.det = 1 := by simp [det, id]

/-- Matrix product of two `MoebiusCoeff` representatives. -/
def mul (M₁ M₂ : MoebiusCoeff) : MoebiusCoeff where
  a := M₁.a * M₂.a + M₁.b * M₂.c
  b := M₁.a * M₂.b + M₁.b * M₂.d
  c := M₁.c * M₂.a + M₁.d * M₂.c
  d := M₁.c * M₂.b + M₁.d * M₂.d
  det_ne_zero := by
    have h : (M₁.a * M₂.a + M₁.b * M₂.c) * (M₁.c * M₂.b + M₁.d * M₂.d) -
        (M₁.a * M₂.b + M₁.b * M₂.d) * (M₁.c * M₂.a + M₁.d * M₂.c) =
        (M₁.a * M₁.d - M₁.b * M₁.c) * (M₂.a * M₂.d - M₂.b * M₂.c) := by ring
    rw [h]
    exact mul_ne_zero M₁.det_ne_zero M₂.det_ne_zero

@[simp] theorem mul_a (M₁ M₂ : MoebiusCoeff) :
    (M₁.mul M₂).a = M₁.a * M₂.a + M₁.b * M₂.c := rfl
@[simp] theorem mul_b (M₁ M₂ : MoebiusCoeff) :
    (M₁.mul M₂).b = M₁.a * M₂.b + M₁.b * M₂.d := rfl
@[simp] theorem mul_c (M₁ M₂ : MoebiusCoeff) :
    (M₁.mul M₂).c = M₁.c * M₂.a + M₁.d * M₂.c := rfl
@[simp] theorem mul_d (M₁ M₂ : MoebiusCoeff) :
    (M₁.mul M₂).d = M₁.c * M₂.b + M₁.d * M₂.d := rfl
@[simp] theorem det_mul (M₁ M₂ : MoebiusCoeff) :
    (M₁.mul M₂).det = M₁.det * M₂.det := by dsimp only [det, mul]; ring

/-- Adjugate inverse `(d, -b; -c, a)` representing the inverse Möbius transformation. -/
def inv (M : MoebiusCoeff) : MoebiusCoeff where
  a := M.d
  b := -M.b
  c := -M.c
  d := M.a
  det_ne_zero := by
    have h : M.d * M.a - (-M.b) * (-M.c) = M.a * M.d - M.b * M.c := by ring
    rw [h]; exact M.det_ne_zero

@[simp] theorem inv_a (M : MoebiusCoeff) : M.inv.a = M.d := rfl
@[simp] theorem inv_b (M : MoebiusCoeff) : M.inv.b = -M.b := rfl
@[simp] theorem inv_c (M : MoebiusCoeff) : M.inv.c = -M.c := rfl
@[simp] theorem inv_d (M : MoebiusCoeff) : M.inv.d = M.a := rfl
@[simp] theorem det_inv (M : MoebiusCoeff) : M.inv.det = M.det := by
  dsimp only [det, inv]; ring

/-- Linear action of `M` on `ℝ × ℝ`. -/
def linAct (M : MoebiusCoeff) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

@[simp] theorem linAct_fst (M : MoebiusCoeff) (v : ℝ × ℝ) :
    (M.linAct v).1 = M.a * v.1 + M.b * v.2 := rfl
@[simp] theorem linAct_snd (M : MoebiusCoeff) (v : ℝ × ℝ) :
    (M.linAct v).2 = M.c * v.1 + M.d * v.2 := rfl

theorem linAct_ne_zero (M : MoebiusCoeff) {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    M.linAct v ≠ (0, 0) := by
  intro h0
  have h1 : (M.linAct v).1 = 0 := congrArg Prod.fst h0
  have h2 : (M.linAct v).2 = 0 := congrArg Prod.snd h0
  dsimp only [linAct] at h1 h2
  have hx : (M.a * M.d - M.b * M.c) * v.1 = 0 := by linear_combination M.d * h1 - M.b * h2
  have hy : (M.a * M.d - M.b * M.c) * v.2 = 0 := by linear_combination -M.c * h1 + M.a * h2
  exact hv (Prod.ext ((mul_eq_zero.mp hx).resolve_left M.det_ne_zero)
    ((mul_eq_zero.mp hy).resolve_left M.det_ne_zero))

/-- Projective Möbius action on `OnePoint ℝ` (`z ↦ (a z + b) / (c z + d)`). -/
def act (M : MoebiusCoeff) (z : OnePoint ℝ) : OnePoint ℝ :=
  let v := M.linAct (projHom z)
  if v.2 = 0 then ∞ else ((v.1 / v.2 : ℝ) : OnePoint ℝ)

/-- Nonzero homogeneous scaling factor relating `M.linAct (projHom z)` to `projHom (M.act z)`. -/
def scale (M : MoebiusCoeff) (z : OnePoint ℝ) : ℝ :=
  let v := M.linAct (projHom z)
  if v.2 = 0 then v.1 else v.2

theorem scale_ne_zero (M : MoebiusCoeff) (z : OnePoint ℝ) : M.scale z ≠ 0 := by
  have hne := M.linAct_ne_zero (projHom_ne_zero z)
  dsimp only [scale]
  split_ifs with h2
  · intro h1; exact hne (Prod.ext h1 h2)
  · exact h2

theorem linAct_projHom (M : MoebiusCoeff) (z : OnePoint ℝ) :
    M.linAct (projHom z) =
      (M.scale z * (projHom (M.act z)).1, M.scale z * (projHom (M.act z)).2) := by
  dsimp only [act, scale]
  set v := M.linAct (projHom z)
  by_cases hv2 : v.2 = 0
  · ext <;> simp [hv2]
  · simp [hv2, mul_div_cancel₀ _ hv2]

theorem act_of_linAct_smul {z w : OnePoint ℝ} (M : MoebiusCoeff) {μ : ℝ} (hμ : μ ≠ 0)
    (h : M.linAct (projHom z) = (μ * (projHom w).1, μ * (projHom w).2)) :
    M.act z = w := by
  dsimp only [act]
  rw [h]
  induction w using OnePoint.rec with
  | infty => simp
  | coe x => simp [hμ]

theorem act_coe_of_ne_zero (M : MoebiusCoeff) {x : ℝ} (h : M.c * x + M.d ≠ 0) :
    M.act x = (((M.a * x + M.b) / (M.c * x + M.d) : ℝ) : OnePoint ℝ) := by
  simp [act, linAct, h]

theorem act_coe_of_eq_zero (M : MoebiusCoeff) {x : ℝ} (h : M.c * x + M.d = 0) :
    M.act x = ∞ := by
  simp [act, linAct, h]

theorem act_infty_of_ne_zero (M : MoebiusCoeff) (h : M.c ≠ 0) :
    M.act ∞ = (((M.a / M.c) : ℝ) : OnePoint ℝ) := by
  simp [act, linAct, h]

theorem act_infty_of_eq_zero (M : MoebiusCoeff) (h : M.c = 0) :
    M.act ∞ = ∞ := by
  simp [act, linAct, h]

@[simp]
theorem act_id (z : OnePoint ℝ) : MoebiusCoeff.id.act z = z :=
  act_of_linAct_smul MoebiusCoeff.id one_ne_zero (by simp [MoebiusCoeff.id, linAct])

theorem act_mul (M₁ M₂ : MoebiusCoeff) (z : OnePoint ℝ) :
    (M₁.mul M₂).act z = M₁.act (M₂.act z) := by
  have hcomp : ∀ v : ℝ × ℝ, (M₁.mul M₂).linAct v = M₁.linAct (M₂.linAct v) := fun v ↦ by
    ext <;> dsimp [mul, linAct] <;> ring
  have hlin : (M₁.mul M₂).linAct (projHom z) =
      ((M₂.scale z * M₁.scale (M₂.act z)) * (projHom (M₁.act (M₂.act z))).1,
       (M₂.scale z * M₁.scale (M₂.act z)) * (projHom (M₁.act (M₂.act z))).2) := by
    rw [hcomp, M₂.linAct_projHom z]
    have hsmul : ∀ (μ : ℝ) (w : ℝ × ℝ),
        M₁.linAct (μ * w.1, μ * w.2) = (μ * (M₁.linAct w).1, μ * (M₁.linAct w).2) :=
      fun μ w ↦ by ext <;> dsimp [linAct] <;> ring
    rw [hsmul, M₁.linAct_projHom (M₂.act z)]
    ext <;> dsimp <;> ring
  exact act_of_linAct_smul (M₁.mul M₂)
    (mul_ne_zero (M₂.scale_ne_zero z) (M₁.scale_ne_zero (M₂.act z))) hlin

@[simp]
theorem act_inv_left (M : MoebiusCoeff) (z : OnePoint ℝ) : M.inv.act (M.act z) = z := by
  rw [← act_mul]
  refine act_of_linAct_smul (M.inv.mul M) M.det_ne_zero ?_
  ext <;> dsimp [inv, mul, linAct] <;> ring

@[simp]
theorem act_inv_right (M : MoebiusCoeff) (z : OnePoint ℝ) : M.act (M.inv.act z) = z := by
  rw [← act_mul]
  refine act_of_linAct_smul (M.mul M.inv) M.det_ne_zero ?_
  ext <;> dsimp [inv, mul, linAct] <;> ring

theorem act_injective (M : MoebiusCoeff) : Function.Injective M.act :=
  Function.LeftInverse.injective M.act_inv_left

theorem act_bijective (M : MoebiusCoeff) : Function.Bijective M.act :=
  ⟨M.act_injective, fun w ↦ ⟨M.inv.act w, M.act_inv_right w⟩⟩

/-- Scaling covariance of `projDet` under `M.act`. -/
theorem projDet_act (M : MoebiusCoeff) (u v : OnePoint ℝ) :
    projDet (M.act u) (M.act v) =
      (M.det / (M.scale u * M.scale v)) * projDet u v := by
  have hu := M.linAct_projHom u
  have hv := M.linAct_projHom v
  have hsu := M.scale_ne_zero u
  have hsv := M.scale_ne_zero v
  have hdet_lin : (M.linAct (projHom u)).1 * (M.linAct (projHom v)).2 -
      (M.linAct (projHom u)).2 * (M.linAct (projHom v)).1 = M.det * projDet u v := by
    dsimp only [linAct, det, projDet]; ring
  have hrhs : (M.linAct (projHom u)).1 * (M.linAct (projHom v)).2 -
      (M.linAct (projHom u)).2 * (M.linAct (projHom v)).1 =
      (M.scale u * M.scale v) * projDet (M.act u) (M.act v) := by
    rw [hu, hv]; dsimp only [projDet]; ring
  rw [hrhs] at hdet_lin
  field_simp [hsu, hsv]
  linarith

/-- **Cross-ratio Möbius invariance (`6v_perm4.tex:882, 1073`)**: `projCrossRatio` is invariant
under every `M : MoebiusCoeff` for all `p₀, p₁, q₀, q₁ : OnePoint ℝ`. -/
theorem projCrossRatio_act (M : MoebiusCoeff) (p₀ p₁ q₀ q₁ : OnePoint ℝ) :
    projCrossRatio (M.act p₀) (M.act p₁) (M.act q₀) (M.act q₁) =
      projCrossRatio p₀ p₁ q₀ q₁ := by
  dsimp only [projCrossRatio]
  rw [M.projDet_act q₁ p₀, M.projDet_act q₀ p₁, M.projDet_act q₀ p₀, M.projDet_act q₁ p₁]
  have hd : M.det ≠ 0 := M.det_ne_zero
  have hp0 := M.scale_ne_zero p₀; have hp1 := M.scale_ne_zero p₁
  have hq0 := M.scale_ne_zero q₀; have hq1 := M.scale_ne_zero q₁
  have hfac : ((M.det / (M.scale q₁ * M.scale p₀) * projDet q₁ p₀) *
      (M.det / (M.scale q₀ * M.scale p₁) * projDet q₀ p₁)) /
      ((M.det / (M.scale q₀ * M.scale p₀) * projDet q₀ p₀) *
      (M.det / (M.scale q₁ * M.scale p₁) * projDet q₁ p₁)) =
      (((M.det ^ 2 / (M.scale p₀ * M.scale p₁ * M.scale q₀ * M.scale q₁)) *
        (projDet q₁ p₀ * projDet q₀ p₁)) /
       ((M.det ^ 2 / (M.scale p₀ * M.scale p₁ * M.scale q₀ * M.scale q₁)) *
        (projDet q₀ p₀ * projDet q₁ p₁))) := by
    congr 1 <;> field_simp [hp0, hp1, hq0, hq1]
  rw [hfac, mul_div_mul_left _ _ (div_ne_zero (pow_ne_zero 2 hd)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hp0 hp1) hq0) hq1))]

/-- Helper: every compact subset of `ℝ` is contained in `[-R, R]` for some `R ≥ 0`. -/
private lemma exists_abs_le_of_isCompact {K : Set ℝ} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, |x| ≤ R := by
  obtain ⟨R, hsub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp hK.isBounded
  refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
  have hm := Metric.mem_closedBall.mp (hsub hx)
  rw [Real.dist_eq, sub_zero] at hm
  exact hm.trans (le_max_left R 0)

/-- Every Möbius transformation `M.act : OnePoint ℝ → OnePoint ℝ` is continuous. -/
theorem continuous_act (M : MoebiusCoeff) : Continuous M.act := by
  rw [OnePoint.continuous_iff]
  by_cases hc : M.c = 0
  · -- Affine case `c = 0`: `M.act ∞ = ∞` and `M.act x = (M.a * x + M.b) / M.d`.
    have hd : M.d ≠ 0 := fun hd0 ↦ M.det_ne_zero (by simp [hc, hd0])
    have ha : M.a ≠ 0 := fun ha0 ↦ M.det_ne_zero (by simp [hc, ha0])
    have hact_coe : ∀ x : ℝ, M.act x = (((M.a * x + M.b) / M.d : ℝ) : OnePoint ℝ) := fun x ↦ by
      rw [M.act_coe_of_ne_zero (by simp [hc, hd])]; simp [hc]
    refine ⟨?_, ?_⟩
    · rw [M.act_infty_of_eq_zero hc]
      have htend : Tendsto (fun x : ℝ ↦ (M.a * x + M.b) / M.d) (coclosedCompact ℝ)
          (coclosedCompact ℝ) := by
        rw [hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact]
        rintro K ⟨hK_cl, hK_cp⟩
        obtain ⟨R, hR0, hR⟩ := exists_abs_le_of_isCompact hK_cp
        let B := (|M.d| * R + |M.b|) / |M.a|
        refine ⟨Set.Icc (-B) B, ⟨isClosed_Icc, isCompact_Icc⟩, fun x hx hmem ↦ hx ?_⟩
        have habs := hR _ hmem
        rw [abs_div] at habs
        have h1 : |M.a * x + M.b| ≤ R * |M.d| := (div_le_iff₀ (abs_pos.mpr hd)).mp habs
        have h2 : |M.a| * |x| - |M.b| ≤ |M.a * x + M.b| := by
          have htri := abs_sub_abs_le_abs_sub (M.a * x) (-M.b)
          rw [abs_mul, abs_neg, sub_neg_eq_add] at htri
          exact htri
        have h3 : |x| ≤ B := (le_div_iff₀ (abs_pos.mpr ha)).mpr (by linarith)
        exact abs_le.mp h3
      exact (OnePoint.tendsto_coe_infty.comp htend).congr fun x ↦ (hact_coe x).symm
    · simp_rw [hact_coe]
      exact OnePoint.continuous_coe.comp (((continuous_const.mul continuous_id).add
        continuous_const).div_const M.d)
  · -- Non-affine case `c ≠ 0`: pole at `x₀ := -M.d / M.c`, value at `∞` is `M.a / M.c`.
    let x₀ := -M.d / M.c
    have hx₀_eq : ∀ x : ℝ, M.c * x + M.d = M.c * (x - x₀) := fun x ↦ by
      dsimp [x₀]; field_simp [hc]; ring
    have hdecomp : ∀ {x : ℝ}, x ≠ x₀ →
        (M.a * x + M.b) / (M.c * x + M.d) =
          M.a / M.c - M.det / (M.c ^ 2 * (x - x₀)) := fun {x} hx ↦ by
      have hne : M.c * x + M.d ≠ 0 := by rw [hx₀_eq]; exact mul_ne_zero hc (sub_ne_zero.mpr hx)
      have hcx : M.c ^ 2 * (x - x₀) = M.c * (M.c * x + M.d) := by
        rw [hx₀_eq]; ring
      rw [hcx]
      dsimp only [det]
      rw [div_sub_div _ _ hc (mul_ne_zero hc hne),
        div_eq_div_iff hne (mul_ne_zero hc (mul_ne_zero hc hne))]
      ring
    refine ⟨?_, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
    · rw [M.act_infty_of_ne_zero hc]
      have htend_real : Tendsto (fun x : ℝ ↦ M.a / M.c - M.det / (M.c ^ 2 * (x - x₀)))
          (coclosedCompact ℝ) (𝓝 (M.a / M.c)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        rw [hasBasis_coclosedCompact.eventually_iff]
        let R := |x₀| + 1 + |M.det| / (M.c ^ 2 * (ε / 2))
        refine ⟨Set.Icc (-R) R, ⟨isClosed_Icc, isCompact_Icc⟩, fun x hx ↦ ?_⟩
        have habs_gt : R < |x| := by
          by_contra hle; exact hx (abs_le.mp (le_of_not_gt hle))
        have hdiff_gt : 1 + |M.det| / (M.c ^ 2 * (ε / 2)) < |x - x₀| := by
          have htri : |x| - |x₀| ≤ |x - x₀| := abs_sub_abs_le_abs_sub x x₀
          dsimp [R] at habs_gt; linarith
        have hpos_dx : 0 < |x - x₀| := lt_of_le_of_lt (by positivity) hdiff_gt
        have hc2_pos : 0 < M.c ^ 2 := sq_pos_of_ne_zero hc
        rw [Real.dist_eq, show (M.a / M.c - M.det / (M.c ^ 2 * (x - x₀))) - M.a / M.c =
          -(M.det / (M.c ^ 2 * (x - x₀))) by ring, abs_neg, abs_div, abs_mul,
          abs_of_pos hc2_pos, div_lt_iff₀ (mul_pos hc2_pos hpos_dx)]
        have h1 : |M.det| / (M.c ^ 2 * (ε / 2)) < |x - x₀| := by linarith
        have h2 := (div_lt_iff₀ (mul_pos hc2_pos (half_pos hε))).mp h1
        nlinarith [mul_pos hc2_pos hpos_dx]
      have hev_eq : (fun x : ℝ ↦ (((M.a / M.c - M.det / (M.c ^ 2 * (x - x₀)) : ℝ) : OnePoint ℝ)))
          =ᶠ[coclosedCompact ℝ] fun x : ℝ ↦ M.act x := by
        change ∀ᶠ x in coclosedCompact ℝ, _ = _
        rw [hasBasis_coclosedCompact.eventually_iff]
        refine ⟨{x₀}, ⟨isClosed_singleton, isCompact_singleton⟩, fun x hx ↦ ?_⟩
        have hne : x ≠ x₀ := hx
        rw [M.act_coe_of_ne_zero (by rw [hx₀_eq]; exact mul_ne_zero hc (sub_ne_zero.mpr hne)),
          hdecomp hne]
      exact (OnePoint.continuous_coe.continuousAt.tendsto.comp htend_real).congr' hev_eq
    · by_cases hx : x = x₀
      · subst hx
        have hact0 : M.act x₀ = ∞ := M.act_coe_of_eq_zero (by rw [hx₀_eq, sub_self, mul_zero])
        rw [ContinuousAt, hact0, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
        rintro K ⟨_, hK_cp⟩
        obtain ⟨R, hR0, hR⟩ := exists_abs_le_of_isCompact hK_cp
        let δ := |M.det| / (M.c ^ 2 * (R + |M.a / M.c| + 1))
        have hδ_pos : 0 < δ :=
          div_pos (abs_pos.mpr M.det_ne_zero) (mul_pos (sq_pos_of_ne_zero hc) (by positivity))
        filter_upwards [Metric.ball_mem_nhds x₀ hδ_pos] with y hy
        by_cases hyx : y = x₀
        · rw [hyx, hact0]; exact Or.inr rfl
        · rw [M.act_coe_of_ne_zero (by rw [hx₀_eq]; exact mul_ne_zero hc (sub_ne_zero.mpr hyx)),
            hdecomp hyx]
          refine Or.inl ⟨_, fun hmem ↦ ?_, rfl⟩
          have habs_le := hR _ hmem
          have hdist : |y - x₀| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
          have hpos_dy : 0 < |y - x₀| := abs_pos.mpr (sub_ne_zero.mpr hyx)
          have hc2_pos : 0 < M.c ^ 2 := sq_pos_of_ne_zero hc
          have hbig : R + |M.a / M.c| + 1 < |M.det / (M.c ^ 2 * (y - x₀))| := by
            rw [abs_div M.det, abs_mul, abs_of_pos hc2_pos, lt_div_iff₀ (mul_pos hc2_pos hpos_dy)]
            have h1 := (lt_div_iff₀ (mul_pos hc2_pos (by positivity))).mp hdist
            linarith
          have htri : |M.det / (M.c ^ 2 * (y - x₀))| - |M.a / M.c| ≤
              |M.a / M.c - M.det / (M.c ^ 2 * (y - x₀))| := by
            have := abs_sub_abs_le_abs_sub (M.det / (M.c ^ 2 * (y - x₀))) (M.a / M.c)
            rwa [abs_sub_comm] at this
          linarith
      · have hne0 : M.c * x + M.d ≠ 0 := by rw [hx₀_eq]; exact mul_ne_zero hc (sub_ne_zero.mpr hx)
        have hcont_rat : ContinuousAt
            (fun y : ℝ ↦ (((M.a * y + M.b) / (M.c * y + M.d) : ℝ) : OnePoint ℝ)) x :=
          OnePoint.continuous_coe.continuousAt.comp
            ((((continuous_const.mul continuous_id).add continuous_const).continuousAt).div
              (((continuous_const.mul continuous_id).add continuous_const).continuousAt) hne0)
        refine hcont_rat.congr ?_
        filter_upwards [(((continuous_const.mul continuous_id).add continuous_const).continuousAt
          |>.eventually_ne hne0)] with y hy
        exact (M.act_coe_of_ne_zero hy).symm

/-- **3-transitivity on `OnePoint ℝ`**: any triple of pairwise distinct points `(z₁, z₂, z₃)` in
`OnePoint ℝ` can be mapped to `(0, ∞, 1)` by an explicit `M : MoebiusCoeff`. -/
theorem exists_moebius_triple {z₁ z₂ z₃ : OnePoint ℝ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h13 : z₁ ≠ z₃) :
    ∃ M : MoebiusCoeff, M.act z₁ = (0 : ℝ) ∧ M.act z₂ = ∞ ∧ M.act z₃ = (1 : ℝ) := by
  let u₁ := projHom z₁; let u₂ := projHom z₂; let u₃ := projHom z₃
  have hd32 : projDet z₃ z₂ ≠ 0 := projDet_ne_zero_iff.mpr h23.symm
  have hd31 : projDet z₃ z₁ ≠ 0 := projDet_ne_zero_iff.mpr h13.symm
  have hd12 : projDet z₁ z₂ ≠ 0 := projDet_ne_zero_iff.mpr h12
  let M : MoebiusCoeff :=
    { a := projDet z₃ z₂ * u₁.2
      b := -projDet z₃ z₂ * u₁.1
      c := projDet z₃ z₁ * u₂.2
      d := -projDet z₃ z₁ * u₂.1
      det_ne_zero := by
        have hdet : (projDet z₃ z₂ * u₁.2) * (-projDet z₃ z₁ * u₂.1) -
            (-projDet z₃ z₂ * u₁.1) * (projDet z₃ z₁ * u₂.2) =
            projDet z₃ z₂ * projDet z₃ z₁ * projDet z₁ z₂ := by
          dsimp only [u₁, u₂, projDet]; ring
        rw [hdet]
        exact mul_ne_zero (mul_ne_zero hd32 hd31) hd12 }
  refine ⟨M, ?_, ?_, ?_⟩
  · refine act_of_linAct_smul M (mul_ne_zero hd31 hd12) ?_
    ext <;> dsimp only [M, linAct, u₁, u₂, projDet, projHom_coe] <;> ring
  · refine act_of_linAct_smul M (mul_ne_zero hd32 (projDet_ne_zero_iff.mpr h12.symm)) ?_
    ext <;> dsimp only [M, linAct, u₁, u₂, projDet, projHom_infty] <;> ring
  · refine act_of_linAct_smul M (mul_ne_zero hd32 hd31) ?_
    ext <;> dsimp only [M, linAct, u₁, u₂, u₃, projDet, projHom_coe] <;> ring

/-- **Rigidity of `PGL(2, ℝ)` on `(0, ∞, 1)`**: any `M : MoebiusCoeff` fixing `0`, `∞`, and `1`
acts as the identity on all of `OnePoint ℝ`. -/
theorem act_eq_of_fix_zero_infty_one (M : MoebiusCoeff)
    (h0 : M.act (0 : ℝ) = (0 : ℝ)) (hinf : M.act ∞ = ∞) (h1 : M.act (1 : ℝ) = (1 : ℝ)) :
    ∀ z : OnePoint ℝ, M.act z = z := by
  have hc : M.c = 0 := by
    by_contra hc_ne
    rw [M.act_infty_of_ne_zero hc_ne] at hinf
    exact OnePoint.coe_ne_infty _ hinf
  have hd : M.d ≠ 0 := fun hd0 ↦ M.det_ne_zero (by simp [hc, hd0])
  have hb : M.b = 0 := by
    rw [M.act_coe_of_ne_zero (by simp [hc, hd]), hc, mul_zero, zero_add, mul_zero, zero_add,
      OnePoint.coe_eq_coe, div_eq_zero_iff] at h0
    exact h0.resolve_right hd
  have ha : M.a = M.d := by
    rw [M.act_coe_of_ne_zero (by simp [hc, hd]), hc, mul_one, zero_mul, zero_add, hb, add_zero,
      OnePoint.coe_eq_coe, div_eq_one_iff_eq hd] at h1
    exact h1
  intro z
  refine act_of_linAct_smul M hd ?_
  ext <;> simp [linAct, ha, hb, hc]

/-- Two Möbius transformations agreeing on three distinct points of `OnePoint ℝ` define the same
bijection on `OnePoint ℝ`. -/
theorem act_eq_act_of_eq_on_triple (M₁ M₂ : MoebiusCoeff) {z₁ z₂ z₃ : OnePoint ℝ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h13 : z₁ ≠ z₃)
    (e1 : M₁.act z₁ = M₂.act z₁) (e2 : M₁.act z₂ = M₂.act z₂) (e3 : M₁.act z₃ = M₂.act z₃) :
    ∀ z : OnePoint ℝ, M₁.act z = M₂.act z := by
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_moebius_triple h12 h23 h13
  let K := (N.mul M₂.inv).mul (M₁.mul N.inv)
  have hK : ∀ w : OnePoint ℝ, K.act w = w := by
    refine act_eq_of_fix_zero_infty_one K ?_ ?_ ?_
    · simp only [K, act_mul, ← hN1, act_inv_left, e1]
    · simp only [K, act_mul, ← hN2, act_inv_left, e2]
    · simp only [K, act_mul, ← hN3, act_inv_left, e3]
  intro z
  have hz := hK (N.act z)
  simp only [K, act_mul, act_inv_left] at hz
  have h1 := congrArg M₂.act (congrArg N.inv.act hz)
  simpa only [act_inv_left, act_inv_right] using h1

end MoebiusCoeff

/-! ### 2. Remark 4.2 & Remark 4.3: Liouville Identity, Möbius & Trigonometric Invariance -/

/-- **Remark 4.2 (`Remark_Liouville`, `6v_perm4.tex:685-690`)**: pointwise mixed-derivative
identity `∂_x (∂_y log |φ(x) - ψ(y)|) = - φ'(x) ψ'(y) / (φ(x) - ψ(y))²` connecting `eq_Ansatz` to
the hyperbolic Liouville PDE `(ln g)_{xy} = 2 r g`. -/
theorem liouville_log_deriv_identity {φ ψ : ℝ → ℝ} {s t φ' ψ' : ℝ}
    (hφ : HasDerivAt φ φ' s) (hψ : HasDerivAt ψ ψ' t) (hne : φ s ≠ ψ t) :
    HasDerivAt (fun y ↦ Real.log |φ s - ψ y|) (-ψ' / (φ s - ψ t)) t ∧
      HasDerivAt (fun x ↦ -ψ' / (φ x - ψ t)) (φ' * ψ' / (φ s - ψ t) ^ 2) s := by
  have hsub_ne : φ s - ψ t ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨?_, ?_⟩
  · have hd_sub : HasDerivAt (fun y ↦ φ s - ψ y) (-ψ') t := hψ.const_sub (φ s)
    have hd_log := hd_sub.log hsub_ne
    simpa only [Real.log_abs] using hd_log
  · have hd_sub : HasDerivAt (fun x ↦ φ x - ψ t) φ' s := hφ.sub_const (ψ t)
    have hd_q := (hasDerivAt_const s (-ψ')).div hd_sub hsub_ne
    convert hd_q using 1
    field_simp [hsub_ne]; ring

/-- **Remark 4.3 (`Remark_Moebius`, `6v_perm4.tex:692-697`)**: simultaneous real Möbius
transformations `φ ↦ (a φ + b) / (c φ + d)`, `ψ ↦ (a ψ + b) / (c ψ + d)` preserve `eq_Ansatz`
identically wherever finite. -/
theorem moebius_ansatz_invariant (M : MoebiusCoeff) (r : ℝ) {φ ψ : ℝ → ℝ} {s t φ' ψ' : ℝ}
    (hφ : HasDerivAt φ φ' s) (hψ : HasDerivAt ψ ψ' t) (hne : φ s ≠ ψ t)
    (hden_φ : M.c * φ s + M.d ≠ 0) (hden_ψ : M.c * ψ t + M.d ≠ 0) :
    let φM := fun x ↦ (M.a * φ x + M.b) / (M.c * φ x + M.d)
    let ψM := fun y ↦ (M.a * ψ y + M.b) / (M.c * ψ y + M.d)
    φM s ≠ ψM t ∧
      -(1 / r) * (deriv φM s * deriv ψM t) / (φM s - ψM t) ^ 2 =
        -(1 / r) * (φ' * ψ') / (φ s - ψ t) ^ 2 := by
  intro φM ψM
  have hdφ : HasDerivAt φM ((M.det * φ') / (M.c * φ s + M.d) ^ 2) s := by
    have hnum : HasDerivAt (fun x ↦ M.a * φ x + M.b) (M.a * φ') s :=
      (hφ.const_mul M.a).add_const M.b
    have hden : HasDerivAt (fun x ↦ M.c * φ x + M.d) (M.c * φ') s :=
      (hφ.const_mul M.c).add_const M.d
    convert hnum.div hden hden_φ using 1
    dsimp only [MoebiusCoeff.det]; ring
  have hdψ : HasDerivAt ψM ((M.det * ψ') / (M.c * ψ t + M.d) ^ 2) t := by
    have hnum : HasDerivAt (fun y ↦ M.a * ψ y + M.b) (M.a * ψ') t :=
      (hψ.const_mul M.a).add_const M.b
    have hden : HasDerivAt (fun y ↦ M.c * ψ y + M.d) (M.c * ψ') t :=
      (hψ.const_mul M.c).add_const M.d
    convert hnum.div hden hden_ψ using 1
    dsimp only [MoebiusCoeff.det]; ring
  have hdiff : φM s - ψM t =
      M.det * (φ s - ψ t) / ((M.c * φ s + M.d) * (M.c * ψ t + M.d)) := by
    dsimp only [φM, ψM, MoebiusCoeff.det]
    rw [div_sub_div _ _ hden_φ hden_ψ,
      div_eq_div_iff (mul_ne_zero hden_φ hden_ψ) (mul_ne_zero hden_φ hden_ψ)]
    ring
  have hsub_ne : φ s - ψ t ≠ 0 := sub_ne_zero.mpr hne
  have hdet_ne : M.det ≠ 0 := M.det_ne_zero
  have hdiff_ne : φM s - ψM t ≠ 0 := by
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero hdet_ne hsub_ne) (mul_ne_zero hden_φ hden_ψ)
  refine ⟨sub_ne_zero.mp hdiff_ne, ?_⟩
  rw [hdφ.deriv, hdψ.deriv, hdiff]
  field_simp [hden_φ, hden_ψ, hdet_ne, hsub_ne]

/-- **Remark 4.3 (`eq_Ansatz_trigonometric`, `6v_perm4.tex:699-702`, same-orientation Cayley
angles)**: setting `φ(s) = tan(θ₁(s) / 2)` and `ψ(t) = tan(θ₂(t) / 2)` (the real stereographic
projection of `e^{i θ_k} = (i + φ_k) / (i - φ_k)` with the same orientation on both circles)
transforms `eq_Ansatz` with prefactor `-1 / r`. -/
theorem trigonometric_ansatz_same_orient (r : ℝ) {θ₁ θ₂ : ℝ → ℝ} {s t θ₁' θ₂' : ℝ}
    (hθ₁ : HasDerivAt θ₁ θ₁' s) (hθ₂ : HasDerivAt θ₂ θ₂' t)
    (hc₁ : Real.cos (θ₁ s / 2) ≠ 0) (hc₂ : Real.cos (θ₂ t / 2) ≠ 0)
    (hne : Real.tan (θ₁ s / 2) ≠ Real.tan (θ₂ t / 2)) :
    let φ := fun x ↦ Real.tan (θ₁ x / 2)
    let ψ := fun y ↦ Real.tan (θ₂ y / 2)
    (-(1 / r) * (deriv φ s * deriv ψ t) / (φ s - ψ t) ^ 2 =
      -(1 / r) * (θ₁' * θ₂') /
        ((Real.sin (θ₁ s) - Real.sin (θ₂ t)) ^ 2 + (Real.cos (θ₁ s) - Real.cos (θ₂ t)) ^ 2)) := by
  intro φ ψ
  have htan_deriv : ∀ (θ : ℝ → ℝ) (x₀ θ' : ℝ), HasDerivAt θ θ' x₀ →
      Real.cos (θ x₀ / 2) ≠ 0 →
      HasDerivAt (fun x ↦ Real.tan (θ x / 2)) ((θ' / 2) / Real.cos (θ x₀ / 2) ^ 2) x₀ := by
    intro θ x₀ θ' hθ hc
    have h_eq : (fun x ↦ Real.tan (θ x / 2)) =
        fun x ↦ Real.sin (θ x / 2) / Real.cos (θ x / 2) :=
      funext fun x ↦ Real.tan_eq_sin_div_cos (θ x / 2)
    rw [h_eq]
    have hsin : HasDerivAt (fun x ↦ Real.sin (θ x / 2))
        (Real.cos (θ x₀ / 2) * (θ' / 2)) x₀ := (hθ.div_const 2).sin
    have hcos : HasDerivAt (fun x ↦ Real.cos (θ x / 2))
        (-Real.sin (θ x₀ / 2) * (θ' / 2)) x₀ := (hθ.div_const 2).cos
    refine (hsin.div hcos hc).congr_deriv ?_
    have hsq := Real.sin_sq_add_cos_sq (θ x₀ / 2)
    rw [div_eq_div_iff (pow_ne_zero 2 hc) (pow_ne_zero 2 hc)]
    linear_combination (θ' / 2 * Real.cos (θ x₀ / 2) ^ 2) * hsq
  have hd₁ := htan_deriv θ₁ s θ₁' hθ₁ hc₁
  have hd₂ := htan_deriv θ₂ t θ₂' hθ₂ hc₂
  have htan_sub : Real.tan (θ₁ s / 2) - Real.tan (θ₂ t / 2) =
      Real.sin (θ₁ s / 2 - θ₂ t / 2) / (Real.cos (θ₁ s / 2) * Real.cos (θ₂ t / 2)) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
    field_simp [hc₁, hc₂]
  have hsin_ne : Real.sin (θ₁ s / 2 - θ₂ t / 2) ≠ 0 := by
    intro h0
    apply sub_ne_zero.mpr hne
    rw [htan_sub, h0, zero_div]
  have hchord : (Real.sin (θ₁ s) - Real.sin (θ₂ t)) ^ 2 +
      (Real.cos (θ₁ s) - Real.cos (θ₂ t)) ^ 2 = 4 * Real.sin (θ₁ s / 2 - θ₂ t / 2) ^ 2 := by
    set a := θ₁ s / 2; set b := θ₂ t / 2
    have h1 := Real.sin_sq_add_cos_sq (θ₁ s)
    have h2 := Real.sin_sq_add_cos_sq (θ₂ t)
    have h3 : Real.cos (θ₁ s) * Real.cos (θ₂ t) + Real.sin (θ₁ s) * Real.sin (θ₂ t) =
        Real.cos (2 * (a - b)) := by
      rw [← Real.cos_sub]; congr 1; dsimp [a, b]; ring
    have h4 := Real.cos_two_mul' (a - b)
    have h5 := Real.sin_sq_add_cos_sq (a - b)
    linear_combination h1 + h2 - 2 * h3 - 2 * h4 - 2 * h5
  rw [hd₁.deriv, hd₂.deriv]
  dsimp only [φ, ψ]
  rw [htan_sub, hchord]
  field_simp [hc₁, hc₂, hsin_ne]; ring

/-- **Remark 4.3 (`eq_Ansatz_trigonometric`, `6v_perm4.tex:700-701`, opposite-orientation circle
angles)**: setting `φ(s) = tan(θ₁(s) / 2)` and `ψ(t) = -tan(θ₂(t) / 2)` recovers the `+1 / r`
prefactor printed in `6v_perm4.tex:701`. -/
theorem trigonometric_ansatz_opp_orient (r : ℝ) {θ₁ θ₂ : ℝ → ℝ} {s t θ₁' θ₂' : ℝ}
    (hθ₁ : HasDerivAt θ₁ θ₁' s) (hθ₂ : HasDerivAt θ₂ θ₂' t)
    (hc₁ : Real.cos (θ₁ s / 2) ≠ 0) (hc₂ : Real.cos (θ₂ t / 2) ≠ 0)
    (hne : Real.tan (θ₁ s / 2) ≠ -Real.tan (θ₂ t / 2)) :
    let φ := fun x ↦ Real.tan (θ₁ x / 2)
    let ψ := fun y ↦ -Real.tan (θ₂ y / 2)
    (-(1 / r) * (deriv φ s * deriv ψ t) / (φ s - ψ t) ^ 2 =
      (1 / r) * (θ₁' * θ₂') /
        ((Real.sin (θ₁ s) - Real.sin (-θ₂ t)) ^ 2 +
          (Real.cos (θ₁ s) - Real.cos (-θ₂ t)) ^ 2)) := by
  intro φ ψ
  have hneg : HasDerivAt (fun y ↦ -θ₂ y) (-θ₂') t := hθ₂.neg
  have hc₂' : Real.cos ((-θ₂ t) / 2) ≠ 0 := by rwa [neg_div, Real.cos_neg]
  have hne' : Real.tan (θ₁ s / 2) ≠ Real.tan ((-θ₂ t) / 2) := by rwa [neg_div, Real.tan_neg]
  have h := trigonometric_ansatz_same_orient r hθ₁ hneg hc₁ hc₂' hne'
  have hψ_eq : (fun y ↦ Real.tan ((-θ₂ y) / 2)) = ψ := by
    ext y; simp [ψ, neg_div, Real.tan_neg]
  rw [hψ_eq] at h
  rw [h]; ring

end Papers.arxiv_2408_14446
end
