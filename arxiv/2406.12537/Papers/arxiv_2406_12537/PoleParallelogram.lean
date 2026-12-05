module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.PoleTriangleContinuity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Planar Parallelogram Width and Pole Diameter in $\mathbb{R}^2$

Formalizes the parallelogram observation of Section 3 (*Dual approach to $\omega_K$*) of
Mushkarov, Nikolov, and Thomas (*Lipschitzness of the width and diameter functions of convex
bodies in $\mathbb{R}^n$*, `arXiv:2406.12537`):

* `parallelogramBody`, `parallelogramHeight₁`, `parallelogramHeight₂`, and
  `parallelogram_thickness_eq_poleThickness_lt_poleDiam` (**Parallelogram observation**): for a
  non-degenerate parallelogram $K$ with heights $h_1 \le h_2$,
  $h_1 = \omega_K = \varepsilon_K < e_K(O)$ for every $O \in \mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2406_12537.parallelogramBody`
* `Papers.arxiv_2406_12537.parallelogramHeight₁`
* `Papers.arxiv_2406_12537.parallelogramHeight₂`
* `Papers.arxiv_2406_12537.parallelogram_thickness_eq_poleThickness_lt_poleDiam`

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 3, lines 448–450):
  Parallelogram observation (`parallelogramBody`, `parallelogramHeight₁`, `parallelogramHeight₂`,
  `parallelogram_thickness_eq_poleThickness_lt_poleDiam`).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Planar determinant, $90^\circ$ rotation, and basis helpers -/

section PlanarOrthoHelpers
private abbrev E₂ := EuclideanSpace ℝ (Fin 2)
private noncomputable def det2 (u v : E₂) : ℝ :=
  u 0 * v 1 - u 1 * v 0
private noncomputable def rot90 (u : E₂) : E₂ :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-u 1, u 0]
private lemma rot90_zero (u : E₂) : rot90 u 0 = -u 1 := rfl
private lemma rot90_one (u : E₂) : rot90 u 1 = u 0 := rfl
private lemma det2_self (u : E₂) : det2 u u = 0 := by simp [det2]; ring
private lemma det2_anticomm (u v : E₂) : det2 u v = -det2 v u := by simp [det2]; ring
private lemma det2_add_left (u₁ u₂ v : E₂) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp [det2]; ring
private lemma det2_add_right (u v₁ v₂ : E₂) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp [det2]; ring
private lemma det2_smul_left (c : ℝ) (u v : E₂) : det2 (c • u) v = c * det2 u v := by
  simp [det2]; ring
private lemma det2_smul_right (c : ℝ) (u v : E₂) : det2 u (c • v) = c * det2 u v := by
  simp [det2]; ring
private lemma inner_e2 (u v : E₂) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
private lemma norm_sq_e2 (u : E₂) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e2]; ring
private lemma inner_rot90_eq_det2 (u v : E₂) : inner ℝ (rot90 u) v = det2 u v := by
  rw [inner_e2, rot90_zero, rot90_one]; simp [det2]; ring
private lemma inner_rot90_self (u : E₂) : inner ℝ (rot90 u) u = 0 := by
  rw [inner_rot90_eq_det2, det2_self]
private lemma norm_rot90 (u : E₂) : ‖rot90 u‖ = ‖u‖ := by
  have h : ‖rot90 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_e2, norm_sq_e2, rot90_zero, rot90_one]; ring
  nlinarith [norm_nonneg (rot90 u), norm_nonneg u]
private lemma unit_rot90_norm {v : E₂} (hv : ‖v‖ ≠ 0) : ‖‖v‖⁻¹ • rot90 v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hv)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), norm_rot90, inv_mul_cancel₀ hv]
private lemma rot90_unit_rot90_eq (v : E₂) :
    rot90 (‖v‖⁻¹ • rot90 v) = -(‖v‖⁻¹ • v) := by
  ext i; fin_cases i <;> simp [rot90, PiLp.smul_apply, smul_eq_mul]
private lemma det2_orthonormal {u : E₂} (hu : ‖u‖ = 1) (v w : E₂) :
    det2 v w = inner ℝ u v * inner ℝ (rot90 u) w - inner ℝ (rot90 u) v * inner ℝ u w := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_e2 u; rw [hu, one_pow] at this; linarith
  rw [inner_e2, inner_rot90_eq_det2, inner_rot90_eq_det2, inner_e2]
  simp only [det2]
  linear_combination -(v 0 * w 1 - v 1 * w 0) * h1

private lemma det2_ne_zero_of_linearIndependent {v₁ v₂ : E₂}
    (hv : LinearIndependent ℝ ![v₁, v₂]) : det2 v₁ v₂ ≠ 0 := by
  have hv₂_ne : v₂ ≠ 0 := hv.ne_zero 1
  intro hdet
  rw [Fintype.linearIndependent_iff] at hv
  have h0 : v₂ 1 • v₁ - v₁ 1 • v₂ = 0 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      have : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 := hdet
      linarith
    · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
  have hlin0 := hv ![v₂ 1, -v₁ 1] (by
    simpa [Fin.sum_univ_two, sub_eq_add_neg, neg_smul] using h0)
  have hc21 : v₂ 1 = 0 := by simpa using hlin0 0
  have hc11 : v₁ 1 = 0 := by
    have : -v₁ 1 = 0 := by simpa using hlin0 1
    linarith
  have h1 : v₂ 0 • v₁ - v₁ 0 • v₂ = 0 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
    · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        hc11, hc21, mul_zero, sub_self]
  have hlin1 := hv ![v₂ 0, -v₁ 0] (by
    simpa [Fin.sum_univ_two, sub_eq_add_neg, neg_smul] using h1)
  have hc20 : v₂ 0 = 0 := by simpa using hlin1 0
  have hv₂0 : v₂ = 0 := by ext i; fin_cases i <;> simp [hc20, hc21]
  exact hv₂_ne hv₂0
private lemma exists_coord_of_det2_ne_zero {v₁ v₂ : E₂} (hdet : det2 v₁ v₂ ≠ 0) (x : E₂) :
    ∃ a b : ℝ, x = a • v₁ + b • v₂ := by
  have hdet' : v₂ 1 * v₁ 0 - v₂ 0 * v₁ 1 ≠ 0 := by
    intro h; apply hdet; simp only [det2]; linarith
  refine ⟨det2 x v₂ / det2 v₁ v₂, det2 v₁ x / det2 v₁ v₂, ?_⟩
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2] <;>
    field_simp [hdet, hdet'] <;> ring
private lemma coord_eq_zero_of_smul_add_smul_eq_zero {v₁ v₂ : E₂}
    (hdet : det2 v₁ v₂ ≠ 0) {r₁ r₂ : ℝ} (hw : r₁ • v₁ + r₂ • v₂ = 0) :
    r₁ = 0 ∧ r₂ = 0 := by
  refine ⟨?_, ?_⟩
  · have := congrArg (fun z ↦ det2 z v₂) hw
    have hz0 : det2 0 v₂ = 0 := by simp [det2]
    simp only [hz0, det2_add_left, det2_smul_left, det2_self, mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hdet
  · have := congrArg (fun z ↦ det2 v₁ z) hw
    have hz0 : det2 v₁ 0 = 0 := by simp [det2]
    simp only [hz0, det2_add_right, det2_smul_right, det2_self, mul_zero, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_right hdet
private lemma norm_gt_abs_inner_unit_of_not_orth {u v : E₂} (hu : ‖u‖ = 1)
    (horth : inner ℝ (rot90 u) v ≠ 0) : |inner ℝ u v| < ‖v‖ := by
  have hsq : ‖v‖ ^ 2 = (inner ℝ u v) ^ 2 + (inner ℝ (rot90 u) v) ^ 2 := by
    have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := norm_sq_e2 u; rw [hu, one_pow] at this; linarith
    rw [norm_sq_e2, inner_e2, inner_rot90_eq_det2]; simp only [det2]
    linear_combination -(v 0 ^ 2 + v 1 ^ 2) * h1
  have hpos : 0 < (inner ℝ (rot90 u) v) ^ 2 := sq_pos_of_ne_zero horth
  have hlt_sq : |inner ℝ u v| ^ 2 < ‖v‖ ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (inner ℝ u v), norm_nonneg v]
end PlanarOrthoHelpers
/-! ### Parallelogram observation -/
section ParallelogramObservation
/-- The parallelogram spanned by edge vectors $v_1, v_2$ from base point $p_0$ in $\mathbb{R}^2$,
$\{p_0 + t_1 v_1 + t_2 v_2 : 0 \le t_1, t_2 \le 1\}$, as a convex body. -/
noncomputable def parallelogramBody (p₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) |
    ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, ∃ t₂ ∈ Set.Icc (0 : ℝ) 1, x = p₀ + t₁ • v₁ + t₂ • v₂}
  convex' := by
    rintro x ⟨t₁, ht₁, t₂, ht₂, rfl⟩ y ⟨s₁, hs₁, s₂, hs₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * s₁,
      ⟨by nlinarith [ht₁.1, hs₁.1], by nlinarith [ht₁.2, hs₁.2]⟩,
      a * t₂ + b * s₂,
      ⟨by nlinarith [ht₂.1, hs₂.1], by nlinarith [ht₂.2, hs₂.2]⟩, ?_⟩
    calc a • (p₀ + t₁ • v₁ + t₂ • v₂) + b • (p₀ + s₁ • v₁ + s₂ • v₂)
        = (a + b) • p₀ + (a * t₁ + b * s₁) • v₁ + (a * t₂ + b * s₂) • v₂ := by module
      _ = p₀ + (a * t₁ + b * s₁) • v₁ + (a * t₂ + b * s₂) • v₂ := by rw [hab, one_smul]
  isCompact' := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hcont : Continuous (fun q : ℝ × ℝ ↦ p₀ + q.1 • v₁ + q.2 • v₂) := by fun_prop
    convert hcomp.image hcont using 1
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
    tauto
  nonempty' :=
    ⟨p₀, 0, Set.left_mem_Icc.mpr zero_le_one, 0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩
/-- The height $h_1$ of the parallelogram spanned by $v_1, v_2$ perpendicular to $v_1$. -/
noncomputable def parallelogramHeight₁ (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |det2 v₁ v₂| / ‖v₁‖
/-- The height $h_2$ of the parallelogram spanned by $v_1, v_2$ perpendicular to $v_2$. -/
noncomputable def parallelogramHeight₂ (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |det2 v₁ v₂| / ‖v₂‖
private lemma mem_parallelogram_center_add (p₀ v₁ v₂ : E₂) {r₁ r₂ : ℝ}
    (hr₁ : |r₁| ≤ 1 / 2) (hr₂ : |r₂| ≤ 1 / 2) :
    p₀ + (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ + r₁ • v₁ + r₂ • v₂ ∈
      (parallelogramBody p₀ v₁ v₂ : Set E₂) := by
  rcases abs_le.mp hr₁ with ⟨h1a, h1b⟩
  rcases abs_le.mp hr₂ with ⟨h2a, h2b⟩
  refine ⟨1 / 2 + r₁, ⟨by linarith, by linarith⟩, 1 / 2 + r₂, ⟨by linarith, by linarith⟩, ?_⟩
  module
private lemma nonempty_interior_parallelogramBody {p₀ v₁ v₂ : E₂}
    (hdet : det2 v₁ v₂ ≠ 0) : (interior (parallelogramBody p₀ v₁ v₂ : Set E₂)).Nonempty := by
  have hdet' : v₂ 1 * v₁ 0 - v₂ 0 * v₁ 1 ≠ 0 := by
    intro h; apply hdet; simp only [det2]; linarith
  let c₁ : E₂ → ℝ := fun x ↦ det2 (x - p₀) v₂ / det2 v₁ v₂
  let c₂ : E₂ → ℝ := fun x ↦ det2 v₁ (x - p₀) / det2 v₁ v₂
  have hc1_cont : Continuous c₁ := by
    unfold c₁ det2; simp only [PiLp.sub_apply]; fun_prop
  have hc2_cont : Continuous c₂ := by
    unfold c₂ det2; simp only [PiLp.sub_apply]; fun_prop
  let U : Set E₂ := {x | 0 < c₁ x ∧ c₁ x < 1 ∧ 0 < c₂ x ∧ c₂ x < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hc1_cont).inter ((isOpen_lt hc1_cont continuous_const).inter
      ((isOpen_lt continuous_const hc2_cont).inter (isOpen_lt hc2_cont continuous_const)))
  have hU_sub : U ⊆ (parallelogramBody p₀ v₁ v₂ : Set E₂) := by
    intro x hx
    refine ⟨c₁ x, ⟨hx.1.le, hx.2.1.le⟩, c₂ x, ⟨hx.2.2.1.le, hx.2.2.2.le⟩, ?_⟩
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, c₁, c₂, det2, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hdet, hdet'] <;> ring
  refine ⟨p₀ + (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂, mem_interior.mpr ⟨U, hU_sub, hU_open, ?_⟩⟩
  have h1 : c₁ (p₀ + (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) = 1 / 2 := by
    have hsub : (p₀ + (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) - p₀ =
        (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ := by module
    simp only [c₁, hsub, det2_add_left, det2_smul_left, det2_self, mul_zero, add_zero]
    exact mul_div_cancel_right₀ (1 / 2 : ℝ) hdet
  have h2 : c₂ (p₀ + (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) = 1 / 2 := by
    have hsub : (p₀ + (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) - p₀ =
        (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ := by module
    simp only [c₂, hsub, det2_add_right, det2_smul_right, det2_self, mul_zero, zero_add]
    exact mul_div_cancel_right₀ (1 / 2 : ℝ) hdet
  simp only [U, mem_ofPred_eq, h1, h2]; norm_num
private lemma innerSupportFun_parallelogramBody_le (p₀ v₁ v₂ u : E₂) :
    (parallelogramBody p₀ v₁ v₂).innerSupportFun u ≤ inner ℝ p₀ u +
      (if 0 ≤ inner ℝ u v₁ then inner ℝ u v₁ else 0) +
      (if 0 ≤ inner ℝ u v₂ then inner ℝ u v₂ else 0) := by
  rw [(parallelogramBody p₀ v₁ v₂).innerSupportFun_def]
  refine csSup_le ((parallelogramBody p₀ v₁ v₂).nonempty.image _) ?_
  rintro _ ⟨x, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, rfl⟩
  dsimp only
  have hid : inner ℝ (p₀ + t₁ • v₁ + t₂ • v₂) u =
      inner ℝ p₀ u + t₁ * inner ℝ u v₁ + t₂ * inner ℝ u v₂ := by
    simp only [inner_add_left, real_inner_smul_left]; simp only [real_inner_comm]
  rw [hid]
  have h1 : t₁ * inner ℝ u v₁ ≤ if 0 ≤ inner ℝ u v₁ then inner ℝ u v₁ else 0 := by
    split_ifs with hp; · nlinarith [ht₁.1, ht₁.2]
    · push Not at hp; nlinarith [ht₁.1, ht₁.2]
  have h2 : t₂ * inner ℝ u v₂ ≤ if 0 ≤ inner ℝ u v₂ then inner ℝ u v₂ else 0 := by
    split_ifs with hp; · nlinarith [ht₂.1, ht₂.2]
    · push Not at hp; nlinarith [ht₂.1, ht₂.2]
  linarith
private lemma dirWidth_parallelogramBody (p₀ v₁ v₂ u : E₂) :
    dirWidth (parallelogramBody p₀ v₁ v₂) u = |inner ℝ u v₁| + |inner ℝ u v₂| := by
  let K := parallelogramBody p₀ v₁ v₂
  rw [dirWidth_def, K.innerWidth_def]
  apply le_antisymm
  · have hpos := innerSupportFun_parallelogramBody_le p₀ v₁ v₂ u
    have hneg := innerSupportFun_parallelogramBody_le p₀ v₁ v₂ (-u)
    simp only [inner_neg_right, inner_neg_left] at hneg
    have habs : (if 0 ≤ inner ℝ u v₁ then inner ℝ u v₁ else 0) +
        (if 0 ≤ inner ℝ u v₂ then inner ℝ u v₂ else 0) +
        ((if 0 ≤ -inner ℝ u v₁ then -inner ℝ u v₁ else 0) +
          (if 0 ≤ -inner ℝ u v₂ then -inner ℝ u v₂ else 0)) =
        |inner ℝ u v₁| + |inner ℝ u v₂| := by
      have hid : ∀ x : ℝ, (if 0 ≤ x then x else 0) + (if 0 ≤ -x then -x else 0) = |x| := by
        intro x
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · have h1 : ¬ 0 ≤ x := not_le.mpr hx
          have h2 : 0 ≤ -x := by linarith
          simp [h1, h2, abs_of_neg hx]
        · simp
        · have h1 : 0 ≤ x := hx.le
          have h2 : ¬ 0 ≤ -x := not_le.mpr (by linarith)
          simp [h1, h2, abs_of_nonneg hx.le]
      linarith [hid (inner ℝ u v₁), hid (inner ℝ u v₂)]
    linarith
  · let t₁ : ℝ := if 0 ≤ inner ℝ u v₁ then 1 else 0
    let t₂ : ℝ := if 0 ≤ inner ℝ u v₂ then 1 else 0
    let s₁ : ℝ := if 0 ≤ inner ℝ u v₁ then 0 else 1
    let s₂ : ℝ := if 0 ≤ inner ℝ u v₂ then 0 else 1
    have hx : p₀ + t₁ • v₁ + t₂ • v₂ ∈ (K : Set E₂) := by
      refine ⟨t₁, ?_, t₂, ?_, rfl⟩ <;> dsimp only [t₁, t₂] <;> split_ifs <;> norm_num
    have hy : p₀ + s₁ • v₁ + s₂ • v₂ ∈ (K : Set E₂) := by
      refine ⟨s₁, ?_, s₂, ?_, rfl⟩ <;> dsimp only [s₁, s₂] <;> split_ifs <;> norm_num
    have h1 := K.inner_le_innerSupportFun u hx
    have h2 := K.inner_le_innerSupportFun (-u) hy
    rw [inner_neg_right] at h2
    have heq : inner ℝ (p₀ + t₁ • v₁ + t₂ • v₂) u - inner ℝ (p₀ + s₁ • v₁ + s₂ • v₂) u =
        |inner ℝ u v₁| + |inner ℝ u v₂| := by
      simp only [inner_add_left, real_inner_smul_left, t₁, t₂, s₁, s₂]
      simp only [real_inner_comm]
      split_ifs with hp1 hp2 hp2
      · rw [abs_of_nonneg hp1, abs_of_nonneg hp2]; ring
      · push Not at hp2; rw [abs_of_nonneg hp1, abs_of_neg hp2]; ring
      · push Not at hp1; rw [abs_of_neg hp1, abs_of_nonneg hp2]; ring
      · push Not at hp1 hp2; rw [abs_of_neg hp1, abs_of_neg hp2]; ring
    linarith

private lemma inner_rot90_decomp (u w : E₂) :
    inner ℝ u w • u + inner ℝ (rot90 u) w • rot90 u = ‖u‖ ^ 2 • w := by
  ext i; fin_cases i <;>
    (simp [Fin.zero_eta, Fin.mk_one, rot90, inner_e2, norm_sq_e2,
       PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
     ring)

private lemma abs_add_mul_le_half_of_nonpos {s lam d : ℝ} (hs : |s| = 1 / 2)
    (hlam : 0 < lam) (hle : lam ≤ 1 / |d|) (hprod : s * d ≤ 0) :
    |s + lam * d| ≤ 1 / 2 := by
  have hd0 : d ≠ 0 := by
    intro h; rw [h, abs_zero, div_zero] at hle; linarith
  have h1 : |lam * d| ≤ 1 := by
    rw [abs_mul, abs_of_pos hlam]
    exact (mul_le_mul_of_nonneg_right hle (abs_nonneg d)).trans
      (by rw [one_div_mul_cancel (abs_ne_zero.mpr hd0)])
  have hsgn : s * (lam * d) ≤ 0 := by nlinarith
  rcases le_or_gt 0 s with hsp | hsn
  · have hseq : s = 1 / 2 := by have := abs_of_nonneg hsp; linarith
    have hd_le : lam * d ≤ 0 := by nlinarith
    have hd_ge : -1 ≤ lam * d := by linarith [abs_le.mp h1]
    rw [abs_le]; constructor <;> linarith
  · have hseq : s = -(1 / 2) := by have := abs_of_neg hsn; linarith
    have hd_ge : 0 ≤ lam * d := by nlinarith
    have hd_le : lam * d ≤ 1 := by linarith [abs_le.mp h1]
    rw [abs_le]; constructor <;> linarith
private lemma inner_rot90_not_diag_eq_zero
    {v₁ v₂ u₁ : E₂} {α β s₁ s₂ : ℝ} (hdet : det2 v₁ v₂ ≠ 0)
    (hh : parallelogramHeight₁ v₁ v₂ ≤ parallelogramHeight₂ v₁ v₂)
    (hv₁0 : ‖v₁‖ ≠ 0) (hv₂0 : ‖v₂‖ ≠ 0)
    (hu₁_norm : ‖u₁‖ = 1) (hu₁_v₁ : inner ℝ u₁ v₁ = 0)
    (hu₁_coord : u₁ = α • v₁ + β • v₂) (hβ0 : β ≠ 0)
    (hs₁_abs : |s₁| = 1 / 2) (hs₂_abs : |s₂| = 1 / 2) :
    inner ℝ (rot90 u₁) (s₁ • v₁ + s₂ • v₂) ≠ 0 := by
  have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hv₁0)
  have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hv₂0)
  intro horth_s
  have hs_u1 : s₁ • v₁ + s₂ • v₂ = inner ℝ u₁ (s₁ • v₁ + s₂ • v₂) • u₁ := by
    have hdecomp := inner_rot90_decomp u₁ (s₁ • v₁ + s₂ • v₂)
    rw [hu₁_norm, one_pow, one_smul, horth_s, zero_smul, add_zero] at hdecomp
    exact hdecomp.symm
  have hdet_s : det2 (s₁ • v₁ + s₂ • v₂) u₁ = 0 := by
    rw [hs_u1, det2_smul_left, det2_self, mul_zero]
  have hdet_calc : det2 (s₁ • v₁ + s₂ • v₂) u₁ = (s₁ * β - s₂ * α) * det2 v₁ v₂ := by
    rw [hu₁_coord]
    simp only [det2_add_left, det2_add_right, det2_smul_left, det2_smul_right, det2_self]
    rw [det2_anticomm v₂ v₁]; ring
  rw [hdet_calc] at hdet_s
  have hsb : s₁ * β = s₂ * α := by
    have := mul_eq_zero.mp hdet_s |>.resolve_right hdet; linarith
  have hsq_eq : (s₁ * β) ^ 2 = (s₂ * α) ^ 2 := by rw [hsb]
  have hs1_sq : s₁ ^ 2 = 1 / 4 := by
    have : |s₁| ^ 2 = 1 / 4 := by rw [hs₁_abs]; norm_num
    rwa [sq_abs] at this
  have hs2_sq : s₂ ^ 2 = 1 / 4 := by
    have : |s₂| ^ 2 = 1 / 4 := by rw [hs₂_abs]; norm_num
    rwa [sq_abs] at this
  have hu1_v1_eq : inner ℝ u₁ v₁ = α * ‖v₁‖ ^ 2 + β * inner ℝ v₁ v₂ := by
    rw [hu₁_coord, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm]
  rw [hu₁_v₁] at hu1_v1_eq
  have hlag : (‖v₁‖ * ‖v₂‖) ^ 2 - (inner ℝ v₁ v₂) ^ 2 = (det2 v₁ v₂) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, det2]; ring
  have h1_sq : (α * ‖v₁‖ ^ 2) ^ 2 = (β * inner ℝ v₁ v₂) ^ 2 := by
    have : α * ‖v₁‖ ^ 2 = -(β * inner ℝ v₁ v₂) := by linarith
    rw [this]; ring
  have h2_sq : α ^ 2 = β ^ 2 := by
    linear_combination -4 * hsq_eq + 4 * β ^ 2 * hs1_sq - 4 * α ^ 2 * hs2_sq
  have hβ_sq_pos : 0 < β ^ 2 := sq_pos_of_ne_zero hβ0
  have hnorm_eq_sq : ‖v₁‖ ^ 4 = (inner ℝ v₁ v₂) ^ 2 := by
    have : β ^ 2 * ‖v₁‖ ^ 4 = β ^ 2 * (inner ℝ v₁ v₂) ^ 2 := by
      linear_combination h1_sq - ‖v₁‖ ^ 4 * h2_sq
    exact mul_left_cancel₀ hβ_sq_pos.ne' this
  have hinner_sq_lt : (inner ℝ v₁ v₂) ^ 2 < ‖v₁‖ ^ 4 := by
    have hv₂_le_v₁ : ‖v₂‖ ≤ ‖v₁‖ := by
      have h1 : |det2 v₁ v₂| / ‖v₁‖ ≤ |det2 v₁ v₂| / ‖v₂‖ := hh
      rw [div_le_div_iff₀ hv₁_pos hv₂_pos] at h1
      have hdet_pos : 0 < |det2 v₁ v₂| := abs_pos.mpr hdet
      nlinarith
    have hdet_sq_pos : 0 < (det2 v₁ v₂) ^ 2 := sq_pos_of_ne_zero hdet
    have hsq_le : (‖v₁‖ * ‖v₂‖) ^ 2 ≤ ‖v₁‖ ^ 4 := by
      have h1 : ‖v₁‖ * ‖v₂‖ ≤ ‖v₁‖ ^ 2 := by
        calc ‖v₁‖ * ‖v₂‖ ≤ ‖v₁‖ * ‖v₁‖ := by gcongr
          _ = ‖v₁‖ ^ 2 := by ring
      calc (‖v₁‖ * ‖v₂‖) ^ 2 ≤ (‖v₁‖ ^ 2) ^ 2 := by gcongr
        _ = ‖v₁‖ ^ 4 := by ring
    linarith
  linarith
private lemma parallelogram_lt_poleDiam_of_collinear_u1
    {p₀ v₁ v₂ O u₁ u₂ : E₂} (hdet : det2 v₁ v₂ ≠ 0)
    (hh : parallelogramHeight₁ v₁ v₂ ≤ parallelogramHeight₂ v₁ v₂)
    (hv₁0 : ‖v₁‖ ≠ 0) (hv₂0 : ‖v₂‖ ≠ 0)
    (hu₁_norm : ‖u₁‖ = 1) (hu₁_v₁ : inner ℝ u₁ v₁ = 0)
    (hu₁_v₂ : |inner ℝ u₁ v₂| = parallelogramHeight₁ v₁ v₂)
    (hu₂_norm : ‖u₂‖ = 1) (hu₂_v₂ : inner ℝ u₂ v₂ = 0)
    (hu₂_v₁ : |inner ℝ u₂ v₁| = parallelogramHeight₂ v₁ v₂)
    {c : ℝ} (hc0 : c ≠ 0)
    (hOM_u1 : O - (p₀ + (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) = c • u₁) :
    parallelogramHeight₁ v₁ v₂ < poleDiam (parallelogramBody p₀ v₁ v₂) O := by
  let K := parallelogramBody p₀ v₁ v₂
  let M : E₂ := p₀ + (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂
  obtain ⟨α, β, hu₁_coord⟩ := exists_coord_of_det2_ne_zero hdet u₁
  have hβ0 : β ≠ 0 := by
    intro hβ
    have h0 : inner ℝ u₁ v₁ = α * ‖v₁‖ ^ 2 := by
      rw [hu₁_coord, hβ, zero_smul, add_zero, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    rw [hu₁_v₁] at h0
    have hα : α = 0 :=
      (mul_eq_zero.mp h0.symm).resolve_right (pow_ne_zero 2 hv₁0)
    have hu0 : u₁ = 0 := by rw [hu₁_coord, hα, hβ, zero_smul, zero_smul, add_zero]
    rw [hu0, norm_zero] at hu₁_norm
    norm_num at hu₁_norm
  let s₂ : ℝ := if 0 < c * β then -(1 / 2) else 1 / 2
  have hs₂_abs : |s₂| = 1 / 2 := by dsimp only [s₂]; split_ifs <;> norm_num
  have hs₂_sign : s₂ * (c * β) < 0 := by
    dsimp only [s₂]; split_ifs with hp
    · nlinarith
    · push Not at hp; have : c * β < 0 := lt_of_le_of_ne hp (mul_ne_zero hc0 hβ0); nlinarith
  let s₁ : ℝ := if 0 ≤ c * α then -(1 / 2) else 1 / 2
  have hs₁_abs : |s₁| = 1 / 2 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hs₁_sign : s₁ * (c * α) ≤ 0 := by
    dsimp only [s₁]; split_ifs with hp
    · nlinarith
    · push Not at hp; nlinarith
  let x : E₂ := M + s₁ • v₁ + s₂ • v₂
  have hx_mem : x ∈ K := mem_parallelogram_center_add p₀ v₁ v₂ hs₁_abs.le hs₂_abs.le
  let d₁ : ℝ := c * α - s₁
  let d₂ : ℝ := c * β - s₂
  have hd₂_abs : |d₂| = |c * β| + 1 / 2 := by
    dsimp only [d₂, s₂]; split_ifs with hp
    · rw [abs_of_pos hp, abs_of_pos (by linarith)]; ring
    · push Not at hp; have hneg : c * β < 0 := lt_of_le_of_ne hp (mul_ne_zero hc0 hβ0)
      rw [abs_of_neg hneg, abs_of_neg (by linarith)]; ring
  have hd₂_pos : 0 < |d₂| := by linarith [abs_nonneg (c * β)]
  let lam : ℝ := if d₁ = 0 then 1 / |d₂| else min (1 / |d₂|) (1 / |d₁|)
  have hlam_pos : 0 < lam := by
    dsimp only [lam]; split_ifs with hd10
    · positivity
    · exact lt_min (by positivity) (div_pos one_pos (abs_pos.mpr hd10))
  have hlam_le_d₂ : lam ≤ 1 / |d₂| := by
    dsimp only [lam]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hlam_le_d₁ : d₁ ≠ 0 → lam ≤ 1 / |d₁| := by
    intro hd10; simp only [lam, hd10, ↓reduceIte]; exact min_le_right _ _
  let y : E₂ := M + (s₁ + lam * d₁) • v₁ + (s₂ + lam * d₂) • v₂
  have hy_mem : y ∈ K := by
    refine mem_parallelogram_center_add p₀ v₁ v₂ ?_ ?_
    · by_cases hd10 : d₁ = 0
      · rw [hd10, mul_zero, add_zero]; exact hs₁_abs.le
      · have hs1_sq : s₁ ^ 2 = 1 / 4 := by
          have : |s₁| ^ 2 = 1 / 4 := by rw [hs₁_abs]; norm_num
          rwa [sq_abs] at this
        have hprod1 : s₁ * d₁ ≤ 0 := by dsimp only [d₁]; nlinarith
        exact abs_add_mul_le_half_of_nonpos hs₁_abs hlam_pos (hlam_le_d₁ hd10) hprod1
    · have hs2_sq : s₂ ^ 2 = 1 / 4 := by
        have : |s₂| ^ 2 = 1 / 4 := by rw [hs₂_abs]; norm_num
        rwa [sq_abs] at this
      have hprod2 : s₂ * d₂ ≤ 0 := by dsimp only [d₂]; nlinarith
      exact abs_add_mul_le_half_of_nonpos hs₂_abs hlam_pos hlam_le_d₂ hprod2
  have hOx_coord : O - x = d₁ • v₁ + d₂ • v₂ := by
    have : O - x = (O - M) - (s₁ • v₁ + s₂ • v₂) := by simp only [x, M]; module
    rw [this, hOM_u1, hu₁_coord]; simp only [d₁, d₂]; module
  have hy_sub_x : y - x = lam • (O - x) := by
    simp only [y, x, hOx_coord]; module
  have hO_comb : O = (1 - lam⁻¹) • x + lam⁻¹ • y := by
    have h1 : lam⁻¹ • (y - x) = O - x := by
      rw [hy_sub_x, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
    calc O = x + (O - x) := by module
      _ = x + lam⁻¹ • (y - x) := by rw [h1]
      _ = (1 - lam⁻¹) • x + lam⁻¹ • y := by module
  have hlen_le : ‖y - x‖ ≤ poleDiam K O := by
    rw [norm_sub_rev]; exact le_poleDiam_of_mem K hx_mem hy_mem hO_comb
  have horth_Ox : inner ℝ (rot90 u₁) (O - x) ≠ 0 := by
    have hOx : O - x = c • u₁ - (s₁ • v₁ + s₂ • v₂) := by
      have h1 : O - M = c • u₁ := hOM_u1
      simp only [x]; rw [← h1]; module
    rw [hOx, inner_sub_right, real_inner_smul_right, inner_rot90_self, mul_zero, zero_sub,
      neg_ne_zero]
    exact inner_rot90_not_diag_eq_zero hdet hh hv₁0 hv₂0 hu₁_norm hu₁_v₁ hu₁_coord hβ0
      hs₁_abs hs₂_abs
  have horth_yx : inner ℝ (rot90 u₁) (y - x) ≠ 0 := by
    rw [hy_sub_x, real_inner_smul_right]; exact mul_ne_zero hlam_pos.ne' horth_Ox
  by_cases hhit2 : lam = 1 / |d₂|
  · have hgt := norm_gt_abs_inner_unit_of_not_orth hu₁_norm horth_yx
    have hiu : |inner ℝ u₁ (y - x)| = parallelogramHeight₁ v₁ v₂ := by
      have hdiff_y : y - x = (lam * d₁) • v₁ + (lam * d₂) • v₂ := by simp only [y, x]; module
      rw [hdiff_y, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hu₁_v₁, mul_zero, zero_add, abs_mul, hu₁_v₂, hhit2, abs_mul,
        abs_of_pos (div_pos one_pos hd₂_pos), one_div_mul_cancel hd₂_pos.ne', one_mul]
    calc parallelogramHeight₁ v₁ v₂ = |inner ℝ u₁ (y - x)| := hiu.symm
      _ < ‖y - x‖ := hgt
      _ ≤ poleDiam K O := hlen_le
  · have hd10 : d₁ ≠ 0 := by intro h; apply hhit2; simp only [lam, h, ↓reduceIte]
    have hhit1 : lam = 1 / |d₁| := by
      have : lam = min (1 / |d₂|) (1 / |d₁|) := by simp only [lam, hd10, ↓reduceIte]
      rcases min_cases (1 / |d₂|) (1 / |d₁|) with ⟨h, _⟩ | ⟨h, _⟩
      · exact False.elim (hhit2 (this.trans h))
      · exact this.trans h
    have hge2 : parallelogramHeight₂ v₁ v₂ ≤ ‖y - x‖ := by
      have hdiff_y : y - x = (lam * d₁) • v₁ + (lam * d₂) • v₂ := by simp only [y, x]; module
      calc parallelogramHeight₂ v₁ v₂
          = |inner ℝ u₂ (y - x)| := by
            rw [hdiff_y, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              hu₂_v₂, mul_zero, add_zero, abs_mul, hu₂_v₁, hhit1, abs_mul,
              abs_of_pos (div_pos one_pos (abs_pos.mpr hd10)),
              one_div_mul_cancel (abs_ne_zero.mpr hd10), one_mul]
        _ ≤ ‖u₂‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
        _ = ‖y - x‖ := by rw [hu₂_norm, one_mul]
    by_cases hlt_h : parallelogramHeight₁ v₁ v₂ < parallelogramHeight₂ v₁ v₂
    · exact hlt_h.trans_le (hge2.trans hlen_le)
    · have heq_h : parallelogramHeight₁ v₁ v₂ = parallelogramHeight₂ v₁ v₂ :=
        le_antisymm hh (not_lt.mp hlt_h)
      have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hv₁0)
      have hv_eq : ‖v₁‖ = ‖v₂‖ := by
        have h1 : |det2 v₁ v₂| / ‖v₁‖ = |det2 v₁ v₂| / ‖v₂‖ := heq_h
        rw [div_eq_div_iff hv₁0 hv₂0] at h1
        exact mul_left_cancel₀ (abs_ne_zero.mpr hdet) h1.symm
      have hα_lt_β : |α| < |β| := by
        have hu1_v1_eq : α * ‖v₁‖ ^ 2 = -(β * inner ℝ v₁ v₂) := by
          have h0 : inner ℝ u₁ v₁ = α * ‖v₁‖ ^ 2 + β * inner ℝ v₁ v₂ := by
            rw [hu₁_coord, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq, real_inner_comm]
          rw [hu₁_v₁] at h0; linarith
        have h1_sq : α ^ 2 * ‖v₁‖ ^ 4 = β ^ 2 * (inner ℝ v₁ v₂) ^ 2 := by
          have := congrArg (fun x ↦ x ^ 2) hu1_v1_eq; linarith
        have hlag : (‖v₁‖ * ‖v₂‖) ^ 2 - (inner ℝ v₁ v₂) ^ 2 = (det2 v₁ v₂) ^ 2 := by
          rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
            star_trivial, det2]; ring
        have hdet_sq_pos : 0 < (det2 v₁ v₂) ^ 2 := sq_pos_of_ne_zero hdet
        have hinner_lt : (inner ℝ v₁ v₂) ^ 2 < ‖v₁‖ ^ 4 := by
          have hsq : (‖v₁‖ * ‖v₂‖) ^ 2 = ‖v₁‖ ^ 4 := by rw [← hv_eq]; ring
          linarith
        have hβ_sq_pos : 0 < β ^ 2 := sq_pos_of_ne_zero hβ0
        have hα_sq_lt : α ^ 2 < β ^ 2 := by
          have hmul : α ^ 2 * ‖v₁‖ ^ 4 < β ^ 2 * ‖v₁‖ ^ 4 := by
            calc α ^ 2 * ‖v₁‖ ^ 4 = β ^ 2 * (inner ℝ v₁ v₂) ^ 2 := h1_sq
              _ < β ^ 2 * ‖v₁‖ ^ 4 := mul_lt_mul_of_pos_left hinner_lt hβ_sq_pos
          exact lt_of_mul_lt_mul_right hmul (by positivity)
        have hsq_abs : |α| ^ 2 < |β| ^ 2 := by rwa [sq_abs, sq_abs]
        nlinarith [abs_nonneg α, abs_nonneg β]
      have hd1_lt_d2 : |d₁| < |d₂| := by
        have hca_lt : |c * α| < |c * β| := by
          rw [abs_mul, abs_mul]
          exact mul_lt_mul_of_pos_left hα_lt_β (abs_pos.mpr hc0)
        have hd1_le : |d₁| ≤ |c * α| + 1 / 2 := by
          calc |d₁| = |c * α - s₁| := rfl
            _ ≤ |c * α| + |s₁| := abs_sub _ _
            _ = |c * α| + 1 / 2 := by rw [hs₁_abs]
        linarith
      have hd1_pos : 0 < |d₁| := abs_pos.mpr hd10
      have hinv_lt : 1 / |d₂| < 1 / |d₁| := one_div_lt_one_div_of_lt hd1_pos hd1_lt_d2
      have hlam_eq : lam = 1 / |d₂| := by
        simp only [lam, hd10, ↓reduceIte, min_eq_left hinv_lt.le]
      exact False.elim (hhit2 hlam_eq)
private lemma parallelogram_thickness_lt_poleDiam_of_ne_center
    {p₀ v₁ v₂ O : E₂} (hdet : det2 v₁ v₂ ≠ 0)
    (hh : parallelogramHeight₁ v₁ v₂ ≤ parallelogramHeight₂ v₁ v₂)
    (hOM_ne : O ≠ p₀ + (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) :
    parallelogramHeight₁ v₁ v₂ < poleDiam (parallelogramBody p₀ v₁ v₂) O := by
  let K := parallelogramBody p₀ v₁ v₂
  let M : E₂ := p₀ + (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂
  have hv₁0 : ‖v₁‖ ≠ 0 := fun h ↦ hdet (by rw [norm_eq_zero.mp h]; simp [det2])
  have hv₂0 : ‖v₂‖ ≠ 0 := fun h ↦ hdet (by rw [norm_eq_zero.mp h]; simp [det2])
  have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hv₁0)
  have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hv₂0)
  let u₁ : E₂ := ‖v₁‖⁻¹ • rot90 v₁
  have hu₁_norm : ‖u₁‖ = 1 := unit_rot90_norm hv₁0
  have hu₁_v₁ : inner ℝ u₁ v₁ = 0 := by
    simp only [u₁, real_inner_smul_left, inner_rot90_self, mul_zero]
  have hu₁_v₂ : |inner ℝ u₁ v₂| = parallelogramHeight₁ v₁ v₂ := by
    simp only [u₁, real_inner_smul_left, inner_rot90_eq_det2, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hv₁_pos.le), parallelogramHeight₁, div_eq_inv_mul]
  let u₂ : E₂ := ‖v₂‖⁻¹ • rot90 v₂
  have hu₂_norm : ‖u₂‖ = 1 := unit_rot90_norm hv₂0
  have hu₂_v₂ : inner ℝ u₂ v₂ = 0 := by
    simp only [u₂, real_inner_smul_left, inner_rot90_self, mul_zero]
  have hu₂_v₁ : |inner ℝ u₂ v₁| = parallelogramHeight₂ v₁ v₂ := by
    simp only [u₂, real_inner_smul_left, inner_rot90_eq_det2, det2_anticomm v₂ v₁, abs_mul,
      abs_neg, abs_of_nonneg (inv_nonneg.mpr hv₂_pos.le), parallelogramHeight₂, div_eq_inv_mul]
  obtain ⟨c₁, c₂, hOM⟩ := exists_coord_of_det2_ne_zero hdet (O - M)
  have hOM0 : ¬ (c₁ = 0 ∧ c₂ = 0) := by
    rintro ⟨hc1, hc2⟩
    apply hOM_ne
    have : O - M = 0 := by rw [hOM, hc1, hc2, zero_smul, zero_smul, add_zero]
    exact sub_eq_zero.mp this
  push Not at hOM0
  let m : ℝ := max |c₁| |c₂|
  have hm_pos : 0 < m := by
    by_cases hc1 : c₁ = 0
    · exact lt_of_lt_of_le (abs_pos.mpr (hOM0 hc1)) (le_max_right _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr hc1) (le_max_left _ _)
  have h2m_pos : 0 < 2 * m := by linarith
  let r₁ : ℝ := c₁ / (2 * m)
  let r₂ : ℝ := c₂ / (2 * m)
  have hr₁_le : |r₁| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2m_pos, div_le_div_iff₀ h2m_pos two_pos]
    linarith [le_max_left |c₁| |c₂|]
  have hr₂_le : |r₂| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2m_pos, div_le_div_iff₀ h2m_pos two_pos]
    linarith [le_max_right |c₁| |c₂|]
  let w : E₂ := r₁ • v₁ + r₂ • v₂
  have hw_symm : 2 * ‖w‖ ≤ poleDiam K O := by
    have hx := mem_parallelogram_center_add p₀ v₁ v₂ hr₁_le hr₂_le
    have hy := mem_parallelogram_center_add p₀ v₁ v₂
      (by rwa [abs_neg] : |-r₁| ≤ 1 / 2) (by rwa [abs_neg] : |-r₂| ≤ 1 / 2)
    have hO_comb : O = (1 - (1 - 2 * m) / 2) • (M + r₁ • v₁ + r₂ • v₂) +
        ((1 - 2 * m) / 2) • (M + (-r₁) • v₁ + (-r₂) • v₂) := by
      have hO_eq : O = M + (c₁ • v₁ + c₂ • v₂) := by rw [← hOM]; abel
      rw [hO_eq]
      have hc1_eq : c₁ = (2 * m) * r₁ := by simp only [r₁]; field_simp [hm_pos.ne']
      have hc2_eq : c₂ = (2 * m) * r₂ := by simp only [r₂]; field_simp [hm_pos.ne']
      rw [hc1_eq, hc2_eq]; module
    have hdiff : (M + r₁ • v₁ + r₂ • v₂) - (M + (-r₁) • v₁ + (-r₂) • v₂) = (2 : ℝ) • w := by
      simp only [w]; module
    have hle := le_poleDiam_of_mem K hx hy hO_comb
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)] at hle
    exact hle
  have hw0 : w ≠ 0 := by
    intro hw0
    obtain ⟨hr1_0, hr2_0⟩ := coord_eq_zero_of_smul_add_smul_eq_zero hdet hw0
    rcases div_eq_zero_iff.mp hr1_0 with hc1_0 | h
    · exact hOM0 hc1_0
        ((div_eq_zero_iff.mp hr2_0).elim id fun h2 ↦ False.elim (by linarith))
    · linarith
  have hOM_w : O - M = (2 * m) • w := by
    rw [hOM]; simp only [w, r₁, r₂]; ext i; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
       field_simp [hm_pos.ne'])
  have hcollinear : ∀ u : E₂, ‖u‖ = 1 → inner ℝ (rot90 u) w = 0 →
      ∃ c : ℝ, c ≠ 0 ∧ O - M = c • u := by
    intro u hu horth
    have hw_u : w = inner ℝ u w • u := by
      have hdecomp := inner_rot90_decomp u w
      rw [hu, one_pow, one_smul, horth, zero_smul, add_zero] at hdecomp
      exact hdecomp.symm
    have hiu_ne : inner ℝ u w ≠ 0 := by
      intro h; apply hw0; rw [hw_u, h, zero_smul]
    refine ⟨(2 * m) * inner ℝ u w, mul_ne_zero h2m_pos.ne' hiu_ne, ?_⟩
    rw [hOM_w]
    conv_lhs => rw [hw_u]
    rw [smul_smul]
  by_cases horth1 : inner ℝ (rot90 u₁) w = 0
  · obtain ⟨c, hc0, hOM_u1⟩ := hcollinear u₁ hu₁_norm horth1
    exact parallelogram_lt_poleDiam_of_collinear_u1 hdet hh hv₁0 hv₂0 hu₁_norm hu₁_v₁ hu₁_v₂
      hu₂_norm hu₂_v₂ hu₂_v₁ hc0 hOM_u1
  · have hgt := norm_gt_abs_inner_unit_of_not_orth hu₁_norm horth1
    have hmax : |r₁| = 1 / 2 ∨ |r₂| = 1 / 2 := by
      by_cases h12 : |c₂| ≤ |c₁|
      · left; have hm_eq : m = |c₁| := max_eq_left h12
        have hc1_pos : 0 < |c₁| := hm_eq ▸ hm_pos
        simp only [r₁, hm_eq, abs_div, abs_of_pos (by linarith : 0 < 2 * |c₁|)]
        field_simp [hc1_pos.ne']
      · right; push Not at h12; have hm_eq : m = |c₂| := max_eq_right h12.le
        have hc2_pos : 0 < |c₂| := hm_eq ▸ hm_pos
        simp only [r₂, hm_eq, abs_div, abs_of_pos (by linarith : 0 < 2 * |c₂|)]
        field_simp [hc2_pos.ne']
    rcases hmax with hr1_half | hr2_half
    · by_cases hlt_h : parallelogramHeight₁ v₁ v₂ < parallelogramHeight₂ v₁ v₂
      · have hge2 : parallelogramHeight₂ v₁ v₂ ≤ 2 * ‖w‖ := by
          calc parallelogramHeight₂ v₁ v₂
              = 2 * |inner ℝ u₂ w| := by
                simp only [w, inner_add_right, real_inner_smul_right, hu₂_v₂, mul_zero, add_zero,
                  abs_mul, hr1_half, hu₂_v₁]; ring
            _ ≤ 2 * (‖u₂‖ * ‖w‖) := by gcongr; exact abs_real_inner_le_norm _ _
            _ = 2 * ‖w‖ := by rw [hu₂_norm, one_mul]
        linarith
      · have heq_h : parallelogramHeight₁ v₁ v₂ = parallelogramHeight₂ v₁ v₂ :=
          le_antisymm hh (not_lt.mp hlt_h)
        by_cases horth2 : inner ℝ (rot90 u₂) w = 0
        · obtain ⟨c, hc0, hOM_u2⟩ := hcollinear u₂ hu₂_norm horth2
          have hswap_body : parallelogramBody p₀ v₂ v₁ = parallelogramBody p₀ v₁ v₂ := by
            ext z; constructor
            · rintro ⟨t₂, ht₂, t₁, ht₁, rfl⟩; exact ⟨t₁, ht₁, t₂, ht₂, by module⟩
            · rintro ⟨t₁, ht₁, t₂, ht₂, rfl⟩; exact ⟨t₂, ht₂, t₁, ht₁, by module⟩
          have hdet_swap : det2 v₂ v₁ ≠ 0 := by rw [det2_anticomm]; exact neg_ne_zero.mpr hdet
          have h1_swap : parallelogramHeight₁ v₂ v₁ = parallelogramHeight₂ v₁ v₂ := by
            rw [parallelogramHeight₁, parallelogramHeight₂, det2_anticomm v₂ v₁, abs_neg]
          have h2_swap : parallelogramHeight₂ v₂ v₁ = parallelogramHeight₁ v₁ v₂ := by
            rw [parallelogramHeight₂, parallelogramHeight₁, det2_anticomm v₂ v₁, abs_neg]
          have hM_swap : p₀ + (1 / 2 : ℝ) • v₂ + (1 / 2 : ℝ) • v₁ = M := by simp only [M]; module
          have hlt_swap := parallelogram_lt_poleDiam_of_collinear_u1 hdet_swap (by linarith)
            hv₂0 hv₁0 hu₂_norm hu₂_v₂ (hu₂_v₁.trans h1_swap.symm)
            hu₁_norm hu₁_v₁ (hu₁_v₂.trans h2_swap.symm) hc0 (by rwa [hM_swap])
          rw [hswap_body] at hlt_swap
          linarith
        · have hgt2 := norm_gt_abs_inner_unit_of_not_orth hu₂_norm horth2
          have hiu2 : 2 * |inner ℝ u₂ w| = parallelogramHeight₂ v₁ v₂ := by
            simp only [w, inner_add_right, real_inner_smul_right, hu₂_v₂, mul_zero, add_zero,
              abs_mul, hr1_half, hu₂_v₁]; ring
          linarith
    · have hiu : 2 * |inner ℝ u₁ w| = parallelogramHeight₁ v₁ v₂ := by
        simp only [w, inner_add_right, real_inner_smul_right, hu₁_v₁, mul_zero, zero_add,
          abs_mul, hr2_half, hu₁_v₂]; ring
      linarith

/-- **Parallelogram observation** (`arXiv:2406.12537`, Section 3, lines 448–450): for any
non-degenerate parallelogram $K$ in $\mathbb{R}^2$ with heights $h_1 \le h_2$,
$h_1 = \omega_K = \varepsilon_K < e_K(O)$ for every point $O \in \mathbb{R}^2$. -/
theorem parallelogram_thickness_eq_poleThickness_lt_poleDiam
    (p₀ : EuclideanSpace ℝ (Fin 2)) {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hv : LinearIndependent ℝ ![v₁, v₂])
    (hh : parallelogramHeight₁ v₁ v₂ ≤ parallelogramHeight₂ v₁ v₂) :
    thickness (parallelogramBody p₀ v₁ v₂) = parallelogramHeight₁ v₁ v₂ ∧
      poleThickness (parallelogramBody p₀ v₁ v₂) = parallelogramHeight₁ v₁ v₂ ∧
      ∀ O : EuclideanSpace ℝ (Fin 2),
        poleThickness (parallelogramBody p₀ v₁ v₂) < poleDiam (parallelogramBody p₀ v₁ v₂) O := by
  let K := parallelogramBody p₀ v₁ v₂
  have hdet := det2_ne_zero_of_linearIndependent hv
  have hv₁0 : ‖v₁‖ ≠ 0 := norm_ne_zero_iff.mpr (hv.ne_zero 0)
  have hv₂0 : ‖v₂‖ ≠ 0 := norm_ne_zero_iff.mpr (hv.ne_zero 1)
  have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr (hv.ne_zero 0)
  have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr (hv.ne_zero 1)
  have hdet_pos : 0 < |det2 v₁ v₂| := abs_pos.mpr hdet
  have hv₂_le_v₁ : ‖v₂‖ ≤ ‖v₁‖ := by
    have h1 : |det2 v₁ v₂| / ‖v₁‖ ≤ |det2 v₁ v₂| / ‖v₂‖ := hh
    rw [div_le_div_iff₀ hv₁_pos hv₂_pos] at h1
    nlinarith
  let u₁ : E₂ := ‖v₁‖⁻¹ • rot90 v₁
  have hu₁_norm : ‖u₁‖ = 1 := unit_rot90_norm hv₁0
  have hu₁_sph : u₁ ∈ Metric.sphere (0 : E₂) 1 := mem_sphere_zero_iff_norm.mpr hu₁_norm
  have hu₁_v₁ : inner ℝ u₁ v₁ = 0 := by
    simp only [u₁, real_inner_smul_left, inner_rot90_self, mul_zero]
  have hu₁_v₂ : |inner ℝ u₁ v₂| = parallelogramHeight₁ v₁ v₂ := by
    simp only [u₁, real_inner_smul_left, inner_rot90_eq_det2, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hv₁_pos.le), parallelogramHeight₁, div_eq_inv_mul]
  have hthick : thickness K = parallelogramHeight₁ v₁ v₂ := by
    apply le_antisymm
    · calc thickness K ≤ dirWidth K u₁ := thickness_le_dirWidth K hu₁_sph
        _ = parallelogramHeight₁ v₁ v₂ := by
            rw [dirWidth_parallelogramBody, hu₁_v₁, abs_zero, zero_add, hu₁_v₂]
    · obtain ⟨u, hu_sph, hu_eq⟩ := exists_mem_sphere_dirWidth_eq_thickness (E := E₂) K
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
      rw [← hu_eq, dirWidth_parallelogramBody]
      have hcs : ∀ z : E₂, |inner ℝ (rot90 u) z| ≤ ‖z‖ := fun z ↦ by
        simpa [norm_rot90, hu_norm] using abs_real_inner_le_norm (rot90 u) z
      have hbound : |det2 v₁ v₂| ≤ ‖v₁‖ * (|inner ℝ u v₁| + |inner ℝ u v₂|) := by
        calc |det2 v₁ v₂|
            = |inner ℝ u v₁ * inner ℝ (rot90 u) v₂ - inner ℝ (rot90 u) v₁ * inner ℝ u v₂| := by
                rw [det2_orthonormal hu_norm]
          _ ≤ |inner ℝ u v₁| * |inner ℝ (rot90 u) v₂| +
              |inner ℝ (rot90 u) v₁| * |inner ℝ u v₂| := by
                simpa only [abs_mul] using abs_sub (inner ℝ u v₁ * inner ℝ (rot90 u) v₂)
                  (inner ℝ (rot90 u) v₁ * inner ℝ u v₂)
          _ ≤ |inner ℝ u v₁| * ‖v₂‖ + ‖v₁‖ * |inner ℝ u v₂| := by
                gcongr
                · exact hcs v₂
                · exact hcs v₁
          _ ≤ |inner ℝ u v₁| * ‖v₁‖ + ‖v₁‖ * |inner ℝ u v₂| := by gcongr
          _ = ‖v₁‖ * (|inner ℝ u v₁| + |inner ℝ u v₂|) := by ring
      rw [parallelogramHeight₁, div_le_iff₀ hv₁_pos]
      linarith
  have hpole_thick : poleThickness K = parallelogramHeight₁ v₁ v₂ :=
    (thickness_eq_poleThickness_and_liminf (nonempty_interior_parallelogramBody hdet)).1.symm.trans
      hthick
  refine ⟨hthick, hpole_thick, fun O ↦ ?_⟩
  rw [hpole_thick]
  let M : E₂ := p₀ + (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂
  by_cases hOM_eq : O = M
  · rw [hOM_eq]
    have hdiag : ∀ s : ℝ, |s| = 1 → ‖v₁ + s • v₂‖ ≤ poleDiam K M := by
      intro s hs
      have hx := mem_parallelogram_center_add p₀ v₁ v₂ (r₁ := 1 / 2) (r₂ := s / 2)
        (by norm_num) (by rw [abs_div, hs]; norm_num)
      have hy := mem_parallelogram_center_add p₀ v₁ v₂ (r₁ := -(1 / 2)) (r₂ := -(s / 2))
        (by norm_num) (by rw [abs_neg, abs_div, hs]; norm_num)
      have hM : M = (1 - (1 / 2 : ℝ)) • (M + (1 / 2 : ℝ) • v₁ + (s / 2) • v₂) +
          (1 / 2 : ℝ) • (M + (-(1 / 2 : ℝ)) • v₁ + (-(s / 2)) • v₂) := by module
      have hdiff : (M + (1 / 2 : ℝ) • v₁ + (s / 2) • v₂) -
          (M + (-(1 / 2 : ℝ)) • v₁ + (-(s / 2)) • v₂) = v₁ + s • v₂ := by module
      rw [← hdiff]; exact le_poleDiam_of_mem K hx hy hM
    have hd1 : ‖v₁ + v₂‖ ≤ poleDiam K M := by simpa using hdiag 1 (by norm_num)
    have hd2 : ‖v₁ - v₂‖ ≤ poleDiam K M := by simpa [sub_eq_add_neg] using hdiag (-1) (by norm_num)
    have hsum_orth : inner ℝ (rot90 u₁) (v₁ + v₂) + inner ℝ (rot90 u₁) (v₁ - v₂) ≠ 0 := by
      have hid : inner ℝ (rot90 u₁) (v₁ + v₂) + inner ℝ (rot90 u₁) (v₁ - v₂) =
          2 * inner ℝ (rot90 u₁) v₁ := by rw [inner_add_right, inner_sub_right]; ring
      have hneg : -(‖v₁‖⁻¹ • v₁) = (-‖v₁‖⁻¹) • v₁ := by module
      rw [hid, rot90_unit_rot90_eq v₁, hneg, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hval : 2 * ((-‖v₁‖⁻¹) * ‖v₁‖ ^ 2) = -2 * ‖v₁‖ := by field_simp [hv₁0]
      linarith
    have horth_one : inner ℝ (rot90 u₁) (v₁ + v₂) ≠ 0 ∨ inner ℝ (rot90 u₁) (v₁ - v₂) ≠ 0 := by
      by_cases ho1 : inner ℝ (rot90 u₁) (v₁ + v₂) = 0
      · right; intro ho2; exact hsum_orth (by linarith)
      · exact Or.inl ho1
    rcases horth_one with ho1 | ho2
    · have hgt := norm_gt_abs_inner_unit_of_not_orth hu₁_norm ho1
      have hiu : |inner ℝ u₁ (v₁ + v₂)| = parallelogramHeight₁ v₁ v₂ := by
        rw [inner_add_right, hu₁_v₁, zero_add, hu₁_v₂]
      linarith
    · have hgt := norm_gt_abs_inner_unit_of_not_orth hu₁_norm ho2
      have hiu : |inner ℝ u₁ (v₁ - v₂)| = parallelogramHeight₁ v₁ v₂ := by
        rw [inner_sub_right, hu₁_v₁, zero_sub, abs_neg, hu₁_v₂]
      linarith
  · exact parallelogram_thickness_lt_poleDiam_of_ne_center hdet hh hOM_eq
end ParallelogramObservation
end Papers.arxiv_2406_12537
