module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu and Cristina Maria Păcurar,
   "Mappings contracting triangles", arXiv:2403.19488 (v1), https://arxiv.org/abs/2403.19488.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ChoudhuryGauge

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Triangle-Contracting Gauge Functions

This module formalizes the class $\Phi$ of three-variable triangle gauge functions
$\varphi : [0, \infty)^3 \to [0, \infty)$ introduced by Popescu and Păcurar (`arXiv:2403.19488v1`)
to study mappings contracting features of triangles in metric spaces, together with its basic
symmetry, continuity, monotonicity, linear lower-bound, and zero-detection API, four canonical
models, and separating negative witnesses.

## Main declarations

- `Papers.arxiv_2403_19488.IsTriangleGauge`, `Papers.arxiv_2403_19488.isTriangleGauge_def`,
  `Papers.arxiv_2403_19488.isTriangleGauge_iff`:
  the predicate characterizing functions $\varphi : \mathbb{R}_{\ge 0}^3 \to \mathbb{R}_{\ge 0}$
  that are fully symmetric under coordinate permutations, continuous, coordinatewise nondecreasing,
  bounded below by $k a$ in the first argument for some $k > 0$, and zero exclusively at
  $(0, 0, 0)$.
- `Papers.arxiv_2403_19488.IsTriangleGauge.of_swap`: ergonomic constructor establishing
  `IsTriangleGauge` from invariance under the two generating transpositions
  $(a, b, c) \mapsto (b, a, c)$ and $(a, b, c) \mapsto (a, c, b)$, continuity, monotonicity, a
  positive linear lower bound in the first coordinate, and $\varphi(0, 0, 0) = 0$.
- `Papers.arxiv_2403_19488.IsTriangleGauge.isZeroDetecting3_comp_toNNReal`: bridge showing that
  extending any triangle gauge to $\mathbb{R}^3$ via `Real.toNNReal` yields a three-variable
  zero-detecting control function (`IsZeroDetecting3`).
- `Papers.arxiv_2403_19488.perimeterGauge`,
  `Papers.arxiv_2403_19488.isTriangleGauge_perimeterGauge`:
  the perimeter gauge $(a, b, c) \mapsto a + b + c$.
- `Papers.arxiv_2403_19488.maxSideGauge`,
  `Papers.arxiv_2403_19488.isTriangleGauge_maxSideGauge`:
  the maximum-side gauge $(a, b, c) \mapsto \max(\max(a, b), c)$.
- `Papers.arxiv_2403_19488.lpSideGauge`, `Papers.arxiv_2403_19488.isTriangleGauge_lpSideGauge`:
  the $\ell^p$ side gauge $(a, b, c) \mapsto (a^p + b^p + c^p)^{1/p}$ for integers $p \ge 2$.
- `Papers.arxiv_2403_19488.sqrtSumSqGauge`,
  `Papers.arxiv_2403_19488.isTriangleGauge_sqrtSumSqGauge`:
  the squared root-sum gauge $(a, b, c) \mapsto (\sqrt{a} + \sqrt{b} + \sqrt{c})^2$.
- `Papers.arxiv_2403_19488.exists_isTriangleGauge`,
  `Papers.arxiv_2403_19488.not_isTriangleGauge_zero`,
  `Papers.arxiv_2403_19488.not_isTriangleGauge_const_one`,
  `Papers.arxiv_2403_19488.not_isTriangleGauge_fst`,
  `Papers.arxiv_2403_19488.not_isTriangleGauge_add_sq`:
  non-vacuity and axiom-separation witnesses.

## Source correspondence

- Source file: `Mappings_contracting_triangles.tex`
  (`arXiv:2403.19488v1`)
- Section 2, lines 122–132 (class $\Phi$, axioms $\Phi 1$–$\Phi 5$): `IsTriangleGauge`,
  `isTriangleGauge_def`, `isTriangleGauge_iff`, `IsTriangleGauge.comm_right`,
  `IsTriangleGauge.comm_left`, `IsTriangleGauge.rotate_left`, `IsTriangleGauge.rotate_right`,
  `IsTriangleGauge.comm_outer`, `IsTriangleGauge.continuous`, `IsTriangleGauge.continuous_coe`,
  `IsTriangleGauge.monotone`, `IsTriangleGauge.mono`, `IsTriangleGauge.exists_mul_le`,
  `IsTriangleGauge.exists_pos_real_mul_le`, `IsTriangleGauge.mul_middle_le`,
  `IsTriangleGauge.mul_right_le`, `IsTriangleGauge.eq_zero_iff`, `IsTriangleGauge.coe_eq_zero_iff`,
  `IsTriangleGauge.map_zero`, `IsTriangleGauge.coe_map_zero`, `IsTriangleGauge.pos_of_ne_zero`,
  `IsTriangleGauge.pos_left`, `IsTriangleGauge.of_swap`,
  `IsTriangleGauge.isZeroDetecting3_comp_toNNReal`
- Section 2, Remark 2.1, item 1 (line 137): `perimeterGauge`, `isTriangleGauge_perimeterGauge`
- Section 2, Remark 2.1, item 2 (line 138): `maxSideGauge`, `isTriangleGauge_maxSideGauge`
- Section 2, Remark 2.1, item 3 (line 139): `lpSideGauge`, `coe_lpSideGauge_two_apply`,
  `isTriangleGauge_lpSideGauge`
- Section 2, Remark 2.1, item 4 (line 140): `sqrtSumSqGauge`, `isTriangleGauge_sqrtSumSqGauge`
-/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2403_19488

/-- A three-variable nonnegative function $\varphi : \mathbb{R}_{\ge 0}^3 \to \mathbb{R}_{\ge 0}$
is a triangle gauge (`IsTriangleGauge`) if it is invariant under all permutations of its three
coordinates, continuous with respect to the product topology, coordinatewise nondecreasing,
bounded below by $k a$ for some constant $k > 0$, and equal to $0$ if and only if all three
arguments vanish. -/
def IsTriangleGauge (φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0) : Prop :=
  (∀ a b c : ℝ≥0,
    φ (a, c, b) = φ (a, b, c) ∧
    φ (b, a, c) = φ (a, b, c) ∧
    φ (b, c, a) = φ (a, b, c) ∧
    φ (c, a, b) = φ (a, b, c) ∧
    φ (c, b, a) = φ (a, b, c)) ∧
  Continuous φ ∧
  Monotone φ ∧
  (∃ k : ℝ≥0, 0 < k ∧ ∀ a b c : ℝ≥0, k * a ≤ φ (a, b, c)) ∧
  (∀ a b c : ℝ≥0, φ (a, b, c) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0)

/-- Definitional unfolding equality for `IsTriangleGauge`. -/
lemma isTriangleGauge_def (φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0) :
    IsTriangleGauge φ =
      ((∀ a b c : ℝ≥0,
        φ (a, c, b) = φ (a, b, c) ∧
        φ (b, a, c) = φ (a, b, c) ∧
        φ (b, c, a) = φ (a, b, c) ∧
        φ (c, a, b) = φ (a, b, c) ∧
        φ (c, b, a) = φ (a, b, c)) ∧
      Continuous φ ∧
      Monotone φ ∧
      (∃ k : ℝ≥0, 0 < k ∧ ∀ a b c : ℝ≥0, k * a ≤ φ (a, b, c)) ∧
      (∀ a b c : ℝ≥0, φ (a, b, c) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0)) :=
  rfl

/-- Logical characterization of `IsTriangleGauge`. -/
@[grind =]
lemma isTriangleGauge_iff {φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0} :
    IsTriangleGauge φ ↔
      (∀ a b c : ℝ≥0,
        φ (a, c, b) = φ (a, b, c) ∧
        φ (b, a, c) = φ (a, b, c) ∧
        φ (b, c, a) = φ (a, b, c) ∧
        φ (c, a, b) = φ (a, b, c) ∧
        φ (c, b, a) = φ (a, b, c)) ∧
      Continuous φ ∧
      Monotone φ ∧
      (∃ k : ℝ≥0, 0 < k ∧ ∀ a b c : ℝ≥0, k * a ≤ φ (a, b, c)) ∧
      (∀ a b c : ℝ≥0, φ (a, b, c) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0) :=
  Iff.rfl

namespace IsTriangleGauge

section Projections

variable {φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0}

/-- Every triangle gauge is invariant under swapping its second and third arguments. -/
theorem comm_right (hφ : IsTriangleGauge φ) (a b c : ℝ≥0) :
    φ (a, c, b) = φ (a, b, c) :=
  (hφ.1 a b c).1

/-- Every triangle gauge is invariant under swapping its first and second arguments. -/
theorem comm_left (hφ : IsTriangleGauge φ) (a b c : ℝ≥0) :
    φ (b, a, c) = φ (a, b, c) :=
  (hφ.1 a b c).2.1

/-- Every triangle gauge is invariant under cyclic left rotation $(a, b, c) \mapsto (b, c, a)$. -/
theorem rotate_left (hφ : IsTriangleGauge φ) (a b c : ℝ≥0) :
    φ (b, c, a) = φ (a, b, c) :=
  (hφ.1 a b c).2.2.1

/-- Every triangle gauge is invariant under cyclic right rotation $(a, b, c) \mapsto (c, a, b)$. -/
theorem rotate_right (hφ : IsTriangleGauge φ) (a b c : ℝ≥0) :
    φ (c, a, b) = φ (a, b, c) :=
  (hφ.1 a b c).2.2.2.1

/-- Every triangle gauge is invariant under swapping its first and third arguments. -/
theorem comm_outer (hφ : IsTriangleGauge φ) (a b c : ℝ≥0) :
    φ (c, b, a) = φ (a, b, c) :=
  (hφ.1 a b c).2.2.2.2

/-- Every triangle gauge is continuous on $\mathbb{R}_{\ge 0}^3$. -/
theorem continuous (hφ : IsTriangleGauge φ) : Continuous φ :=
  hφ.2.1

/-- Every triangle gauge remains continuous when coerced to $\mathbb{R}$. -/
theorem continuous_coe (hφ : IsTriangleGauge φ) :
    Continuous (fun x : ℝ≥0 × ℝ≥0 × ℝ≥0 ↦ (φ x : ℝ)) :=
  NNReal.continuous_coe.comp hφ.continuous

/-- Every triangle gauge is monotone with respect to the product order on $\mathbb{R}_{\ge 0}^3$. -/
theorem monotone (hφ : IsTriangleGauge φ) : Monotone φ :=
  hφ.2.2.1

/-- Coordinatewise monotonicity of a triangle gauge in all three arguments. -/
theorem mono (hφ : IsTriangleGauge φ) {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ≥0}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    φ (a₁, b₁, c₁) ≤ φ (a₂, b₂, c₂) :=
  hφ.monotone ⟨ha, hb, hc⟩

/-- Every triangle gauge admits $k > 0$ bounding $k a \le \varphi(a, b, c)$ for all $a, b, c$. -/
theorem exists_mul_le (hφ : IsTriangleGauge φ) :
    ∃ k : ℝ≥0, 0 < k ∧ ∀ a b c : ℝ≥0, k * a ≤ φ (a, b, c) :=
  hφ.2.2.2.1

/-- Real-valued linear lower bound for a triangle gauge in its first coordinate. -/
theorem exists_pos_real_mul_le (hφ : IsTriangleGauge φ) :
    ∃ k : ℝ, 0 < k ∧ ∀ a b c : ℝ≥0, k * (a : ℝ) ≤ (φ (a, b, c) : ℝ) := by
  obtain ⟨k, hk, hle⟩ := hφ.exists_mul_le
  exact ⟨(k : ℝ), NNReal.coe_pos.mpr hk, fun a b c ↦ by exact_mod_cast hle a b c⟩

/-- By symmetry, any first-coordinate lower-bound constant $k$ for a triangle gauge also bounds
the second coordinate: $k b \le \varphi(a, b, c)$. -/
theorem mul_middle_le (hφ : IsTriangleGauge φ) {k : ℝ≥0}
    (hk : ∀ a b c : ℝ≥0, k * a ≤ φ (a, b, c)) (a b c : ℝ≥0) :
    k * b ≤ φ (a, b, c) := by
  rw [← hφ.comm_left]
  exact hk b a c

/-- By symmetry, any first-coordinate lower-bound constant $k$ for a triangle gauge also bounds
the third coordinate: $k c \le \varphi(a, b, c)$. -/
theorem mul_right_le (hφ : IsTriangleGauge φ) {k : ℝ≥0}
    (hk : ∀ a b c : ℝ≥0, k * a ≤ φ (a, b, c)) (a b c : ℝ≥0) :
    k * c ≤ φ (a, b, c) := by
  rw [← hφ.comm_outer]
  exact hk c b a

/-- Every triangle gauge admits a single constant $k > 0$ simultaneously bounding all three
coordinates: $k a \le \varphi(a, b, c)$, $k b \le \varphi(a, b, c)$, and
$k c \le \varphi(a, b, c)$. -/
theorem exists_mul_le_all (hφ : IsTriangleGauge φ) :
    ∃ k : ℝ≥0, 0 < k ∧ ∀ a b c : ℝ≥0,
      k * a ≤ φ (a, b, c) ∧ k * b ≤ φ (a, b, c) ∧ k * c ≤ φ (a, b, c) := by
  obtain ⟨k, hk, hle⟩ := hφ.exists_mul_le
  exact ⟨k, hk, fun a b c ↦ ⟨hle a b c, hφ.mul_middle_le hle a b c, hφ.mul_right_le hle a b c⟩⟩

/-- A triangle gauge vanishes at $(a, b, c)$ if and only if $a = 0$, $b = 0$, and $c = 0$. -/
theorem eq_zero_iff (hφ : IsTriangleGauge φ) {a b c : ℝ≥0} :
    φ (a, b, c) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 :=
  hφ.2.2.2.2 a b c

/-- Coerced to $\mathbb{R}$, a triangle gauge vanishes at $(a, b, c)$ if and only if
$a = 0$, $b = 0$, and $c = 0$. -/
theorem coe_eq_zero_iff (hφ : IsTriangleGauge φ) {a b c : ℝ≥0} :
    (φ (a, b, c) : ℝ) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [NNReal.coe_eq_zero, hφ.eq_zero_iff]

/-- Every triangle gauge maps $(0, 0, 0)$ to $0$. -/
theorem map_zero (hφ : IsTriangleGauge φ) : φ (0, 0, 0) = 0 :=
  hφ.eq_zero_iff.mpr ⟨rfl, rfl, rfl⟩

/-- Coerced to $\mathbb{R}$, every triangle gauge maps $(0, 0, 0)$ to $0$. -/
theorem coe_map_zero (hφ : IsTriangleGauge φ) : (φ (0, 0, 0) : ℝ) = 0 := by
  rw [hφ.map_zero, NNReal.coe_zero]

/-- A triangle gauge is strictly positive whenever at least one of its three arguments is
nonzero. -/
theorem pos_of_ne_zero (hφ : IsTriangleGauge φ) {a b c : ℝ≥0}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : 0 < φ (a, b, c) := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  rcases hφ.eq_zero_iff.mp h0 with ⟨rfl, rfl, rfl⟩
  rcases hne with h | h | h <;> exact h rfl

/-- A triangle gauge is strictly positive whenever its first argument is nonzero. -/
theorem pos_left (hφ : IsTriangleGauge φ) {a b c : ℝ≥0} (ha : a ≠ 0) :
    0 < φ (a, b, c) :=
  hφ.pos_of_ne_zero (Or.inl ha)

/-- A triangle gauge is strictly positive whenever its second argument is nonzero. -/
theorem pos_middle (hφ : IsTriangleGauge φ) {a b c : ℝ≥0} (hb : b ≠ 0) :
    0 < φ (a, b, c) :=
  hφ.pos_of_ne_zero (Or.inr (Or.inl hb))

/-- A triangle gauge is strictly positive whenever its third argument is nonzero. -/
theorem pos_right (hφ : IsTriangleGauge φ) {a b c : ℝ≥0} (hc : c ≠ 0) :
    0 < φ (a, b, c) :=
  hφ.pos_of_ne_zero (Or.inr (Or.inr hc))

/-- If $(\varphi(a, b, c) : \mathbb{R}) \le \alpha (\varphi(a, b, c) : \mathbb{R})$ for some
$\alpha < 1$, then all three arguments vanish. -/
theorem eq_zero_of_coe_le_mul (hφ : IsTriangleGauge φ) {α : ℝ} {a b c : ℝ≥0}
    (hα : α < 1) (hle : (φ (a, b, c) : ℝ) ≤ α * (φ (a, b, c) : ℝ)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hnonneg : 0 ≤ (φ (a, b, c) : ℝ) := NNReal.coe_nonneg _
  have hsub : 0 < 1 - α := sub_pos.mpr hα
  have hmul : (1 - α) * (φ (a, b, c) : ℝ) ≤ 0 := by linarith
  have h0 : (φ (a, b, c) : ℝ) = 0 := by nlinarith
  exact hφ.coe_eq_zero_iff.mp h0

/-- If $\varphi(a, b, c) \le \alpha \varphi(a, b, c)$ in $\mathbb{R}_{\ge 0}$ for some
$\alpha < 1$, then all three arguments vanish. -/
theorem eq_zero_of_le_mul (hφ : IsTriangleGauge φ) {α a b c : ℝ≥0}
    (hα : α < 1) (hle : φ (a, b, c) ≤ α * φ (a, b, c)) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  hφ.eq_zero_of_coe_le_mul (NNReal.coe_lt_coe.mpr hα) (by exact_mod_cast hle)

/-- Continuity of a triangle gauge at $(0, 0, 0)$ yields, for every $\varepsilon > 0$, a positive
radius $\delta > 0$ with $\varphi(\delta, \delta, \delta) < \varepsilon$. -/
theorem exists_pos_diag_lt (hφ : IsTriangleGauge φ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ φ (δ, δ, δ) < ε := by
  have hcont : Continuous (fun t : ℝ≥0 ↦ φ (t, t, t)) :=
    hφ.continuous.comp (continuous_id.prodMk (continuous_id.prodMk continuous_id))
  have hmem : {t : ℝ≥0 | φ (t, t, t) < ε} ∈ nhds (0 : ℝ≥0) :=
    ((isOpen_gt' ε).preimage hcont).mem_nhds (by simpa [hφ.map_zero] using hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hr2 : 0 < r / 2 := half_pos hr
  refine ⟨Real.toNNReal (r / 2), Real.toNNReal_pos.mpr hr2, hball ?_⟩
  rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
    Real.coe_toNNReal _ hr2.le, abs_of_pos hr2]
  exact half_lt_self hr

/-- Ergonomic constructor for `IsTriangleGauge`: invariance under the two generating
transpositions $(a, b, c) \mapsto (b, a, c)$ and $(a, b, c) \mapsto (a, c, b)$ implies full
$S_3$-symmetry, and together with $\varphi(0, 0, 0) = 0$ and $k a \le \varphi(a, b, c)$ ($k > 0$)
automatically implies the zero-detection equivalence $\varphi(a, b, c) = 0 \iff a = b = c = 0$. -/
theorem of_swap
    (hleft : ∀ a b c : ℝ≥0, φ (b, a, c) = φ (a, b, c))
    (hright : ∀ a b c : ℝ≥0, φ (a, c, b) = φ (a, b, c))
    (hcont : Continuous φ)
    (hmono : Monotone φ)
    (hmul : ∃ k : ℝ≥0, 0 < k ∧ ∀ a b c : ℝ≥0, k * a ≤ φ (a, b, c))
    (hzero : φ (0, 0, 0) = 0) :
    IsTriangleGauge φ := by
  have hrot_l : ∀ a b c : ℝ≥0, φ (b, c, a) = φ (a, b, c) := fun a b c ↦ by
    rw [hright b a c, hleft a b c]
  have hrot_r : ∀ a b c : ℝ≥0, φ (c, a, b) = φ (a, b, c) := fun a b c ↦ by
    rw [hleft a c b, hright a b c]
  have houter : ∀ a b c : ℝ≥0, φ (c, b, a) = φ (a, b, c) := fun a b c ↦ by
    rw [hleft b c a, hrot_l a b c]
  refine ⟨fun a b c ↦ ⟨hright a b c, hleft a b c, hrot_l a b c, hrot_r a b c, houter a b c⟩,
    hcont, hmono, hmul, fun a b c ↦ ?_⟩
  constructor
  · intro hφ0
    obtain ⟨k, hk, hle⟩ := hmul
    have hka : a = 0 := by
      have ha0 : k * a = 0 := le_zero_iff.mp ((hle a b c).trans hφ0.le)
      exact (mul_eq_zero.mp ha0).resolve_left hk.ne'
    have hkb : b = 0 := by
      have hb0 : k * b = 0 := le_zero_iff.mp ((hle b a c).trans (by rw [hleft, hφ0]))
      exact (mul_eq_zero.mp hb0).resolve_left hk.ne'
    have hkc : c = 0 := by
      have hc0 : k * c = 0 := le_zero_iff.mp ((hle c b a).trans (by rw [houter, hφ0]))
      exact (mul_eq_zero.mp hc0).resolve_left hk.ne'
    exact ⟨hka, hkb, hkc⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact hzero

/-- Extending any triangle gauge $\varphi : \mathbb{R}_{\ge 0}^3 \to \mathbb{R}_{\ge 0}$ to
$\mathbb{R}^3$ via `Real.toNNReal` produces a three-variable zero-detecting control function
(`IsZeroDetecting3`). -/
theorem isZeroDetecting3_comp_toNNReal (hφ : IsTriangleGauge φ) :
    IsZeroDetecting3
      (fun a b c : ℝ ↦ (φ (Real.toNNReal a, Real.toNNReal b, Real.toNNReal c) : ℝ)) := by
  rw [isZeroDetecting3_iff]
  refine ⟨?_, fun _ _ _ _ _ _ ↦ NNReal.coe_nonneg _, fun x hx y hy z hz ↦ ?_⟩
  · exact (hφ.continuous_coe.comp
      ((continuous_real_toNNReal.comp continuous_fst).prodMk
        ((continuous_real_toNNReal.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_real_toNNReal.comp (continuous_snd.comp continuous_snd))))).continuousOn
  · rw [hφ.coe_eq_zero_iff, Real.toNNReal_eq_zero, Real.toNNReal_eq_zero, Real.toNNReal_eq_zero]
    exact ⟨fun ⟨hx0, hy0, hz0⟩ ↦ ⟨le_antisymm hx0 hx, le_antisymm hy0 hy, le_antisymm hz0 hz⟩,
      fun ⟨hx0, hy0, hz0⟩ ↦ ⟨hx0.le, hy0.le, hz0.le⟩⟩

end Projections

end IsTriangleGauge

/-! ### Canonical Triangle Gauge Models -/

/-- Perimeter triangle gauge mapping $(a, b, c) \in \mathbb{R}_{\ge 0}^3$ to $a + b + c$. -/
def perimeterGauge (x : ℝ≥0 × ℝ≥0 × ℝ≥0) : ℝ≥0 :=
  x.1 + x.2.1 + x.2.2

/-- Definitional unfolding of `perimeterGauge`. -/
lemma perimeterGauge_def (x : ℝ≥0 × ℝ≥0 × ℝ≥0) :
    perimeterGauge x = x.1 + x.2.1 + x.2.2 :=
  rfl

@[simp, grind =]
lemma perimeterGauge_apply (a b c : ℝ≥0) :
    perimeterGauge (a, b, c) = a + b + c :=
  rfl

@[simp]
lemma coe_perimeterGauge_apply (a b c : ℝ≥0) :
    (perimeterGauge (a, b, c) : ℝ) = (a : ℝ) + (b : ℝ) + (c : ℝ) := by
  simp

/-- The perimeter function $(a, b, c) \mapsto a + b + c$ is a triangle gauge. -/
theorem isTriangleGauge_perimeterGauge : IsTriangleGauge perimeterGauge := by
  refine IsTriangleGauge.of_swap
    (fun a b c ↦ by simp [add_comm b a])
    (fun a b c ↦ by simp [add_right_comm])
    ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd))
    (fun x y hxy ↦ add_le_add (add_le_add hxy.1 hxy.2.1) hxy.2.2)
    ⟨1, zero_lt_one, fun a b c ↦ ?_⟩
    (by simp)
  simp [add_assoc]

/-- Maximum-side triangle gauge mapping $(a, b, c) \in \mathbb{R}_{\ge 0}^3$ to
$\max(\max(a, b), c)$. -/
def maxSideGauge (x : ℝ≥0 × ℝ≥0 × ℝ≥0) : ℝ≥0 :=
  max (max x.1 x.2.1) x.2.2

/-- Definitional unfolding of `maxSideGauge`. -/
lemma maxSideGauge_def (x : ℝ≥0 × ℝ≥0 × ℝ≥0) :
    maxSideGauge x = max (max x.1 x.2.1) x.2.2 :=
  rfl

@[simp, grind =]
lemma maxSideGauge_apply (a b c : ℝ≥0) :
    maxSideGauge (a, b, c) = max (max a b) c :=
  rfl

/-- Real coercion of `maxSideGauge`. -/
lemma coe_maxSideGauge_apply (a b c : ℝ≥0) :
    (maxSideGauge (a, b, c) : ℝ) = max (max (a : ℝ) (b : ℝ)) (c : ℝ) := by
  simp

/-- The maximum-side function $(a, b, c) \mapsto \max(\max(a, b), c)$ is a triangle gauge. -/
theorem isTriangleGauge_maxSideGauge : IsTriangleGauge maxSideGauge := by
  refine IsTriangleGauge.of_swap
    (fun a b c ↦ by simp [max_comm b a])
    (fun a b c ↦ by simp [max_right_comm])
    ((continuous_fst.max (continuous_fst.comp continuous_snd)).max
      (continuous_snd.comp continuous_snd))
    (fun x y hxy ↦ max_le_max (max_le_max hxy.1 hxy.2.1) hxy.2.2)
    ⟨1, zero_lt_one, fun a b c ↦ ?_⟩
    (by simp)
  simp [le_max_of_le_left]

/-- Power-mean ($\ell^p$) side gauge mapping $(a, b, c) \in \mathbb{R}_{\ge 0}^3$ to
$(a^p + b^p + c^p)^{1/p}$. -/
noncomputable def lpSideGauge (p : ℕ) (x : ℝ≥0 × ℝ≥0 × ℝ≥0) : ℝ≥0 :=
  (x.1 ^ p + x.2.1 ^ p + x.2.2 ^ p) ^ (1 / (p : ℝ))

/-- Definitional unfolding of `lpSideGauge`. -/
lemma lpSideGauge_def (p : ℕ) (x : ℝ≥0 × ℝ≥0 × ℝ≥0) :
    lpSideGauge p x = (x.1 ^ p + x.2.1 ^ p + x.2.2 ^ p) ^ (1 / (p : ℝ)) :=
  rfl

@[simp, grind =]
lemma lpSideGauge_apply (p : ℕ) (a b c : ℝ≥0) :
    lpSideGauge p (a, b, c) = (a ^ p + b ^ p + c ^ p) ^ (1 / (p : ℝ)) :=
  rfl

/-- Real coercion of `lpSideGauge`. -/
lemma coe_lpSideGauge_apply (p : ℕ) (a b c : ℝ≥0) :
    (lpSideGauge p (a, b, c) : ℝ) =
      ((a : ℝ) ^ p + (b : ℝ) ^ p + (c : ℝ) ^ p) ^ (1 / (p : ℝ)) := by
  simp [NNReal.coe_rpow]

/-- At $p = 2$, `lpSideGauge` coerced to $\mathbb{R}$ equals
$\sqrt{a^2 + b^2 + c^2}$. -/
lemma coe_lpSideGauge_two_apply (a b c : ℝ≥0) :
    (lpSideGauge 2 (a, b, c) : ℝ) =
      Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2) := by
  rw [coe_lpSideGauge_apply, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]

/-- For every integer $p \ge 2$, the $\ell^p$ side function
$(a, b, c) \mapsto (a^p + b^p + c^p)^{1/p}$ is a triangle gauge. -/
theorem isTriangleGauge_lpSideGauge {p : ℕ} (hp : 2 ≤ p) :
    IsTriangleGauge (lpSideGauge p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hinv_pos : (0 : ℝ) < 1 / (p : ℝ) := div_pos zero_lt_one hp_pos
  have hsum_cont : Continuous (fun x : ℝ≥0 × ℝ≥0 × ℝ≥0 ↦ x.1 ^ p + x.2.1 ^ p + x.2.2 ^ p) :=
    ((continuous_fst.pow p).add ((continuous_fst.comp continuous_snd).pow p)).add
      ((continuous_snd.comp continuous_snd).pow p)
  refine IsTriangleGauge.of_swap
    (fun a b c ↦ by simp [add_comm (b ^ p) (a ^ p)])
    (fun a b c ↦ by simp [add_right_comm])
    ((NNReal.continuous_rpow_const hinv_pos.le).comp hsum_cont)
    (fun x y hxy ↦ NNReal.rpow_le_rpow
      (add_le_add (add_le_add (pow_le_pow_left' hxy.1 p) (pow_le_pow_left' hxy.2.1 p))
        (pow_le_pow_left' hxy.2.2 p))
      hinv_pos.le)
    ⟨1, zero_lt_one, fun a b c ↦ ?_⟩
    ?_
  · rw [one_mul, lpSideGauge_apply]
    have ha : a = (a ^ p) ^ (1 / (p : ℝ)) := by
      rw [← NNReal.rpow_natCast a p, ← NNReal.rpow_mul, mul_one_div_cancel hp_pos.ne',
        NNReal.rpow_one]
    nth_rw 1 [ha]
    refine NNReal.rpow_le_rpow ?_ hinv_pos.le
    rw [add_assoc]
    exact self_le_add_right (a ^ p) (b ^ p + c ^ p)
  · have hp0 : p ≠ 0 := by omega
    rw [lpSideGauge_apply, zero_pow hp0, add_zero, add_zero, NNReal.zero_rpow hinv_pos.ne']

/-- Squared root-sum triangle gauge mapping $(a, b, c) \in \mathbb{R}_{\ge 0}^3$ to
$(\sqrt{a} + \sqrt{b} + \sqrt{c})^2$. -/
noncomputable def sqrtSumSqGauge (x : ℝ≥0 × ℝ≥0 × ℝ≥0) : ℝ≥0 :=
  (NNReal.sqrt x.1 + NNReal.sqrt x.2.1 + NNReal.sqrt x.2.2) ^ 2

/-- Definitional unfolding of `sqrtSumSqGauge`. -/
lemma sqrtSumSqGauge_def (x : ℝ≥0 × ℝ≥0 × ℝ≥0) :
    sqrtSumSqGauge x = (NNReal.sqrt x.1 + NNReal.sqrt x.2.1 + NNReal.sqrt x.2.2) ^ 2 :=
  rfl

@[simp, grind =]
lemma sqrtSumSqGauge_apply (a b c : ℝ≥0) :
    sqrtSumSqGauge (a, b, c) = (NNReal.sqrt a + NNReal.sqrt b + NNReal.sqrt c) ^ 2 :=
  rfl

/-- Real coercion of `sqrtSumSqGauge`. -/
lemma coe_sqrtSumSqGauge_apply (a b c : ℝ≥0) :
    (sqrtSumSqGauge (a, b, c) : ℝ) = (Real.sqrt a + Real.sqrt b + Real.sqrt c) ^ 2 := by
  simp

/-- The squared root-sum function $(a, b, c) \mapsto (\sqrt{a} + \sqrt{b} + \sqrt{c})^2$ is a
triangle gauge. -/
theorem isTriangleGauge_sqrtSumSqGauge : IsTriangleGauge sqrtSumSqGauge := by
  have hsqrt_cont : Continuous NNReal.sqrt := by
    have h : NNReal.sqrt = fun x : ℝ≥0 ↦ Real.toNNReal (Real.sqrt x) :=
      funext fun x ↦ NNReal.eq (by simp)
    rw [h]
    exact continuous_real_toNNReal.comp (Real.continuous_sqrt.comp NNReal.continuous_coe)
  refine IsTriangleGauge.of_swap
    (fun a b c ↦ by simp [add_comm (NNReal.sqrt b) (NNReal.sqrt a)])
    (fun a b c ↦ by simp [add_right_comm])
    ((((hsqrt_cont.comp continuous_fst).add
        (hsqrt_cont.comp (continuous_fst.comp continuous_snd))).add
      (hsqrt_cont.comp (continuous_snd.comp continuous_snd))).pow 2)
    (fun x y hxy ↦ pow_le_pow_left'
      (add_le_add (add_le_add (NNReal.sqrt_le_sqrt.mpr hxy.1) (NNReal.sqrt_le_sqrt.mpr hxy.2.1))
        (NNReal.sqrt_le_sqrt.mpr hxy.2.2))
      2)
    ⟨1, zero_lt_one, fun a b c ↦ ?_⟩
    (by simp)
  rw [one_mul, sqrtSumSqGauge_apply]
  nth_rw 1 [← NNReal.sq_sqrt a]
  refine pow_le_pow_left' ?_ 2
  rw [add_assoc]
  exact self_le_add_right (NNReal.sqrt a) (NNReal.sqrt b + NNReal.sqrt c)

/-! ### Non-Vacuity and Axiom-Separation Benchmarks -/

/-- Non-vacuity witness: the class of triangle gauges is inhabited. -/
theorem exists_isTriangleGauge : ∃ φ, IsTriangleGauge φ :=
  ⟨perimeterGauge, isTriangleGauge_perimeterGauge⟩

/-- The identically zero function is not a triangle gauge. -/
theorem not_isTriangleGauge_zero : ¬ IsTriangleGauge 0 :=
  fun hφ ↦ one_ne_zero ((hφ.eq_zero_iff (a := 1) (b := 0) (c := 0)).mp rfl).1

/-- The constant function $1$ is not a triangle gauge because it does not vanish at $(0, 0, 0)$. -/
theorem not_isTriangleGauge_const_one : ¬ IsTriangleGauge (fun _ ↦ 1) :=
  fun hφ ↦ one_ne_zero hφ.map_zero

/-- The first-coordinate projection $(a, b, c) \mapsto a$ is not a triangle gauge. -/
theorem not_isTriangleGauge_fst : ¬ IsTriangleGauge (fun x ↦ x.1) :=
  fun hφ ↦ one_ne_zero ((hφ.eq_zero_iff (a := 0) (b := 1) (c := 0)).mp rfl).2.1

/-- The squared-perimeter function $(a, b, c) \mapsto (a + b + c)^2$ is symmetric, continuous,
monotone, and vanishes solely at $(0, 0, 0)$, yet fails `IsTriangleGauge` because no
positive constant $k > 0$ can satisfy $k a \le a^2$ as $a \to 0^+$. -/
theorem not_isTriangleGauge_add_sq :
    ¬ IsTriangleGauge (fun x ↦ (x.1 + x.2.1 + x.2.2) ^ 2) := by
  intro hφ
  obtain ⟨k, hk, hle⟩ := hφ.exists_mul_le
  have hk_real : (0 : ℝ) < k := NNReal.coe_pos.mpr hk
  have hspec : (k : ℝ) * ((k : ℝ) / 2) ≤ ((k : ℝ) / 2) ^ 2 := by
    have h := hle (k / 2) 0 0
    simpa using NNReal.coe_le_coe.mpr h
  nlinarith

end Papers.arxiv_2403_19488
