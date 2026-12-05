module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqing Jia, Ashley Prater-Bennette, Lixin
   Shen, "Computing Proximity Operators of Scale and Signed Permutation Invariant Functions",
   arXiv:2404.00713v1, https://arxiv.org/abs/2404.00713. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_00713/README.md.
-/

public import Papers.arxiv_2404_00713.ProxH1Dim2.Region

/-!
# Proximity Operator of $h_1$: Explicit Two-Dimensional Region Theorem

This module formalizes the axis-ray characterization, the disjoint
partition of $\mathbb{R}^2_{\downarrow} \setminus \{\alpha \mathbf{e}\}$ into $I_1, I_2, I_3$ and
the sub-regions $I_{1i}, I_{2i}$ ($i = 1, 2, 3, 4$), together with the explicit proximity operator
characterization of $h_1$ on $\mathbb{R}^2$ from Section 4.2 of
*Computing Proximity Operators of Scale and Signed Permutation Invariant Functions*
(`arXiv:2404.00713v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00713.h1I1`, `Papers.arxiv_2404_00713.h1I2`,
  `Papers.arxiv_2404_00713.h1I3`, `Papers.arxiv_2404_00713.h1I11`,
  `Papers.arxiv_2404_00713.h1I12`, `Papers.arxiv_2404_00713.h1I13`,
  `Papers.arxiv_2404_00713.h1I14`, `Papers.arxiv_2404_00713.h1I21`,
  `Papers.arxiv_2404_00713.h1I22`, `Papers.arxiv_2404_00713.h1I23`,
  `Papers.arxiv_2404_00713.h1I24`:
  disjoint partition of $\{\mathbf{x} \in \mathbb{R}^2_\downarrow : x_1 < x_0\}$ and their
  sub-regions.
- `Papers.arxiv_2404_00713.proxOp_h1_finTwo_I11_or_I21`,
  `Papers.arxiv_2404_00713.proxOp_h1_finTwo_I12_or_I22`,
  `Papers.arxiv_2404_00713.proxOp_h1_finTwo_I13_or_I23`,
  `Papers.arxiv_2404_00713.proxOp_h1_finTwo_I14_or_I24`,
  `Papers.arxiv_2404_00713.proxOp_h1_finTwo_I24`,
  `Papers.arxiv_2404_00713.proxOp_h1_finTwo_I3`,
  `Papers.arxiv_2404_00713.proxOp_h1_finTwo_explicit`:
  explicit characterization of $\mathrm{prox}_{\frac{1}{\rho} h_1}(\mathbf{x})$ across
  $I_1 \cup I_2$ and $I_3$.
- `Papers.arxiv_2404_00713.proxOp_h1_axis_two`:
  axis-ray characterization $\mathrm{prox}_{\frac{1}{\rho} h_1}(\alpha \mathbf{e}_0)$.

## Source correspondence

Corresponds to `\label{prop:h1:n=2-x2=0}` (lines 1224–1243), the region partition
(lines 1361–1379), and `\label{thm:h1:n=2}` (lines 1382–1407) in
`MP_Main.tex`. Note that on $I_{14}$, any point with
$Q(0) = Q(\theta_1)$ satisfies $G(\mathbf{w}^\star) = 1 - \frac{\rho}{2} x_0^2 > 0$, so both
minimizers of $G$ give $\mathrm{prox}_{\frac{1}{\rho} h_1}(\mathbf{x}) = \{\mathbf{0}\}$ and
exact equality holds throughout `\label{thm:h1:n=2}`.

## Formalization Notes

None in the definitions and results of this file.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2404_00713

/-! ### 1. Partition $I_1, I_2, I_3$ and sub-regions $I_{1i}, I_{2i}$ -/

section RegionDefinitions

/-- Region $I_1 = \{(x_0, x_1) \in \mathbb{R}^2_\downarrow : x_1 < x_0,\; \rho x_0 x_1 < 1\}$. -/
def h1I1 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ monotoneCone 2 ∧ x 1 < x 0 ∧ ρ * x 0 * x 1 < 1}

/-- Region $I_2 = \{(x_0, x_1) \in \mathbb{R}^2_\downarrow : x_1 < x_0,\; \rho x_0 x_1 = 1\}$. -/
def h1I2 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ monotoneCone 2 ∧ x 1 < x 0 ∧ ρ * x 0 * x 1 = 1}

/-- Region $I_3 = \{(x_0, x_1) \in \mathbb{R}^2_\downarrow : x_1 < x_0,\; \rho x_0 x_1 > 1\}$. -/
def h1I3 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ monotoneCone 2 ∧ x 1 < x 0 ∧ 1 < ρ * x 0 * x 1}

/-- Sub-region $I_{11} = \{x \in I_1 : x_0 > \sqrt{2 / \rho}\}$. -/
def h1I11 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ h1I1 ρ ∧ Real.sqrt (2 / ρ) < x 0}

/-- Sub-region $I_{12} = \{x \in I_1 : x_0 = \sqrt{2 / \rho}\}$. -/
def h1I12 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ h1I1 ρ ∧ x 0 = Real.sqrt (2 / ρ)}

/-- Sub-region $I_{13} = \{x \in I_1 : \frac{\sqrt{5}+1}{2} x_1 \le x_0 < \sqrt{2 / \rho}\}$. -/
def h1I13 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ h1I1 ρ ∧ (Real.sqrt 5 + 1) / 2 * x 1 ≤ x 0 ∧ x 0 < Real.sqrt (2 / ρ)}

/-- Sub-region $I_{14} = \{x \in I_1 : \frac{\sqrt{5}+1}{2} x_1 > x_0\}$. -/
def h1I14 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ h1I1 ρ ∧ x 0 < (Real.sqrt 5 + 1) / 2 * x 1}

/-- Sub-region $I_{21} = \{x \in I_2 : x_0 > \sqrt{2 / \rho}\}$. -/
def h1I21 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ h1I2 ρ ∧ Real.sqrt (2 / ρ) < x 0}

/-- Sub-region $I_{22} = \{(\sqrt{2/\rho}, \sqrt{1/(2\rho)})\} \subseteq I_2$. -/
def h1I22 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ h1I2 ρ ∧ x 0 = Real.sqrt (2 / ρ)}

/-- Sub-region
$I_{23} = \{x \in I_2 : \sqrt{\frac{\sqrt{5}+1}{2\rho}} \le x_0 < \sqrt{2 / \rho}\}$. -/
def h1I23 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ h1I2 ρ ∧ Real.sqrt ((Real.sqrt 5 + 1) / (2 * ρ)) ≤ x 0 ∧ x 0 < Real.sqrt (2 / ρ)}

/-- Sub-region
$I_{24} = \{x \in I_2 : \sqrt{1/\rho} < x_0 < \sqrt{\frac{\sqrt{5}+1}{2\rho}}\}$. -/
def h1I24 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ h1I2 ρ ∧ Real.sqrt (1 / ρ) < x 0 ∧
    x 0 < Real.sqrt ((Real.sqrt 5 + 1) / (2 * ρ))}

lemma h1I22_eq_singleton {ρ : ℝ} (hρ : 0 < ρ) :
    h1I22 ρ = {WithLp.toLp 2 ![Real.sqrt (2 / ρ), Real.sqrt (1 / (2 * ρ))]} := by
  ext x
  simp only [h1I22, h1I2, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx_mono, _, heq⟩, hx0⟩
    have hx1_sq : x 1 ^ 2 = 1 / (2 * ρ) := by
      have h0sq : x 0 ^ 2 = 2 / ρ := by rw [hx0, Real.sq_sqrt (div_pos two_pos hρ).le]
      have hsq : ρ ^ 2 * x 0 ^ 2 * x 1 ^ 2 = 1 := by
        calc ρ ^ 2 * x 0 ^ 2 * x 1 ^ 2 = (ρ * x 0 * x 1) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [heq]
          _ = 1 := one_pow 2
      rw [h0sq] at hsq
      field_simp [hρ.ne'] at hsq ⊢
      linarith
    have hx1 : x 1 = Real.sqrt (1 / (2 * ρ)) := by
      rw [← Real.sqrt_sq (hx_mono.1 1), hx1_sq]
    ext i; fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    have hx0_sq : Real.sqrt (2 / ρ) ^ 2 = 2 / ρ := Real.sq_sqrt (div_pos two_pos hρ).le
    have hx1_sq : Real.sqrt (1 / (2 * ρ)) ^ 2 = 1 / (2 * ρ) :=
      Real.sq_sqrt (by positivity)
    have hlt : Real.sqrt (1 / (2 * ρ)) < Real.sqrt (2 / ρ) :=
      Real.sqrt_lt_sqrt (by positivity) (by
        rw [div_lt_div_iff₀ (by positivity) hρ]; linarith)
    refine ⟨⟨⟨fun i ↦ by fin_cases i <;> exact Real.sqrt_nonneg _, fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact hlt.le
      · simp at hij
      · exact le_rfl⟩, hlt, ?_⟩, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ * Real.sqrt (2 / ρ) * Real.sqrt (1 / (2 * ρ)))]
    have hsq : (ρ * Real.sqrt (2 / ρ) * Real.sqrt (1 / (2 * ρ))) ^ 2 = 1 := by
      calc (ρ * Real.sqrt (2 / ρ) * Real.sqrt (1 / (2 * ρ))) ^ 2
          = ρ ^ 2 * Real.sqrt (2 / ρ) ^ 2 * Real.sqrt (1 / (2 * ρ)) ^ 2 := by ring
        _ = ρ ^ 2 * (2 / ρ) * (1 / (2 * ρ)) := by rw [hx0_sq, hx1_sq]
        _ = 1 := by field_simp [hρ.ne']
    rw [hsq, Real.sqrt_one]

lemma h1I_partition (ρ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2)
    (hlt : x 1 < x 0) :
    x ∈ h1I1 ρ ∨ x ∈ h1I2 ρ ∨ x ∈ h1I3 ρ := by
  rcases lt_trichotomy (ρ * x 0 * x 1) 1 with h1 | h2 | h3
  · exact Or.inl ⟨hx, hlt, h1⟩
  · exact Or.inr (Or.inl ⟨hx, hlt, h2⟩)
  · exact Or.inr (Or.inr ⟨hx, hlt, h3⟩)

lemma h1I1_partition (ρ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ h1I1 ρ) :
    x ∈ h1I11 ρ ∨ x ∈ h1I12 ρ ∨ x ∈ h1I13 ρ ∨ x ∈ h1I14 ρ := by
  rcases lt_trichotomy (Real.sqrt (2 / ρ)) (x 0) with hgt | heq | hlt
  · exact Or.inl ⟨hx, hgt⟩
  · exact Or.inr (Or.inl ⟨hx, heq.symm⟩)
  · by_cases hle : (Real.sqrt 5 + 1) / 2 * x 1 ≤ x 0
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hle, hlt⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx, not_le.mp hle⟩))

lemma h1I2_partition {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ h1I2 ρ) :
    x ∈ h1I21 ρ ∨ x ∈ h1I22 ρ ∨ x ∈ h1I23 ρ ∨ x ∈ h1I24 ρ := by
  rcases lt_trichotomy (Real.sqrt (2 / ρ)) (x 0) with hgt | heq | hlt
  · exact Or.inl ⟨hx, hgt⟩
  · exact Or.inr (Or.inl ⟨hx, heq.symm⟩)
  · have hx0_pos : 0 < x 0 := lt_of_le_of_lt (hx.1.1 1) hx.2.1
    have hmul : ρ * x 0 * x 1 = 1 := hx.2.2
    have hx0_gt_inv : Real.sqrt (1 / ρ) < x 0 := by
      rw [← Real.sqrt_sq hx0_pos.le]
      apply Real.sqrt_lt_sqrt (by positivity)
      have hsq : x 1 < x 0 := hx.2.1
      have h1 : 1 = ρ * x 0 * x 1 := hmul.symm
      have h2 : ρ * x 0 * x 1 < ρ * x 0 * x 0 := mul_lt_mul_of_pos_left hsq (mul_pos hρ hx0_pos)
      rw [← h1] at h2
      rw [div_lt_iff₀ hρ]; linarith
    by_cases hle : Real.sqrt ((Real.sqrt 5 + 1) / (2 * ρ)) ≤ x 0
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hle, hlt⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx, hx0_gt_inv, not_le.mp hle⟩))

end RegionDefinitions

/-! ### 2. Explicit proximity operator of $h_1$ on $I_1 \cup I_2$ and $I_3$ -/

section ProxH1Explicit

private lemma h1_le_ratio_iff_mul {x : EuclideanSpace ℝ (Fin 2)} (hx0_pos : 0 < x 0) :
    x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2 ↔ (Real.sqrt 5 + 1) / 2 * x 1 ≤ x 0 := by
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv : (Real.sqrt 5 + 1) / 2 * ((Real.sqrt 5 - 1) / 2) = 1 := by
    nlinarith [h5_sq]
  have hpos : 0 < (Real.sqrt 5 + 1) / 2 := by positivity
  rw [div_le_iff₀ hx0_pos]
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h hpos.le
    calc (Real.sqrt 5 + 1) / 2 * x 1
        ≤ (Real.sqrt 5 + 1) / 2 * ((Real.sqrt 5 - 1) / 2 * x 0) := h1
      _ = ((Real.sqrt 5 + 1) / 2 * ((Real.sqrt 5 - 1) / 2)) * x 0 := by ring
      _ = x 0 := by rw [hinv, one_mul]
  · intro h
    have hpos_m : 0 < (Real.sqrt 5 - 1) / 2 := by
      have : (1 : ℝ) < Real.sqrt 5 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    have h1 := mul_le_mul_of_nonneg_left h hpos_m.le
    calc x 1 = ((Real.sqrt 5 - 1) / 2 * ((Real.sqrt 5 + 1) / 2)) * x 1 := by
          nlinarith [hinv]
      _ = (Real.sqrt 5 - 1) / 2 * ((Real.sqrt 5 + 1) / 2 * x 1) := by ring
      _ ≤ (Real.sqrt 5 - 1) / 2 * x 0 := h1

private lemma h1_I2_threshold_iff {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0_pos : 0 < x 0) (hmul : ρ * x 0 * x 1 = 1) :
    x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2 ↔ Real.sqrt ((Real.sqrt 5 + 1) / (2 * ρ)) ≤ x 0 := by
  rw [h1_le_ratio_iff_mul hx0_pos]
  have hx1_eq : x 1 = 1 / (ρ * x 0) := by
    field_simp [hρ.ne', hx0_pos.ne']
    linarith [hmul]
  have h1 : (Real.sqrt 5 + 1) / 2 * (1 / (ρ * x 0)) ≤ x 0 ↔
      (Real.sqrt 5 + 1) / (2 * ρ) ≤ x 0 ^ 2 := by
    rw [div_mul_div_comm, mul_one, div_le_iff₀ (mul_pos two_pos (mul_pos hρ hx0_pos)),
      div_le_iff₀ (mul_pos two_pos hρ)]
    constructor <;> intro h <;> nlinarith
  rw [hx1_eq, h1, Real.sqrt_le_iff]
  exact ⟨fun h ↦ ⟨hx0_pos.le, h⟩, fun h ↦ h.2⟩

private lemma proxOp_h1_mem_nonnegOrthant {ρ : ℝ} (hρ : 0 < ρ)
    {x u : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2)
    (hu : u ∈ proxOp (hpEReal 1) (1 / ρ) x) :
    u ∈ nonnegOrthant 2 := by
  intro i
  rcases eq_or_lt_of_le (hx.1 i) with hi0 | hipos
  · by_contra hlt_u
    have hu_neg : u i < 0 := not_le.mp hlt_u
    let u0 : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun j ↦ if j = i then (0 : ℝ) else u j
    have hxu_eq : ‖x - u0‖ ^ 2 < ‖x - u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
      fin_cases i
      · have hxi0 : x 0 = 0 := hi0.symm
        have h0 : (x 0 - u0 0) ^ 2 = 0 := by simp [u0, hxi0]
        have h1 : (x 1 - u0 1) ^ 2 = (x 1 - u 1) ^ 2 := by simp [u0]
        have hlt : 0 < (x 0 - u 0) ^ 2 := by
          rw [hxi0, zero_sub, neg_sq]; exact sq_pos_of_neg hu_neg
        linarith
      · have hxi0 : x 1 = 0 := hi0.symm
        have h0 : (x 0 - u0 0) ^ 2 = (x 0 - u 0) ^ 2 := by simp [u0]
        have h1 : (x 1 - u0 1) ^ 2 = 0 := by simp [u0, hxi0]
        have hlt : 0 < (x 1 - u 1) ^ 2 := by
          rw [hxi0, zero_sub, neg_sq]; exact sq_pos_of_neg hu_neg
        linarith
    have hh1_le : hpFun 1 u0 ≤ hpFun 1 u := by
      by_cases hu0z : u0 = 0
      · rw [hu0z, hpFun_zero]; exact hpFun_nonneg 1 u
      · have hu_ne0 : u ≠ 0 := fun hz ↦ hu0z (by ext j; simp [u0, hz])
        rw [hpFun_ne_zero 1 hu0z, hpFun_ne_zero 1 hu_ne0, pow_one, pow_one]
        have hu0_eq_one : EuclideanSpace.l1Norm u0 / ‖u0‖ = 1 := by
          fin_cases i
          · have h0 : u0 0 = 0 := by simp [u0]
            have h1 : u0 1 = u 1 := by simp [u0]
            have hu1_ne : u 1 ≠ 0 := fun hz ↦ hu0z (by ext j; fin_cases j <;> simp [u0, hz])
            have hn : ‖u0‖ = |u 1| := by
              rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
              change Real.sqrt (u0 0 ^ 2 + u0 1 ^ 2) = |u 1|
              rw [h0, h1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
            have hl1 : EuclideanSpace.l1Norm u0 = |u 1| := by
              rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two]
              change |u0 0| + |u0 1| = |u 1|
              rw [h0, h1, abs_zero, zero_add]
            rw [hl1, hn, div_self (abs_pos.mpr hu1_ne).ne']
          · have h0 : u0 0 = u 0 := by simp [u0]
            have h1 : u0 1 = 0 := by simp [u0]
            have hu0_ne : u 0 ≠ 0 := fun hz ↦ hu0z (by ext j; fin_cases j <;> simp [u0, hz])
            have hn : ‖u0‖ = |u 0| := by
              rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
              change Real.sqrt (u0 0 ^ 2 + u0 1 ^ 2) = |u 0|
              rw [h0, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
            have hl1 : EuclideanSpace.l1Norm u0 = |u 0| := by
              rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two]
              change |u0 0| + |u0 1| = |u 0|
              rw [h0, h1, abs_zero, add_zero]
            rw [hl1, hn, div_self (abs_pos.mpr hu0_ne).ne']
        rw [hu0_eq_one]
        exact (one_le_div (norm_pos_iff.mpr hu_ne0)).mpr (EuclideanSpace.norm_le_l1Norm u)
    have hmin := (mem_proxOp_inv_iff hρ).mp hu (Set.mem_univ u0)
    change wrdF (hpEReal 1) ρ x u ≤ wrdF (hpEReal 1) ρ x u0 at hmin
    rw [wrdF_def, wrdF_def, hpEReal_def, hpEReal_def, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, norm_sub_rev u x, norm_sub_rev u0 x] at hmin
    have hq_lt : ρ / 2 * ‖x - u0‖ ^ 2 < ρ / 2 * ‖x - u‖ ^ 2 :=
      mul_lt_mul_of_pos_left hxu_eq (half_pos hρ)
    linarith
  · exact nonneg_apply_of_mem_proxOp (isSignedPermInvariant_hpEReal 1 2)
      (isProperLsc_hpEReal 1 2) (one_div_pos.mpr hρ) hu hipos

private lemma proxOp_h1_iff_wrd_finTwo {ρ : ℝ} (hρ : 0 < ρ)
    {x wStar : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2)
    (hwStar : wStar ∈ unitSpherePlus 2)
    (hmin : IsMinOn (wrdG (hpEReal 1) ρ x) (unitSpherePlus 2) wStar)
    (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ proxOp (hpEReal 1) (1 / ρ) x ↔
      (u = 0 ∧ wrdF (hpEReal 1) ρ x 0 ≤ wrdF (hpEReal 1) ρ x (⟪x, wStar⟫_ℝ • wStar)) ∨
      (∃ w' ∈ unitSpherePlus 2, IsMinOn (wrdG (hpEReal 1) ρ x) (unitSpherePlus 2) w' ∧
        wrdF (hpEReal 1) ρ x (⟪x, w'⟫_ℝ • w') ≤ wrdF (hpEReal 1) ρ x 0 ∧ u = ⟪x, w'⟫_ℝ • w') := by
  have hiff := mem_proxOp_inter_nonneg_iff_wrd (isScaleInvariant_hpEReal 1 2)
    (isSignedPermInvariant_hpEReal 1 2) (isProperLsc_hpEReal 1 2) hρ hx hwStar hmin u
  constructor
  · intro hu
    exact hiff.mp ⟨hu, proxOp_h1_mem_nonnegOrthant hρ hx hu⟩
  · intro h
    exact (hiff.mpr h).1

private lemma wrdG_h1_zero_val {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) :
    wrdG (hpEReal 1) ρ x (wThetaH1 0) = ((1 - (ρ / 2) * x 0 ^ 2 : ℝ) : EReal) := by
  have h1 : wrdG (hpEReal 1) ρ x (wThetaH1 0) = ((QH1 ρ x 0 : ℝ) : EReal) :=
    wrdG_hpEReal_one_wThetaH1 ρ hx hx0 ⟨le_rfl, by positivity⟩
  rw [h1, QH1_def, EReal.coe_eq_coe_iff]
  have hsum1 : Real.sqrt 2 * Real.sin (0 + Real.pi / 4) = 1 := by
    rw [zero_add, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; linarith
  have hcos_sq : Real.cos (0 - alphaH1 x / 2) ^ 2 = x 0 ^ 2 / ‖x‖ ^ 2 := by
    rw [zero_sub, Real.cos_neg, Real.cos_sq, show 2 * (alphaH1 x / 2) = alphaH1 x by ring,
      cos_alphaH1 hx hx0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
      have : 0 < x 0 := head_pos_of_mem_monotoneCone hx hx0
      positivity
    field_simp [hne]; ring
  have hnx : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx0)).ne'
  rw [hsum1, hcos_sq]
  field_simp [hnx]; ring

private lemma proxOp_h1_of_unique_wStar_zero {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0)
    (hlt : x 1 < x 0)
    (hwStar0 : thetaStarH1 ρ x = 0)
    (huniq : ∀ w ∈ unitSpherePlus 2,
      wrdG (hpEReal 1) ρ x w = wrdG (hpEReal 1) ρ x (wStarH1 ρ x) → w = wStarH1 ρ x) :
    proxOp (hpEReal 1) (1 / ρ) x =
      if Real.sqrt (2 / ρ) < x 0 then {x 0 • EuclideanSpace.single 0 1}
      else if x 0 = Real.sqrt (2 / ρ) then {0, Real.sqrt (2 / ρ) • EuclideanSpace.single 0 1}
      else {0} := by
  have hx0_pos : 0 < x 0 := head_pos_of_mem_monotoneCone hx hx0
  have hw0_mem : wThetaH1 0 ∈ unitSpherePlus 2 :=
    wThetaH1_mem_unitSpherePlus ⟨le_rfl, by positivity⟩
  have hG_min := (isMinOn_wrdG_h1_finTwo hρ hx hx0 hlt).2.1
  rw [wStarH1_def, hwStar0] at hG_min huniq
  have hxe : ⟪x, wThetaH1 0⟫_ℝ • wThetaH1 0 = x 0 • EuclideanSpace.single 0 1 := by
    have hinner : ⟪x, wThetaH1 0⟫_ℝ = x 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [wThetaH1_zero, wThetaH1_one]
    rw [hinner, wThetaH1_zero_angle]
  have hG_val : wrdG (hpEReal 1) ρ x (wThetaH1 0) = ((1 - (ρ / 2) * x 0 ^ 2 : ℝ) : EReal) :=
    wrdG_h1_zero_val hx hx0
  have hG_sign :
      (wrdG (hpEReal 1) ρ x (wThetaH1 0) < 0 ↔ Real.sqrt (2 / ρ) < x 0) ∧
      (wrdG (hpEReal 1) ρ x (wThetaH1 0) = 0 ↔ x 0 = Real.sqrt (2 / ρ)) ∧
      (0 < wrdG (hpEReal 1) ρ x (wThetaH1 0) ↔ x 0 < Real.sqrt (2 / ρ)) := by
    rw [hG_val]
    have hc_pos : 0 < Real.sqrt (2 / ρ) := Real.sqrt_pos.mpr (div_pos two_pos hρ)
    have hc_sq : Real.sqrt (2 / ρ) ^ 2 = 2 / ρ := Real.sq_sqrt (div_pos two_pos hρ).le
    change (((1 - (ρ / 2) * x 0 ^ 2 : ℝ) : EReal) < ((0 : ℝ) : EReal) ↔ _) ∧
      (((1 - (ρ / 2) * x 0 ^ 2 : ℝ) : EReal) = ((0 : ℝ) : EReal) ↔ _) ∧
      (((0 : ℝ) : EReal) < ((1 - (ρ / 2) * x 0 ^ 2 : ℝ) : EReal) ↔ _)
    simp only [EReal.coe_lt_coe_iff, EReal.coe_eq_coe_iff]
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> intro h
      · exact (sq_lt_sq₀ hc_pos.le hx0_pos.le).mp (by rw [hc_sq, div_lt_iff₀ hρ]; linarith)
      · have h1 := (sq_lt_sq₀ hc_pos.le hx0_pos.le).mpr h
        rw [hc_sq, div_lt_iff₀ hρ] at h1; linarith
    · constructor <;> intro h
      · exact (sq_eq_sq₀ hx0_pos.le hc_pos.le).mp (by rw [hc_sq, eq_div_iff hρ.ne']; linarith)
      · rw [h, hc_sq]; field_simp [hρ.ne']; ring
    · constructor <;> intro h
      · exact (sq_lt_sq₀ hx0_pos.le hc_pos.le).mp (by rw [hc_sq, lt_div_iff₀ hρ]; linarith)
      · have h1 := (sq_lt_sq₀ hx0_pos.le hc_pos.le).mpr h
        rw [hc_sq, lt_div_iff₀ hρ] at h1; linarith
  have hF_order : (wrdF (hpEReal 1) ρ x 0 ≤
        wrdF (hpEReal 1) ρ x (⟪x, wThetaH1 0⟫_ℝ • wThetaH1 0) ↔
        0 ≤ wrdG (hpEReal 1) ρ x (wThetaH1 0)) ∧
      (wrdF (hpEReal 1) ρ x (⟪x, wThetaH1 0⟫_ℝ • wThetaH1 0) ≤
        wrdF (hpEReal 1) ρ x 0 ↔
        wrdG (hpEReal 1) ρ x (wThetaH1 0) ≤ 0) := by
    have hpos : 0 < ⟪x, wThetaH1 0⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [wThetaH1_zero, wThetaH1_one, hx0_pos]
    have hsm := wrdF_smul_eq_wrdG (isScaleInvariant_hpEReal 1 2) ρ x hw0_mem.1 hpos
    rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_add] at hsm
    have hF0 : wrdF (hpEReal 1) ρ x 0 = ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
      rw [wrdF_def, hpEReal_def, hpFun_zero, zero_sub, norm_neg, EReal.coe_zero, add_zero]
    rw [hsm, hF0, hG_val]
    change (((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≤ ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) +
        ((1 - (ρ / 2) * x 0 ^ 2 : ℝ) : EReal) ↔
        ((0 : ℝ) : EReal) ≤ ((1 - (ρ / 2) * x 0 ^ 2 : ℝ) : EReal)) ∧
      (((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) + ((1 - (ρ / 2) * x 0 ^ 2 : ℝ) : EReal) ≤
        ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ↔
        ((1 - (ρ / 2) * x 0 ^ 2 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal))
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    constructor <;> constructor <;> intro h <;> linarith
  have hchar : ∀ u : EuclideanSpace ℝ (Fin 2),
      u ∈ proxOp (hpEReal 1) (1 / ρ) x ↔
        (u = 0 ∧ 0 ≤ wrdG (hpEReal 1) ρ x (wThetaH1 0)) ∨
        (u = x 0 • EuclideanSpace.single 0 1 ∧ wrdG (hpEReal 1) ρ x (wThetaH1 0) ≤ 0) := by
    intro u
    rw [proxOp_h1_iff_wrd_finTwo hρ hx hw0_mem hG_min u]
    constructor
    · rintro (⟨rfl, hle⟩ | ⟨w', hw', hw'_min, hle, rfl⟩)
      · exact Or.inl ⟨rfl, hF_order.1.mp hle⟩
      · have hw'_eq : w' = wThetaH1 0 :=
          huniq w' hw' (le_antisymm (hw'_min hw0_mem) (hG_min hw'))
        rw [hw'_eq] at hle ⊢
        exact Or.inr ⟨hxe, hF_order.2.mp hle⟩
    · rintro (⟨rfl, hle⟩ | ⟨rfl, hle⟩)
      · exact Or.inl ⟨rfl, hF_order.1.mpr hle⟩
      · exact Or.inr ⟨wThetaH1 0, hw0_mem, hG_min, hF_order.2.mpr hle, hxe.symm⟩
  rcases lt_trichotomy (Real.sqrt (2 / ρ)) (x 0) with hgt | heq | hlt_r
  · rw [ite_eq_left hgt]
    have hGn : wrdG (hpEReal 1) ρ x (wThetaH1 0) < 0 := hG_sign.1.mpr hgt
    ext u; rw [hchar u, Set.mem_singleton_iff]
    refine ⟨?_, fun hu ↦ Or.inr ⟨hu, hGn.le⟩⟩
    rintro (⟨rfl, hle⟩ | ⟨rfl, _⟩)
    · exact absurd hGn (not_lt_of_ge hle)
    · rfl
  · rw [ite_eq_right (not_lt_of_ge heq.symm.le), ite_eq_left heq.symm]
    have hGe : wrdG (hpEReal 1) ρ x (wThetaH1 0) = 0 := hG_sign.2.1.mpr heq.symm
    ext u; rw [hchar u, Set.mem_insert_iff, Set.mem_singleton_iff, ← heq]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hGe.symm.le⟩
      · exact Or.inr ⟨rfl, hGe.le⟩
  · rw [ite_eq_right (not_lt_of_gt hlt_r), ite_eq_right (ne_of_lt hlt_r)]
    have hGp : 0 < wrdG (hpEReal 1) ρ x (wThetaH1 0) := hG_sign.2.2.mpr hlt_r
    ext u; rw [hchar u, Set.mem_singleton_iff]
    refine ⟨?_, fun hu ↦ Or.inl ⟨hu, hGp.le⟩⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, hle⟩)
    · rfl
    · exact absurd hGp (not_lt_of_ge hle)

private lemma proxOp_h1_of_thetaStar_zero_of_lt {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0)
    (hlt : x 1 < x 0)
    (hκ_le : x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2)
    (hle_p : ρ * x 0 * x 1 ≤ 1) :
    proxOp (hpEReal 1) (1 / ρ) x =
      if Real.sqrt (2 / ρ) < x 0 then {x 0 • EuclideanSpace.single 0 1}
      else if x 0 = Real.sqrt (2 / ρ) then {0, Real.sqrt (2 / ρ) • EuclideanSpace.single 0 1}
      else {0} := by
  have hw0 : thetaStarH1 ρ x = 0 := by
    rw [thetaStarH1_def]
    rcases lt_or_eq_of_le hle_p with hlt_p | heq_p
    · rw [ite_eq_left hlt_p, ite_eq_left hκ_le]
    · rw [ite_eq_right (not_lt_of_ge heq_p.ge), ite_eq_left heq_p, ite_eq_left hκ_le]
  have huniq : ∀ w ∈ unitSpherePlus 2,
      wrdG (hpEReal 1) ρ x w = wrdG (hpEReal 1) ρ x (wStarH1 ρ x) → w = wStarH1 ρ x := by
    intro w hw heq
    rcases (isMinOn_wrdG_h1_finTwo hρ hx hx0 hlt).2.2 w hw heq with rfl | hbad
    · rfl
    · exact absurd hκ_le (not_le.mpr hbad.2.1)
  exact proxOp_h1_of_unique_wStar_zero hρ hx hx0 hlt hw0 huniq

/-- Part of Theorem `\label{thm:h1:n=2}` for $x \in I_{11} \cup I_{21}$. -/
theorem proxOp_h1_finTwo_I11_or_I21 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_reg : x ∈ h1I11 ρ ∨ x ∈ h1I21 ρ) :
    proxOp (hpEReal 1) (1 / ρ) x = {x 0 • EuclideanSpace.single 0 1} := by
  have hcore : ∀ {x' : EuclideanSpace ℝ (Fin 2)},
      x' ∈ monotoneCone 2 → x' 1 < x' 0 → ρ * x' 0 * x' 1 ≤ 1 → Real.sqrt (2 / ρ) < x' 0 →
      proxOp (hpEReal 1) (1 / ρ) x' = {x' 0 • EuclideanSpace.single 0 1} := by
    intro x' hx' hlt' hmul' hgt'
    have hx'0 : x' ≠ 0 := fun h0 ↦ by have := hlt'; rw [h0] at this; norm_num at this
    have hκ_lt : x' 1 / x' 0 < 1 / 2 := by
      have hx0_pos : 0 < x' 0 := head_pos_of_mem_monotoneCone hx' hx'0
      have h0sq : 2 / ρ < x' 0 ^ 2 := by
        rw [← Real.sq_sqrt (div_pos two_pos hρ).le]
        exact sq_lt_sq₀ (Real.sqrt_nonneg _) hx0_pos.le |>.mpr hgt'
      have hx1_lt : x' 1 < x' 0 / 2 := by
        have h2 : 2 < ρ * x' 0 * x' 0 := by
          have := mul_lt_mul_of_pos_left h0sq hρ
          have hmul2 : ρ * (2 / ρ) = 2 := by field_simp [hρ.ne']
          linarith
        nlinarith [hmul', mul_pos hρ hx0_pos]
      rw [div_lt_div_iff₀ hx0_pos two_pos]
      linarith
    have hgolden : (1 : ℝ) / 2 ≤ (Real.sqrt 5 - 1) / 2 := by
      have h4 : (2 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    rw [proxOp_h1_of_thetaStar_zero_of_lt hρ hx' hx'0 hlt' (hκ_lt.le.trans hgolden) hmul',
      ite_eq_left hgt']
  rcases hx_reg with ⟨⟨hx, hlt, hmul⟩, hgt⟩ | ⟨⟨hx, hlt, hmul⟩, hgt⟩
  · exact hcore hx hlt hmul.le hgt
  · exact hcore hx hlt hmul.le hgt

/-- Part of Theorem `\label{thm:h1:n=2}` for $x \in I_{12} \cup I_{22}$. -/
theorem proxOp_h1_finTwo_I12_or_I22 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_reg : x ∈ h1I12 ρ ∨ x ∈ h1I22 ρ) :
    proxOp (hpEReal 1) (1 / ρ) x = {0, Real.sqrt (2 / ρ) • EuclideanSpace.single 0 1} := by
  have hcore : ∀ {x' : EuclideanSpace ℝ (Fin 2)},
      x' ∈ monotoneCone 2 → x' 1 < x' 0 → ρ * x' 0 * x' 1 ≤ 1 → x' 0 = Real.sqrt (2 / ρ) →
      proxOp (hpEReal 1) (1 / ρ) x' = {0, Real.sqrt (2 / ρ) • EuclideanSpace.single 0 1} := by
    intro x' hx' hlt' hmul' heq'
    have hx'0 : x' ≠ 0 := fun h0 ↦ by have := hlt'; rw [h0] at this; norm_num at this
    have hx0_pos : 0 < x' 0 := head_pos_of_mem_monotoneCone hx' hx'0
    have h0sq : x' 0 ^ 2 = 2 / ρ := by rw [heq', Real.sq_sqrt (div_pos two_pos hρ).le]
    have hκ_le : x' 1 / x' 0 ≤ 1 / 2 := by
      have hx1_le : x' 1 ≤ x' 0 / 2 := by
        have h2 : ρ * x' 0 * x' 0 = 2 := by
          calc ρ * x' 0 * x' 0 = ρ * (x' 0 ^ 2) := by ring
            _ = ρ * (2 / ρ) := by rw [h0sq]
            _ = 2 := by field_simp [hρ.ne']
        nlinarith [hmul']
      rw [div_le_div_iff₀ hx0_pos two_pos]; linarith
    have hgolden : (1 : ℝ) / 2 ≤ (Real.sqrt 5 - 1) / 2 := by
      have h4 : (2 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    rw [proxOp_h1_of_thetaStar_zero_of_lt hρ hx' hx'0 hlt' (hκ_le.trans hgolden) hmul',
      ite_eq_right (not_lt_of_ge heq'.le), ite_eq_left heq']
  rcases hx_reg with ⟨⟨hx, hlt, hmul⟩, heq⟩ | ⟨⟨hx, hlt, hmul⟩, heq⟩
  · exact hcore hx hlt hmul.le heq
  · exact hcore hx hlt hmul.le heq

/-- Part of Theorem `\label{thm:h1:n=2}` for $x \in I_{13} \cup I_{23}$. -/
theorem proxOp_h1_finTwo_I13_or_I23 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_reg : x ∈ h1I13 ρ ∨ x ∈ h1I23 ρ) :
    proxOp (hpEReal 1) (1 / ρ) x = {0} := by
  rcases hx_reg with ⟨⟨hx, hlt, hmul⟩, hmul_le, hlt_r⟩ | ⟨⟨hx, hlt, hmul⟩, hge_r, hlt_r⟩
  · have hx0 : x ≠ 0 := fun h0 ↦ by have := hlt; rw [h0] at this; norm_num at this
    have hx0_pos : 0 < x 0 := head_pos_of_mem_monotoneCone hx hx0
    have hκ_le := (h1_le_ratio_iff_mul hx0_pos).mpr hmul_le
    rw [proxOp_h1_of_thetaStar_zero_of_lt hρ hx hx0 hlt hκ_le hmul.le,
      ite_eq_right hlt_r.not_gt, ite_eq_right hlt_r.ne]
  · have hx0 : x ≠ 0 := fun h0 ↦ by have := hlt; rw [h0] at this; norm_num at this
    have hx0_pos : 0 < x 0 := head_pos_of_mem_monotoneCone hx hx0
    have hκ_le := (h1_I2_threshold_iff hρ hx0_pos hmul).mpr hge_r
    rw [proxOp_h1_of_thetaStar_zero_of_lt hρ hx hx0 hlt hκ_le hmul.le,
      ite_eq_right hlt_r.not_gt, ite_eq_right hlt_r.ne]

private lemma mem_h1_cand_min_iff (ρ : ℝ) (x wStar z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ {z ∈ ({0, ⟪x, wStar⟫_ℝ • wStar} : Set (EuclideanSpace ℝ (Fin 2))) |
        IsMinOn (wrdF (hpEReal 1) ρ x) {0, ⟪x, wStar⟫_ℝ • wStar} z} ↔
      (z = 0 ∧ wrdF (hpEReal 1) ρ x 0 ≤ wrdF (hpEReal 1) ρ x (⟪x, wStar⟫_ℝ • wStar)) ∨
      (z = ⟪x, wStar⟫_ℝ • wStar ∧
        wrdF (hpEReal 1) ρ x (⟪x, wStar⟫_ℝ • wStar) ≤ wrdF (hpEReal 1) ρ x 0) := by
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hmin_c⟩
    · exact Or.inl ⟨rfl, hmin_c (Or.inr rfl)⟩
    · exact Or.inr ⟨rfl, hmin_c (Or.inl rfl)⟩
  · rintro (⟨rfl, hle⟩ | ⟨rfl, hle⟩)
    · refine ⟨Or.inl rfl, fun v hv ↦ ?_⟩
      rw [Set.mem_ofPred_eq]
      rcases hv with rfl | rfl
      · exact le_rfl
      · exact hle
    · refine ⟨Or.inr rfl, fun v hv ↦ ?_⟩
      rw [Set.mem_ofPred_eq]
      rcases hv with rfl | rfl
      · exact hle
      · exact le_rfl

private lemma one_sub_half_rho_x0_sq_pos_of_mem_h1I14 {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx_reg : x ∈ h1I14 ρ) :
    0 < 1 - (ρ / 2) * x 0 ^ 2 := by
  rcases hx_reg with ⟨⟨hx, hlt, hmul⟩, hratio⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by have := hlt; rw [h0] at this; norm_num at this
  have hx0_pos : 0 < x 0 := head_pos_of_mem_monotoneCone hx hx0
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv : (Real.sqrt 5 + 1) / 2 * ((Real.sqrt 5 - 1) / 2) = 1 := by nlinarith [h5_sq]
  have hpos_m : 0 < (Real.sqrt 5 - 1) / 2 := by
    have : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hx1_gt : (Real.sqrt 5 - 1) / 2 * x 0 < x 1 := by
    have h1 := mul_lt_mul_of_pos_left hratio hpos_m
    calc (Real.sqrt 5 - 1) / 2 * x 0
        < (Real.sqrt 5 - 1) / 2 * ((Real.sqrt 5 + 1) / 2 * x 1) := h1
      _ = ((Real.sqrt 5 + 1) / 2 * ((Real.sqrt 5 - 1) / 2)) * x 1 := by ring
      _ = x 1 := by rw [hinv, one_mul]
  have hprod : ρ * x 0 ^ 2 * ((Real.sqrt 5 - 1) / 2) < 1 := by
    have h1 : (ρ * x 0) * ((Real.sqrt 5 - 1) / 2 * x 0) < (ρ * x 0) * x 1 :=
      mul_lt_mul_of_pos_left hx1_gt (mul_pos hρ hx0_pos)
    have h2 : (ρ * x 0) * ((Real.sqrt 5 - 1) / 2 * x 0) =
        ρ * x 0 ^ 2 * ((Real.sqrt 5 - 1) / 2) := by ring
    linarith
  have hpos_p : 0 < (Real.sqrt 5 + 1) / 2 := by positivity
  have hx0_sq_lt : ρ * x 0 ^ 2 < (Real.sqrt 5 + 1) / 2 := by
    have h1 := mul_lt_mul_of_pos_right hprod hpos_p
    calc ρ * x 0 ^ 2
        = ρ * x 0 ^ 2 * ((Real.sqrt 5 - 1) / 2 * ((Real.sqrt 5 + 1) / 2)) := by
          rw [mul_comm ((Real.sqrt 5 - 1) / 2), hinv, mul_one]
      _ = ρ * x 0 ^ 2 * ((Real.sqrt 5 - 1) / 2) * ((Real.sqrt 5 + 1) / 2) := by ring
      _ < 1 * ((Real.sqrt 5 + 1) / 2) := h1
      _ = (Real.sqrt 5 + 1) / 2 := one_mul _
  have h5_lt_3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Part of Theorem `\label{thm:h1:n=2}` for $x \in I_{14} \cup I_{24}$: exact equality with
$\arg\min \{F(\mathbf{z}) : \mathbf{z} \in \{\mathbf{0},
\langle \mathbf{x}, \mathbf{w}^\star \rangle \mathbf{w}^\star\}\}$. -/
theorem proxOp_h1_finTwo_I14_or_I24 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_reg : x ∈ h1I14 ρ ∨ x ∈ h1I24 ρ) :
    let wStar := wStarH1 ρ x
    let cand : Set (EuclideanSpace ℝ (Fin 2)) := {0, ⟪x, wStar⟫_ℝ • wStar}
    proxOp (hpEReal 1) (1 / ρ) x = {z ∈ cand | IsMinOn (wrdF (hpEReal 1) ρ x) cand z} := by
  intro wStar cand
  have hx_base : x ∈ monotoneCone 2 ∧ x 1 < x 0 := by
    rcases hx_reg with ⟨⟨hx, hlt, _⟩, _⟩ | ⟨⟨hx, hlt, _⟩, _⟩ <;> exact ⟨hx, hlt⟩
  rcases hx_base with ⟨hx, hlt⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by have := hlt; rw [h0] at this; norm_num at this
  obtain ⟨hwStar, hminG, huniq⟩ := isMinOn_wrdG_h1_finTwo hρ hx hx0 hlt
  ext z
  rw [proxOp_h1_iff_wrd_finTwo hρ hx hwStar hminG z, mem_h1_cand_min_iff ρ x wStar z]
  constructor
  · rintro (⟨rfl, hle⟩ | ⟨w', hw', hw'_min, hle, rfl⟩)
    · exact Or.inl ⟨rfl, hle⟩
    · have heqG : wrdG (hpEReal 1) ρ x w' = wrdG (hpEReal 1) ρ x wStar :=
        le_antisymm (hw'_min hwStar) (hminG hw')
      rcases huniq w' hw' heqG with rfl | ⟨h1, h2, h3, h4, _⟩
      · exact Or.inr ⟨rfl, hle⟩
      · exfalso
        have hx14 : x ∈ h1I14 ρ := by
          rcases hx_reg with hI14 | hI24
          · exact hI14
          · linarith [hI24.1.2.2]
        have hθStar0 : thetaStarH1 ρ x = 0 := by
          rw [thetaStarH1_def, ite_eq_left h1, ite_eq_right h2.not_ge, ite_eq_right h3.not_ge]
          exact ite_eq_left h4.le
        have hwStar0 : wStar = wThetaH1 0 := by
          change wStarH1 ρ x = wThetaH1 0
          rw [wStarH1_def, hθStar0]
        have hG_w' : wrdG (hpEReal 1) ρ x w' = ((1 - (ρ / 2) * x 0 ^ 2 : ℝ) : EReal) := by
          rw [heqG, hwStar0, wrdG_h1_zero_val hx hx0]
        have hinner_w' : 0 < ⟪x, w'⟫_ℝ :=
          inner_pos_of_isMinOn_wrdG (isSignedPermInvariant_hpEReal 1 2)
            (fun z ↦ (isProperLsc_hpEReal 1 2).1 z) hρ hx hx0 hw' hw'_min
            (EReal.coe_ne_top _)
        have hsm := wrdF_smul_eq_wrdG (isScaleInvariant_hpEReal 1 2) ρ x hw'.1 hinner_w'
        rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_add, hG_w'] at hsm
        have hF0 : wrdF (hpEReal 1) ρ x 0 = ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
          rw [wrdF_def, hpEReal_def, hpFun_zero, zero_sub, norm_neg, EReal.coe_zero, add_zero]
        rw [hsm, hF0, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
        have hpos_gap := one_sub_half_rho_x0_sq_pos_of_mem_h1I14 hρ hx14
        linarith
  · rintro (⟨rfl, hle⟩ | ⟨rfl, hle⟩)
    · exact Or.inl ⟨rfl, hle⟩
    · exact Or.inr ⟨wStar, hwStar, hminG, hle, rfl⟩

/-- Specialization of `proxOp_h1_finTwo_I14_or_I24` to $x \in I_{24}$. -/
theorem proxOp_h1_finTwo_I24 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_reg : x ∈ h1I24 ρ) :
    let wStar := wStarH1 ρ x
    let cand : Set (EuclideanSpace ℝ (Fin 2)) := {0, ⟪x, wStar⟫_ℝ • wStar}
    proxOp (hpEReal 1) (1 / ρ) x = {z ∈ cand | IsMinOn (wrdF (hpEReal 1) ρ x) cand z} :=
  proxOp_h1_finTwo_I14_or_I24 hρ (Or.inr hx_reg)

/-- Part of Theorem `\label{thm:h1:n=2}` for $x \in I_3$: exact equality with
$\arg\min \{F(\mathbf{z}) : \mathbf{z} \in \{\mathbf{0},
\langle \mathbf{x}, \mathbf{w}^\star \rangle \mathbf{w}^\star\}\}$. -/
theorem proxOp_h1_finTwo_I3 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_reg : x ∈ h1I3 ρ) :
    let wStar := wStarH1 ρ x
    let cand : Set (EuclideanSpace ℝ (Fin 2)) := {0, ⟪x, wStar⟫_ℝ • wStar}
    proxOp (hpEReal 1) (1 / ρ) x = {z ∈ cand | IsMinOn (wrdF (hpEReal 1) ρ x) cand z} := by
  intro wStar cand
  have hx : x ∈ monotoneCone 2 := hx_reg.1
  have hlt : x 1 < x 0 := hx_reg.2.1
  have hmul : 1 < ρ * x 0 * x 1 := hx_reg.2.2
  have hx0 : x ≠ 0 := fun h0 ↦ by have := hlt; rw [h0] at this; norm_num at this
  obtain ⟨hwStar, hminG, huniq⟩ := isMinOn_wrdG_h1_finTwo hρ hx hx0 hlt
  have huniq' : ∀ w ∈ unitSpherePlus 2,
      wrdG (hpEReal 1) ρ x w = wrdG (hpEReal 1) ρ x wStar → w = wStar := by
    intro w hw heq
    rcases huniq w hw heq with rfl | hbad
    · rfl
    · linarith [hbad.1]
  ext z
  rw [proxOp_h1_iff_wrd_finTwo hρ hx hwStar hminG z, mem_h1_cand_min_iff ρ x wStar z]
  constructor
  · rintro (⟨rfl, hle⟩ | ⟨w', hw', hw'_min, hle, rfl⟩)
    · exact Or.inl ⟨rfl, hle⟩
    · have hw'_eq : w' = wStar :=
        huniq' w' hw' (le_antisymm (hw'_min hwStar) (hminG hw'))
      rw [hw'_eq] at hle ⊢
      exact Or.inr ⟨rfl, hle⟩
  · rintro (⟨rfl, hle⟩ | ⟨rfl, hle⟩)
    · exact Or.inl ⟨rfl, hle⟩
    · exact Or.inr ⟨wStar, hwStar, hminG, hle, rfl⟩

/-- Combined statement of Theorem `\label{thm:h1:n=2}` across all regions $I_{11}$–$I_{24}$
and $I_3$. -/
theorem proxOp_h1_finTwo_explicit {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)} :
    ((x ∈ h1I11 ρ ∨ x ∈ h1I21 ρ) →
      proxOp (hpEReal 1) (1 / ρ) x = {x 0 • EuclideanSpace.single 0 1}) ∧
    ((x ∈ h1I12 ρ ∨ x ∈ h1I22 ρ) →
      proxOp (hpEReal 1) (1 / ρ) x = {0, Real.sqrt (2 / ρ) • EuclideanSpace.single 0 1}) ∧
    ((x ∈ h1I13 ρ ∨ x ∈ h1I23 ρ) →
      proxOp (hpEReal 1) (1 / ρ) x = {0}) ∧
    ((x ∈ h1I14 ρ ∨ x ∈ h1I24 ρ) →
      let wStar := wStarH1 ρ x
      let cand : Set (EuclideanSpace ℝ (Fin 2)) := {0, ⟪x, wStar⟫_ℝ • wStar}
      proxOp (hpEReal 1) (1 / ρ) x = {z ∈ cand | IsMinOn (wrdF (hpEReal 1) ρ x) cand z}) ∧
    (x ∈ h1I3 ρ →
      let wStar := wStarH1 ρ x
      let cand : Set (EuclideanSpace ℝ (Fin 2)) := {0, ⟪x, wStar⟫_ℝ • wStar}
      proxOp (hpEReal 1) (1 / ρ) x = {z ∈ cand | IsMinOn (wrdF (hpEReal 1) ρ x) cand z}) :=
  ⟨fun h ↦ proxOp_h1_finTwo_I11_or_I21 hρ h,
   fun h ↦ proxOp_h1_finTwo_I12_or_I22 hρ h,
   fun h ↦ proxOp_h1_finTwo_I13_or_I23 hρ h,
   fun h ↦ proxOp_h1_finTwo_I14_or_I24 hρ h,
   fun h ↦ proxOp_h1_finTwo_I3 hρ h⟩

end ProxH1Explicit

/-! ### 3. Axis ray characterization -/

section ProxH1Axis

/-- Axis ray characterization in $\mathbb{R}^2$: for $\rho > 0$ and $\alpha > 0$,
$\mathrm{prox}_{\frac{1}{\rho} h_1}(\alpha \mathbf{e}_0)$ (1-based $\mathbf{e}_1$ in
`\label{prop:h1:n=2-x2=0}`). -/
theorem proxOp_h1_axis_two {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) :
    let x : EuclideanSpace ℝ (Fin 2) := α • EuclideanSpace.single 0 1
    proxOp (hpEReal 1) (1 / ρ) x =
      if α < Real.sqrt (2 / ρ) then {0}
      else if α = Real.sqrt (2 / ρ) then {0, x}
      else {x} := by
  intro x
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_mem : e₀ ∈ unitSpherePlus 2 :=
    ⟨by rw [mem_unitSphere_iff]; simp [e₀], fun i ↦ by fin_cases i <;> simp [e₀]⟩
  have hx_mono : x ∈ monotoneCone 2 :=
    ⟨fun i ↦ by fin_cases i <;> simp [x, hα.le], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [x, hα.le]⟩
  have hG_e₀ : wrdG (hpEReal 1) ρ x e₀ = ((-(ρ / 2) * α ^ 2 + 1 : ℝ) : EReal) := by
    rw [wrdG_hpEReal_one_eq_real ρ x he₀_mem]
    have hxe : ⟪x, e₀⟫_ℝ = α := by
      dsimp [x, e₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; simp
    have hsum : ∑ i : Fin 2, e₀ i = 1 := by rw [Fin.sum_univ_two]; simp [e₀]
    rw [hxe, hsum]
  have hG_min : IsMinOn (wrdG (hpEReal 1) ρ x) (unitSpherePlus 2) e₀ := fun w hw ↦ by
    change wrdG (hpEReal 1) ρ x e₀ ≤ wrdG (hpEReal 1) ρ x w
    rw [hG_e₀, wrdG_hpEReal_one_eq_real ρ x hw, EReal.coe_le_coe_iff]
    have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) (mem_unitSphere_iff.mp hw.1)
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using this
    have hw0_le : w 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w 1)]
    have hsum_ge : 1 ≤ w 0 + w 1 := by
      have h1 : 1 ≤ (w 0 + w 1) ^ 2 := by nlinarith [mul_nonneg (hw.2 0) (hw.2 1)]
      nlinarith [hw.2 0, hw.2 1]
    have hxw : ⟪x, w⟫_ℝ = α * w 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [x]; ring
    have hle_quad : -(ρ / 2) * α ^ 2 ≤ -(ρ / 2) * (α * w 0) ^ 2 := by
      have h1 : (ρ / 2 * α ^ 2) * w 0 ^ 2 ≤ (ρ / 2 * α ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hw0_le (by positivity)
      linarith
    rw [hxw, Fin.sum_univ_two]
    linarith
  have hG_uniq : ∀ w ∈ unitSpherePlus 2,
      wrdG (hpEReal 1) ρ x w = wrdG (hpEReal 1) ρ x e₀ → w = e₀ := by
    intro w hw heq
    rw [hG_e₀, wrdG_hpEReal_one_eq_real ρ x hw, EReal.coe_eq_coe_iff] at heq
    have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) (mem_unitSphere_iff.mp hw.1)
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using this
    have hsum_ge : 1 ≤ w 0 + w 1 := by
      have h1 : 1 ≤ (w 0 + w 1) ^ 2 := by nlinarith [mul_nonneg (hw.2 0) (hw.2 1)]
      nlinarith [hw.2 0, hw.2 1]
    have hxw : ⟪x, w⟫_ℝ = α * w 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [x]; ring
    rw [hxw, Fin.sum_univ_two] at heq
    have hw0_sq : w 0 ^ 2 = 1 := by
      have hlt : ¬ (w 0 ^ 2 < 1) := fun hw_lt ↦ by
        have h1 : -(ρ / 2) * α ^ 2 < -(ρ / 2) * (α * w 0) ^ 2 := by
          have h2 : (ρ / 2 * α ^ 2) * w 0 ^ 2 < (ρ / 2 * α ^ 2) * 1 :=
            mul_lt_mul_of_pos_left hw_lt (mul_pos (half_pos hρ) (sq_pos_of_pos hα))
          linarith
        linarith
      exact le_antisymm (by nlinarith [sq_nonneg (w 1)]) (not_lt.mp hlt)
    have hw1_zero : w 1 = 0 := by nlinarith [sq_nonneg (w 1)]
    have hw0_one : w 0 = 1 := by nlinarith [hw.2 0]
    ext i; fin_cases i <;> simp [e₀, hw0_one, hw1_zero]
  have hxe_smul : ⟪x, e₀⟫_ℝ • e₀ = x := by
    have hxe : ⟪x, e₀⟫_ℝ = α := by
      dsimp [x, e₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; simp
    rw [hxe]
  have hF_diff : wrdF (hpEReal 1) ρ x x - wrdF (hpEReal 1) ρ x 0 =
      ((-(ρ / 2) * α ^ 2 + 1 : ℝ) : EReal) := by
    have hF0 : wrdF (hpEReal 1) ρ x 0 = ((ρ / 2 * α ^ 2 : ℝ) : EReal) := by
      have hnx : ‖x‖ ^ 2 = α ^ 2 := by
        dsimp [x, e₀]; rw [norm_smul, Real.norm_of_nonneg hα.le]; simp
      rw [wrdF_def, hpEReal_def, hpFun_zero, zero_sub, norm_neg, hnx, EReal.coe_zero, add_zero]
    have hFx : wrdF (hpEReal 1) ρ x x = ((1 : ℝ) : EReal) := by
      have hx_ne : x ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
        have h0' : α = 0 := by
          simpa only [x, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one,
            PiLp.zero_apply] using h0
        exact hα.ne' h0'
      have hx_h1 : hpFun 1 x = 1 := by
        rw [hpFun_ne_zero 1 hx_ne, pow_one]; dsimp [x, e₀]
        rw [EuclideanSpace.l1Norm_smul, norm_smul, Real.norm_of_nonneg hα.le]
        simp [abs_of_pos hα, div_self hα.ne']
      rw [wrdF_def, hpEReal_def, hx_h1, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
        EReal.coe_zero, zero_add]
    rw [hFx, hF0, ← EReal.coe_sub]
    congr 1; ring
  have hc_pos : 0 < Real.sqrt (2 / ρ) := Real.sqrt_pos.mpr (div_pos two_pos hρ)
  have hc_sq : Real.sqrt (2 / ρ) ^ 2 = 2 / ρ := Real.sq_sqrt (div_pos two_pos hρ).le
  have hsign : (0 < -(ρ / 2) * α ^ 2 + 1 ↔ α < Real.sqrt (2 / ρ)) ∧
      (-(ρ / 2) * α ^ 2 + 1 = 0 ↔ α = Real.sqrt (2 / ρ)) ∧
      (-(ρ / 2) * α ^ 2 + 1 < 0 ↔ Real.sqrt (2 / ρ) < α) := by
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> intro h
      · exact (sq_lt_sq₀ hα.le hc_pos.le).mp (by rw [hc_sq, lt_div_iff₀ hρ]; linarith)
      · have h1 := (sq_lt_sq₀ hα.le hc_pos.le).mpr h
        rw [hc_sq, lt_div_iff₀ hρ] at h1; linarith
    · constructor <;> intro h
      · exact (sq_eq_sq₀ hα.le hc_pos.le).mp (by rw [hc_sq, eq_div_iff hρ.ne']; linarith)
      · rw [h, hc_sq]; field_simp [hρ.ne']; ring
    · constructor <;> intro h
      · exact (sq_lt_sq₀ hc_pos.le hα.le).mp (by rw [hc_sq, div_lt_iff₀ hρ]; linarith)
      · have h1 := (sq_lt_sq₀ hc_pos.le hα.le).mpr h
        rw [hc_sq, div_lt_iff₀ hρ] at h1; linarith
  have hchar : ∀ u : EuclideanSpace ℝ (Fin 2),
      u ∈ proxOp (hpEReal 1) (1 / ρ) x ↔
        (u = 0 ∧ wrdF (hpEReal 1) ρ x 0 ≤ wrdF (hpEReal 1) ρ x x) ∨
        (u = x ∧ wrdF (hpEReal 1) ρ x x ≤ wrdF (hpEReal 1) ρ x 0) := by
    intro u
    constructor
    · intro hu
      have hu_abs : (WithLp.toLp 2 fun i : Fin 2 ↦ |u i|) ∈
          proxOp (hpEReal 1) (1 / ρ) x ∩ nonnegOrthant 2 :=
        ⟨absVec_mem_proxOp (isSignedPermInvariant_hpEReal 1 2) (one_div_pos.mpr hρ)
          (monotoneCone_subset_nonnegOrthant 2 hx_mono) hu, fun i ↦ abs_nonneg _⟩
      rw [mem_proxOp_inter_nonneg_iff_wrd (isScaleInvariant_hpEReal 1 2)
        (isSignedPermInvariant_hpEReal 1 2) (isProperLsc_hpEReal 1 2) hρ hx_mono he₀_mem
        hG_min] at hu_abs
      have hu0_nn : 0 ≤ u 0 := nonneg_apply_of_mem_proxOp (isSignedPermInvariant_hpEReal 1 2)
        (isProperLsc_hpEReal 1 2) (one_div_pos.mpr hρ) hu (by simpa [x, e₀] using hα)
      rcases hu_abs with ⟨habs0, hle⟩ | ⟨w', hw', hw'_min, hle, habs_eq⟩
      · left
        refine ⟨?_, ?_⟩
        · ext i
          have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) habs0
          exact abs_eq_zero.mp hi
        · rwa [hxe_smul] at hle
      · right
        have hw'_eq : w' = e₀ :=
          hG_uniq w' hw' (le_antisymm (hw'_min he₀_mem) (hG_min hw'))
        rw [hw'_eq, hxe_smul] at habs_eq hle
        refine ⟨?_, hle⟩
        have h0 : |u 0| = x 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) habs_eq
        have h1 : |u 1| = 0 := by
          have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) habs_eq
          simpa [x, e₀] using this
        rw [abs_of_nonneg hu0_nn] at h0
        ext i; fin_cases i
        · exact h0
        · simpa [x, e₀] using abs_eq_zero.mp h1
    · rintro (⟨rfl, hle⟩ | ⟨rfl, hle⟩)
      · have hle' : wrdF (hpEReal 1) ρ x 0 ≤ wrdF (hpEReal 1) ρ x (⟪x, e₀⟫_ℝ • e₀) := by
          rwa [hxe_smul]
        rcases lt_or_eq_of_le hle' with hlt | heq
        · exact (wrd_mem_proxOp_of_isMinOn (isScaleInvariant_hpEReal 1 2)
            (isSignedPermInvariant_hpEReal 1 2) (isProperLsc_hpEReal 1 2) hρ hx_mono he₀_mem
            hG_min).1 hlt
        · exact ((wrd_mem_proxOp_of_isMinOn (isScaleInvariant_hpEReal 1 2)
            (isSignedPermInvariant_hpEReal 1 2) (isProperLsc_hpEReal 1 2) hρ hx_mono he₀_mem
            hG_min).2.1 heq).1
      · have hle' : wrdF (hpEReal 1) ρ x (⟪x, e₀⟫_ℝ • e₀) ≤ wrdF (hpEReal 1) ρ x 0 := by
          rwa [hxe_smul]
        have hmem : ⟪x, e₀⟫_ℝ • e₀ ∈ proxOp (hpEReal 1) (1 / ρ) x := by
          rcases lt_or_eq_of_le hle' with hlt | heq
          · exact (wrd_mem_proxOp_of_isMinOn (isScaleInvariant_hpEReal 1 2)
              (isSignedPermInvariant_hpEReal 1 2) (isProperLsc_hpEReal 1 2) hρ hx_mono he₀_mem
              hG_min).2.2 hlt
          · exact ((wrd_mem_proxOp_of_isMinOn (isScaleInvariant_hpEReal 1 2)
              (isSignedPermInvariant_hpEReal 1 2) (isProperLsc_hpEReal 1 2) hρ hx_mono he₀_mem
              hG_min).2.1 heq.symm).2
        rwa [hxe_smul] at hmem
  have hF_order :
      (wrdF (hpEReal 1) ρ x 0 < wrdF (hpEReal 1) ρ x x ↔ α < Real.sqrt (2 / ρ)) ∧
      (wrdF (hpEReal 1) ρ x 0 = wrdF (hpEReal 1) ρ x x ↔ α = Real.sqrt (2 / ρ)) ∧
      (wrdF (hpEReal 1) ρ x x < wrdF (hpEReal 1) ρ x 0 ↔ Real.sqrt (2 / ρ) < α) := by
    have hF0_fin : wrdF (hpEReal 1) ρ x 0 ≠ ⊥ ∧ wrdF (hpEReal 1) ρ x 0 ≠ ⊤ := by
      rw [wrdF_def, hpEReal_def, hpFun_zero, zero_sub, norm_neg, EReal.coe_zero, add_zero]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
    have hFx_fin : wrdF (hpEReal 1) ρ x x ≠ ⊥ ∧ wrdF (hpEReal 1) ρ x x ≠ ⊤ := by
      rw [wrdF_def, hpEReal_def, ← EReal.coe_add]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
    have hdiff_real : (wrdF (hpEReal 1) ρ x x).toReal - (wrdF (hpEReal 1) ρ x 0).toReal =
        -(ρ / 2) * α ^ 2 + 1 := by
      have := congrArg EReal.toReal hF_diff
      rw [← EReal.coe_toReal hFx_fin.2 hFx_fin.1, ← EReal.coe_toReal hF0_fin.2 hF0_fin.1,
        ← EReal.coe_sub, EReal.toReal_coe, EReal.toReal_coe] at this
      exact this
    have hcmp1 : wrdF (hpEReal 1) ρ x 0 < wrdF (hpEReal 1) ρ x x ↔
        0 < -(ρ / 2) * α ^ 2 + 1 := by
      rw [← EReal.coe_toReal hF0_fin.2 hF0_fin.1, ← EReal.coe_toReal hFx_fin.2 hFx_fin.1,
        EReal.coe_lt_coe_iff, ← hdiff_real]; exact sub_pos.symm
    have hcmp2 : wrdF (hpEReal 1) ρ x 0 = wrdF (hpEReal 1) ρ x x ↔
        -(ρ / 2) * α ^ 2 + 1 = 0 := by
      rw [← EReal.coe_toReal hF0_fin.2 hF0_fin.1, ← EReal.coe_toReal hFx_fin.2 hFx_fin.1,
        EReal.coe_eq_coe_iff, ← hdiff_real]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hcmp3 : wrdF (hpEReal 1) ρ x x < wrdF (hpEReal 1) ρ x 0 ↔
        -(ρ / 2) * α ^ 2 + 1 < 0 := by
      rw [← EReal.coe_toReal hF0_fin.2 hF0_fin.1, ← EReal.coe_toReal hFx_fin.2 hFx_fin.1,
        EReal.coe_lt_coe_iff, ← hdiff_real]; exact sub_neg.symm
    exact ⟨hcmp1.trans hsign.1, hcmp2.trans hsign.2.1, hcmp3.trans hsign.2.2⟩
  rcases lt_trichotomy α (Real.sqrt (2 / ρ)) with hlt | heq | hgt
  · rw [ite_eq_left hlt]
    have hFl := hF_order.1.mpr hlt
    ext u; rw [hchar u, Set.mem_singleton_iff]
    refine ⟨?_, fun hu ↦ Or.inl ⟨hu, hFl.le⟩⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, hle⟩)
    · rfl
    · exact absurd hFl (not_lt_of_ge hle)
  · rw [ite_eq_right heq.not_lt, ite_eq_left heq]
    have hFe := hF_order.2.1.mpr heq
    ext u; rw [hchar u, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hFe.le⟩
      · exact Or.inr ⟨rfl, hFe.symm.le⟩
  · rw [ite_eq_right hgt.not_gt, ite_eq_right hgt.ne']
    have hFg := hF_order.2.2.mpr hgt
    ext u; rw [hchar u, Set.mem_singleton_iff]
    refine ⟨?_, fun hu ↦ Or.inr ⟨hu, hFg.le⟩⟩
    rintro (⟨rfl, hle⟩ | ⟨rfl, _⟩)
    · exact absurd hFg (not_lt_of_ge hle)
    · rfl

end ProxH1Axis

end Papers.arxiv_2404_00713
