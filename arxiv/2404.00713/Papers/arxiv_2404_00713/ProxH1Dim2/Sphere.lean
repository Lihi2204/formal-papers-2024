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

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2404_00713.Basic
public import Papers.arxiv_2404_00713.SphereQuadratic

import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
# Proximity Operator of $h_1$: General Sphere Reduction, Constant Vectors, and $S_1 \cup S_2$

This module formalizes Section 4.1 and `\label{prop:region-crude-h1}` of Section 4.2 of *Computing
Proximity Operators of Scale and Signed Permutation Invariant Functions* (`arXiv:2404.00713v1`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00713.onesVec`, `Papers.arxiv_2404_00713.A1`,
  `Papers.arxiv_2404_00713.wrdG_hpEReal_one_eq_sphereQuadObj`:
  the all-ones vector $\mathbf{e}$, rank-one matrix $\mathbf{A}_{\rho, \mathbf{x}}$, and the
  identification of $G$ on $\mathbb{S}^{n-1}_+$ with `sphereQuadObj`.
- `Papers.arxiv_2404_00713.isMinOn_sphereQuadObj_A1_iff`,
  `Papers.arxiv_2404_00713.optQuarticPoly`,
  `Papers.arxiv_2404_00713.existsUnique_isMinOn_sphereQuadObj_A1`,
  `Papers.arxiv_2404_00713.forall_lt_zero_of_isMinOn_sphereQuadObj_A1`:
  full KKT characterization, quartic root uniqueness via Descartes' rule of signs, explicit
  solution, and strict coordinate negativity for the unconstrained sphere subproblem.
- `Papers.arxiv_2404_00713.proxOp_h1_smul_onesVec`,
  `Papers.arxiv_2404_00713.zero_mem_proxOp_h1_of_norm_le`,
  `Papers.arxiv_2404_00713.S1H1`, `Papers.arxiv_2404_00713.S2H1`,
  `Papers.arxiv_2404_00713.zero_notMem_proxOp_h1_of_mem_S1_union_S2`:
  proximity operator at $\alpha \mathbf{e}$, norm-ball zero inclusion, and the crude nonzero-origin
  regions $S_1 \cup S_2$ in $\mathbb{R}^2_\downarrow$.

## Source correspondence

Corresponds to Section 4.1 and `\label{prop:region-crude-h1}` in Section 4.2 of
`MP_Main.tex`.

## Formalization Notes

None in the definitions and results of this file.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00713

/-! ### 1. All-ones vector, rank-one matrix $A_{\rho, x}$, and $G$ reduction -/

section MatrixAndReduction

variable {n : ℕ}

/-- The all-ones vector $\mathbf{e} \in \mathbb{R}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)

lemma onesVec_def (n : ℕ) :
    onesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := rfl

@[simp, grind =] lemma onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl

lemma norm_sq_onesVec (n : ℕ) : ‖onesVec n‖ ^ 2 = n := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [onesVec_apply]

@[simp] lemma norm_onesVec (n : ℕ) : ‖onesVec n‖ = Real.sqrt n := by
  rw [← Real.sqrt_sq (norm_nonneg (onesVec n)), norm_sq_onesVec]

lemma onesVec_ne_zero [NeZero n] : onesVec n ≠ 0 := by
  intro h
  have h0 : onesVec n 0 = 0 := by rw [h]; rfl
  simp at h0

@[simp] lemma inner_onesVec_left (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪onesVec n, w⟫_ℝ = ∑ i : Fin n, w i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change w i * onesVec n i = w i
  simp [onesVec_apply]

@[simp] lemma inner_onesVec_right (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪w, onesVec n⟫_ℝ = ∑ i : Fin n, w i := by
  rw [real_inner_comm, inner_onesVec_left]

lemma inner_onesVec_eq_l1Norm {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ nonnegOrthant n) :
    ⟪onesVec n, w⟫_ℝ = EuclideanSpace.l1Norm w := by
  rw [inner_onesVec_left, EuclideanSpace.l1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (hw i)).symm

/-- The rank-one symmetric matrix $\mathbf{A}_{\rho, \mathbf{x}} = -\rho \mathbf{x}\mathbf{x}^\top$
for the $h_1$ $\mathbf{w}$-step. -/
noncomputable def A1 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  -(ρ • Matrix.of fun i j : Fin n ↦ x i * x j)

lemma A1_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    A1 ρ x i j = -(ρ * (x i * x j)) := rfl

lemma isHermitian_A1 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : (A1 ρ x).IsHermitian := by
  ext i j
  simp [A1_def, mul_comm]

lemma A1_mulVec (ρ : ℝ) (x u : EuclideanSpace ℝ (Fin n)) :
    (A1 ρ x).mulVec (WithLp.ofLp u) = -(ρ * ⟪x, u⟫_ℝ) • WithLp.ofLp x := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply]
  simp only [A1_def, neg_mul, Finset.sum_neg_distrib, neg_inj]
  change ∑ j : Fin n, ρ * (x i * x j) * u j = ρ * (∑ j : Fin n, u j * x j) * x i
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma dotProduct_A1_mulVec (ρ : ℝ) (x u : EuclideanSpace ℝ (Fin n)) :
    dotProduct (WithLp.ofLp u) ((A1 ρ x).mulVec (WithLp.ofLp u)) = -(ρ * ⟪x, u⟫_ℝ ^ 2) := by
  rw [A1_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : dotProduct (WithLp.ofLp u) (WithLp.ofLp x) = ⟪x, u⟫_ℝ := by
    rw [dotProduct, PiLp.inner_apply]
    rfl
  rw [hdot]; ring

/-- Identification of `wrdG (hpEReal 1) ρ x` on `unitSpherePlus n` with `sphereQuadObj`. -/
theorem wrdG_hpEReal_one_eq_sphereQuadObj (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ unitSpherePlus n) :
    wrdG (hpEReal 1) ρ x w = ((sphereQuadObj (A1 ρ x) (onesVec n) w : ℝ) : EReal) := by
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 := hw.1
    rw [mem_unitSphere_iff, h0, norm_zero] at h1
    norm_num at h1
  rw [wrdG_def, hpEReal_def, hpFun_ne_zero 1 hw_ne, pow_one, mem_unitSphere_iff.mp hw.1,
    div_one, ← EReal.coe_add, sphereQuadObj_def, dotProduct_A1_mulVec, inner_onesVec_left,
    ← inner_onesVec_eq_l1Norm hw.2, inner_onesVec_left]
  congr 1; ring

lemma wrdG_hpEReal_one_eq_real (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ unitSpherePlus n) :
    wrdG (hpEReal 1) ρ x w =
      ((-(ρ / 2) * ⟪x, w⟫_ℝ ^ 2 + ∑ i : Fin n, w i : ℝ) : EReal) := by
  rw [wrdG_hpEReal_one_eq_sphereQuadObj ρ x hw, sphereQuadObj_def, dotProduct_A1_mulVec,
    inner_onesVec_left]
  congr 1; ring

lemma sphereQuadObj_A1_eq (ρ : ℝ) (x w : EuclideanSpace ℝ (Fin n)) :
    sphereQuadObj (A1 ρ x) (onesVec n) w = -(ρ / 2) * ⟪x, w⟫_ℝ ^ 2 + ∑ i : Fin n, w i := by
  rw [sphereQuadObj_def, dotProduct_A1_mulVec, inner_onesVec_left]
  ring

end MatrixAndReduction

/-! ### 2. Unconstrained sphere subproblem and quartic root characterization -/

section UnconstrainedSphere

variable {n : ℕ}

private lemma posSemidef_A1_add_iff [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    (A1 ρ x + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ↔ ρ * ‖x‖ ^ 2 ≤ lam := by
  have hH : (A1 ρ x + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    (isHermitian_A1 ρ x).add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hquad⟩
    by_cases hx : x = 0
    · subst hx
      simp only [norm_zero, zero_pow two_ne_zero, mul_zero]
      have h0 := hquad (WithLp.ofLp (onesVec n))
      rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_A1_mulVec, dotProduct_smul, smul_eq_mul, inner_zero_left,
        zero_pow two_ne_zero, mul_zero, neg_zero, zero_add] at h0
      have hdot : dotProduct (WithLp.ofLp (onesVec n)) (WithLp.ofLp (onesVec n)) = (n : ℝ) := by
        rw [← norm_sq_onesVec n, EuclideanSpace.real_norm_sq_eq]
        simp only [dotProduct, sq]
      rw [hdot] at h0
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      exact nonneg_of_mul_nonneg_left h0 hn
    · have h0 := hquad (WithLp.ofLp x)
      rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_A1_mulVec, dotProduct_smul, smul_eq_mul] at h0
      have hdot : dotProduct (WithLp.ofLp x) (WithLp.ofLp x) = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]
      have hxx : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
      rw [hdot, hxx] at h0
      have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      nlinarith
  · intro hlam
    refine ⟨hH, fun v ↦ ?_⟩
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hv : v = WithLp.ofLp u := rfl
    rw [hv, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_A1_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct (WithLp.ofLp u) (WithLp.ofLp u) = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]
    have hcs : ⟪x, u⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
      have h1 : |⟪x, u⟫_ℝ| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
      have h2 := mul_self_le_mul_self (abs_nonneg ⟪x, u⟫_ℝ) h1
      rw [abs_mul_abs_self] at h2
      nlinarith [h2]
    have h1 : ρ * ⟪x, u⟫_ℝ ^ 2 ≤ (ρ * ‖x‖ ^ 2) * ‖u‖ ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs hρ.le
    have h2 : (ρ * ‖x‖ ^ 2) * ‖u‖ ^ 2 ≤ lam * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hlam (sq_nonneg _)
    rw [hdot]
    linarith

private lemma kkt_dot_x_eq {ρ lam : ℝ} {x wStar : EuclideanSpace ℝ (Fin n)}
    (hkkt : (A1 ρ x + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (WithLp.ofLp wStar) =
      -WithLp.ofLp (onesVec n)) :
    ⟪x, wStar⟫_ℝ * (lam - ρ * ‖x‖ ^ 2) = -(∑ j : Fin n, x j) := by
  have hdot := congrArg (dotProduct (WithLp.ofLp x)) hkkt
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, A1_mulVec, dotProduct_smul, smul_eq_mul] at hdot
  have hxx : dotProduct (WithLp.ofLp x) (WithLp.ofLp x) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]
  have hxw : dotProduct (WithLp.ofLp x) (WithLp.ofLp wStar) = ⟪x, wStar⟫_ℝ := by
    rw [dotProduct, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hxe : dotProduct (WithLp.ofLp x) (-WithLp.ofLp (onesVec n)) = -(∑ j : Fin n, x j) := by
    rw [dotProduct_neg, dotProduct]; simp [onesVec_apply]
  rw [hxx, hxw, hxe] at hdot
  linarith

private lemma sum_pos_of_nonneg_ne_zero {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) : 0 < ∑ i : Fin n, x i := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
    by_contra hno; push Not at hno; exact hx0 (by ext i; exact hno i)
  exact Finset.sum_pos' (fun i _ ↦ hx i)
    ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hx i₀) (Ne.symm hi₀)⟩

private lemma ne_rho_norm_sq_of_kkt [NeZero n] {ρ : ℝ} {x wStar : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) {lam : ℝ}
    (hkkt : (A1 ρ x + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (WithLp.ofLp wStar) =
      -WithLp.ofLp (onesVec n)) :
    lam ≠ ρ * ‖x‖ ^ 2 := by
  intro heq
  subst heq
  by_cases hx0 : x = 0
  · subst hx0
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, A1_mulVec, inner_zero_left,
      mul_zero, neg_zero, zero_smul, norm_zero, zero_pow two_ne_zero, mul_zero, zero_smul,
      zero_add] at hkkt
    have h0 := congrArg (fun f : Fin n → ℝ ↦ f 0) hkkt
    simp [onesVec_apply] at h0
  · have hdot := kkt_dot_x_eq hkkt
    rw [sub_self, mul_zero] at hdot
    have hsum_pos : 0 < ∑ i : Fin n, x i := sum_pos_of_nonneg_ne_zero hx hx0
    linarith

/-- Necessary and sufficient optimality condition for the unconstrained sphere subproblem
associated with the $h_1$ $\mathbf{w}$-step. -/
theorem isMinOn_sphereQuadObj_A1_iff [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n)
    (wStar : EuclideanSpace ℝ (Fin n)) :
    (wStar ∈ unitSphere n ∧ IsMinOn (sphereQuadObj (A1 ρ x) (onesVec n)) (unitSphere n) wStar) ↔
      ∃! lam : ℝ, ρ * ‖x‖ ^ 2 < lam ∧
        (A1 ρ x + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (WithLp.ofLp wStar) =
          -WithLp.ofLp (onesVec n) ∧
        ‖wStar‖ = 1 := by
  have hH := isHermitian_A1 ρ x
  have hsphere : unitSphere n = {w : EuclideanSpace ℝ (Fin n) | ‖w‖ = 1} := rfl
  constructor
  · rintro ⟨hw, hmin⟩
    have hw1 : ‖wStar‖ = 1 := mem_unitSphere_iff.mp hw
    obtain ⟨lam, hlam_psd, hlam_eq, _⟩ :=
      (isMinOn_sphereQuadObj_iff hH (onesVec n) one_pos hw1).mp (hsphere ▸ hmin)
    have hle : ρ * ‖x‖ ^ 2 ≤ lam := (posSemidef_A1_add_iff hρ x lam).mp hlam_psd
    have hne : lam ≠ ρ * ‖x‖ ^ 2 := ne_rho_norm_sq_of_kkt hx hlam_eq
    refine ⟨lam, ⟨lt_of_le_of_ne hle (Ne.symm hne), hlam_eq, hw1⟩, ?_⟩
    intro lam' ⟨_, hlam'_eq, _⟩
    exact taoAn_multiplier_unique one_pos hw1 hlam'_eq hlam_eq
  · rintro ⟨lam, ⟨hgt, heq, hw1⟩, _⟩
    refine ⟨mem_unitSphere_iff.mpr hw1, ?_⟩
    rw [hsphere]
    exact (isMinOn_sphereQuadObj_iff hH (onesVec n) one_pos hw1).mpr
      ⟨lam, (posSemidef_A1_add_iff hρ x lam).mpr hgt.le, heq, hw1⟩

/-- Every solution to the unconstrained sphere subproblem has strictly negative coordinates,
hence lies outside `unitSpherePlus n`. -/
theorem forall_lt_zero_of_isMinOn_sphereQuadObj_A1 [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n)
    (hw : wStar ∈ unitSphere n)
    (hmin : IsMinOn (sphereQuadObj (A1 ρ x) (onesVec n)) (unitSphere n) wStar) :
    ∀ i : Fin n, wStar i < 0 := by
  obtain ⟨lam, ⟨hgt, hkkt, _⟩, _⟩ :=
    (isMinOn_sphereQuadObj_A1_iff hρ hx wStar).mp ⟨hw, hmin⟩
  have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg hρ.le (sq_nonneg _)) hgt
  let q : ℝ := lam - ρ * ‖x‖ ^ 2
  have hq_pos : 0 < q := sub_pos.mpr hgt
  have hinner_eq : ⟪x, wStar⟫_ℝ = -(∑ j : Fin n, x j) / q :=
    (eq_div_iff hq_pos.ne').mpr (kkt_dot_x_eq hkkt)
  intro i
  have hi := congrArg (fun f : Fin n → ℝ ↦ f i) hkkt
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, A1_mulVec, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, onesVec_apply] at hi
  change -(ρ * ⟪x, wStar⟫_ℝ) * x i + lam * wStar i = -1 at hi
  rw [hinner_eq] at hi
  have hcoord : lam * wStar i = -(1 + ρ * (∑ j : Fin n, x j) / q * x i) := by
    calc lam * wStar i = -1 + ρ * (-(∑ j : Fin n, x j) / q) * x i := by linarith [hi]
      _ = -(1 + ρ * (∑ j : Fin n, x j) / q * x i) := by ring
  have hsum_nn : 0 ≤ ∑ j : Fin n, x j := Finset.sum_nonneg fun j _ ↦ hx j
  have hterm_nn : 0 ≤ ρ * (∑ j : Fin n, x j) / q * x i :=
    mul_nonneg (div_nonneg (mul_nonneg hρ.le hsum_nn) hq_pos.le) (hx i)
  have hmul_neg : lam * wStar i < 0 := by linarith
  nlinarith

/-- Quartic polynomial $Q(q)$ whose unique positive root determines the Lagrange multiplier
$\lambda^\star = q^\star + \rho \|\mathbf{x}\|_2^2$ for the unconstrained sphere subproblem. -/
noncomputable def optQuarticPoly {n : ℕ} (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Polynomial ℝ :=
  Polynomial.X ^ 4 +
    Polynomial.C (2 * ρ * ‖x‖ ^ 2) * Polynomial.X ^ 3 +
    Polynomial.C (ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)) * Polynomial.X ^ 2 -
    Polynomial.C (2 * ρ * (∑ i : Fin n, x i) ^ 2) * Polynomial.X -
    Polynomial.C (ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2)

lemma eval_optQuarticPoly (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (q : ℝ) :
    (optQuarticPoly ρ x).eval q =
      q ^ 4 + (2 * ρ * ‖x‖ ^ 2) * q ^ 3 + (ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)) * q ^ 2 -
        (2 * ρ * (∑ i : Fin n, x i) ^ 2) * q -
        ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2 := by
  simp only [optQuarticPoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]

private lemma coeff_optQuarticPoly (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (optQuarticPoly ρ x).coeff 4 = 1 ∧
    (optQuarticPoly ρ x).coeff 3 = 2 * ρ * ‖x‖ ^ 2 ∧
    (optQuarticPoly ρ x).coeff 2 = ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ) ∧
    (optQuarticPoly ρ x).coeff 1 = -(2 * ρ * (∑ i : Fin n, x i) ^ 2) ∧
    (optQuarticPoly ρ x).coeff 0 = -(ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2) ∧
    (optQuarticPoly ρ x).natDegree = 4 := by
  let a3 : ℝ := 2 * ρ * ‖x‖ ^ 2
  let a2 : ℝ := ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)
  let a1 : ℝ := -(2 * ρ * (∑ i : Fin n, x i) ^ 2)
  let a0 : ℝ := -(ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2)
  have hpoly : optQuarticPoly ρ x =
      Polynomial.X ^ 4 + (Polynomial.C a3 * Polynomial.X ^ 3 +
        (Polynomial.C a2 * Polynomial.X ^ 2 +
          (Polynomial.C a1 * Polynomial.X + Polynomial.C a0))) := by
    simp only [optQuarticPoly, a3, a2, a1, a0, Polynomial.C_neg, neg_mul]
    ring
  have hlt4 : (Polynomial.C a3 * Polynomial.X ^ 3 +
      (Polynomial.C a2 * Polynomial.X ^ 2 +
        (Polynomial.C a1 * Polynomial.X + Polynomial.C a0))).natDegree ≤ 3 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le
      ((Polynomial.natDegree_C_mul_le a3 (Polynomial.X ^ 3)).trans (by simp)) ?_)
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le
      ((Polynomial.natDegree_C_mul_le a2 (Polynomial.X ^ 2)).trans (by simp)) ?_)
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le
      ((Polynomial.natDegree_C_mul_le a1 Polynomial.X).trans (by simp)) (by simp))
  have hdeg : (optQuarticPoly ρ x).natDegree = 4 := by
    rw [hpoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp only [Polynomial.natDegree_X_pow]
      exact lt_of_le_of_lt hlt4 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, hdeg⟩ <;>
  · rw [hpoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, a3, a2, a1, a0]
    norm_num

private lemma signVariations_optQuarticPoly {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) :
    (optQuarticPoly ρ x).signVariations = 1 := by
  obtain ⟨hc4, hc3, hc2, hc1, hc0, hdeg⟩ := coeff_optQuarticPoly ρ x
  have hne : optQuarticPoly ρ x ≠ 0 := by
    intro h0; have := hc4; rw [h0, Polynomial.coeff_zero] at this; norm_num at this
  have hlist : (optQuarticPoly ρ x).coeffList =
      [1, 2 * ρ * ‖x‖ ^ 2, ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ),
        -(2 * ρ * (∑ i : Fin n, x i) ^ 2),
        -(ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2)] := by
    have hrev : (List.range (4 + 1)).reverse = [4, 3, 2, 1, 0] := by decide
    rw [Polynomial.coeffList_of_ne_zero hne, hdeg, hrev]
    simp only [List.map_cons, List.map_nil, hc4, hc3, hc2, hc1, hc0]
  have hsum_pos : 0 < ∑ i : Fin n, x i := sum_pos_of_nonneg_ne_zero hx hx0
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hc3_pos : 0 < 2 * ρ * ‖x‖ ^ 2 := by positivity
  have hc1_neg : -(2 * ρ * (∑ i : Fin n, x i) ^ 2) < 0 := by
    have : 0 < 2 * ρ * (∑ i : Fin n, x i) ^ 2 := by positivity
    linarith
  have hc0_neg : -(ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2) < 0 := by
    have : 0 < ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2 := by positivity
    linarith
  rw [Polynomial.signVariations, hlist]
  rcases lt_trichotomy (ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)) 0 with hc2_neg | hc2_zero | hc2_pos
  · rw [List.signVariations_cons_cons_of_ne_zero _ one_ne_zero hc3_pos.ne']
    rw [List.signVariations_cons_cons_of_ne_zero _ hc3_pos.ne' hc2_neg.ne]
    rw [List.signVariations_cons_cons_of_ne_zero _ hc2_neg.ne hc1_neg.ne]
    rw [List.signVariations_cons_cons_of_ne_zero _ hc1_neg.ne hc0_neg.ne]
    rw [List.signVariations_singleton]
    simp [hc3_pos, hc2_neg, hc1_neg, hc0_neg]
  · rw [hc2_zero]
    rw [List.signVariations_cons_cons_of_ne_zero _ one_ne_zero hc3_pos.ne']
    rw [List.signVariations_cons_zero_cons]
    rw [List.signVariations_cons_cons_of_ne_zero _ hc3_pos.ne' hc1_neg.ne]
    rw [List.signVariations_cons_cons_of_ne_zero _ hc1_neg.ne hc0_neg.ne]
    rw [List.signVariations_singleton]
    simp [hc3_pos, hc1_neg, hc0_neg]
  · rw [List.signVariations_cons_cons_of_ne_zero _ one_ne_zero hc3_pos.ne']
    rw [List.signVariations_cons_cons_of_ne_zero _ hc3_pos.ne' hc2_pos.ne']
    rw [List.signVariations_cons_cons_of_ne_zero _ hc2_pos.ne' hc1_neg.ne]
    rw [List.signVariations_cons_cons_of_ne_zero _ hc1_neg.ne hc0_neg.ne]
    rw [List.signVariations_singleton]
    simp [hc3_pos, hc2_pos, hc1_neg, hc0_neg]

private lemma existsUnique_pos_root_optQuarticPoly {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) :
    ∃! q : ℝ, 0 < q ∧ (optQuarticPoly ρ x).eval q = 0 := by
  have hsum_pos : 0 < ∑ i : Fin n, x i := sum_pos_of_nonneg_ne_zero hx hx0
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hev0 : (optQuarticPoly ρ x).eval 0 < 0 := by
    rw [eval_optQuarticPoly]
    have : 0 < ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2 := by positivity
    linarith
  have hM : ∃ M > (0 : ℝ), 0 < (optQuarticPoly ρ x).eval M := by
    let B : ℝ := |ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)| + 2 * ρ * (∑ i : Fin n, x i) ^ 2 +
      ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2 + 1
    let M : ℝ := max 1 B
    have hM1 : 1 ≤ M := le_max_left 1 B
    have hMB : B ≤ M := le_max_right 1 B
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    refine ⟨M, hM_pos, ?_⟩
    rw [eval_optQuarticPoly]
    have hM2 : M ^ 2 ≤ M ^ 3 := by nlinarith
    have hM3 : M ^ 3 ≤ M ^ 4 := by nlinarith
    have h1 : |ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)| * M ^ 2 ≤
        |ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)| * M ^ 3 :=
      mul_le_mul_of_nonneg_left hM2 (abs_nonneg _)
    have h2 : (2 * ρ * (∑ i : Fin n, x i) ^ 2) * M ≤
        (2 * ρ * (∑ i : Fin n, x i) ^ 2) * M ^ 3 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2 ≤
        (ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2) * M ^ 3 :=
      le_mul_of_one_le_right (by positivity) (by nlinarith)
    have hneg : -(ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)) * M ^ 2 +
        (2 * ρ * (∑ i : Fin n, x i) ^ 2) * M +
        ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2 < M ^ 4 := by
      have habs : -(ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)) ≤ |ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)| := neg_le_abs _
      have hsub : -(ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)) * M ^ 2 ≤
          |ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)| * M ^ 2 :=
        mul_le_mul_of_nonneg_right habs (sq_nonneg _)
      have hsum : (|ρ ^ 2 * ‖x‖ ^ 4 - (n : ℝ)| + 2 * ρ * (∑ i : Fin n, x i) ^ 2 +
          ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2) * M ^ 3 < M * M ^ 3 := by
        refine mul_lt_mul_of_pos_right ?_ (pow_pos hM_pos 3)
        linarith
      nlinarith
    have hcub : 0 ≤ (2 * ρ * ‖x‖ ^ 2) * M ^ 3 := by positivity
    linarith
  obtain ⟨M, hM_pos, hevM⟩ := hM
  have hzero_mem : (0 : ℝ) ∈ Set.Icc ((optQuarticPoly ρ x).eval 0) ((optQuarticPoly ρ x).eval M) :=
    ⟨hev0.le, hevM.le⟩
  have hcont : ContinuousOn (fun q ↦ (optQuarticPoly ρ x).eval q) (Set.Icc 0 M) :=
    (optQuarticPoly ρ x).continuous.continuousOn
  obtain ⟨qStar, hq_mem, hq_eval⟩ := intermediate_value_Icc hM_pos.le hcont hzero_mem
  have hq_pos : 0 < qStar := lt_of_le_of_ne hq_mem.1 fun h0 ↦ by
    rw [← h0] at hq_eval; linarith
  refine ⟨qStar, ⟨hq_pos, hq_eval⟩, fun q ⟨hq_p, hq_e⟩ ↦ ?_⟩
  by_contra hne
  have hP_ne : optQuarticPoly ρ x ≠ 0 := by
    intro h0; have := (coeff_optQuarticPoly ρ x).1; rw [h0, Polynomial.coeff_zero] at this
    norm_num at this
  have hdv1 : Polynomial.X - Polynomial.C qStar ∣ optQuarticPoly ρ x :=
    Polynomial.dvd_iff_isRoot.mpr hq_eval
  obtain ⟨R, hR⟩ := hdv1
  have hmul_ne : (Polynomial.X - Polynomial.C qStar) * R ≠ 0 := hR ▸ hP_ne
  have hR_ne : R ≠ 0 := fun h0 ↦ hP_ne (by rw [hR, h0, mul_zero])
  have hq_root_R : R.IsRoot q := by
    have h0 : (Polynomial.X - Polynomial.C qStar).eval q * R.eval q = 0 := by
      simpa [hR] using hq_e
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
  have hcount : 2 ≤ (optQuarticPoly ρ x).roots.countP (0 < ·) := by
    have h1 : (optQuarticPoly ρ x).roots =
        (Polynomial.X - Polynomial.C qStar).roots + R.roots := by
      rw [hR, Polynomial.roots_mul hmul_ne]
    have hq_cnt : Multiset.countP (fun x : ℝ ↦ 0 < x) {qStar} = 1 := by
      rw [← Multiset.cons_zero qStar, Multiset.countP_cons_of_pos (a := qStar) 0 hq_pos,
        Multiset.countP_zero]
    rw [h1, Polynomial.roots_X_sub_C, Multiset.countP_add, hq_cnt]
    have hmem : q ∈ R.roots := (Polynomial.mem_roots hR_ne).mpr hq_root_R
    have hpos_R : 0 < R.roots.countP (0 < ·) := Multiset.countP_pos.mpr ⟨q, hmem, hq_p⟩
    omega
  have hdescartes := (optQuarticPoly ρ x).roots_countP_pos_le_signVariations
  rw [signVariations_optQuarticPoly hρ hx hx0] at hdescartes
  omega

/-- Existence, uniqueness, and explicit closed-form formula for the unique minimizer of
`sphereQuadObj (A1 ρ x) (onesVec n)` on `unitSphere n` (covering `x = α • onesVec n` including
`x = 0`, as well as general nonzero `x ∈ nonnegOrthant n`). -/
theorem existsUnique_isMinOn_sphereQuadObj_A1 [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) :
    ∃! wStar : EuclideanSpace ℝ (Fin n),
      wStar ∈ unitSphere n ∧ IsMinOn (sphereQuadObj (A1 ρ x) (onesVec n)) (unitSphere n) wStar := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hkkt_char : ∀ {lam : ℝ} {wStar : EuclideanSpace ℝ (Fin n)},
      ρ * ‖x‖ ^ 2 < lam →
      (A1 ρ x + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (WithLp.ofLp wStar) =
        -WithLp.ofLp (onesVec n) →
      wStar = -(1 / lam) • (onesVec n + (ρ * (∑ i : Fin n, x i) / (lam - ρ * ‖x‖ ^ 2)) • x) := by
    intro lam wStar hgt hkkt
    have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg hρ.le (sq_nonneg _)) hgt
    have hq_pos : 0 < lam - ρ * ‖x‖ ^ 2 := sub_pos.mpr hgt
    have hinner_eq : ⟪x, wStar⟫_ℝ = -(∑ j : Fin n, x j) / (lam - ρ * ‖x‖ ^ 2) :=
      (eq_div_iff hq_pos.ne').mpr (kkt_dot_x_eq hkkt)
    ext i
    have hi := congrArg (fun f : Fin n → ℝ ↦ f i) hkkt
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, A1_mulVec, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, onesVec_apply] at hi
    change -(ρ * ⟪x, wStar⟫_ℝ) * x i + lam * wStar i = -1 at hi
    rw [hinner_eq] at hi
    simp only [PiLp.smul_apply, PiLp.add_apply, onesVec_apply, smul_eq_mul]
    field_simp [hlam_pos.ne', hq_pos.ne'] at hi ⊢
    linarith
  by_cases hx0 : x = 0
  · subst hx0
    let w₀ : EuclideanSpace ℝ (Fin n) := -(1 / Real.sqrt n) • onesVec n
    let lam₀ : ℝ := Real.sqrt n
    have hw₀_unit : ‖w₀‖ = 1 := by
      dsimp [w₀]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), norm_onesVec,
        one_div_mul_cancel hsqrt_pos.ne']
    have hkkt₀ : (A1 ρ 0 + lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (WithLp.ofLp w₀) =
        -WithLp.ofLp (onesVec n) := by
      ext i
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, A1_mulVec, inner_zero_left, mul_zero, neg_zero, zero_smul]
      change 0 + lam₀ * (-(1 / Real.sqrt n) * 1) = -1
      dsimp [lam₀]; field_simp [hsqrt_pos.ne']; ring
    have hgt₀ : ρ * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 < lam₀ := by
      simpa [lam₀] using hsqrt_pos
    have hw₀_min : w₀ ∈ unitSphere n ∧
        IsMinOn (sphereQuadObj (A1 ρ 0) (onesVec n)) (unitSphere n) w₀ :=
      (isMinOn_sphereQuadObj_A1_iff hρ hx w₀).mpr
        ⟨lam₀, ⟨hgt₀, hkkt₀, hw₀_unit⟩, fun l ⟨_, hl, _⟩ ↦
          taoAn_multiplier_unique one_pos hw₀_unit hl hkkt₀⟩
    refine ⟨w₀, hw₀_min, fun w hw ↦ ?_⟩
    obtain ⟨lam, ⟨hgt, hkkt, hw1⟩, _⟩ := (isMinOn_sphereQuadObj_A1_iff hρ hx w).mp hw
    have hw_eq := hkkt_char hgt hkkt
    simp only [norm_zero, zero_pow two_ne_zero, smul_zero, add_zero] at hw_eq
    have hgt' : 0 < lam := by simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using hgt
    have hnorm : ‖w‖ = 1 := hw1
    rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (one_div_nonneg.mpr hgt'.le), norm_onesVec] at hnorm
    have hlam_eq : lam = Real.sqrt n := by
      rw [one_div_mul_eq_div, div_eq_one_iff_eq hgt'.ne'] at hnorm
      exact hnorm.symm
    rw [hw_eq, hlam_eq]
  · obtain ⟨qStar, ⟨hq_pos, hq_eval⟩, hq_uniq⟩ := existsUnique_pos_root_optQuarticPoly hρ hx hx0
    let lamStar : ℝ := qStar + ρ * ‖x‖ ^ 2
    have hgt : ρ * ‖x‖ ^ 2 < lamStar := lt_add_of_pos_left _ hq_pos
    have hlam_pos : 0 < lamStar := lt_of_le_of_lt (mul_nonneg hρ.le (sq_nonneg _)) hgt
    let wStar : EuclideanSpace ℝ (Fin n) :=
      -(1 / lamStar) • (onesVec n + (ρ * (∑ i : Fin n, x i) / qStar) • x)
    have hw_norm_sq : ‖wStar‖ ^ 2 = 1 := by
      dsimp [wStar]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hlam_pos.le),
        mul_pow]
      have hsub : ‖onesVec n + (ρ * (∑ i : Fin n, x i) / qStar) • x‖ ^ 2 =
          (n : ℝ) + 2 * ρ * (∑ i : Fin n, x i) ^ 2 / qStar +
            ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2 / qStar ^ 2 := by
        rw [norm_add_sq_real, norm_sq_onesVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, inner_onesVec_left]
        ring
      rw [hsub]
      rw [eval_optQuarticPoly] at hq_eval
      have hlam_sq : lamStar ^ 2 * qStar ^ 2 =
          qStar ^ 4 + (2 * ρ * ‖x‖ ^ 2) * qStar ^ 3 + ρ ^ 2 * ‖x‖ ^ 4 * qStar ^ 2 := by
        dsimp [lamStar]; ring
      have hrhs : (n : ℝ) * qStar ^ 2 + 2 * ρ * (∑ i : Fin n, x i) ^ 2 * qStar +
          ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2 = lamStar ^ 2 * qStar ^ 2 := by
        linarith
      field_simp [hlam_pos.ne', hq_pos.ne']
      linarith
    have hw_unit : ‖wStar‖ = 1 := by nlinarith [norm_nonneg wStar]
    have hinner_w : ⟪x, wStar⟫_ℝ = -(∑ i : Fin n, x i) / qStar := by
      dsimp [wStar]
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right,
        inner_onesVec_right, real_inner_self_eq_norm_sq]
      field_simp [hlam_pos.ne', hq_pos.ne']
      dsimp [lamStar]; ring
    have hkkt : (A1 ρ x + lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (WithLp.ofLp wStar) =
        -WithLp.ofLp (onesVec n) := by
      ext i
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, A1_mulVec, Pi.smul_apply, smul_eq_mul, hinner_w,
        Pi.neg_apply, onesVec_apply]
      change -(ρ * (-(∑ j : Fin n, x j) / qStar)) * x i +
        lamStar * (-(1 / lamStar) * (1 + ρ * (∑ j : Fin n, x j) / qStar * x i)) = -1
      field_simp [hlam_pos.ne', hq_pos.ne']
      ring
    have hw_min : wStar ∈ unitSphere n ∧
        IsMinOn (sphereQuadObj (A1 ρ x) (onesVec n)) (unitSphere n) wStar :=
      (isMinOn_sphereQuadObj_A1_iff hρ hx wStar).mpr
        ⟨lamStar, ⟨hgt, hkkt, hw_unit⟩, fun l ⟨_, hl, _⟩ ↦
          taoAn_multiplier_unique one_pos hw_unit hl hkkt⟩
    refine ⟨wStar, hw_min, fun w hw ↦ ?_⟩
    obtain ⟨lam, ⟨hgt_w, hkkt_w, hw1⟩, _⟩ := (isMinOn_sphereQuadObj_A1_iff hρ hx w).mp hw
    have hw_eq := hkkt_char hgt_w hkkt_w
    let q : ℝ := lam - ρ * ‖x‖ ^ 2
    have hq_p : 0 < q := sub_pos.mpr hgt_w
    have hlam_p : 0 < lam := lt_of_le_of_lt (mul_nonneg hρ.le (sq_nonneg _)) hgt_w
    have hnorm1 : ‖w‖ ^ 2 = 1 := by rw [hw1, one_pow]
    rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hlam_p.le),
      mul_pow, norm_add_sq_real, norm_sq_onesVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, inner_onesVec_left] at hnorm1
    have hq_e : (optQuarticPoly ρ x).eval q = 0 := by
      rw [eval_optQuarticPoly]
      have hfield : (1 / lam) ^ 2 * ((n : ℝ) +
          2 * (ρ * (∑ i : Fin n, x i) / q * (∑ i : Fin n, x i)) +
          (ρ * (∑ i : Fin n, x i) / q) ^ 2 * ‖x‖ ^ 2) = 1 := hnorm1
      have hmul : ((n : ℝ) * q ^ 2 + 2 * ρ * (∑ i : Fin n, x i) ^ 2 * q +
          ρ ^ 2 * (∑ i : Fin n, x i) ^ 2 * ‖x‖ ^ 2) = lam ^ 2 * q ^ 2 := by
        have h1 : lam ^ 2 * q ^ 2 ≠ 0 := by positivity
        field_simp [hlam_p.ne', hq_p.ne'] at hfield
        linarith
      have hlam_q : lam = q + ρ * ‖x‖ ^ 2 := by dsimp [q]; ring
      rw [hlam_q] at hmul
      linarith
    have hq_eq : q = qStar := hq_uniq q ⟨hq_p, hq_e⟩
    have hlam_eq : lam = lamStar := by dsimp [lamStar]; linarith
    rw [hw_eq, hlam_eq]
    dsimp [wStar]
    have hq_sub : lamStar - ρ * ‖x‖ ^ 2 = qStar := by dsimp [lamStar]; ring
    rw [hq_sub]

end UnconstrainedSphere

/-! ### 3. Diagonal rays $\alpha \mathbf{e}$, zero-ball optimality, and $S_1 \cup S_2$ -/

section BasicH1Results

variable {n : ℕ}

private lemma l1Norm_eq_sqrt_card_iff {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ unitSpherePlus n) :
    EuclideanSpace.l1Norm w = Real.sqrt n ↔ w = (1 / Real.sqrt n) • onesVec n := by
  by_cases hn : n = 0
  · subst hn
    have hw0 : w = 0 := by ext i; exact i.elim0
    rw [hw0]; constructor <;> intro _
    · ext i; exact i.elim0
    · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdiff : ∑ i : Fin n, (w i - 1 / Real.sqrt n) ^ 2 =
      2 * (1 - EuclideanSpace.l1Norm w / Real.sqrt n) := by
    have h1 : ∑ i : Fin n, w i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, mem_unitSphere_iff.mp hw.1, one_pow]
    have h2 : ∑ i : Fin n, w i = EuclideanSpace.l1Norm w := by
      rw [← inner_onesVec_eq_l1Norm hw.2, inner_onesVec_left]
    have h3 : ∑ _i : Fin n, (1 / Real.sqrt n) ^ 2 = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, inv_pow,
        Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [h1, h2, h3]
    field_simp [hsqrt_pos.ne']
    ring
  constructor
  · intro heq
    have hsum0 : ∑ i : Fin n, (w i - 1 / Real.sqrt n) ^ 2 = 0 := by
      rw [hdiff, heq, div_self hsqrt_pos.ne', sub_self, mul_zero]
    have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)), (w i - 1 / Real.sqrt n) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0
    ext i
    have hi := sub_eq_zero.mp (sq_eq_zero_iff.mp (hcoord i (Finset.mem_univ i)))
    simpa [onesVec_apply] using hi
  · rintro rfl
    rw [EuclideanSpace.l1Norm_smul, abs_of_nonneg (by positivity),
      ← inner_onesVec_eq_l1Norm (fun _ ↦ by norm_num), inner_onesVec_left]
    simp only [onesVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp [hsqrt_pos.ne']
    exact (Real.sq_sqrt hn_pos.le).symm

private lemma l1Norm_range_unitSpherePlus {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ unitSpherePlus n) :
    1 ≤ EuclideanSpace.l1Norm w ∧ EuclideanSpace.l1Norm w ≤ Real.sqrt n := by
  refine ⟨EuclideanSpace.one_le_l1Norm_of_norm_eq_one (mem_unitSphere_iff.mp hw.1), ?_⟩
  simpa [Fintype.card_fin, mem_unitSphere_iff.mp hw.1] using
    EuclideanSpace.l1Norm_le_sqrt_card_mul_norm w

private lemma smul_onesVec_wrdG_eq (ρ α : ℝ) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ unitSpherePlus n) :
    wrdG (hpEReal 1) ρ (α • onesVec n) w =
      ((-(1 / 2 : ℝ) * ρ * α ^ 2 * (EuclideanSpace.l1Norm w) ^ 2 +
        EuclideanSpace.l1Norm w : ℝ) : EReal) := by
  rw [wrdG_hpEReal_one_eq_real ρ (α • onesVec n) hw, ← inner_onesVec_left,
    inner_onesVec_eq_l1Norm hw.2, real_inner_smul_left, inner_onesVec_eq_l1Norm hw.2,
    EReal.coe_eq_coe_iff]
  ring

private lemma smul_onesVec_g_bounds (ρ α s rn : ℝ) :
    (rn - 1) * (-(1 / 2 : ℝ) * ρ * α ^ 2 * s ^ 2 + s) =
      (rn - s) * (-(1 / 2 : ℝ) * ρ * α ^ 2 * 1 ^ 2 + 1) +
      (s - 1) * (-(1 / 2 : ℝ) * ρ * α ^ 2 * rn ^ 2 + rn) +
      (rn - 1) * ((1 / 2 : ℝ) * ρ * α ^ 2) * (rn - s) * (s - 1) := by
  ring

private lemma smul_onesVec_min_wE_of_nonpos [NeZero n] {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hgn : -(1 / 2 : ℝ) * ρ * α ^ 2 * (Real.sqrt n) ^ 2 + Real.sqrt n ≤ 0) :
    let wE : EuclideanSpace ℝ (Fin n) := (1 / Real.sqrt n) • onesVec n
    (∀ w ∈ unitSpherePlus n,
      wrdG (hpEReal 1) ρ (α • onesVec n) wE ≤ wrdG (hpEReal 1) ρ (α • onesVec n) w) ∧
    (∀ w ∈ unitSpherePlus n,
      wrdG (hpEReal 1) ρ (α • onesVec n) w = wrdG (hpEReal 1) ρ (α • onesVec n) wE → w = wE) := by
  intro wE
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hwE_mem : wE ∈ unitSpherePlus n := by
    refine ⟨?_, fun _ ↦ by simp only [wE, PiLp.smul_apply, onesVec_apply, smul_eq_mul]; positivity⟩
    rw [mem_unitSphere_iff, norm_smul, Real.norm_of_nonneg (by positivity), norm_onesVec,
      one_div_mul_cancel hsqrt_pos.ne']
  have hl1_wE : EuclideanSpace.l1Norm wE = Real.sqrt n := (l1Norm_eq_sqrt_card_iff hwE_mem).mpr rfl
  let g : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * ρ * α ^ 2 * s ^ 2 + s
  have hgn' : g (Real.sqrt n) ≤ 0 := hgn
  have hg_lt_of_gt : 1 < Real.sqrt n → g (Real.sqrt n) < g 1 := by
    intro hsqrt_gt
    have hsqrt_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
    have hr_ge : 2 / Real.sqrt n ≤ ρ * α ^ 2 := by
      have hgs : g (Real.sqrt n) = Real.sqrt n * (1 - 1 / 2 * ρ * α ^ 2 * Real.sqrt n) := by
        dsimp [g]; nlinarith [hsqrt_sq]
      rw [hgs] at hgn'
      have hle1 : 1 - 1 / 2 * ρ * α ^ 2 * Real.sqrt n ≤ 0 :=
        nonpos_of_mul_nonpos_right hgn' hsqrt_pos
      rw [div_le_iff₀ hsqrt_pos]; linarith
    have hdiff : g 1 - g (Real.sqrt n) =
        (Real.sqrt n - 1) * (1 / 2 * ρ * α ^ 2 * (Real.sqrt n + 1) - 1) := by
      dsimp [g]; nlinarith [hsqrt_sq]
    have hfac : 0 < 1 / 2 * ρ * α ^ 2 * (Real.sqrt n + 1) - 1 := by
      have h1 : (Real.sqrt n + 1) / Real.sqrt n ≤ 1 / 2 * ρ * α ^ 2 * (Real.sqrt n + 1) := by
        have := mul_le_mul_of_nonneg_right hr_ge (by positivity : 0 ≤ Real.sqrt n + 1)
        calc (Real.sqrt n + 1) / Real.sqrt n = 1 / 2 * (2 / Real.sqrt n) * (Real.sqrt n + 1) := by
              field_simp [hsqrt_pos.ne']
          _ ≤ 1 / 2 * (ρ * α ^ 2) * (Real.sqrt n + 1) := by
              nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / 2)]
          _ = 1 / 2 * ρ * α ^ 2 * (Real.sqrt n + 1) := by ring
      have h2 : 1 < (Real.sqrt n + 1) / Real.sqrt n := by
        rw [lt_div_iff₀ hsqrt_pos]; linarith
      linarith
    have : 0 < g 1 - g (Real.sqrt n) := by
      rw [hdiff]; exact mul_pos (sub_pos.mpr hsqrt_gt) hfac
    linarith
  refine ⟨fun w hw ↦ ?_, fun w hw heq ↦ ?_⟩
  · rw [smul_onesVec_wrdG_eq ρ α hwE_mem, smul_onesVec_wrdG_eq ρ α hw, hl1_wE,
      EReal.coe_le_coe_iff]
    obtain ⟨hs1, hsn⟩ := l1Norm_range_unitSpherePlus hw
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with hn_eq | hn_gt
    · have hsq1 : Real.sqrt n = 1 := by rw [← hn_eq]; simp
      have hs_eq : EuclideanSpace.l1Norm w = Real.sqrt n := le_antisymm hsn (hsq1 ▸ hs1)
      rw [hs_eq]
    · have hsqrt_gt : 1 < Real.sqrt n := by
        simpa using Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hn_gt : (1 : ℝ) < n)
      have hg_lt := hg_lt_of_gt hsqrt_gt
      have hcomb := smul_onesVec_g_bounds ρ α (EuclideanSpace.l1Norm w) (Real.sqrt n)
      dsimp [g] at hg_lt
      have h1 : (Real.sqrt n - 1) * (-(1 / 2 : ℝ) * ρ * α ^ 2 * (Real.sqrt n) ^ 2 + Real.sqrt n) ≤
          (Real.sqrt n - EuclideanSpace.l1Norm w) * (-(1 / 2 : ℝ) * ρ * α ^ 2 * 1 ^ 2 + 1) +
            (EuclideanSpace.l1Norm w - 1) *
              (-(1 / 2 : ℝ) * ρ * α ^ 2 * (Real.sqrt n) ^ 2 + Real.sqrt n) := by
        nlinarith [sub_nonneg.mpr hsn, sub_nonneg.mpr hs1]
      have h2 : 0 ≤ (Real.sqrt n - 1) * ((1 / 2 : ℝ) * ρ * α ^ 2) *
          (Real.sqrt n - EuclideanSpace.l1Norm w) * (EuclideanSpace.l1Norm w - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hsqrt_gt.le) (by positivity))
          (sub_nonneg.mpr hsn)) (sub_nonneg.mpr hs1)
      nlinarith [sub_pos.mpr hsqrt_gt]
  · rw [smul_onesVec_wrdG_eq ρ α hw, smul_onesVec_wrdG_eq ρ α hwE_mem, hl1_wE,
      EReal.coe_eq_coe_iff] at heq
    obtain ⟨hs1, hsn⟩ := l1Norm_range_unitSpherePlus hw
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with hn_eq | hn_gt
    · have hsq1 : Real.sqrt n = 1 := by rw [← hn_eq]; simp
      exact (l1Norm_eq_sqrt_card_iff hw).mp (le_antisymm hsn (hsq1 ▸ hs1))
    · have hsqrt_gt : 1 < Real.sqrt n := by
        simpa using Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hn_gt : (1 : ℝ) < n)
      have hg_lt := hg_lt_of_gt hsqrt_gt
      have hcomb := smul_onesVec_g_bounds ρ α (EuclideanSpace.l1Norm w) (Real.sqrt n)
      dsimp [g] at hg_lt
      have hsn_eq : EuclideanSpace.l1Norm w = Real.sqrt n := by
        by_contra hne
        have hlt : EuclideanSpace.l1Norm w < Real.sqrt n := lt_of_le_of_ne hsn hne
        have h1 : (Real.sqrt n - EuclideanSpace.l1Norm w) *
            (-(1 / 2 : ℝ) * ρ * α ^ 2 * (Real.sqrt n) ^ 2 + Real.sqrt n) <
            (Real.sqrt n - EuclideanSpace.l1Norm w) * (-(1 / 2 : ℝ) * ρ * α ^ 2 * 1 ^ 2 + 1) :=
          mul_lt_mul_of_pos_left hg_lt (sub_pos.mpr hlt)
        have h2 : 0 ≤ (Real.sqrt n - 1) * ((1 / 2 : ℝ) * ρ * α ^ 2) *
            (Real.sqrt n - EuclideanSpace.l1Norm w) * (EuclideanSpace.l1Norm w - 1) :=
          mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hsqrt_gt.le) (by positivity))
            (sub_nonneg.mpr hlt.le)) (sub_nonneg.mpr hs1)
        rw [heq] at hcomb
        nlinarith [sub_pos.mpr hsqrt_gt]
      exact (l1Norm_eq_sqrt_card_iff hw).mp hsn_eq

private lemma proxOp_h1_smul_onesVec_lt [NeZero n] {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hlt : α < Real.sqrt (2 / (ρ * Real.sqrt n))) :
    proxOp (hpEReal 1) (1 / ρ) (α • onesVec n) = {0} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hc_pos : 0 < Real.sqrt (2 / (ρ * Real.sqrt n)) :=
    Real.sqrt_pos.mpr (div_pos two_pos (mul_pos hρ hsqrt_pos))
  have hc_sq : Real.sqrt (2 / (ρ * Real.sqrt n)) ^ 2 = 2 / (ρ * Real.sqrt n) :=
    Real.sq_sqrt (div_pos two_pos (mul_pos hρ hsqrt_pos)).le
  let x : EuclideanSpace ℝ (Fin n) := α • onesVec n
  have hx_mono : x ∈ monotoneCone n :=
    ⟨fun _ ↦ mul_nonneg hα.le zero_le_one, fun _ _ _ ↦ le_rfl⟩
  have hx_pos : ∀ i : Fin n, 0 < x i := fun _ ↦ by simpa [x] using hα
  let g : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * ρ * α ^ 2 * s ^ 2 + s
  have hsq : α ^ 2 < 2 / (ρ * Real.sqrt n) := by
    have := (sq_lt_sq₀ hα.le hc_pos.le).mpr hlt; rwa [hc_sq] at this
  have hprod : ρ * α ^ 2 * Real.sqrt n < 2 := by
    have h1 := (lt_div_iff₀ (mul_pos hρ hsqrt_pos)).mp hsq
    linarith
  have hg_sqrt_pos : 0 < g (Real.sqrt n) := by
    have hgs : g (Real.sqrt n) = Real.sqrt n * (1 - 1 / 2 * ρ * α ^ 2 * Real.sqrt n) := by
      dsimp [g]; nlinarith [Real.sq_sqrt hn_pos.le]
    rw [hgs]; exact mul_pos hsqrt_pos (by linarith)
  have hg1_pos : 0 < g 1 := by
    have h1_le : 1 ≤ Real.sqrt n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
      simpa using Real.sqrt_le_sqrt this
    have hρa : ρ * α ^ 2 < 2 := by nlinarith [show 0 ≤ ρ * α ^ 2 by positivity]
    dsimp [g]; linarith
  have hG_pos : ∀ w ∈ unitSpherePlus n, (0 : EReal) < wrdG (hpEReal 1) ρ x w := fun w hw ↦ by
    rw [smul_onesVec_wrdG_eq ρ α hw, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    obtain ⟨hs1, hsn⟩ := l1Norm_range_unitSpherePlus hw
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with hn_eq | hn_gt
    · have hsq1 : Real.sqrt n = 1 := by rw [← hn_eq]; simp
      have hs_eq : EuclideanSpace.l1Norm w = 1 := le_antisymm (hsn.trans_eq hsq1) hs1
      rw [hs_eq]; exact hg1_pos
    · have hsqrt_gt : 1 < Real.sqrt n := by
        simpa using Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hn_gt : (1 : ℝ) < n)
      have hcomb := smul_onesVec_g_bounds ρ α (EuclideanSpace.l1Norm w) (Real.sqrt n)
      have h2 : 0 ≤ (Real.sqrt n - 1) * ((1 / 2 : ℝ) * ρ * α ^ 2) *
          (Real.sqrt n - EuclideanSpace.l1Norm w) * (EuclideanSpace.l1Norm w - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hsqrt_gt.le) (by positivity))
          (sub_nonneg.mpr hsn)) (sub_nonneg.mpr hs1)
      have hmin_pos : 0 < min (g 1) (g (Real.sqrt n)) := lt_min hg1_pos hg_sqrt_pos
      have hpos_rhs : 0 < (Real.sqrt n - EuclideanSpace.l1Norm w) * g 1 +
          (EuclideanSpace.l1Norm w - 1) * g (Real.sqrt n) := by
        calc 0 < (Real.sqrt n - 1) * min (g 1) (g (Real.sqrt n)) :=
              mul_pos (sub_pos.mpr hsqrt_gt) hmin_pos
          _ = (Real.sqrt n - EuclideanSpace.l1Norm w) * min (g 1) (g (Real.sqrt n)) +
              (EuclideanSpace.l1Norm w - 1) * min (g 1) (g (Real.sqrt n)) := by ring
          _ ≤ (Real.sqrt n - EuclideanSpace.l1Norm w) * g 1 +
              (EuclideanSpace.l1Norm w - 1) * g (Real.sqrt n) :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hsn))
                (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hs1))
      dsimp [g] at hpos_rhs
      nlinarith [sub_pos.mpr hsqrt_gt]
  obtain ⟨wStar, hwStar, hmin⟩ := exists_isMinOn_wrdG (lowerSemicontinuous_hpEReal 1 n) ρ x
  have hF_lt : wrdF (hpEReal 1) ρ x 0 < wrdF (hpEReal 1) ρ x (⟪x, wStar⟫_ℝ • wStar) := by
    have hinner : 0 < ⟪x, wStar⟫_ℝ :=
      inner_pos_of_isMinOn_wrdG (isSignedPermInvariant_hpEReal 1 n)
        (fun _ ↦ EReal.coe_ne_bot _) hρ hx_mono (fun h0 ↦ by
          have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z 0) h0
          simp only [x, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
            PiLp.zero_apply] at this
          exact hα.ne' this)
        hwStar hmin (EReal.coe_ne_top _)
    rw [wrdF_smul_eq_wrdG (isScaleInvariant_hpEReal 1 n) ρ x hwStar.1 hinner, sub_self,
      zero_pow two_ne_zero, mul_zero, zero_add]
    have hF0 : wrdF (hpEReal 1) ρ x 0 = ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
      rw [wrdF_def, hpEReal_def, hpFun_zero, zero_sub, norm_neg, EReal.coe_zero, add_zero]
    rw [hF0]
    simpa only [add_zero] using EReal.add_lt_add_left_coe (hG_pos wStar hwStar) (ρ / 2 * ‖x‖ ^ 2)
  have hsub := proxOp_subset_nonnegOrthant_of_pos (isSignedPermInvariant_hpEReal 1 n)
    (isProperLsc_hpEReal 1 n) (one_div_pos.mpr hρ) hx_pos
  ext u
  change u ∈ proxOp (hpEReal 1) (1 / ρ) x ↔ u = 0
  rw [← mem_proxOp_inter_nonneg_eq_singleton_zero_of_lt (isScaleInvariant_hpEReal 1 n)
    (isSignedPermInvariant_hpEReal 1 n) (isProperLsc_hpEReal 1 n) hρ hx_mono hwStar hmin hF_lt u]
  exact ⟨fun hu ↦ ⟨hu, hsub hu⟩, fun hu ↦ hu.1⟩

/-- Exact formula for $\mathrm{prox}_{\frac{1}{\rho} h_1}(\alpha \mathbf{e})$ with $\alpha > 0$. -/
theorem proxOp_h1_smul_onesVec [NeZero n] {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) :
    proxOp (hpEReal 1) (1 / ρ) (α • onesVec n) =
      if α < Real.sqrt (2 / (ρ * Real.sqrt n)) then {0}
      else if α = Real.sqrt (2 / (ρ * Real.sqrt n)) then {0, α • onesVec n}
      else {α • onesVec n} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let x : EuclideanSpace ℝ (Fin n) := α • onesVec n
  have hx_mono : x ∈ monotoneCone n :=
    ⟨fun _ ↦ mul_nonneg hα.le zero_le_one, fun _ _ _ ↦ le_rfl⟩
  have hx_pos : ∀ i : Fin n, 0 < x i := fun _ ↦ by simpa [x] using hα
  let wE : EuclideanSpace ℝ (Fin n) := (1 / Real.sqrt n) • onesVec n
  have hwE_mem : wE ∈ unitSpherePlus n := by
    refine ⟨?_, fun _ ↦ by simp only [wE, PiLp.smul_apply, onesVec_apply, smul_eq_mul]; positivity⟩
    rw [mem_unitSphere_iff, norm_smul, Real.norm_of_nonneg (by positivity), norm_onesVec,
      one_div_mul_cancel hsqrt_pos.ne']
  have hl1_wE : EuclideanSpace.l1Norm wE = Real.sqrt n := (l1Norm_eq_sqrt_card_iff hwE_mem).mpr rfl
  have hxwE : ⟪x, wE⟫_ℝ • wE = x := by
    have hinner : ⟪x, wE⟫_ℝ = α * Real.sqrt n := by
      dsimp [x]; rw [real_inner_smul_left, inner_onesVec_eq_l1Norm hwE_mem.2, hl1_wE]
    rw [hinner]; dsimp [wE, x]; rw [smul_smul]; congr 1; field_simp [hsqrt_pos.ne']
  have hc_pos : 0 < Real.sqrt (2 / (ρ * Real.sqrt n)) :=
    Real.sqrt_pos.mpr (div_pos two_pos (mul_pos hρ hsqrt_pos))
  have hc_sq : Real.sqrt (2 / (ρ * Real.sqrt n)) ^ 2 = 2 / (ρ * Real.sqrt n) :=
    Real.sq_sqrt (div_pos two_pos (mul_pos hρ hsqrt_pos)).le
  rcases lt_trichotomy α (Real.sqrt (2 / (ρ * Real.sqrt n))) with hlt | heq | hgt
  · rw [ite_eq_left hlt]
    exact proxOp_h1_smul_onesVec_lt hρ hα hlt
  · rw [ite_eq_right heq.not_lt, ite_eq_left heq]
    have hgn0 : -(1 / 2 : ℝ) * ρ * α ^ 2 * (Real.sqrt n) ^ 2 + Real.sqrt n = 0 := by
      have hsq : α ^ 2 = 2 / (ρ * Real.sqrt n) := by rw [heq, hc_sq]
      have h1 : ρ * α ^ 2 * Real.sqrt n = 2 := by
        rw [hsq]; field_simp [hρ.ne', hsqrt_pos.ne']
      nlinarith [Real.sq_sqrt hn_pos.le, h1]
    obtain ⟨hmin_wE, huniq_wE⟩ := smul_onesVec_min_wE_of_nonpos hρ hα hgn0.le
    have hG_wE : wrdG (hpEReal 1) ρ x wE = 0 := by
      rw [smul_onesVec_wrdG_eq ρ α hwE_mem, hl1_wE, hgn0, EReal.coe_zero]
    have hF_eq : wrdF (hpEReal 1) ρ x (⟪x, wE⟫_ℝ • wE) = wrdF (hpEReal 1) ρ x 0 := by
      have hinner : 0 < ⟪x, wE⟫_ℝ := by
        dsimp [x]; rw [real_inner_smul_left, inner_onesVec_eq_l1Norm hwE_mem.2, hl1_wE]
        exact mul_pos hα hsqrt_pos
      rw [wrdF_smul_eq_wrdG (isScaleInvariant_hpEReal 1 n) ρ x hwE_mem.1 hinner, sub_self,
        zero_pow two_ne_zero, mul_zero, zero_add, hG_wE, add_zero, wrdF_def, hpEReal_def,
        hpFun_zero, zero_sub, norm_neg, EReal.coe_zero, add_zero]
    ext u
    rw [mem_proxOp_iff_wrd_of_pos (isScaleInvariant_hpEReal 1 n)
      (isSignedPermInvariant_hpEReal 1 n) (isProperLsc_hpEReal 1 n) hρ hx_mono hx_pos hwE_mem
      hmin_wE u]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨w', hw', hw'_min, _, rfl⟩)
      · exact Or.inl rfl
      · right; rw [huniq_wE w' hw' (le_antisymm (hw'_min hwE_mem) (hmin_wE w' hw')), hxwE]
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hF_eq.symm.le⟩
      · exact Or.inr ⟨wE, hwE_mem, hmin_wE, hF_eq.le, hxwE.symm⟩
  · rw [ite_eq_right hgt.not_gt, ite_eq_right hgt.ne']
    have hgn_neg : -(1 / 2 : ℝ) * ρ * α ^ 2 * (Real.sqrt n) ^ 2 + Real.sqrt n < 0 := by
      have hsq : 2 / (ρ * Real.sqrt n) < α ^ 2 := by
        have := (sq_lt_sq₀ hc_pos.le hα.le).mpr hgt; rwa [hc_sq] at this
      have h1 : 2 < ρ * α ^ 2 * Real.sqrt n := by
        have := (div_lt_iff₀ (mul_pos hρ hsqrt_pos)).mp hsq
        linarith
      have hgs : -(1 / 2 : ℝ) * ρ * α ^ 2 * (Real.sqrt n) ^ 2 + Real.sqrt n =
          Real.sqrt n * (1 - 1 / 2 * ρ * α ^ 2 * Real.sqrt n) := by
        nlinarith [Real.sq_sqrt hn_pos.le]
      rw [hgs]; exact mul_neg_of_pos_of_neg hsqrt_pos (by linarith)
    obtain ⟨hmin_wE, huniq_wE⟩ := smul_onesVec_min_wE_of_nonpos hρ hα hgn_neg.le
    have hG_wE : wrdG (hpEReal 1) ρ x wE < 0 := by
      rw [smul_onesVec_wrdG_eq ρ α hwE_mem, hl1_wE, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact hgn_neg
    have hF_lt : wrdF (hpEReal 1) ρ x (⟪x, wE⟫_ℝ • wE) < wrdF (hpEReal 1) ρ x 0 := by
      have hinner : 0 < ⟪x, wE⟫_ℝ := by
        dsimp [x]; rw [real_inner_smul_left, inner_onesVec_eq_l1Norm hwE_mem.2, hl1_wE]
        exact mul_pos hα hsqrt_pos
      rw [wrdF_smul_eq_wrdG (isScaleInvariant_hpEReal 1 n) ρ x hwE_mem.1 hinner, sub_self,
        zero_pow two_ne_zero, mul_zero, zero_add]
      have hF0 : wrdF (hpEReal 1) ρ x 0 = ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
        rw [wrdF_def, hpEReal_def, hpFun_zero, zero_sub, norm_neg, EReal.coe_zero, add_zero]
      rw [hF0]
      conv_rhs => rw [← add_zero ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)]
      exact EReal.add_lt_add_left_coe hG_wE _
    ext u
    rw [mem_proxOp_iff_wrd_of_pos (isScaleInvariant_hpEReal 1 n)
      (isSignedPermInvariant_hpEReal 1 n) (isProperLsc_hpEReal 1 n) hρ hx_mono hx_pos hwE_mem
      hmin_wE u, Set.mem_singleton_iff]
    constructor
    · rintro (⟨rfl, hle⟩ | ⟨w', hw', hw'_min, _, rfl⟩)
      · exact absurd hF_lt (not_lt_of_ge hle)
      · rw [huniq_wE w' hw' (le_antisymm (hw'_min hwE_mem) (hmin_wE w' hw')), hxwE]
    · rintro rfl
      exact Or.inr ⟨wE, hwE_mem, hmin_wE, hF_lt.le, hxwE.symm⟩

/-- Unconditional zero inclusion in $\mathrm{prox}_{\frac{1}{\rho} h_1}(\mathbf{x})$ when
$\|\mathbf{x}\|_2 \le \sqrt{2/\rho}$. -/
theorem zero_mem_proxOp_h1_of_norm_le {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ Real.sqrt (2 / ρ)) :
    0 ∈ proxOp (hpEReal 1) (1 / ρ) x := by
  rw [mem_proxOp_inv_iff hρ, isMinOn_univ_iff]
  intro v
  change wrdF (hpEReal 1) ρ x 0 ≤ wrdF (hpEReal 1) ρ x v
  rw [wrdF_def, wrdF_def, hpEReal_def, hpEReal_def, hpFun_zero, zero_sub, norm_neg,
    EReal.coe_zero, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hnorm_sq : ‖x‖ ^ 2 ≤ 2 / ρ := by
    have hsq := sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg (2 / ρ)) |>.mpr hx
    rwa [Real.sq_sqrt (div_pos two_pos hρ).le] at hsq
  have hquad_x : ρ / 2 * ‖x‖ ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hnorm_sq (half_pos hρ).le
    have hid : ρ / 2 * (2 / ρ) = 1 := by field_simp [hρ.ne']
    linarith
  rcases eq_or_ne v 0 with rfl | hv
  · rw [hpFun_zero, zero_sub, norm_neg, add_zero]
  · have h1 : 1 ≤ hpFun 1 v := one_le_hpFun_of_ne_zero 1 hv
    have hnn : 0 ≤ ρ / 2 * ‖v - x‖ ^ 2 := mul_nonneg (half_pos hρ).le (sq_nonneg _)
    linarith

/-- The region $S_1 \subseteq \mathbb{R}^2_\downarrow$ where $x_1 > \sqrt{2/\rho}$. -/
noncomputable def S1H1 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ monotoneCone 2 | Real.sqrt (2 / ρ) < x 0}

lemma S1H1_def (ρ : ℝ) :
    S1H1 ρ = {x ∈ monotoneCone 2 | Real.sqrt (2 / ρ) < x 0} := rfl

@[simp, grind =] lemma mem_S1H1_iff {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ S1H1 ρ ↔ x ∈ monotoneCone 2 ∧ Real.sqrt (2 / ρ) < x 0 := Iff.rfl

/-- The region $S_2 \subseteq \mathbb{R}^2_\downarrow$ where $x_2 = \kappa x_1$ and
$x_1 > \sqrt{\frac{2(1+\kappa)}{\rho(1+\kappa^2)^{3/2}}}$ for some $\kappa \in [0, 1]$. -/
noncomputable def S2H1 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ monotoneCone 2 | ∃ κ ∈ Set.Icc (0 : ℝ) 1,
    x 1 = κ * x 0 ∧
      Real.sqrt (2 * (1 + κ) / (ρ * (1 + κ ^ 2) ^ (3 / 2 : ℝ))) < x 0}

lemma S2H1_def (ρ : ℝ) :
    S2H1 ρ = {x ∈ monotoneCone 2 | ∃ κ ∈ Set.Icc (0 : ℝ) 1,
      x 1 = κ * x 0 ∧
        Real.sqrt (2 * (1 + κ) / (ρ * (1 + κ ^ 2) ^ (3 / 2 : ℝ))) < x 0} := rfl

@[simp, grind =] lemma mem_S2H1_iff {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ S2H1 ρ ↔ x ∈ monotoneCone 2 ∧ ∃ κ ∈ Set.Icc (0 : ℝ) 1,
      x 1 = κ * x 0 ∧
        Real.sqrt (2 * (1 + κ) / (ρ * (1 + κ ^ 2) ^ (3 / 2 : ℝ))) < x 0 := Iff.rfl

/-- Outside the origin: for $\mathbf{x} \in S_1 \cup S_2$, $\mathbf{0} \notin
\mathrm{prox}_{\frac{1}{\rho} h_1}(\mathbf{x})$. -/
theorem zero_notMem_proxOp_h1_of_mem_S1_union_S2 {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S1H1 ρ ∪ S2H1 ρ) :
    0 ∉ proxOp (hpEReal 1) (1 / ρ) x := by
  intro h0
  rw [mem_proxOp_inv_iff hρ, isMinOn_univ_iff] at h0
  rcases hx with ⟨_, hx0⟩ | ⟨hx_mono, κ, hκ, hx1, hx0⟩
  · let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (x 0)
    have hz_ne : z ≠ 0 := by
      intro h
      have hz0 : z 0 = 0 := by rw [h]; rfl
      simp only [z, PiLp.single_apply, ↓reduceIte] at hz0
      linarith [Real.sqrt_nonneg (2 / ρ)]
    have hz_h1 : hpFun 1 z = 1 := by
      rw [hpFun_ne_zero 1 hz_ne, pow_one, EuclideanSpace.l1Norm_single, PiLp.norm_single,
        Real.norm_eq_abs, div_self (abs_pos.mpr (by
          linarith [Real.sqrt_pos.mpr (div_pos two_pos hρ)])).ne']
    have hle := h0 z
    change wrdF (hpEReal 1) ρ x 0 ≤ wrdF (hpEReal 1) ρ x z at hle
    rw [wrdF_def, wrdF_def, hpEReal_def, hpEReal_def, hpFun_zero, hz_h1, EReal.coe_zero,
      add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, zero_sub, norm_neg] at hle
    have hnorm_x : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hnorm_z : ‖z - x‖ ^ 2 = x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [z]
    rw [hnorm_x, hnorm_z] at hle
    have hsq : 2 / ρ < x 0 ^ 2 := by
      have h1 := (sq_lt_sq₀ (Real.sqrt_nonneg (2 / ρ)) (by
        linarith [Real.sqrt_nonneg (2 / ρ)])).mpr hx0
      rwa [Real.sq_sqrt (div_pos two_pos hρ).le] at h1
    have hmul : 1 < ρ / 2 * x 0 ^ 2 := by
      have := mul_lt_mul_of_pos_left hsq (half_pos hρ)
      have hid : ρ / 2 * (2 / ρ) = 1 := by field_simp [hρ.ne']
      linarith
    linarith
  · have hbase_pos : 0 < 1 + κ ^ 2 := by positivity
    have hx0_pos : 0 < x 0 :=
      lt_of_le_of_lt (Real.sqrt_nonneg _) hx0
    have hx_ne : x ≠ 0 := fun h ↦ by
      have : x 0 = 0 := by rw [h]; rfl
      linarith
    have hnorm_x : ‖x‖ = x 0 * Real.sqrt (1 + κ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hx1]
      have hsq : x 0 ^ 2 + (κ * x 0) ^ 2 = x 0 ^ 2 * (1 + κ ^ 2) := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx0_pos.le]
    have hl1_x : EuclideanSpace.l1Norm x = x 0 * (1 + κ) := by
      rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two, abs_of_nonneg (hx_mono.1 0),
        abs_of_nonneg (hx_mono.1 1), hx1]
      ring
    have hx_h1 : hpFun 1 x = (1 + κ) / Real.sqrt (1 + κ ^ 2) := by
      rw [hpFun_ne_zero 1 hx_ne, pow_one, hl1_x, hnorm_x]
      field_simp [hx0_pos.ne']
    have hle := h0 x
    change wrdF (hpEReal 1) ρ x 0 ≤ wrdF (hpEReal 1) ρ x x at hle
    rw [wrdF_def, wrdF_def, hpEReal_def, hpEReal_def, hpFun_zero, hx_h1, EReal.coe_zero,
      add_zero, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, zero_add,
      EReal.coe_le_coe_iff, zero_sub, norm_neg, hnorm_x] at hle
    have hrpow : (1 + κ ^ 2) ^ (3 / 2 : ℝ) = (1 + κ ^ 2) * Real.sqrt (1 + κ ^ 2) := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hbase_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrpow] at hx0
    have hden_pos : 0 < ρ * ((1 + κ ^ 2) * Real.sqrt (1 + κ ^ 2)) :=
      mul_pos hρ (mul_pos hbase_pos (Real.sqrt_pos.mpr hbase_pos))
    have hsq : 2 * (1 + κ) / (ρ * ((1 + κ ^ 2) * Real.sqrt (1 + κ ^ 2))) < x 0 ^ 2 := by
      have h1 := (sq_lt_sq₀ (Real.sqrt_nonneg _) hx0_pos.le).mpr hx0
      rwa [Real.sq_sqrt (div_pos (mul_pos two_pos (by linarith [hκ.1])) hden_pos).le] at h1
    have hmul : 2 * (1 + κ) < ρ * ((1 + κ ^ 2) * Real.sqrt (1 + κ ^ 2)) * x 0 ^ 2 := by
      have := (div_lt_iff₀ hden_pos).mp hsq
      linarith
    have hsqrt_ne : Real.sqrt (1 + κ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hbase_pos).ne'
    have hmul2 : (1 + κ) / Real.sqrt (1 + κ ^ 2) <
        ρ / 2 * (x 0 * Real.sqrt (1 + κ ^ 2)) ^ 2 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hbase_pos)]
      have hlhs : ρ / 2 * (x 0 * Real.sqrt (1 + κ ^ 2)) ^ 2 * Real.sqrt (1 + κ ^ 2) =
          (ρ * ((1 + κ ^ 2) * Real.sqrt (1 + κ ^ 2)) * x 0 ^ 2) / 2 := by
        rw [mul_pow, Real.sq_sqrt hbase_pos.le]; ring
      rw [hlhs]; linarith
    linarith

end BasicH1Results

end Papers.arxiv_2404_00713
