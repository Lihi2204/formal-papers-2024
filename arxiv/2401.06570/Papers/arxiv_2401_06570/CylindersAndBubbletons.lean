module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Discrete constant mean curvature cylinders and isothermic tori", arXiv:2401.06570 (v1),
   https://arxiv.org/abs/2401.06570v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2401_06570.Basic
public import Papers.arxiv_2401_06570.ContinuumAndResonance
public import Papers.arxiv_2401_06570.DiscreteCMC
public import Papers.arxiv_2401_06570.DiscreteCircle
public import Papers.arxiv_2401_06570.IsothermicAndDarboux
public import Papers.arxiv_2401_06570.Monodromy
public import Papers.arxiv_2401_06570.PolarisedCurves
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Isothermic Cylinders and Discrete CMC Bubbletons

Formalization of Sections 4.2, 4.3, and 4.4 (lines 936–1309) of Joseph Cho, Katrin Leschke, and
Yuta Ogata, *Discrete constant mean curvature cylinders and isothermic tori* (`arXiv:2401.06570v1`,
`CLO_discTori.tex`): discrete surfaces of revolution and closed
isothermic cylinders, discrete circular cylinders and explicit bubbletons, and discrete parallel
CMC-`1/2` cylinders, obstructions, and CMC bubbletons.
No source discrepancies arise in Sections 4.2–4.4.
-/

public section

open scoped Quaternion

namespace Papers.arxiv_2401_06570

/-! ### Private quaternion, complex, and trigonometric helpers -/

section PrivateHelpers

private lemma coeComplex_sub (z w : ℂ) : ((z - w : ℂ) : ℍ) = (z : ℍ) - (w : ℍ) := by ext <;> simp
private lemma coeComplex_neg (z : ℂ) : ((-z : ℂ) : ℍ) = -(z : ℍ) := by ext <;> simp
private lemma coeComplex_I_mul_real_re (x : ℝ) : (((Complex.I * (x : ℂ) : ℂ) : ℍ)).re = 0 := by simp
private lemma mul_coe_real (q : ℍ) (x : ℝ) : q * (x : ℍ) = (x : ℍ) * q :=
  (Quaternion.coe_commutes x q).symm
private lemma quat_smul_inv (r : ℝ) (q : ℍ) : (r • q)⁻¹ = r⁻¹ • q⁻¹ := by
  rw [← Quaternion.coe_mul_eq_smul, mul_inv_rev, ← Quaternion.coeComplex_coe, inv_coeComplex,
    ← Complex.ofReal_inv, Quaternion.coeComplex_coe, mul_coe_real, Quaternion.coe_mul_eq_smul]
private lemma quat_smul_quatJ_coe (r : ℝ) (z : ℂ) :
    r • (quatJ * (z : ℍ)) = quatJ * ((((r : ℂ) * z : ℂ) : ℍ)) := by
  rw [← mul_smul_comm, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coeComplex_coe,
    ← Quaternion.coeComplex_mul]
private lemma quat_star_smul (r : ℝ) (q : ℍ) : star (r • q) = r • star q := by ext <;> simp
private lemma star_quatI : star quatI = -quatI := by ext <;> simp
private lemma quat_normSq_smul (r : ℝ) (q : ℍ) : (r • q).normSq = r ^ 2 * q.normSq := by
  simp [Quaternion.normSq_def']; ring
private lemma quatI_mul_real_eq (x : ℝ) : (((x : ℂ) * Complex.I : ℂ) : ℍ) = x • quatI := by
  ext <;> simp
private lemma quatI_mul_quatJ_coeComplex (z : ℂ) :
    quatI * (quatJ * (z : ℍ)) = -((quatJ * (z : ℍ)) * quatI) := by ext <;> simp
private lemma quatI_mul_coeComplex (z : ℂ) : quatI * (z : ℍ) = (z : ℍ) * quatI := by
  rw [← coeComplex_quatI, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm]
private lemma smul_add_sub_smul_add (a b c d : ℝ) (x y : ℍ) :
    (a • x + b • y) - (c • x + d • y) = (a - c) • x + (b - d) • y := by
  rw [sub_smul, sub_smul]; abel
private lemma smul_sub_sub_smul_sub (a b c d : ℝ) (x y : ℍ) :
    (a • x - b • y) - (c • x - d • y) = (a - c) • x - (b - d) • y := by
  rw [sub_smul, sub_smul]; abel
private lemma quat_normSq_add_smul (a b : ℝ) (p q : ℍ) : (a • p + b • q).normSq =
    a ^ 2 * p.normSq + b ^ 2 * q.normSq + a * b * (p * star q + q * star p).re := by
  simp [Quaternion.normSq_def']; ring
private lemma quat_normSq_sub_smul (a b : ℝ) (p q : ℍ) : (a • p - b • q).normSq =
    a ^ 2 * p.normSq + b ^ 2 * q.normSq - a * b * (p * star q + q * star p).re := by
  have h := quat_normSq_add_smul a (-b) p q; rw [neg_smul, ← sub_eq_add_neg, neg_sq] at h; linarith
private lemma quat_mul_star_combo (a b : ℝ) (p q : ℍ) : (a • p + b • q) * star (a • p - b • q) =
    ((a ^ 2 * p.normSq - b ^ 2 * q.normSq : ℝ) : ℍ) + (a * b) • (q * star p - p * star q) := by
  ext <;>
    simp [Quaternion.normSq_def', -Quaternion.coe_sub, -Quaternion.coe_mul, -Quaternion.coe_pow] <;>
    ring
private lemma quat_mul_split (x0 x1 y0 y1 : ℂ) :
    ((x0 : ℍ) + quatJ * (x1 : ℍ)) * ((y0 : ℍ) + quatJ * (y1 : ℍ)) =
      ((x0 * y0 - star x1 * y1 : ℂ) : ℍ) + quatJ * ((star x0 * y1 + x1 * y0 : ℂ) : ℍ) := by
  ext <;> simp <;> ring
private lemma quat_normSq_split (x0 x1 : ℂ) :
    ((x0 : ℍ) + quatJ * (x1 : ℍ)).normSq = ‖x0‖ ^ 2 + ‖x1‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Quaternion.normSq_def', Complex.normSq_apply]; ring
private lemma quat_split_pair_ops (r : ℝ) (u0 u1 : ℂ) :
    let p : ℍ := r • ((u0 : ℍ) + quatJ * (u1 : ℍ))
    let q : ℍ := r • (((-u0 : ℂ) : ℍ) + quatJ * (u1 : ℍ))
    p.normSq = r ^ 2 * (‖u0‖ ^ 2 + ‖u1‖ ^ 2) ∧ q.normSq = r ^ 2 * (‖u0‖ ^ 2 + ‖u1‖ ^ 2) ∧
      p * star q + q * star p = ((2 * r ^ 2 * (‖u1‖ ^ 2 - ‖u0‖ ^ 2) : ℝ) : ℍ) ∧
      q * star p - p * star q = quatJ * ((((4 * r ^ 2 : ℝ) : ℂ) * (u1 * star u0) : ℂ) : ℍ) := by
  intro p q
  refine ⟨by rw [quat_normSq_smul, quat_normSq_split],
    by rw [quat_normSq_smul, quat_normSq_split, norm_neg], ?_,
    by ext <;> simp [p, q, pow_two] <;> ring⟩
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  ext <;>
    simp [p, q, Complex.normSq_apply, -Quaternion.coe_mul, -Quaternion.coe_sub, -Quaternion.coe_pow]
      <;> ring
private lemma exp_ofReal_mul_I_star (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) = Complex.exp (-(x : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, neg_mul]
private lemma zpow_sq (x : ℝ) (m : ℤ) : (x ^ m) ^ 2 = x ^ (2 * m) := by
  rw [← zpow_natCast (x ^ m) 2, ← zpow_mul]; congr 1; ring
private lemma zpow_one_add_sub_div (s : ℝ) {N : ℤ} (hN : N ≠ 0) (n : ℤ) :
    (1 + s / N) ^ n = ((N : ℝ) + s) ^ n / (N : ℝ) ^ n ∧
      (1 - s / N) ^ n = ((N : ℝ) - s) ^ n / (N : ℝ) ^ n ∧
      (N : ℝ) ^ n * (N : ℝ) ^ n = (N : ℝ) ^ (2 * n) := by
  have hN' : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  exact ⟨by rw [← div_zpow]; congr 1; field_simp [hN'],
    by rw [← div_zpow]; congr 1; field_simp [hN'], by rw [← zpow_add₀ hN', two_mul]⟩
private lemma uniform_step_ne {N : ℤ} (hN : N ≠ 0) (n : ℤ) :
    (n : ℝ) / N ≠ ((n + 1 : ℤ) : ℝ) / N := fun heq ↦ by
  have hN' : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have h := congrArg (· * (N : ℝ)) heq; push_cast at h
  rw [div_mul_cancel₀ _ hN', div_mul_cancel₀ _ hN'] at h; linarith
private lemma pi_div_mem_Ioo {M : ℕ} (hM : 2 < M) : 0 < Real.pi / M ∧ Real.pi / M < Real.pi / 2 :=
  ⟨div_pos Real.pi_pos (by exact_mod_cast (show 0 < M by omega)),
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast hM)⟩
private lemma sin_pi_div_pos_of_two_lt {M : ℕ} (hM : 2 < M) : 0 < Real.sin (Real.pi / M) :=
  Real.sin_pos_of_pos_of_lt_pi (pi_div_mem_Ioo hM).1
    (by linarith [(pi_div_mem_Ioo hM).2, Real.pi_pos])
private lemma cos_pi_div_pos_of_two_lt {M : ℕ} (hM : 2 < M) : 0 < Real.cos (Real.pi / M) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(pi_div_mem_Ioo hM).1, Real.pi_pos], (pi_div_mem_Ioo hM).2⟩
private lemma planar_W_inv {M ρ : ℕ} {k : ℤ} (hM : 2 < M)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes 1 M ρ k < 0) :
    let W : ℝ := Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M))
    0 < W ∧ W = -8 * nuRes 1 M ρ k * Real.sin (Real.pi / M) ^ 2 *
        Real.cos (k * Real.pi / (ρ * M)) ^ 2 ∧
      (4 * nuRes 1 M ρ k * Real.sin (Real.pi / M) ^ 2 *
        Real.cos (k * Real.pi / (ρ * M)) ^ 2)⁻¹ = -(2 / W) := by
  intro W; have hsin := (sin_pi_div_pos_of_two_lt hM).ne'
  have hW_eq : W = -8 * nuRes 1 M ρ k * Real.sin (Real.pi / M) ^ 2 *
      Real.cos (k * Real.pi / (ρ * M)) ^ 2 := by
    simp only [W]; rw [nuRes_eq_sin_sq_sub_div 1 M ρ k hsin hcos,
      show 2 * Real.pi / (M : ℝ) = 2 * (Real.pi / M) by ring,
      show 2 * (k : ℝ) * Real.pi / ((ρ : ℝ) * M) = 2 * (k * Real.pi / (ρ * M)) by ring,
      Real.cos_two_mul', Real.cos_two_mul']
    set A := Real.pi / M; set B := (k : ℝ) * Real.pi / (ρ * M)
    have hA := Real.sin_sq_add_cos_sq A; have hB := Real.sin_sq_add_cos_sq B
    field_simp [hsin, hcos]; nlinarith
  have h4 : 4 * nuRes 1 M ρ k * Real.sin (Real.pi / M) ^ 2 *
      Real.cos (k * Real.pi / (ρ * M)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hν.ne) (pow_ne_zero 2 hsin))
      (pow_ne_zero 2 hcos)
  exact ⟨cos_sub_cos_pos_of_nuRes_neg hM hcos hν, hW_eq, by rw [hW_eq]; field_simp [h4]; ring⟩
private lemma cylSol_vert_roots {M ρ : ℕ} {k N : ℤ} (hN : N ≠ 0) (hν : nuRes 1 M ρ k < 0)
    (hνN : nuRes 1 M ρ k ≠ -((N : ℝ) ^ 2)) :
    let s := Real.sqrt (-nuRes 1 M ρ k)
    s ^ 2 = -nuRes 1 M ρ k ∧
      (1 + s / (N : ℝ)) * (1 - s / (N : ℝ)) = 1 + nuRes 1 M ρ k / (N : ℝ) ^ 2 ∧
      1 + s / (N : ℝ) ≠ 0 ∧ 1 - s / (N : ℝ) ≠ 0 := by
  intro s; have hs2 : s ^ 2 = -nuRes 1 M ρ k := Real.sq_sqrt (by linarith)
  have hN' : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have hprod : (1 + s / (N : ℝ)) * (1 - s / (N : ℝ)) = 1 + nuRes 1 M ρ k / (N : ℝ) ^ 2 := by
    field_simp [hN']; nlinarith
  have hne : 1 + nuRes 1 M ρ k / (N : ℝ) ^ 2 ≠ 0 := fun h0 ↦
    hνN (by field_simp [hN'] at h0; linarith)
  exact ⟨hs2, hprod, fun h0 ↦ hne (by rw [← hprod, h0, zero_mul]),
    fun h0 ↦ hne (by rw [← hprod, h0, mul_zero])⟩
private lemma discreteCircle_one_curveDualForm {M : ℕ} (hM : 2 < M) (m : ℤ) :
    curveDualForm (discreteCircle 1 M) (circlePol 1 M) m =
      -(discreteCircle 1 M m - discreteCircle 1 M (m + 1)) := by
  set d := discreteCircle 1 M m - discreteCircle 1 M (m + 1)
  have hd_ns : d.normSq ≠ 0 :=
    mt Quaternion.normSq_eq_zero.mp (sub_ne_zero.mpr (discreteCircle_step_ne one_ne_zero hM m))
  rw [curveDualForm_def, show (circlePol 1 M m)⁻¹ = d.normSq by
      rw [circlePol_inv, discreteCircle_sub_normSq]; ring,
    inv_eq_neg_div_normSq_of_pure
      ((discreteCircle_mem_imagSpace 1 M m).sub (discreteCircle_mem_imagSpace 1 M (m + 1))),
    smul_neg, smul_smul, mul_inv_cancel₀ hd_ns, one_smul]
private lemma circleSol_shift {M ρ : ℕ} {k : ℤ} (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (cPlus cMinus : ℍ) (m : ℤ) :
    let h : ℝ := (-1 : ℝ) ^ ρ * (Real.cos (Real.pi / M) /
      Real.cos (k * Real.pi / (ρ * M))) ^ (ρ * M) * (-1 : ℝ) ^ k
    h ≠ 0 ∧ circleSolA M ρ k cPlus cMinus (m + (ρ * M : ℕ)) = h • circleSolA M ρ k cPlus cMinus m ∧
      circleSolB 1 M ρ k cPlus cMinus (m + (ρ * M : ℕ)) =
        h • circleSolB 1 M ρ k cPlus cMinus m := by
  intro h; have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ' : (ρ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hρ.ne'
  set R : ℝ := Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M))
  have hR_ne : R ≠ 0 := div_ne_zero (cos_pi_div_pos_of_two_lt hM).ne' hcos
  have h2 : Complex.exp (k * Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / (ρ * M)) =
      (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) := by
    rw [show k * Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / (ρ * M) =
        (k : ℂ) * Real.pi * Complex.I + k * Real.pi * Complex.I * m / (ρ * M) by
          push_cast; field_simp [hM', hρ']; ring,
      Complex.exp_add, mul_assoc (k : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I,
      Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]
  have h1 : Complex.exp (-(k * Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / (ρ * M))) =
      (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) := by
    rw [Complex.exp_neg, h2, mul_inv, ← Complex.exp_neg, ← Complex.ofReal_inv, ← inv_zpow,
      inv_neg, inv_one]
  have hb : (Complex.exp (-(Real.pi * Complex.I / M)) * (R : ℂ)) ^ (m + (ρ * M : ℕ)) =
      (((-1 : ℝ) ^ ρ * R ^ (ρ * M) : ℝ) : ℂ) *
        (Complex.exp (-(Real.pi * Complex.I / M)) * (R : ℂ)) ^ m := by
    rw [zpow_add₀ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hR_ne)),
      zpow_natCast, mul_comm (_ ^ m)]; congr 1
    rw [mul_pow, ← Complex.exp_nat_mul,
      show ((ρ * M : ℕ) : ℂ) * -(Real.pi * Complex.I / M) = -((ρ : ℂ) * Real.pi * Complex.I) by
        push_cast; field_simp [hM'],
      Complex.exp_neg, mul_assoc (ρ : ℂ), Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← inv_pow,
      inv_neg, inv_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
  have hα : circleAlpha M ρ k cPlus cMinus (m + (ρ * M : ℕ)) =
      ((-1 : ℝ) ^ k) • circleAlpha M ρ k cPlus cMinus m := by
    rw [circleAlpha_def, circleAlpha_def, h1, h2]
    simp only [Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, Quaternion.coe_mul_eq_smul,
      smul_mul_assoc, ← smul_add]
  have hβ : circleBeta M ρ k cPlus cMinus (m + (ρ * M : ℕ)) =
      ((-1 : ℝ) ^ k) • circleBeta M ρ k cPlus cMinus m := by
    rw [circleBeta_def, circleBeta_def, h1, h2]
    simp only [Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, Quaternion.coe_mul_eq_smul,
      smul_mul_assoc, mul_smul_comm, ← smul_add]
  refine ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hR_ne))
      (zpow_ne_zero _ (by norm_num)), ?_, ?_⟩
  · rw [circleSolA_def, circleSolA_def, hb, hα]
    simp only [Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, Quaternion.coe_mul_eq_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; simp only [h, R]; ring
  · rw [circleSolB_def, circleSolB_def, hb, hβ]
    simp only [Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, Quaternion.coe_mul_eq_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; simp only [h, R]; ring
end PrivateHelpers
/-! ### 1. Discrete surfaces of revolution and discrete isothermic cylinders (Section 4.2) -/
section DiscreteSurfacesOfRevolution

/-- Discrete surface of revolution `f_{m, n} = \mathbf{i} q_n + \mathbf{j} p_n e^{2\pi i m / M}`
in `\mathrm{Im}\,\mathbb{H}` (line 939 of `CLO_discTori.tex`). -/
noncomputable def surfaceOfRev (p q : ℤ → ℝ) (M : ℕ) (v : ℤ × ℤ) : ℍ :=
  (q v.2 : ℝ) • quatI + quatJ * (((p v.2 : ℂ) * circleExp M v.1 : ℂ) : ℍ)
theorem surfaceOfRev_def (p q : ℤ → ℝ) (M : ℕ) (v : ℤ × ℤ) :
    surfaceOfRev p q M v =
      (q v.2 : ℝ) • quatI + quatJ * (((p v.2 : ℂ) * circleExp M v.1 : ℂ) : ℍ) := by rfl
/-- Each `m`-curvature line of `surfaceOfRev` is a vertical translate of `discreteCircle`. -/
theorem surfaceOfRev_eq_add_discreteCircle (p q : ℤ → ℝ) (M : ℕ) (m n : ℤ) :
    surfaceOfRev p q M (m, n) = (q n : ℝ) • quatI + discreteCircle (p n) M m := by
  rw [surfaceOfRev_def, discreteCircle_def]
/-- Horizontal factorising function `\mu_{ij}` with `1 / \mu_{ij} = |1 - e^{2\pi i / M}|^2`
(line 952 of `CLO_discTori.tex`). -/
noncomputable def sorMuH (M : ℕ) : ℤ → ℝ := circlePol 1 M
theorem sorMuH_def (M : ℕ) (m : ℤ) : sorMuH M m = circlePol 1 M m := by rfl
@[simp] theorem sorMuH_inv (M : ℕ) (m : ℤ) : (sorMuH M m)⁻¹ = ‖(1 : ℂ) - circleExp M 1‖ ^ 2 := by
  rw [sorMuH_def, circlePol_inv, one_mul]
/-- Vertical factorising function `\mu_{i\ell}` for a discrete surface of revolution, with
`1 / \mu_{i\ell} = -((p_n - p_{n+1})^2 + (q_n - q_{n+1})^2) / (p_n p_{n+1})` (line 956). -/
noncomputable def sorMuV (p q : ℤ → ℝ) : ℤ → ℝ :=
  fun n ↦ -(p n * p (n + 1)) / ((p n - p (n + 1)) ^ 2 + (q n - q (n + 1)) ^ 2)
theorem sorMuV_def (p q : ℤ → ℝ) (n : ℤ) :
    sorMuV p q n = -(p n * p (n + 1)) / ((p n - p (n + 1)) ^ 2 + (q n - q (n + 1)) ^ 2) := by rfl
theorem sorMuV_inv (p q : ℤ → ℝ) (n : ℤ) :
    (sorMuV p q n)⁻¹ = -(((p n - p (n + 1)) ^ 2 + (q n - q (n + 1)) ^ 2) / (p n * p (n + 1))) := by
  rw [sorMuV_def, inv_div, div_neg]
/-- Every vertex of a discrete surface of revolution lies in `\mathrm{Im}\,\mathbb{H}`. -/
theorem surfaceOfRev_mem_imagSpace (p q : ℤ → ℝ) (M : ℕ) (v : ℤ × ℤ) :
    surfaceOfRev p q M v ∈ imagSpace := by rw [surfaceOfRev_def, mem_imagSpace_iff]; simp
/-- A discrete surface of revolution is `\rho M`-periodic in `m` for every `\rho`. -/
theorem surfaceOfRev_periodic_m (p q : ℤ → ℝ) (M ρ : ℕ) (m n : ℤ) :
    surfaceOfRev p q M (m + (ρ * M : ℕ), n) = surfaceOfRev p q M (m, n) := by
  simp only [surfaceOfRev_eq_add_discreteCircle, discreteCircle_periodic]
/-- A discrete surface of revolution has `M`-periodic `m`-curvature lines. -/
theorem surfaceOfRev_periodic_m_one (p q : ℤ → ℝ) (M : ℕ) (m n : ℤ) :
    surfaceOfRev p q M (m + (M : ℕ), n) = surfaceOfRev p q M (m, n) := by
  simpa using surfaceOfRev_periodic_m p q M 1 m n
/-- Horizontal difference of a discrete surface of revolution agrees with `discreteCircle`. -/
theorem surfaceOfRev_horiz_sub (p q : ℤ → ℝ) (M : ℕ) (m n : ℤ) :
    surfaceOfRev p q M (m, n) - surfaceOfRev p q M (m + 1, n) =
      discreteCircle (p n) M m - discreteCircle (p n) M (m + 1) := by
  rw [surfaceOfRev_eq_add_discreteCircle, surfaceOfRev_eq_add_discreteCircle]; abel
private lemma surfaceOfRev_vert_sub (p q : ℤ → ℝ) (M : ℕ) (m n : ℤ) :
    surfaceOfRev p q M (m, n) - surfaceOfRev p q M (m, n + 1) =
      ((((q n - q (n + 1) : ℝ) : ℂ) * Complex.I : ℂ) : ℍ) +
        quatJ * ((((p n - p (n + 1) : ℝ) : ℂ) * circleExp M m : ℂ) : ℍ) := by
  rw [surfaceOfRev_def, surfaceOfRev_def, quatI_mul_real_eq, sub_smul]; dsimp only
  rw [show ((((p n - p (n + 1) : ℝ) : ℂ) * circleExp M m : ℂ) : ℍ) =
      (((p n : ℂ) * circleExp M m : ℂ) : ℍ) - (((p (n + 1) : ℂ) * circleExp M m : ℂ) : ℍ) by
    rw [← coeComplex_sub]; congr 1; push_cast; ring, mul_sub]; abel
/-- Squared Euclidean length of a vertical edge of a discrete surface of revolution. -/
theorem surfaceOfRev_vert_sub_normSq (p q : ℤ → ℝ) (M : ℕ) (m n : ℤ) :
    (surfaceOfRev p q M (m, n) - surfaceOfRev p q M (m, n + 1)).normSq =
      (p n - p (n + 1)) ^ 2 + (q n - q (n + 1)) ^ 2 := by
  rw [surfaceOfRev_vert_sub, quat_normSq_split, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Complex.norm_I, norm_circleExp, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, add_comm]

/-- Exact cross-ratio factorization  for discrete surfaces of revolution
(line 944 of `CLO_discTori.tex`). -/
theorem surfaceOfRev_crossRatio {p q : ℤ → ℝ} {M : ℕ}
    (hpq : ∀ n, (p n - p (n + 1)) ^ 2 + (q n - q (n + 1)) ^ 2 ≠ 0) (m n : ℤ) :
    quatCrossRatio (surfaceOfRev p q M (m, n)) (surfaceOfRev p q M (m + 1, n))
        (surfaceOfRev p q M (m + 1, n + 1)) (surfaceOfRev p q M (m, n + 1)) =
      ((sorMuV p q n / sorMuH M m : ℝ) : ℍ) := by
  set dq : ℝ := q n - q (n + 1); set dp : ℝ := p n - p (n + 1); set D : ℝ := dp ^ 2 + dq ^ 2
  set em : ℂ := circleExp M m; set ω : ℂ := circleExp M 1
  set E : ℍ := ((0 : ℂ) : ℍ) + quatJ * (((em * (1 - ω) : ℂ) : ℍ))
  have hD : D ≠ 0 := hpq n; have hsem : star em = em⁻¹ := star_circleExp M m
  have hsω : star ω = ω⁻¹ := star_circleExp M 1
  have hem : em ≠ 0 := circleExp_ne_zero M m; have hω : ω ≠ 0 := circleExp_ne_zero M 1
  have hrow : ∀ j, surfaceOfRev p q M (m, j) - surfaceOfRev p q M (m + 1, j) = (p j : ℝ) • E :=
    fun j ↦ by
      rw [surfaceOfRev_horiz_sub, discreteCircle_sub, mul_assoc (p j : ℂ),
        Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, Quaternion.coe_mul_eq_smul,
        mul_smul_comm]; simp only [E, em, ω, Quaternion.coeComplex_zero, zero_add]
  have h_cd : surfaceOfRev p q M (m + 1, n + 1) - surfaceOfRev p q M (m, n + 1) =
      (-(p (n + 1) : ℝ)) • E := by rw [← neg_sub, hrow (n + 1), neg_smul]
  have h_bc_inv : (surfaceOfRev p q M (m + 1, n) - surfaceOfRev p q M (m + 1, n + 1))⁻¹ =
      -(D⁻¹ • ((((dq : ℂ) * Complex.I : ℂ) : ℍ) + quatJ * (((dp : ℂ) * (em * ω) : ℂ) : ℍ))) := by
    rw [inv_sub_eq_neg_div_normSq_of_pure (surfaceOfRev_mem_imagSpace p q M _)
      (surfaceOfRev_mem_imagSpace p q M _), surfaceOfRev_vert_sub_normSq, surfaceOfRev_vert_sub,
      circleExp_add]
  have h_da_inv : (surfaceOfRev p q M (m, n + 1) - surfaceOfRev p q M (m, n))⁻¹ =
      D⁻¹ • ((((dq : ℂ) * Complex.I : ℂ) : ℍ) + quatJ * (((dp : ℂ) * em : ℂ) : ℍ)) := by
    have hns_neg : (-(surfaceOfRev p q M (m, n) - surfaceOfRev p q M (m, n + 1))).normSq =
        (surfaceOfRev p q M (m, n) - surfaceOfRev p q M (m, n + 1)).normSq := by
      simp [Quaternion.normSq_def']; ring
    rw [inv_sub_eq_neg_div_normSq_of_pure (surfaceOfRev_mem_imagSpace p q M _)
      (surfaceOfRev_mem_imagSpace p q M _), ← neg_sub (surfaceOfRev p q M (m, n)), hns_neg,
      surfaceOfRev_vert_sub_normSq, surfaceOfRev_vert_sub, smul_neg, neg_neg]
  have hX : E * ((((dq : ℂ) * Complex.I : ℂ) : ℍ) + quatJ * (((dp : ℂ) * (em * ω) : ℂ) : ℍ)) =
      (((1 - ω) * (dp : ℂ) : ℂ) : ℍ) +
        quatJ * ((em * (1 - ω) * ((dq : ℂ) * Complex.I) : ℂ) : ℍ) := by
    rw [quat_mul_split]; congr 2
    · simp only [zero_mul, zero_sub, star_mul, star_sub, star_one]
      rw [hsem, hsω]; field_simp [hem, hω]; ring
    · simp only [star_zero, zero_mul, zero_add]
  have hY : E * ((((dq : ℂ) * Complex.I : ℂ) : ℍ) + quatJ * (((dp : ℂ) * em : ℂ) : ℍ)) =
      ((-((1 - star ω) * (dp : ℂ)) : ℂ) : ℍ) +
        quatJ * ((em * (1 - ω) * ((dq : ℂ) * Complex.I) : ℂ) : ℍ) := by
    rw [quat_mul_split]; congr 2
    · simp only [zero_mul, zero_sub, star_mul, star_sub, star_one]; rw [hsem]; field_simp [hem]
    · simp only [star_zero, zero_mul, zero_add]
  have hXY : ((((1 - ω) * (dp : ℂ) : ℂ) : ℍ) +
        quatJ * ((em * (1 - ω) * ((dq : ℂ) * Complex.I) : ℂ) : ℍ)) *
      (((-((1 - star ω) * (dp : ℂ)) : ℂ) : ℍ) +
        quatJ * ((em * (1 - ω) * ((dq : ℂ) * Complex.I) : ℂ) : ℍ)) =
      ((-(D * ‖(1 : ℂ) - ω‖ ^ 2) : ℝ) : ℍ) := by
    rw [quat_mul_split]
    have h1ω : (1 - ω) * (1 - star ω) = ((‖(1 : ℂ) - ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - star ω = star (1 - ω) by simp, Complex.star_def, Complex.mul_conj',
        Complex.ofReal_pow]
    have h0 : (1 - ω) * (dp : ℂ) * -((1 - star ω) * (dp : ℂ)) -
        star (em * (1 - ω) * ((dq : ℂ) * Complex.I)) * (em * (1 - ω) * ((dq : ℂ) * Complex.I)) =
        ((-(D * ‖(1 : ℂ) - ω‖ ^ 2) : ℝ) : ℂ) := by
      simp only [star_mul, star_sub, star_one, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I]
      calc _ = -((1 - ω) * (1 - star ω)) *
              ((dp : ℂ) ^ 2 + (star em * em) * (-Complex.I * Complex.I) * (dq : ℂ) ^ 2) := by
            simp only [Complex.star_def]; ring
        _ = _ := by
            rw [h1ω, hsem, inv_mul_cancel₀ hem, neg_mul Complex.I, Complex.I_mul_I, neg_neg,
              mul_one, one_mul]; simp only [D]; push_cast; ring
    have h1 : star ((1 - ω) * (dp : ℂ)) * (em * (1 - ω) * ((dq : ℂ) * Complex.I)) +
        em * (1 - ω) * ((dq : ℂ) * Complex.I) * -((1 - star ω) * (dp : ℂ)) = 0 := by
      simp only [star_mul, star_sub, star_one, Complex.star_def, Complex.conj_ofReal]; ring
    rw [h0, h1, Quaternion.coeComplex_zero, mul_zero, add_zero, Quaternion.coeComplex_coe]
  rw [quatCrossRatio_def, hrow n, h_bc_inv, h_cd, h_da_inv]
  simp only [mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, neg_smul]
  rw [← mul_assoc E ((((dq : ℂ) * Complex.I : ℂ) : ℍ) + quatJ * (((dp : ℂ) * (em * ω) : ℂ) : ℍ)),
    hX, hY, hXY]
  simp only [smul_neg, neg_neg, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, div_eq_mul_inv,
    sorMuH_inv, sorMuV_def]
  congr 1; dsimp only [D, dp, dq, ω]; field_simp [hD]

/-- Every non-degenerate discrete surface of revolution is discrete isothermic. -/
theorem surfaceOfRev_isDiscreteIsothermic {p q : ℤ → ℝ} {M : ℕ} (hM : 2 < M) (hp : ∀ n, p n ≠ 0)
    (hpq : ∀ n, (p n - p (n + 1)) ^ 2 + (q n - q (n + 1)) ^ 2 ≠ 0) :
    IsDiscreteIsothermic (surfaceOfRev p q M) (sorMuH M) (sorMuV p q) := by
  refine (isDiscreteIsothermic_iff _ _ _).2 ⟨fun m ↦ circlePol_ne_zero one_ne_zero hM m,
    fun n ↦ div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (hp n) (hp (n + 1)))) (hpq n),
    fun m n heq ↦ ?_, fun m n heq ↦ ?_, surfaceOfRev_crossRatio hpq⟩
  · have hsub := sub_eq_zero.mpr heq; rw [surfaceOfRev_horiz_sub] at hsub
    exact discreteCircle_step_ne (hp n) hM m (sub_eq_zero.mp hsub)
  · have hns := surfaceOfRev_vert_sub_normSq p q M m n; rw [heq, sub_self, map_zero] at hns
    exact hpq n hns.symm
/-- Constant translation of a periodic discrete polarised curve preserves resonance points
(WLOG reduction `q_{n₀} = 0`, line 958 of `CLO_discTori.tex`). -/
theorem isResonancePoint_const_add {f : ℤ → ℍ} {μ : ℤ → ℝ} {M : ℕ} {ν : ℝ}
    (hfM : f M = f 0) (c : ℍ) :
    IsResonancePoint (fun m ↦ c + f m) μ M ν ↔ IsResonancePoint f μ M ν := by
  rw [isResonancePoint_iff_monodromyMatD_scalar (congrArg (c + ·) hfM),
    isResonancePoint_iff_monodromyMatD_scalar hfM]
  have hD : ∀ m, curveConnD (fun k ↦ c + f k) μ ν m = curveConnD f μ ν m := fun m ↦ by
    simp only [curveConnD_def, add_sub_add_left_eq_sub]
  have hmono : ∀ n : ℕ, monodromyMatD (fun k ↦ c + f k) μ ν 0 n = monodromyMatD f μ ν 0 n := by
    intro n; induction n with
    | zero => rw [monodromyMatD_zero, monodromyMatD_zero]
    | succ k ih => rw [monodromyMatD_succ, monodromyMatD_succ, hD, ih]
  rw [hmono M]
/-- Every `m`-curvature line of `surfaceOfRev` has `nuRes 1 M ρ k` as a `\rho M`-resonance point. -/
theorem surfaceOfRev_mCurvatureLine_isResonancePoint {p q : ℤ → ℝ} {M ρ : ℕ} {k : ℤ}
    (hM : 2 < M) (hρ : 0 < ρ) {n₀ : ℤ} (hp0 : p n₀ ≠ 0)
    (hsin : Real.sin (k * Real.pi / (ρ * M)) ≠ 0)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) :
    IsResonancePoint (mCurvatureLine (surfaceOfRev p q M) n₀) (sorMuH M) (ρ * M)
      (nuRes 1 M ρ k) := by
  have hline : mCurvatureLine (surfaceOfRev p q M) n₀ =
      fun m ↦ (q n₀ : ℝ) • quatI + discreteCircle (p n₀) M m := by
    funext m; rw [mCurvatureLine_apply, surfaceOfRev_eq_add_discreteCircle]
  rw [hline, sorMuH, isResonancePoint_const_add
    (by simpa using discreteCircle_periodic (p n₀) M ρ 0)]
  exact (discreteCircle_isResonancePoint_iff hp0 one_ne_zero hM hρ).2 ⟨k, hsin, hcos, rfl⟩
/-- Discrete isothermic cylinder closure theorem (Section 4.2, lines 964–969 of
`CLO_discTori.tex`): every Darboux transform of a discrete surface of revolution at a resonance
parameter `nuRes 1 M ρ k` (nonzero and avoiding `sorMuV`) closes with period `\rho M` in `m`. -/
theorem surfaceOfRev_darboux_periodic {p q : ℤ → ℝ} {M ρ : ℕ} {k : ℤ} {fhat : ℤ × ℤ → ℍ}
    (hM : 2 < M) (hρ : 0 < ρ) (hp : ∀ n, p n ≠ 0)
    (hpq : ∀ n, (p n - p (n + 1)) ^ 2 + (q n - q (n + 1)) ^ 2 ≠ 0)
    (hsin : Real.sin (k * Real.pi / (ρ * M)) ≠ 0) (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0)
    (hν0 : nuRes 1 M ρ k ≠ 0) (hνv : ∀ n, nuRes 1 M ρ k ≠ sorMuV p q n)
    (hd : IsDarbouxTransform (surfaceOfRev p q M) fhat (sorMuH M) (sorMuV p q)
      (nuRes 1 M ρ k)) :
    ∀ m n, fhat (m + (ρ * M : ℕ), n) = fhat (m, n) :=
  monodromy_reduction_of_resonance_m (surfaceOfRev_isDiscreteIsothermic hM hp hpq)
    (surfaceOfRev_periodic_m p q M ρ) (fun _ ↦ by simp only [sorMuH_def, circlePol_def]) hd hν0
    (nuRes_ne_circlePol one_ne_zero hM hcos) hνv
    (surfaceOfRev_mCurvatureLine_isResonancePoint hM hρ (hp 0) hsin hcos)
/-- Every Darboux transform (at nonzero spectral parameter) of a discrete surface of revolution is
again a discrete isothermic surface in `ℍ` with `(sorMuH M, sorMuV p q)`. -/
theorem surfaceOfRev_darboux_isDiscreteIsothermic {p q : ℤ → ℝ} {M : ℕ} {ν : ℝ} {fhat : ℤ × ℤ → ℍ}
    (hM : 2 < M) (hp : ∀ n, p n ≠ 0)
    (hpq : ∀ n, (p n - p (n + 1)) ^ 2 + (q n - q (n + 1)) ^ 2 ≠ 0) (hν0 : ν ≠ 0)
    (hd : IsDarbouxTransform (surfaceOfRev p q M) fhat (sorMuH M) (sorMuV p q) ν) :
    IsDiscreteIsothermic fhat (sorMuH M) (sorMuV p q) :=
  isDarbouxTransform_isDiscreteIsothermic (surfaceOfRev_isDiscreteIsothermic hM hp hpq) hd hν0
end DiscreteSurfacesOfRevolution
/-! ### 2. Discrete circular cylinder and explicit isothermic bubbletons (Section 4.3) -/
section DiscreteCircularCylinder
/-- Discrete circular cylinder `f_{m, n} = \mathbf{i} q_n + \mathbf{j} e^{2\pi i m / M}`
(line 974 of `CLO_discTori.tex`). -/
noncomputable def circularCylinder (q : ℤ → ℝ) (M : ℕ) : ℤ × ℤ → ℍ := surfaceOfRev (fun _ ↦ 1) q M
theorem circularCylinder_def (q : ℤ → ℝ) (M : ℕ) :
    circularCylinder q M = surfaceOfRev (fun _ ↦ 1) q M := by rfl
theorem circularCylinder_apply (q : ℤ → ℝ) (M : ℕ) (m n : ℤ) :
    circularCylinder q M (m, n) = (q n : ℝ) • quatI + quatJ * ((circleExp M m : ℂ) : ℍ) := by
  simp [circularCylinder, surfaceOfRev]
/-- Every vertex of a discrete circular cylinder lies in `\mathrm{Im}\,\mathbb{H}`. -/
theorem circularCylinder_mem_imagSpace (q : ℤ → ℝ) (M : ℕ) (v : ℤ × ℤ) :
    circularCylinder q M v ∈ imagSpace := surfaceOfRev_mem_imagSpace _ q M v
/-- Periodicity of `circularCylinder` in the `m`-direction. -/
theorem circularCylinder_periodic_m (q : ℤ → ℝ) (M ρ : ℕ) (m n : ℤ) :
    circularCylinder q M (m + (ρ * M : ℕ), n) = circularCylinder q M (m, n) :=
  surfaceOfRev_periodic_m _ q M ρ m n
/-- Vertical factorising function `\mu_{i\ell} = -(q_n - q_{n+1})^{-2}` for a discrete circular
cylinder (line 982 of `CLO_discTori.tex`). -/
noncomputable def cylMuV (q : ℤ → ℝ) : ℤ → ℝ := fun n ↦ -((q n - q (n + 1)) ^ 2)⁻¹
theorem cylMuV_def (q : ℤ → ℝ) (n : ℤ) : cylMuV q n = -((q n - q (n + 1)) ^ 2)⁻¹ := by rfl
@[simp] theorem cylMuV_inv (q : ℤ → ℝ) (n : ℤ) : (cylMuV q n)⁻¹ = -((q n - q (n + 1)) ^ 2) := by
  rw [cylMuV_def, inv_neg, inv_inv]
/-- Agreement of `sorMuV` at unit radius with `cylMuV`. -/
theorem sorMuV_one_eq_cylMuV (q : ℤ → ℝ) : sorMuV (fun _ ↦ 1) q = cylMuV q := by
  funext n; simp [sorMuV, cylMuV, div_eq_mul_inv]
/-- Every discrete circular cylinder with `M > 2` and distinct consecutive heights is isothermic. -/
theorem circularCylinder_isDiscreteIsothermic {q : ℤ → ℝ} {M : ℕ} (hM : 2 < M)
    (hq : ∀ n, q n ≠ q (n + 1)) :
    IsDiscreteIsothermic (circularCylinder q M) (sorMuH M) (cylMuV q) := by
  rw [circularCylinder_def, ← sorMuV_one_eq_cylMuV]
  exact surfaceOfRev_isDiscreteIsothermic hM (fun _ ↦ one_ne_zero)
    (fun n ↦ by simpa using pow_ne_zero 2 (sub_ne_zero.mpr (hq n)))
/-- Every Darboux transform of a discrete circular cylinder at a resonance point closes with
period `\rho M` in `m`. -/
theorem circularCylinder_darboux_periodic {q : ℤ → ℝ} {M ρ : ℕ} {k : ℤ} {fhat : ℤ × ℤ → ℍ}
    (hM : 2 < M) (hρ : 0 < ρ) (hq : ∀ n, q n ≠ q (n + 1))
    (hsin : Real.sin (k * Real.pi / (ρ * M)) ≠ 0) (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0)
    (hν0 : nuRes 1 M ρ k ≠ 0) (hνv : ∀ n, nuRes 1 M ρ k ≠ cylMuV q n)
    (hd : IsDarbouxTransform (circularCylinder q M) fhat (sorMuH M) (cylMuV q) (nuRes 1 M ρ k)) :
    ∀ m n, fhat (m + (ρ * M : ℕ), n) = fhat (m, n) := by
  rw [circularCylinder_def, ← sorMuV_one_eq_cylMuV] at hd; rw [← sorMuV_one_eq_cylMuV] at hνv
  exact surfaceOfRev_darboux_periodic hM hρ (fun _ ↦ one_ne_zero)
    (fun n ↦ by simpa using pow_ne_zero 2 (sub_ne_zero.mpr (hq n))) hsin hcos hν0 hνv hd
/-- Every Darboux transform (at nonzero spectral parameter) of a discrete circular cylinder is a
discrete isothermic surface in `ℍ` with `(sorMuH M, cylMuV q)`. -/
theorem circularCylinder_darboux_isDiscreteIsothermic {q : ℤ → ℝ} {M : ℕ} {ν : ℝ}
    {fhat : ℤ × ℤ → ℍ} (hM : 2 < M) (hq : ∀ n, q n ≠ q (n + 1)) (hν0 : ν ≠ 0)
    (hd : IsDarbouxTransform (circularCylinder q M) fhat (sorMuH M) (cylMuV q) ν) :
    IsDiscreteIsothermic fhat (sorMuH M) (cylMuV q) :=
  isDarbouxTransform_isDiscreteIsothermic (circularCylinder_isDiscreteIsothermic hM hq) hd hν0
/-- For uniform vertical spacing `q_n = n / N` (`N ≠ 0`), `cylMuV` is constant `-N^2`. -/
theorem cylMuV_uniform {N : ℤ} (hN : N ≠ 0) (n : ℤ) :
    cylMuV (fun j ↦ (j : ℝ) / N) n = -((N : ℝ) ^ 2) := by
  have hN' : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  rw [cylMuV_def, show (n : ℝ) / N - ((n + 1 : ℤ) : ℝ) / N = -(1 / (N : ℝ)) by
    push_cast; field_simp [hN']; ring, neg_sq, one_div, inv_pow, inv_inv]
/-- Auxiliary `m`-dependent quaternion amplitude `\gamma_m^+` (lines 1050, 1054). -/
noncomputable def cylGammaPlus (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) : ℍ :=
  (1 / 2 : ℝ) • (circleSolA M ρ k cPlus cMinus m -
    ((Real.sqrt (-nuRes 1 M ρ k))⁻¹ : ℝ) • (quatI * circleSolB 1 M ρ k cPlus cMinus m))
theorem cylGammaPlus_def (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    cylGammaPlus M ρ k cPlus cMinus m = (1 / 2 : ℝ) • (circleSolA M ρ k cPlus cMinus m -
      ((Real.sqrt (-nuRes 1 M ρ k))⁻¹ : ℝ) • (quatI * circleSolB 1 M ρ k cPlus cMinus m)) := by rfl
/-- Auxiliary `m`-dependent quaternion amplitude `\gamma_m^-` (lines 1050, 1054). -/
noncomputable def cylGammaMinus (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) : ℍ :=
  (1 / 2 : ℝ) • (circleSolA M ρ k cPlus cMinus m +
    ((Real.sqrt (-nuRes 1 M ρ k))⁻¹ : ℝ) • (quatI * circleSolB 1 M ρ k cPlus cMinus m))
theorem cylGammaMinus_def (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    cylGammaMinus M ρ k cPlus cMinus m = (1 / 2 : ℝ) • (circleSolA M ρ k cPlus cMinus m +
      ((Real.sqrt (-nuRes 1 M ρ k))⁻¹ : ℝ) • (quatI * circleSolB 1 M ρ k cPlus cMinus m)) := by rfl
private lemma cylGamma_beta_term (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    ((Real.sqrt (-nuRes 1 M ρ k))⁻¹ : ℝ) • (quatI * circleSolB 1 M ρ k cPlus cMinus m) =
      (((Complex.exp (-(Real.pi * Complex.I / M)) *
        ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ) *
      (((2 * Real.sqrt (-nuRes 1 M ρ k) * Real.sin (Real.pi / M) *
        Real.cos (k * Real.pi / (ρ * M)))⁻¹ : ℝ) • (quatI * circleBeta M ρ k cPlus cMinus m)) := by
  rw [circleSolB_def, Quaternion.coe_mul_eq_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← mul_assoc quatI, quatI_mul_coeComplex, mul_assoc _ quatI, mul_smul_comm]
  congr 1; simp only [← mul_inv]; congr 1; ring
/-- Explicit expression of `\gamma_m^+` in terms of `circleAlpha` and `circleBeta` (line 1054). -/
theorem cylGammaPlus_eq_alpha_beta (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    cylGammaPlus M ρ k cPlus cMinus m = (1 / 2 : ℝ) •
      ((((Complex.exp (-(Real.pi * Complex.I / M)) *
          ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ) *
        (circleAlpha M ρ k cPlus cMinus m -
          ((2 * Real.sqrt (-nuRes 1 M ρ k) * Real.sin (Real.pi / M) *
            Real.cos (k * Real.pi / (ρ * M)))⁻¹ : ℝ) •
            (quatI * circleBeta M ρ k cPlus cMinus m))) := by
  rw [cylGammaPlus_def, circleSolA_def, cylGamma_beta_term, ← mul_sub]
/-- Explicit expression of `\gamma_m^-` in terms of `circleAlpha` and `circleBeta` (line 1054). -/
theorem cylGammaMinus_eq_alpha_beta (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    cylGammaMinus M ρ k cPlus cMinus m = (1 / 2 : ℝ) •
      ((((Complex.exp (-(Real.pi * Complex.I / M)) *
          ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ) *
        (circleAlpha M ρ k cPlus cMinus m +
          ((2 * Real.sqrt (-nuRes 1 M ρ k) * Real.sin (Real.pi / M) *
            Real.cos (k * Real.pi / (ρ * M)))⁻¹ : ℝ) •
            (quatI * circleBeta M ρ k cPlus cMinus m))) := by
  rw [cylGammaMinus_def, circleSolA_def, cylGamma_beta_term, ← mul_add]
/-- Explicit linearized Riccati solution `a_{m, n}` on the uniform circular cylinder (line 1037). -/
noncomputable def cylSolA (M ρ : ℕ) (k N : ℤ) (cPlus cMinus : ℍ) (v : ℤ × ℤ) : ℍ :=
  ((1 + Real.sqrt (-nuRes 1 M ρ k) / N) ^ v.2 : ℝ) • cylGammaPlus M ρ k cPlus cMinus v.1 +
    ((1 - Real.sqrt (-nuRes 1 M ρ k) / N) ^ v.2 : ℝ) • cylGammaMinus M ρ k cPlus cMinus v.1
theorem cylSolA_def (M ρ : ℕ) (k N : ℤ) (cPlus cMinus : ℍ) (v : ℤ × ℤ) :
    cylSolA M ρ k N cPlus cMinus v =
      ((1 + Real.sqrt (-nuRes 1 M ρ k) / N) ^ v.2 : ℝ) • cylGammaPlus M ρ k cPlus cMinus v.1 +
        ((1 - Real.sqrt (-nuRes 1 M ρ k) / N) ^ v.2 : ℝ) •
          cylGammaMinus M ρ k cPlus cMinus v.1 := by rfl
/-- Explicit linearized Riccati solution `b_{m, n}` on the uniform circular cylinder (line 1042). -/
noncomputable def cylSolB (M ρ : ℕ) (k N : ℤ) (cPlus cMinus : ℍ) (v : ℤ × ℤ) : ℍ :=
  Real.sqrt (-nuRes 1 M ρ k) •
    (quatI * (((1 + Real.sqrt (-nuRes 1 M ρ k) / N) ^ v.2 : ℝ) •
        cylGammaPlus M ρ k cPlus cMinus v.1 -
      ((1 - Real.sqrt (-nuRes 1 M ρ k) / N) ^ v.2 : ℝ) • cylGammaMinus M ρ k cPlus cMinus v.1))
theorem cylSolB_def (M ρ : ℕ) (k N : ℤ) (cPlus cMinus : ℍ) (v : ℤ × ℤ) :
    cylSolB M ρ k N cPlus cMinus v = Real.sqrt (-nuRes 1 M ρ k) •
      (quatI * (((1 + Real.sqrt (-nuRes 1 M ρ k) / N) ^ v.2 : ℝ) •
          cylGammaPlus M ρ k cPlus cMinus v.1 -
        ((1 - Real.sqrt (-nuRes 1 M ρ k) / N) ^ v.2 : ℝ) •
          cylGammaMinus M ρ k cPlus cMinus v.1)) := by rfl
/-- Closed-form Darboux transform `\hat{f}_{m, n} = f_{m, n} + a_{m, n} b_{m, n}^{-1}`
(line 1058 of `CLO_discTori.tex`). -/
noncomputable def cylDarboux (M ρ : ℕ) (k N : ℤ) (cPlus cMinus : ℍ) (v : ℤ × ℤ) : ℍ :=
  circularCylinder (fun n ↦ (n : ℝ) / N) M v +
    cylSolA M ρ k N cPlus cMinus v * (cylSolB M ρ k N cPlus cMinus v)⁻¹
theorem cylDarboux_def (M ρ : ℕ) (k N : ℤ) (cPlus cMinus : ℍ) (v : ℤ × ℤ) :
    cylDarboux M ρ k N cPlus cMinus v = circularCylinder (fun n ↦ (n : ℝ) / N) M v +
      cylSolA M ρ k N cPlus cMinus v * (cylSolB M ρ k N cPlus cMinus v)⁻¹ := by rfl
/-- At `n = 0`, `cylSolA` restricts to `circleSolA` (, line 1046). -/
theorem cylSolA_zero_eq (M ρ : ℕ) (k N : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    cylSolA M ρ k N cPlus cMinus (m, 0) = circleSolA M ρ k cPlus cMinus m := by
  simp only [cylSolA_def, cylGammaPlus_def, cylGammaMinus_def, zpow_zero, one_smul, ← smul_add]
  rw [show circleSolA M ρ k cPlus cMinus m -
        ((Real.sqrt (-nuRes 1 M ρ k))⁻¹ : ℝ) • (quatI * circleSolB 1 M ρ k cPlus cMinus m) +
      (circleSolA M ρ k cPlus cMinus m +
        ((Real.sqrt (-nuRes 1 M ρ k))⁻¹ : ℝ) • (quatI * circleSolB 1 M ρ k cPlus cMinus m)) =
      (2 : ℝ) • circleSolA M ρ k cPlus cMinus m by rw [two_smul]; abel, smul_smul]; norm_num
/-- At `n = 0`, `cylSolB` restricts to `circleSolB` for `\nu < 0`. -/
theorem cylSolB_zero_eq {M ρ : ℕ} {k : ℤ} (hν : nuRes 1 M ρ k < 0)
    (N : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    cylSolB M ρ k N cPlus cMinus (m, 0) = circleSolB 1 M ρ k cPlus cMinus m := by
  have hs : Real.sqrt (-nuRes 1 M ρ k) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [cylSolB_def, cylGammaPlus_def, cylGammaMinus_def, zpow_zero, one_smul, ← smul_sub]
  rw [show circleSolA M ρ k cPlus cMinus m -
        ((Real.sqrt (-nuRes 1 M ρ k))⁻¹ : ℝ) • (quatI * circleSolB 1 M ρ k cPlus cMinus m) -
      (circleSolA M ρ k cPlus cMinus m +
        ((Real.sqrt (-nuRes 1 M ρ k))⁻¹ : ℝ) • (quatI * circleSolB 1 M ρ k cPlus cMinus m)) =
      -((2 * (Real.sqrt (-nuRes 1 M ρ k))⁻¹ : ℝ) •
        (quatI * circleSolB 1 M ρ k cPlus cMinus m)) by rw [mul_smul, two_smul]; abel]
  simp only [smul_neg, mul_neg, mul_smul_comm, ← mul_assoc quatI quatI, quatI_sq, neg_one_mul,
    neg_neg, smul_smul]
  rw [show Real.sqrt (-nuRes 1 M ρ k) * ((1 / 2 : ℝ) * (2 * (Real.sqrt (-nuRes 1 M ρ k))⁻¹)) = 1
    by field_simp [hs], one_smul]
/-- At `n = 0`, `cylDarboux` reduces to `circleDarboux`. -/
theorem cylDarboux_zero_eq {M ρ : ℕ} {k : ℤ} (hM : 2 < M)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes 1 M ρ k < 0)
    (N : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    cylDarboux M ρ k N cPlus cMinus (m, 0) = circleDarboux 1 M ρ k cPlus cMinus m := by
  rw [cylDarboux_def, cylSolA_zero_eq, cylSolB_zero_eq hν, circularCylinder_def,
    surfaceOfRev_eq_add_discreteCircle]
  simp only [Int.cast_zero, zero_div, zero_smul, zero_add]
  exact circleDarboux_eq_add_mul_inv hM hcos cPlus cMinus m
/-- Second-order vertical recurrence `a_{m, n+2} - 2 a_{m, n+1} + (1 + \nu/N^2) a_{m, n} = 0`
(line 1033 of `CLO_discTori.tex`). -/
theorem cylSolA_vert_recurrence {M ρ : ℕ} {k N : ℤ} (hN : N ≠ 0) (hν : nuRes 1 M ρ k < 0)
    (hνN : nuRes 1 M ρ k ≠ -((N : ℝ) ^ 2)) (cPlus cMinus : ℍ) (m n : ℤ) :
    cylSolA M ρ k N cPlus cMinus (m, n + 2) - (2 : ℝ) • cylSolA M ρ k N cPlus cMinus (m, n + 1) +
      (1 + nuRes 1 M ρ k / (N : ℝ) ^ 2) • cylSolA M ρ k N cPlus cMinus (m, n) = 0 := by
  obtain ⟨_, hprod, hrp, hrm⟩ := cylSol_vert_roots hN hν hνN
  rw [cylSolA_def, cylSolA_def, cylSolA_def]; dsimp only
  set s := Real.sqrt (-nuRes 1 M ρ k); set c := 1 + nuRes 1 M ρ k / (N : ℝ) ^ 2
  rw [zpow_add₀ hrp, zpow_add₀ hrm, zpow_add₀ hrp, zpow_add₀ hrm, zpow_two, zpow_two, zpow_one,
    zpow_one, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_add_sub_smul_add,
    add_add_add_comm, ← add_smul, ← add_smul]
  rw [show (1 + s / (N : ℝ)) ^ n * ((1 + s / (N : ℝ)) * (1 + s / (N : ℝ))) -
        2 * ((1 + s / (N : ℝ)) ^ n * (1 + s / (N : ℝ))) + c * (1 + s / (N : ℝ)) ^ n = 0 by
      linear_combination (1 + s / (N : ℝ)) ^ n * hprod.symm,
    show (1 - s / (N : ℝ)) ^ n * ((1 - s / (N : ℝ)) * (1 - s / (N : ℝ))) -
        2 * ((1 - s / (N : ℝ)) ^ n * (1 - s / (N : ℝ))) + c * (1 - s / (N : ℝ)) ^ n = 0 by
      linear_combination (1 - s / (N : ℝ)) ^ n * hprod.symm, zero_smul, zero_smul, add_zero]
private lemma cylGamma_horiz_diff {M ρ : ℕ} {k : ℤ} (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes 1 M ρ k < 0)
    (cPlus cMinus : ℍ) (m : ℤ) :
    cylGammaPlus M ρ k cPlus cMinus m - cylGammaPlus M ρ k cPlus cMinus (m + 1) =
        -((discreteCircle 1 M m - discreteCircle 1 M (m + 1)) *
          (Real.sqrt (-nuRes 1 M ρ k) • (quatI * cylGammaPlus M ρ k cPlus cMinus m))) ∧
      cylGammaMinus M ρ k cPlus cMinus m - cylGammaMinus M ρ k cPlus cMinus (m + 1) =
        (discreteCircle 1 M m - discreteCircle 1 M (m + 1)) *
          (Real.sqrt (-nuRes 1 M ρ k) • (quatI * cylGammaMinus M ρ k cPlus cMinus m)) := by
  obtain ⟨ha, hb⟩ := (isLinearizedRiccati_iff _ _ _ _ _).1
    (circleSolA_circleSolB_isLinearizedRiccati one_ne_zero one_ne_zero hM hρ hcos cPlus cMinus) m
  rw [discreteCircle_one_curveDualForm hM m, mul_neg, neg_mul, neg_neg] at hb
  set df := discreteCircle 1 M m - discreteCircle 1 M (m + 1); set s := Real.sqrt (-nuRes 1 M ρ k)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hs2 : s ^ 2 = -nuRes 1 M ρ k := Real.sq_sqrt (by linarith)
  have hdf_anti : quatI * df = -(df * quatI) := by
    simp only [df, discreteCircle_sub]; exact quatI_mul_quatJ_coeComplex _
  have h1 : s • (quatI * cylGammaPlus M ρ k cPlus cMinus m) = (1 / 2 : ℝ) •
      (s • (quatI * circleSolA M ρ k cPlus cMinus m) + circleSolB 1 M ρ k cPlus cMinus m) := by
    rw [cylGammaPlus_def, mul_smul_comm, mul_sub, mul_smul_comm, ← mul_assoc quatI quatI,
      quatI_sq, neg_one_mul, smul_neg, sub_neg_eq_add, smul_comm s (1 / 2 : ℝ), smul_add,
      smul_smul, mul_inv_cancel₀ hs0, one_smul]
  have h2 : s • (quatI * cylGammaMinus M ρ k cPlus cMinus m) = (1 / 2 : ℝ) •
      (s • (quatI * circleSolA M ρ k cPlus cMinus m) - circleSolB 1 M ρ k cPlus cMinus m) := by
    rw [cylGammaMinus_def, mul_smul_comm, mul_add, mul_smul_comm, ← mul_assoc quatI quatI,
      quatI_sq, neg_one_mul, smul_neg, ← sub_eq_add_neg, smul_comm s (1 / 2 : ℝ), smul_sub,
      smul_smul, mul_inv_cancel₀ hs0, one_smul]
  have hbi : s⁻¹ • (quatI * (circleSolB 1 M ρ k cPlus cMinus m -
      circleSolB 1 M ρ k cPlus cMinus (m + 1))) =
      s • (df * (quatI * circleSolA M ρ k cPlus cMinus m)) := by
    rw [hb, mul_assoc (nuRes 1 M ρ k : ℍ), Quaternion.coe_mul_eq_smul, mul_smul_comm, smul_smul,
      show s⁻¹ * nuRes 1 M ρ k = -s by
        rw [show nuRes 1 M ρ k = -(s ^ 2) by linarith]; field_simp [hs0],
      ← mul_assoc quatI df, hdf_anti, neg_mul, smul_neg, neg_smul, neg_neg, mul_assoc]
  exact ⟨by rw [h1, cylGammaPlus_def, cylGammaPlus_def, ← smul_sub, ← sub_sub_sub_comm, ← smul_sub,
      ← mul_sub, ha, hbi, mul_smul_comm, mul_add, mul_smul_comm, ← smul_neg]; congr 1; abel,
    by rw [h2, cylGammaMinus_def, cylGammaMinus_def, ← smul_sub, ← sub_add_sub_comm, ← smul_sub,
      ← mul_sub, ha, hbi, mul_smul_comm, mul_sub, mul_smul_comm]; congr 1; abel⟩
/-- `(cylSolA, cylSolB)` solves the horizontal linearized Riccati system on every `m`-line. -/
theorem cylSolA_cylSolB_horiz_riccati {M ρ : ℕ} {k N : ℤ} (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes 1 M ρ k < 0)
    (cPlus cMinus : ℍ) (n : ℤ) :
    IsLinearizedRiccati (mCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) n)
      (sorMuH M) (nuRes 1 M ρ k) (fun m ↦ cylSolA M ρ k N cPlus cMinus (m, n))
      (fun m ↦ cylSolB M ρ k N cPlus cMinus (m, n)) := by
  refine (isLinearizedRiccati_iff _ _ _ _ _).2 fun m ↦ ?_
  have hdf : mCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) n m -
      mCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) n (m + 1) =
      discreteCircle 1 M m - discreteCircle 1 M (m + 1) := by
    rw [mCurvatureLine_apply, mCurvatureLine_apply, circularCylinder_def, surfaceOfRev_horiz_sub]
  have hdual : curveDualForm (mCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) n)
      (sorMuH M) m = -(discreteCircle 1 M m - discreteCircle 1 M (m + 1)) := by
    rw [curveDualForm_def, hdf, sorMuH_def, ← curveDualForm_def,
      discreteCircle_one_curveDualForm hM m]
  obtain ⟨hgp, hgm⟩ := cylGamma_horiz_diff hM hρ hcos hν cPlus cMinus m
  set df := discreteCircle 1 M m - discreteCircle 1 M (m + 1)
  have hs2 : Real.sqrt (-nuRes 1 M ρ k) ^ 2 = -nuRes 1 M ρ k := Real.sq_sqrt (by linarith)
  have hstep : ∀ x : ℍ, quatI * (df * (quatI * x)) = df * x := fun x ↦ by
    have hdf_anti : quatI * df = -(df * quatI) := by
      simp only [df, discreteCircle_sub]; exact quatI_mul_quatJ_coeComplex _
    rw [← mul_assoc quatI df, hdf_anti, neg_mul, mul_assoc df, ← mul_assoc quatI quatI, quatI_sq,
      neg_one_mul, mul_neg, neg_neg]
  constructor
  · rw [hdf, cylSolA_def, cylSolA_def, cylSolB_def]; dsimp only
    rw [← sub_add_sub_comm, ← smul_sub, ← smul_sub, hgp, hgm]
    simp only [mul_sub, mul_smul_comm, smul_neg, smul_sub, smul_smul,
      mul_comm (Real.sqrt (-nuRes 1 M ρ k))]; abel
  · rw [hdual, cylSolB_def, cylSolB_def, cylSolA_def, mul_neg, neg_mul, neg_neg,
      Quaternion.coe_mul_eq_smul, smul_mul_assoc]; dsimp only
    rw [← smul_sub, ← mul_sub, ← sub_sub_sub_comm, ← smul_sub, ← smul_sub, hgp, hgm,
      mul_sub, mul_smul_comm, mul_smul_comm, mul_neg, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      mul_smul_comm, hstep, hstep, smul_sub, smul_smul, smul_smul, smul_neg, smul_smul, smul_smul,
      sub_eq_add_neg, ← neg_smul, ← neg_smul, mul_add, mul_smul_comm, mul_smul_comm, smul_add,
      smul_smul, smul_smul]
    congr 1
    · congr 1; linear_combination -((1 + Real.sqrt (-nuRes 1 M ρ k) / (N : ℝ)) ^ n) * hs2
    · congr 1; linear_combination -((1 - Real.sqrt (-nuRes 1 M ρ k) / (N : ℝ)) ^ n) * hs2
/-- `(cylSolA, cylSolB)` solves the vertical linearized Riccati system on every `n`-line. -/
theorem cylSolA_cylSolB_vert_riccati {M ρ : ℕ} {k N : ℤ} (hN : N ≠ 0) (hν : nuRes 1 M ρ k < 0)
    (hνN : nuRes 1 M ρ k ≠ -((N : ℝ) ^ 2)) (cPlus cMinus : ℍ) (m : ℤ) :
    IsLinearizedRiccati (nCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) m)
      (cylMuV (fun j ↦ (j : ℝ) / N)) (nuRes 1 M ρ k)
      (fun n ↦ cylSolA M ρ k N cPlus cMinus (m, n))
      (fun n ↦ cylSolB M ρ k N cPlus cMinus (m, n)) := by
  obtain ⟨hs2, _, hrp, hrm⟩ := cylSol_vert_roots hN hν hνN
  have hN' : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  refine (isLinearizedRiccati_iff _ _ _ _ _).2 fun n ↦ ?_
  have hdf : nCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) m n -
      nCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) m (n + 1) =
      (-(N : ℝ)⁻¹ : ℝ) • quatI := by
    rw [nCurvatureLine_apply, nCurvatureLine_apply, circularCylinder_apply, circularCylinder_apply,
      show (((n : ℝ) / (N : ℝ)) • quatI + quatJ * ((circleExp M m : ℂ) : ℍ)) -
          ((((n + 1 : ℤ) : ℝ) / (N : ℝ)) • quatI + quatJ * ((circleExp M m : ℂ) : ℍ)) =
        ((n : ℝ) / (N : ℝ) - ((n + 1 : ℤ) : ℝ) / (N : ℝ)) • quatI by rw [sub_smul]; abel]
    congr 1; push_cast; field_simp [hN']; ring
  have hdual : curveDualForm (nCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) m)
      (cylMuV (fun j ↦ (j : ℝ) / N)) n = (-(N : ℝ)⁻¹ : ℝ) • quatI := by
    rw [curveDualForm_def, hdf, cylMuV_uniform hN, quat_smul_inv,
      inv_eq_neg_div_normSq_of_pure quatI_mem_imagSpace, quatI_normSq, inv_one, one_smul]
    simp only [inv_neg, inv_inv, smul_neg, neg_mul, neg_smul, neg_neg, smul_smul]
    congr 2; field_simp [hN']
  constructor
  · rw [hdf, cylSolA_def, cylSolA_def, cylSolB_def]; dsimp only
    rw [zpow_add_one₀ hrp, zpow_add_one₀ hrm, smul_add_sub_smul_add, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc quatI quatI, quatI_sq, neg_one_mul, smul_neg, smul_neg, neg_neg, smul_smul,
      neg_mul, neg_smul, smul_sub, smul_smul, smul_smul, neg_sub, sub_eq_add_neg, add_comm]
    simp only [sub_eq_add_neg, ← neg_smul]; congr 1 <;> (congr 1; ring)
  · rw [hdual, cylSolB_def, cylSolB_def, cylSolA_def]; dsimp only
    rw [zpow_add_one₀ hrp, zpow_add_one₀ hrm, ← smul_sub, ← mul_sub, smul_sub_sub_smul_sub,
      Quaternion.coe_mul_eq_smul, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_neg, neg_smul,
      neg_neg, mul_add quatI, mul_sub quatI, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      mul_smul_comm, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
      sub_eq_add_neg, ← neg_smul]
    set s0 := Real.sqrt (-nuRes 1 M ρ k)
    congr 1
    · congr 1; linear_combination -(((1 + s0 / (N : ℝ)) ^ n * (N : ℝ)⁻¹)) * hs2
    · congr 1; linear_combination -(((1 - s0 / (N : ℝ)) ^ n * (N : ℝ)⁻¹)) * hs2
/-- Whenever `cylSolA` and `cylSolB` are nowhere vanishing and `\nu < 0` avoids `-N^2`,
`cylDarboux` is a Darboux transform of the uniform discrete circular cylinder. -/
theorem cylDarboux_isDarbouxTransform {M ρ : ℕ} {k N : ℤ} (hM : 2 < M) (hρ : 0 < ρ) (hN : N ≠ 0)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes 1 M ρ k < 0)
    (hνN : nuRes 1 M ρ k ≠ -((N : ℝ) ^ 2)) {cPlus cMinus : ℍ}
    (ha : ∀ m n, cylSolA M ρ k N cPlus cMinus (m, n) ≠ 0)
    (hb : ∀ m n, cylSolB M ρ k N cPlus cMinus (m, n) ≠ 0) :
    IsDarbouxTransform (circularCylinder (fun j ↦ (j : ℝ) / N) M)
      (cylDarboux M ρ k N cPlus cMinus) (sorMuH M) (cylMuV (fun j ↦ (j : ℝ) / N))
      (nuRes 1 M ρ k) := by
  have hiso := circularCylinder_isDiscreteIsothermic hM (uniform_step_ne hN)
  have hhoriz : ∀ n, IsCurveDarbouxPair
      (mCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) n)
      (mCurvatureLine (cylDarboux M ρ k N cPlus cMinus) n) (sorMuH M) (nuRes 1 M ρ k) := fun n ↦ by
    have h := isLinearizedRiccati_darboux (mCurvatureLine_isPolarisedCurve hiso n)
      (cylSolA_cylSolB_horiz_riccati hM hρ hcos hν cPlus cMinus n) hν.ne
      (nuRes_ne_circlePol one_ne_zero hM hcos) (fun m ↦ ha m n) (fun m ↦ hb m n)
    rwa [show (fun m ↦ mCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) n m +
        cylSolA M ρ k N cPlus cMinus (m, n) * (cylSolB M ρ k N cPlus cMinus (m, n))⁻¹) =
        mCurvatureLine (cylDarboux M ρ k N cPlus cMinus) n by
      funext m; rw [mCurvatureLine_apply, mCurvatureLine_apply, cylDarboux_def]] at h
  have hvert : ∀ m, IsCurveDarbouxPair
      (nCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) m)
      (nCurvatureLine (cylDarboux M ρ k N cPlus cMinus) m)
      (cylMuV (fun j ↦ (j : ℝ) / N)) (nuRes 1 M ρ k) := fun m ↦ by
    have h := isLinearizedRiccati_darboux (nCurvatureLine_isPolarisedCurve hiso m)
      (cylSolA_cylSolB_vert_riccati hN hν hνN cPlus cMinus m) hν.ne
      (fun n ↦ by rw [cylMuV_uniform hN]; exact hνN) (fun n ↦ ha m n) (fun n ↦ hb m n)
    rwa [show (fun n ↦ nCurvatureLine (circularCylinder (fun j ↦ (j : ℝ) / N) M) m n +
        cylSolA M ρ k N cPlus cMinus (m, n) * (cylSolB M ρ k N cPlus cMinus (m, n))⁻¹) =
        nCurvatureLine (cylDarboux M ρ k N cPlus cMinus) m by
      funext n; rw [nCurvatureLine_apply, nCurvatureLine_apply, cylDarboux_def]] at h
  refine (isDarbouxTransform_iff _ _ _ _ _).2 ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_,
    fun m n ↦ ?_, fun m n ↦ ?_⟩
  · simpa only [mCurvatureLine_apply] using ((isCurveDarbouxPair_iff _ _ _ _).1 (hhoriz n)).1 m
  · simpa only [mCurvatureLine_apply] using ((isCurveDarbouxPair_iff _ _ _ _).1 (hhoriz n)).2.1 m
  · simpa only [nCurvatureLine_apply] using ((isCurveDarbouxPair_iff _ _ _ _).1 (hvert m)).2.1 n
  · simpa only [mCurvatureLine_apply] using ((isCurveDarbouxPair_iff _ _ _ _).1 (hhoriz n)).2.2 m
  · simpa only [nCurvatureLine_apply] using ((isCurveDarbouxPair_iff _ _ _ _).1 (hvert m)).2.2 n
/-- Whenever `cylSolA` and `cylSolB` are nowhere vanishing and `\nu < 0` avoids `-N^2`,
`cylDarboux` is a discrete isothermic surface in `ℍ` with `(sorMuH M, cylMuV (· / N))`. -/
theorem cylDarboux_isDiscreteIsothermic {M ρ : ℕ} {k N : ℤ} (hM : 2 < M) (hρ : 0 < ρ)
    (hN : N ≠ 0) (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes 1 M ρ k < 0)
    (hνN : nuRes 1 M ρ k ≠ -((N : ℝ) ^ 2)) {cPlus cMinus : ℍ}
    (ha : ∀ m n, cylSolA M ρ k N cPlus cMinus (m, n) ≠ 0)
    (hb : ∀ m n, cylSolB M ρ k N cPlus cMinus (m, n) ≠ 0) :
    IsDiscreteIsothermic (cylDarboux M ρ k N cPlus cMinus)
      (sorMuH M) (cylMuV (fun j ↦ (j : ℝ) / N)) :=
  circularCylinder_darboux_isDiscreteIsothermic hM (uniform_step_ne hN) hν.ne
    (cylDarboux_isDarbouxTransform hM hρ hN hcos hν hνN ha hb)
/-- Unconditional `\rho M`-periodicity of `cylDarboux` in `m`. -/
theorem cylDarboux_periodic_m {M ρ : ℕ} {k N : ℤ} (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (cPlus cMinus : ℍ) (m n : ℤ) :
    cylDarboux M ρ k N cPlus cMinus (m + (ρ * M : ℕ), n) =
      cylDarboux M ρ k N cPlus cMinus (m, n) := by
  obtain ⟨hh, hA, hB⟩ := circleSol_shift hM hρ hcos cPlus cMinus m
  set h : ℝ := (-1 : ℝ) ^ ρ * (Real.cos (Real.pi / M) /
    Real.cos (k * Real.pi / (ρ * M))) ^ (ρ * M) * (-1 : ℝ) ^ k
  have hgp : cylGammaPlus M ρ k cPlus cMinus (m + (ρ * M : ℕ)) =
      h • cylGammaPlus M ρ k cPlus cMinus m := by
    rw [cylGammaPlus_def, cylGammaPlus_def, hA, hB, mul_smul_comm, smul_comm _ h, ← smul_sub,
      smul_comm]
  have hgm : cylGammaMinus M ρ k cPlus cMinus (m + (ρ * M : ℕ)) =
      h • cylGammaMinus M ρ k cPlus cMinus m := by
    rw [cylGammaMinus_def, cylGammaMinus_def, hA, hB, mul_smul_comm, smul_comm _ h, ← smul_add,
      smul_comm]
  rw [cylDarboux_def, cylDarboux_def, circularCylinder_periodic_m,
    show cylSolA M ρ k N cPlus cMinus (m + (ρ * M : ℕ), n) =
      h • cylSolA M ρ k N cPlus cMinus (m, n) by
        rw [cylSolA_def, cylSolA_def, hgp, hgm, smul_comm _ h, smul_comm _ h, ← smul_add],
    show cylSolB M ρ k N cPlus cMinus (m + (ρ * M : ℕ), n) =
      h • cylSolB M ρ k N cPlus cMinus (m, n) by
        rw [cylSolB_def, cylSolB_def, hgp, hgm, smul_comm _ h, smul_comm _ h, ← smul_sub,
          mul_smul_comm, smul_comm _ h],
    quat_smul_inv, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hh, one_smul]
/-! #### Explicit bubbleton parametrisation -/
/-- Complex amplitude `A_m = e^{k\pi i m / (\rho M)} + e^{-k\pi i m / (\rho M)} c_2` (line 1070). -/
noncomputable def expParA (M ρ : ℕ) (k : ℤ) (c₂ : ℂ) (m : ℤ) : ℂ :=
  Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) +
    Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) * c₂
theorem expParA_def (M ρ : ℕ) (k : ℤ) (c₂ : ℂ) (m : ℤ) :
    expParA M ρ k c₂ m = Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) +
      Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) * c₂ := by rfl
/-- Complex amplitude `B_m` from  (line 1071 of `CLO_discTori.tex`). -/
noncomputable def expParB (M ρ : ℕ) (k : ℤ) (c₂ : ℂ) (m : ℤ) : ℂ :=
  Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) *
      (Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) : ℂ) +
    Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) *
      (Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) : ℂ) * c₂
theorem expParB_def (M ρ : ℕ) (k : ℤ) (c₂ : ℂ) (m : ℤ) :
    expParB M ρ k c₂ m =
      Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) *
          (Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) : ℂ) +
        Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) *
          (Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) : ℂ) * c₂ := by rfl
/-- Real denominator `C_{m, n}` in  (lines 1103–1106). -/
noncomputable def expParC (M ρ : ℕ) (k N : ℤ) (c₂ : ℂ) (m n : ℤ) : ℝ :=
  let s := Real.sqrt (-nuRes 1 M ρ k)
  2 * (((N : ℝ) - s) ^ n + ((N : ℝ) + s) ^ n) ^ 2 * ‖expParB M ρ k c₂ m‖ ^ 2 +
    (((N : ℝ) - s) ^ n - ((N : ℝ) + s) ^ n) ^ 2 * ‖expParA M ρ k c₂ m‖ ^ 2 *
      (Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M)))
theorem expParC_def (M ρ : ℕ) (k N : ℤ) (c₂ : ℂ) (m n : ℤ) :
    expParC M ρ k N c₂ m n =
      2 * (((N : ℝ) - Real.sqrt (-nuRes 1 M ρ k)) ^ n +
          ((N : ℝ) + Real.sqrt (-nuRes 1 M ρ k)) ^ n) ^ 2 * ‖expParB M ρ k c₂ m‖ ^ 2 +
        (((N : ℝ) - Real.sqrt (-nuRes 1 M ρ k)) ^ n -
          ((N : ℝ) + Real.sqrt (-nuRes 1 M ρ k)) ^ n) ^ 2 * ‖expParA M ρ k c₂ m‖ ^ 2 *
          (Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M))) := by rfl
/-- Pure-imaginary complex numerator `T^0_{m, n}` in  (lines 1108–1110). -/
noncomputable def expParT0 (M ρ : ℕ) (k N : ℤ) (c₂ : ℂ) (m n : ℤ) : ℂ :=
  let s := Real.sqrt (-nuRes 1 M ρ k)
  Complex.I * (((s⁻¹ * (((N : ℝ) - s) ^ (2 * n) - ((N : ℝ) + s) ^ (2 * n)) *
    (2 * ‖expParB M ρ k c₂ m‖ ^ 2 + ‖expParA M ρ k c₂ m‖ ^ 2 *
      (Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M))))) : ℝ) : ℂ)
theorem expParT0_def (M ρ : ℕ) (k N : ℤ) (c₂ : ℂ) (m n : ℤ) :
    expParT0 M ρ k N c₂ m n = Complex.I * ((((Real.sqrt (-nuRes 1 M ρ k))⁻¹ *
      (((N : ℝ) - Real.sqrt (-nuRes 1 M ρ k)) ^ (2 * n) -
        ((N : ℝ) + Real.sqrt (-nuRes 1 M ρ k)) ^ (2 * n)) *
      (2 * ‖expParB M ρ k c₂ m‖ ^ 2 + ‖expParA M ρ k c₂ m‖ ^ 2 *
        (Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M))))) : ℝ) : ℂ) := by rfl
/-- Complex numerator `T^1_{m, n}` in  (lines 1111–1112). -/
noncomputable def expParT1 (M ρ : ℕ) (k N : ℤ) (c₂ : ℂ) (m n : ℤ) : ℂ :=
  let s := Real.sqrt (-nuRes 1 M ρ k)
  (-16 : ℂ) * circleExp M m * ((((N : ℝ) - s) ^ n * ((N : ℝ) + s) ^ n *
    Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ) *
    expParA M ρ k c₂ m * star (expParB M ρ k c₂ m)
theorem expParT1_def (M ρ : ℕ) (k N : ℤ) (c₂ : ℂ) (m n : ℤ) :
    expParT1 M ρ k N c₂ m n = (-16 : ℂ) * circleExp M m *
      ((((N : ℝ) - Real.sqrt (-nuRes 1 M ρ k)) ^ n * ((N : ℝ) + Real.sqrt (-nuRes 1 M ρ k)) ^ n *
        Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ) *
      expParA M ρ k c₂ m * star (expParB M ρ k c₂ m) := by rfl
/-- Closed-form discrete isothermic cylinder `f + C^{-1} (T^0 + \mathbf{j} T^1)`
(, line 1099 of `CLO_discTori.tex`). -/
noncomputable def expParSurface (M ρ : ℕ) (k N : ℤ) (c₂ : ℂ) (v : ℤ × ℤ) : ℍ :=
  circularCylinder (fun j ↦ (j : ℝ) / N) M v + ((expParC M ρ k N c₂ v.1 v.2)⁻¹ : ℝ) •
    (((expParT0 M ρ k N c₂ v.1 v.2 : ℂ) : ℍ) + quatJ * ((expParT1 M ρ k N c₂ v.1 v.2 : ℂ) : ℍ))
theorem expParSurface_def (M ρ : ℕ) (k N : ℤ) (c₂ : ℂ) (v : ℤ × ℤ) :
    expParSurface M ρ k N c₂ v = circularCylinder (fun j ↦ (j : ℝ) / N) M v +
      ((expParC M ρ k N c₂ v.1 v.2)⁻¹ : ℝ) •
        (((expParT0 M ρ k N c₂ v.1 v.2 : ℂ) : ℍ) +
          quatJ * ((expParT1 M ρ k N c₂ v.1 v.2 : ℂ) : ℍ)) := by rfl
/-- Every vertex of `expParSurface` lies in `\mathrm{Im}\,\mathbb{H}` for every `c₂ ∈ ℂ`. -/
theorem expParSurface_mem_imagSpace (M ρ : ℕ) (k N : ℤ) (c₂ : ℂ) (v : ℤ × ℤ) :
    expParSurface M ρ k N c₂ v ∈ imagSpace := by
  rw [expParSurface_def, mem_imagSpace_iff, QuaternionAlgebra.re_add,
    mem_imagSpace_iff.mp (circularCylinder_mem_imagSpace _ M v), zero_add,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.re_add,
    show ((expParT0 M ρ k N c₂ v.1 v.2 : ℂ) : ℍ).re = 0 by
      rw [expParT0_def]; exact coeComplex_I_mul_real_re _, zero_add]; simp
private lemma cylGamma_planar_split (M ρ : ℕ) (k : ℤ) (c₂ : ℂ) (m : ℤ) :
    let R : ℝ := Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M))
    let E : ℂ := Complex.exp (-(Real.pi * Complex.I * m / M))
    let L : ℝ := (2 * Real.sqrt (-nuRes 1 M ρ k) * Real.sin (Real.pi / M) *
      Real.cos (k * Real.pi / (ρ * M)))⁻¹
    let u0 : ℂ := E * Complex.I * (L : ℂ) * expParB M ρ k c₂ m
    let u1 : ℂ := star E * expParA M ρ k c₂ m
    cylGammaPlus M ρ k quatJ (quatJ * (c₂ : ℍ)) m =
        (1 / 2 * R ^ m : ℝ) • ((u0 : ℍ) + quatJ * (u1 : ℍ)) ∧
      cylGammaMinus M ρ k quatJ (quatJ * (c₂ : ℍ)) m =
        (1 / 2 * R ^ m : ℝ) • (((-u0 : ℂ) : ℍ) + quatJ * (u1 : ℍ)) := by
  intro R E L u0 u1
  have hst2 : star (Complex.exp (k * Real.pi * Complex.I * m / (ρ * M))) =
      Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) := by
    rw [show k * Real.pi * Complex.I * m / (ρ * M) =
        ((((k : ℝ) * Real.pi * m / (ρ * M) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      exp_ofReal_mul_I_star]; congr 1; push_cast; ring
  have hst1 : star (Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M)))) =
      Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) := by rw [← hst2, star_star]
  have hα : circleAlpha M ρ k quatJ (quatJ * (c₂ : ℍ)) m =
      quatJ * ((expParA M ρ k c₂ m : ℂ) : ℍ) := by
    rw [circleAlpha_def, expParA_def, ← mul_assoc _ quatJ (c₂ : ℍ), coeComplex_mul_quatJ,
      coeComplex_mul_quatJ, hst1, hst2, mul_assoc quatJ, ← Quaternion.coeComplex_mul, ← mul_add,
      ← Quaternion.coeComplex_add]
  have hβ : circleBeta M ρ k quatJ (quatJ * (c₂ : ℍ)) m = -((expParB M ρ k c₂ m : ℂ) : ℍ) := by
    rw [circleBeta_def, expParB_def, mul_assoc _ _ quatJ, mul_assoc _ _ (quatJ * (c₂ : ℍ)),
      ← mul_assoc _ quatJ (c₂ : ℍ), coeComplex_mul_quatJ, coeComplex_mul_quatJ, hst1, hst2, mul_add]
    have hstep : ∀ (x : ℝ) (z : ℂ), quatJ * ((x : ℍ) * (quatJ * (z : ℍ))) =
        -(((x : ℂ) * z : ℂ) : ℍ) := fun x z ↦ by
      rw [← mul_assoc quatJ, mul_coe_real, mul_assoc, ← mul_assoc quatJ quatJ, quatJ_sq,
        neg_one_mul, mul_neg, ← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul]
    rw [mul_assoc quatJ (Complex.exp _ : ℍ), ← Quaternion.coeComplex_mul, hstep, hstep, ← neg_add,
      ← Quaternion.coeComplex_add]; congr 2; ring
  have hQ : (Complex.exp (-(Real.pi * Complex.I / M)) * (R : ℂ)) ^ m = ((R ^ m : ℝ) : ℂ) * E := by
    rw [mul_zpow, ← Complex.exp_int_mul, Complex.ofReal_zpow, mul_comm]; congr 2; ring
  have hsplit : ∀ (z0 z1 : ℂ), ((E : ℂ) : ℍ) * ((z0 : ℍ) + quatJ * (z1 : ℍ)) =
      ((E * z0 : ℂ) : ℍ) + quatJ * ((star E * z1 : ℂ) : ℍ) := fun z0 z1 ↦ by
    rw [mul_add, ← Quaternion.coeComplex_mul, ← mul_assoc, coeComplex_mul_quatJ, mul_assoc,
      ← Quaternion.coeComplex_mul]
  have hterm : L • (quatI * -((expParB M ρ k c₂ m : ℂ) : ℍ)) =
      -(((Complex.I * (L : ℂ) * expParB M ρ k c₂ m : ℂ) : ℍ)) := by
    rw [mul_neg, smul_neg, ← coeComplex_quatI, ← Quaternion.coe_mul_eq_smul,
      ← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul]
    congr 2; ring
  exact ⟨by rw [cylGammaPlus_eq_alpha_beta, hQ, hα, hβ, hterm, sub_neg_eq_add, add_comm (quatJ * _),
      Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, Quaternion.coe_mul_eq_smul,
      smul_mul_assoc, smul_smul, hsplit]; congr 3; simp only [u0]; ring,
    by rw [cylGammaMinus_eq_alpha_beta, hQ, hα, hβ, hterm, ← sub_eq_add_neg,
      show quatJ * ((expParA M ρ k c₂ m : ℂ) : ℍ) -
          (((Complex.I * (L : ℂ) * expParB M ρ k c₂ m : ℂ) : ℍ)) =
        ((-(Complex.I * (L : ℂ) * expParB M ρ k c₂ m) : ℂ) : ℍ) +
          quatJ * ((expParA M ρ k c₂ m : ℂ) : ℍ) by rw [coeComplex_neg]; abel,
      Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, Quaternion.coe_mul_eq_smul,
      smul_mul_assoc, smul_smul, hsplit]; congr 3; simp only [u0]; ring⟩
private lemma cylGamma_planar_norms {M ρ : ℕ} {k : ℤ} (hν : nuRes 1 M ρ k < 0)
    (c₂ : ℂ) (m : ℤ) :
    let E : ℂ := Complex.exp (-(Real.pi * Complex.I * m / M))
    let L : ℝ := (2 * Real.sqrt (-nuRes 1 M ρ k) * Real.sin (Real.pi / M) *
      Real.cos (k * Real.pi / (ρ * M)))⁻¹
    ‖E * Complex.I * (L : ℂ) * expParB M ρ k c₂ m‖ ^ 2 =
        -(4 * nuRes 1 M ρ k * Real.sin (Real.pi / M) ^ 2 *
          Real.cos (k * Real.pi / (ρ * M)) ^ 2)⁻¹ * ‖expParB M ρ k c₂ m‖ ^ 2 ∧
      ‖star E * expParA M ρ k c₂ m‖ ^ 2 = ‖expParA M ρ k c₂ m‖ ^ 2 := by
  intro E L
  have hE : ‖E‖ = 1 := by
    dsimp only [E]
    rw [show -(Real.pi * Complex.I * m / M) = (((-(Real.pi * m / M) : ℝ) : ℂ) * Complex.I) by
      simp [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul]; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hs2 : Real.sqrt (-nuRes 1 M ρ k) ^ 2 = -nuRes 1 M ρ k := Real.sq_sqrt (by linarith)
  refine ⟨?_, by simp only [norm_mul, norm_star, hE, one_mul]⟩
  simp only [norm_mul, hE, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_pow,
    sq_abs, L, inv_pow, hs2, ← inv_neg]; congr 2; ring
/-- Squared norm `|\gamma_m^\pm|^2` from  (line 1079). -/
theorem cylGamma_planar_normSq {M ρ : ℕ} {k : ℤ} (hν : nuRes 1 M ρ k < 0) (c₂ : ℂ) (m : ℤ) :
    let R : ℝ := Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M))
    let val : ℝ := (1 / 4) * R ^ (2 * m) * (‖expParA M ρ k c₂ m‖ ^ 2 -
      (4 * nuRes 1 M ρ k * Real.sin (Real.pi / M) ^ 2 *
        Real.cos (k * Real.pi / (ρ * M)) ^ 2)⁻¹ * ‖expParB M ρ k c₂ m‖ ^ 2)
    (cylGammaPlus M ρ k quatJ (quatJ * (c₂ : ℍ)) m).normSq = val ∧
      (cylGammaMinus M ρ k quatJ (quatJ * (c₂ : ℍ)) m).normSq = val := by
  intro R val
  obtain ⟨hp, hm⟩ := cylGamma_planar_split M ρ k c₂ m
  obtain ⟨hu0, hu1⟩ := cylGamma_planar_norms hν c₂ m
  exact ⟨by
      rw [hp, (quat_split_pair_ops _ _ _).1, hu0, hu1, mul_pow, zpow_sq]; simp only [val]; ring,
    by rw [hm, (quat_split_pair_ops _ _ _).2.1, hu0, hu1, mul_pow, zpow_sq]; simp only [val]; ring⟩
/-- Cross-term sum `\gamma_m^+ \overline{\gamma_m^-} + \gamma_m^- \overline{\gamma_m^+}`
from  (line 1080 of `CLO_discTori.tex`). -/
theorem cylGamma_planar_add_mul_star {M ρ : ℕ} {k : ℤ} (hν : nuRes 1 M ρ k < 0)
    (c₂ : ℂ) (m : ℤ) :
    let R : ℝ := Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M))
    cylGammaPlus M ρ k quatJ (quatJ * (c₂ : ℍ)) m *
        star (cylGammaMinus M ρ k quatJ (quatJ * (c₂ : ℍ)) m) +
      cylGammaMinus M ρ k quatJ (quatJ * (c₂ : ℍ)) m *
        star (cylGammaPlus M ρ k quatJ (quatJ * (c₂ : ℍ)) m) =
      (((1 / 2) * R ^ (2 * m) * (‖expParA M ρ k c₂ m‖ ^ 2 +
        (4 * nuRes 1 M ρ k * Real.sin (Real.pi / M) ^ 2 *
          Real.cos (k * Real.pi / (ρ * M)) ^ 2)⁻¹ * ‖expParB M ρ k c₂ m‖ ^ 2) : ℝ) : ℍ) := by
  intro R
  obtain ⟨hp, hm⟩ := cylGamma_planar_split M ρ k c₂ m
  obtain ⟨hu0, hu1⟩ := cylGamma_planar_norms hν c₂ m
  rw [hp, hm, (quat_split_pair_ops _ _ _).2.2.1, hu0, hu1, mul_pow, zpow_sq]; congr 1; ring
/-- Cross-term difference `\gamma_m^- \overline{\gamma_m^+} - \gamma_m^+ \overline{\gamma_m^-}`
from  (line 1081 of `CLO_discTori.tex`). -/
theorem cylGamma_planar_sub_mul_star (M ρ : ℕ) (k : ℤ) (c₂ : ℂ) (m : ℤ) :
    let R : ℝ := Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M))
    let L : ℝ := (2 * Real.sqrt (-nuRes 1 M ρ k) * Real.sin (Real.pi / M) *
      Real.cos (k * Real.pi / (ρ * M)))⁻¹
    cylGammaMinus M ρ k quatJ (quatJ * (c₂ : ℍ)) m *
        star (cylGammaPlus M ρ k quatJ (quatJ * (c₂ : ℍ)) m) -
      cylGammaPlus M ρ k quatJ (quatJ * (c₂ : ℍ)) m *
        star (cylGammaMinus M ρ k quatJ (quatJ * (c₂ : ℍ)) m) =
      -quatJ * (((Complex.I * (L : ℂ) * ((R ^ (2 * m) : ℝ) : ℂ) * circleExp M m *
        expParA M ρ k c₂ m * star (expParB M ρ k c₂ m) : ℂ) : ℍ)) := by
  intro R L
  obtain ⟨hp, hm⟩ := cylGamma_planar_split M ρ k c₂ m
  set E : ℂ := Complex.exp (-(Real.pi * Complex.I * m / M))
  have hEsq : star E * star E = circleExp M m := by
    have hEs : star E = Complex.exp (Real.pi * Complex.I * m / M) := by
      dsimp only [E]
      rw [show -(Real.pi * Complex.I * m / M) = (((-(Real.pi * m / M) : ℝ) : ℂ) * Complex.I) by
          simp [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul]; ring,
        exp_ofReal_mul_I_star]
      congr 1; simp [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul]; ring
    rw [hEs, circleExp_def, ← Complex.exp_add]; congr 1; ring
  rw [hp, hm, (quat_split_pair_ops _ _ _).2.2.2, neg_mul, ← mul_neg, ← coeComplex_neg]; congr 2
  have hsI : star Complex.I = -Complex.I := by simp
  simp only [star_mul, hsI, Complex.star_def, Complex.conj_ofReal, mul_pow, zpow_sq]
  rw [← Complex.star_def, ← hEsq]; dsimp only [R, L]; push_cast; ring
/-- Explicit squared norm `|b_{m, n}|^2` proportional to `expParC` (lines 1085–1088, 1103–1106). -/
theorem cylSolB_planar_normSq {M ρ : ℕ} {k N : ℤ} (hM : 2 < M) (hN : N ≠ 0)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes 1 M ρ k < 0) (c₂ : ℂ) (m n : ℤ) :
    let R : ℝ := Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M))
    let W : ℝ := Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M))
    (cylSolB M ρ k N quatJ (quatJ * (c₂ : ℍ)) (m, n)).normSq =
      (-nuRes 1 M ρ k * R ^ (2 * m) / (4 * W * (N : ℝ) ^ (2 * n))) * expParC M ρ k N c₂ m n := by
  intro R W; set s := Real.sqrt (-nuRes 1 M ρ k)
  obtain ⟨hW_pos, _, hW_inv⟩ := planar_W_inv hM hcos hν
  obtain ⟨hP, hQ, hN2⟩ := zpow_one_add_sub_div s hN n
  have hN2_ne : (N : ℝ) ^ (2 * n) ≠ 0 := zpow_ne_zero _ (Int.cast_ne_zero.mpr hN)
  obtain ⟨hgp_ns, hgm_ns⟩ := cylGamma_planar_normSq hν c₂ m
  have hcross := congrArg QuaternionAlgebra.re (cylGamma_planar_add_mul_star hν c₂ m)
  rw [Quaternion.re_coe] at hcross
  rw [cylSolB_def, quat_normSq_smul, map_mul, quatI_normSq, one_mul, Real.sq_sqrt (by linarith),
    quat_normSq_sub_smul, hgp_ns, hgm_ns, hcross, hW_inv, hP, hQ, expParC_def]
  dsimp only [R, W, s]; rw [div_pow, div_pow, div_mul_div_comm, sq ((N : ℝ) ^ n), hN2]
  generalize Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M)) = W0 at hW_pos ⊢
  field_simp [hW_pos.ne', hN2_ne]; ring
/-- Explicit squared norm `|a_{m, n}|^2` for . -/
theorem cylSolA_planar_normSq {M ρ : ℕ} {k N : ℤ} (hM : 2 < M) (hN : N ≠ 0)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes 1 M ρ k < 0) (c₂ : ℂ) (m n : ℤ) :
    let R : ℝ := Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M))
    let W : ℝ := Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M))
    let s : ℝ := Real.sqrt (-nuRes 1 M ρ k)
    (cylSolA M ρ k N quatJ (quatJ * (c₂ : ℍ)) (m, n)).normSq =
      (R ^ (2 * m) / (4 * W * (N : ℝ) ^ (2 * n))) *
        ((((N : ℝ) - s) ^ n + ((N : ℝ) + s) ^ n) ^ 2 * ‖expParA M ρ k c₂ m‖ ^ 2 * W +
          2 * (((N : ℝ) - s) ^ n - ((N : ℝ) + s) ^ n) ^ 2 * ‖expParB M ρ k c₂ m‖ ^ 2) := by
  intro R W s
  obtain ⟨hW_pos, _, hW_inv⟩ := planar_W_inv hM hcos hν
  obtain ⟨hP, hQ, hN2⟩ := zpow_one_add_sub_div s hN n
  have hN2_ne : (N : ℝ) ^ (2 * n) ≠ 0 := zpow_ne_zero _ (Int.cast_ne_zero.mpr hN)
  obtain ⟨hgp_ns, hgm_ns⟩ := cylGamma_planar_normSq hν c₂ m
  have hcross := congrArg QuaternionAlgebra.re (cylGamma_planar_add_mul_star hν c₂ m)
  rw [Quaternion.re_coe] at hcross
  rw [cylSolA_def, quat_normSq_add_smul, hgp_ns, hgm_ns, hcross, hW_inv, hP, hQ]
  dsimp only [R, W, s]; rw [div_pow, div_pow, div_mul_div_comm, sq ((N : ℝ) ^ n), hN2]
  generalize Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M)) = W0 at hW_pos ⊢
  field_simp [hW_pos.ne', hN2_ne]; ring
/-- Explicit numerator product `a_{m, n} \overline{b_{m, n}}` proportional to
`T^0_{m, n} + \mathbf{j} T^1_{m, n}` (lines 1090–1095, 1108–1112 of `CLO_discTori.tex`). -/
theorem cylSolA_mul_star_cylSolB_planar {M ρ : ℕ} {k N : ℤ} (hM : 2 < M) (hN : N ≠ 0)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes 1 M ρ k < 0) (c₂ : ℂ) (m n : ℤ) :
    let R : ℝ := Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M))
    let W : ℝ := Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M))
    cylSolA M ρ k N quatJ (quatJ * (c₂ : ℍ)) (m, n) *
        star (cylSolB M ρ k N quatJ (quatJ * (c₂ : ℍ)) (m, n)) =
      (-nuRes 1 M ρ k * R ^ (2 * m) / (4 * W * (N : ℝ) ^ (2 * n))) •
        (((expParT0 M ρ k N c₂ m n : ℂ) : ℍ) + quatJ * ((expParT1 M ρ k N c₂ m n : ℂ) : ℍ)) := by
  intro R W; set s := Real.sqrt (-nuRes 1 M ρ k)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hs2 : s ^ 2 = -nuRes 1 M ρ k := Real.sq_sqrt (by linarith)
  have hsin := (sin_pi_div_pos_of_two_lt hM).ne'
  obtain ⟨hW_pos, hW_eq, hW_inv⟩ := planar_W_inv hM hcos hν
  obtain ⟨hP, hQ, hN2⟩ := zpow_one_add_sub_div s hN n
  have hN2_ne : (N : ℝ) ^ (2 * n) ≠ 0 := zpow_ne_zero _ (Int.cast_ne_zero.mpr hN)
  obtain ⟨hgp_ns, hgm_ns⟩ := cylGamma_planar_normSq hν c₂ m
  have hdiff := cylGamma_planar_sub_mul_star M ρ k c₂ m
  rw [cylSolA_def, cylSolB_def]; dsimp only
  set rp : ℝ := (1 + s / (N : ℝ)) ^ n; set rm : ℝ := (1 - s / (N : ℝ)) ^ n
  rw [quat_star_smul, star_mul, star_quatI, mul_neg, smul_neg, ← neg_smul, mul_smul_comm,
    ← mul_assoc, quat_mul_star_combo, add_mul, smul_add, smul_mul_assoc, smul_smul,
    Quaternion.coe_mul_eq_smul, smul_smul, hgp_ns, hgm_ns, hdiff, smul_add]
  congr 1
  · rw [expParT0_def, Quaternion.coeComplex_mul, coeComplex_quatI, Quaternion.coeComplex_coe,
      mul_coe_real quatI, Quaternion.coe_mul_eq_smul, smul_smul]
    congr 1; rw [hW_inv, hP, hQ, div_pow, div_pow, zpow_sq, zpow_sq, zpow_sq]; dsimp only [R, W]
    generalize Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M)) = W0 at hW_pos ⊢
    change -s * _ = (-nuRes 1 M ρ k * _ / (4 * W0 * (N : ℝ) ^ (2 * n))) *
      (s⁻¹ * (((N : ℝ) - s) ^ (2 * n) - ((N : ℝ) + s) ^ (2 * n)) *
        (2 * ‖expParB M ρ k c₂ m‖ ^ 2 + ‖expParA M ρ k c₂ m‖ ^ 2 * W0))
    rw [show -nuRes 1 M ρ k = s ^ 2 from hs2.symm]; field_simp [hs0, hW_pos.ne', hN2_ne]; ring
  · rw [neg_mul quatJ, neg_mul (quatJ * _), smul_neg, neg_mul _ (rp * rm), neg_smul, neg_neg,
      mul_assoc quatJ, ← coeComplex_quatI, ← Quaternion.coeComplex_mul, quat_smul_quatJ_coe,
      quat_smul_quatJ_coe, expParT1_def]
    congr 2
    have hI : (((s * (rp * rm) : ℝ) : ℂ) * (Complex.I * (((2 * s * Real.sin (Real.pi / M) *
          Real.cos (k * Real.pi / (ρ * M)))⁻¹ : ℝ) : ℂ) * ((R ^ (2 * m) : ℝ) : ℂ) *
          circleExp M m * expParA M ρ k c₂ m * star (expParB M ρ k c₂ m) * Complex.I)) =
        (((s * (rp * rm) * (2 * s * Real.sin (Real.pi / M) *
          Real.cos (k * Real.pi / (ρ * M)))⁻¹ * R ^ (2 * m) : ℝ) : ℂ) *
          (-circleExp M m * expParA M ρ k c₂ m * star (expParB M ρ k c₂ m))) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      set K : ℝ := (2 * s * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)))⁻¹
      change ((s * (rp * rm) : ℝ) : ℂ) * (Complex.I * (K : ℂ) * ((R ^ (2 * m) : ℝ) : ℂ) *
          circleExp M m * expParA M ρ k c₂ m * star (expParB M ρ k c₂ m) * Complex.I) =
        ((s * (rp * rm) * K * R ^ (2 * m) : ℝ) : ℂ) *
          (-circleExp M m * expParA M ρ k c₂ m * star (expParB M ρ k c₂ m))
      calc _ = ((s * (rp * rm) : ℝ) : ℂ) * (K : ℂ) * ((R ^ (2 * m) : ℝ) : ℂ) *
              circleExp M m * expParA M ρ k c₂ m * star (expParB M ρ k c₂ m) *
              (Complex.I * Complex.I) := by ring
        _ = _ := by rw [hI2]; push_cast; ring
    have hcoef : s * (rp * rm) * (2 * s * Real.sin (Real.pi / M) *
        Real.cos (k * Real.pi / (ρ * M)))⁻¹ * R ^ (2 * m) =
        (-nuRes 1 M ρ k * R ^ (2 * m) / (4 * W * (N : ℝ) ^ (2 * n))) *
          (16 * ((N : ℝ) - s) ^ n * ((N : ℝ) + s) ^ n *
            Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M))) := by
      dsimp only [W]; rw [hP, hQ, div_mul_div_comm, hN2, hW_eq]
      field_simp [hs0, hsin, hcos, hν.ne, hN2_ne]; ring
    dsimp only [R] at hI hcoef ⊢; rw [hI, hcoef]; push_cast; ring
/-- Closed-form parametrisation theorem (, lines 1098–1113 of
`CLO_discTori.tex`): for `c^+ = \mathbf{j}`, `c^- = \mathbf{j} c_2` (`c_2 \in \mathbb{C}`),
and `\nu < 0`, `cylDarboux` coincides identically with `expParSurface` on all of `\mathbb{Z}^2`. -/
theorem cylDarboux_eq_expPar {M ρ : ℕ} {k N : ℤ} (hM : 2 < M) (hN : N ≠ 0)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes 1 M ρ k < 0) (c₂ : ℂ) (m n : ℤ) :
    cylDarboux M ρ k N quatJ (quatJ * (c₂ : ℍ)) (m, n) = expParSurface M ρ k N c₂ (m, n) := by
  rw [cylDarboux_def, expParSurface_def]; congr 1
  set R : ℝ := Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M))
  set W : ℝ := Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M))
  set lam : ℝ := -nuRes 1 M ρ k * R ^ (2 * m) / (4 * W * (N : ℝ) ^ (2 * n))
  have hlam : lam ≠ 0 := div_ne_zero
    (mul_ne_zero (by linarith)
      (zpow_ne_zero _ (div_ne_zero (cos_pi_div_pos_of_two_lt hM).ne' hcos)))
    (mul_ne_zero (mul_ne_zero (by norm_num) (cos_sub_cos_pos_of_nuRes_neg hM hcos hν).ne')
      (zpow_ne_zero _ (Int.cast_ne_zero.mpr hN)))
  rw [inv_eq_star_div_normSq, mul_smul_comm, cylSolB_planar_normSq hM hN hcos hν c₂ m n,
    cylSolA_mul_star_cylSolB_planar hM hN hcos hν c₂ m n, smul_smul]; dsimp only; congr 1
  change (lam * expParC M ρ k N c₂ m n)⁻¹ * lam = (expParC M ρ k N c₂ m n)⁻¹
  rw [mul_inv, mul_comm lam⁻¹, mul_assoc, inv_mul_cancel₀ hlam, mul_one]
/-- Every planar-initial-condition Darboux transform `cylDarboux` takes values in
`\mathrm{Im}\,\mathbb{H}` on all of `\mathbb{Z}^2`. -/
theorem cylDarboux_planar_mem_imagSpace {M ρ : ℕ} {k N : ℤ} (hM : 2 < M) (hN : N ≠ 0)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes 1 M ρ k < 0)
    (c₂ : ℂ) (v : ℤ × ℤ) :
    cylDarboux M ρ k N quatJ (quatJ * (c₂ : ℍ)) v ∈ imagSpace := by
  rcases v with ⟨m, n⟩; rw [cylDarboux_eq_expPar hM hN hcos hν c₂ m n]
  exact expParSurface_mem_imagSpace M ρ k N c₂ (m, n)
end DiscreteCircularCylinder
/-! ### 3. Discrete CMC bubbletons (Section 4.4) -/
section DiscreteCMCBubbletons

/-- Parallel Christoffel dual `f^*_{m, n} = \mathbf{i} q_n - \mathbf{j} e^{2\pi i m / M}` of the
discrete circular cylinder (line 1158 of `CLO_discTori.tex`). -/
noncomputable def circularCylinderDual (q : ℤ → ℝ) (M : ℕ) (v : ℤ × ℤ) : ℍ :=
  (q v.2 : ℝ) • quatI - quatJ * ((circleExp M v.1 : ℂ) : ℍ)
theorem circularCylinderDual_def (q : ℤ → ℝ) (M : ℕ) (v : ℤ × ℤ) :
    circularCylinderDual q M v = (q v.2 : ℝ) • quatI - quatJ * ((circleExp M v.1 : ℂ) : ℍ) := by rfl
/-- Every vertex of `circularCylinderDual` lies in `\mathrm{Im}\,\mathbb{H}`. -/
theorem circularCylinderDual_mem_imagSpace (q : ℤ → ℝ) (M : ℕ) (v : ℤ × ℤ) :
    circularCylinderDual q M v ∈ imagSpace := by
  rw [circularCylinderDual_def, mem_imagSpace_iff]; simp
/-- Constant vertex-to-vertex squared distance `|f^*_{m, n} - f_{m, n}|^2 = 4` (line 1167). -/
theorem circularCylinderDual_sub_normSq (q : ℤ → ℝ) (M : ℕ) (v : ℤ × ℤ) :
    (circularCylinderDual q M v - circularCylinder q M v).normSq = 4 := by
  rcases v with ⟨m, n⟩
  rw [show circularCylinderDual q M (m, n) - circularCylinder q M (m, n) =
      (-2 : ℝ) • (quatJ * ((circleExp M m : ℂ) : ℍ)) by
      rw [circularCylinderDual_def, circularCylinder_apply, neg_smul, two_smul]; abel,
    quat_normSq_smul, map_mul, quatJ_normSq, one_mul, Quaternion.normSq_eq_norm_mul_self,
    norm_coeComplex, norm_circleExp]; norm_num
/-- `circularCylinderDual q M` is a Christoffel dual of `circularCylinder q M` (lines 1149–1160). -/
theorem circularCylinder_isChristoffelDual {q : ℤ → ℝ} {M : ℕ} (hM : 2 < M)
    (hq : ∀ n, q n ≠ q (n + 1)) :
    IsChristoffelDual (circularCylinder q M) (circularCylinderDual q M) (sorMuH M) (cylMuV q) := by
  refine (isChristoffelDual_iff _ _ _ _).2 fun m n ↦ ⟨?_, ?_⟩
  · rw [dualFormH_def, circularCylinderDual_def, circularCylinderDual_def, circularCylinder_def,
      surfaceOfRev_horiz_sub, sorMuH_def, ← curveDualForm_def,
      discreteCircle_one_curveDualForm hM m]
    simp only [discreteCircle_def, Complex.ofReal_one, one_mul]; abel
  · rw [dualFormV_def, circularCylinderDual_def, circularCylinderDual_def, circularCylinder_apply,
      circularCylinder_apply, cylMuV_inv,
      show ((q n : ℝ) • quatI - quatJ * ((circleExp M m : ℂ) : ℍ)) -
        ((q (n + 1) : ℝ) • quatI - quatJ * ((circleExp M m : ℂ) : ℍ)) =
        (q n - q (n + 1)) • quatI by rw [sub_smul]; abel,
      show ((q n : ℝ) • quatI + quatJ * ((circleExp M m : ℂ) : ℍ)) -
        ((q (n + 1) : ℝ) • quatI + quatJ * ((circleExp M m : ℂ) : ℍ)) =
        (q n - q (n + 1)) • quatI by rw [sub_smul]; abel,
      quat_smul_inv, inv_eq_neg_div_normSq_of_pure quatI_mem_imagSpace, quatI_normSq, inv_one,
      one_smul, smul_neg, smul_neg, neg_smul, neg_neg, smul_smul,
      show (q n - q (n + 1)) ^ 2 * (q n - q (n + 1))⁻¹ = q n - q (n + 1) by
        field_simp [sub_ne_zero.mpr (hq n)]]
/-- Every discrete circular cylinder is discrete cmc-`1/2` (line 1169 of `CLO_discTori.tex`). -/
theorem circularCylinder_isDiscreteCMCWith {q : ℤ → ℝ} {M : ℕ} (hM : 2 < M)
    (hq : ∀ n, q n ≠ q (n + 1)) :
    IsDiscreteCMCWith (circularCylinder q M) (circularCylinderDual q M)
      (sorMuH M) (cylMuV q) (1 / 2) :=
  (isDiscreteCMCWith_iff _ _ _ _ _).2
    ⟨by norm_num, circularCylinder_mem_imagSpace q M, circularCylinderDual_mem_imagSpace q M,
     circularCylinder_isDiscreteIsothermic hM hq, circularCylinder_isChristoffelDual hM hq,
     fun v ↦ by rw [circularCylinderDual_sub_normSq]; norm_num⟩
/-- Every discrete circular cylinder is parallel cmc-`1/2` with partner `circularCylinderDual q M`
(lines 1169–1176 of `CLO_discTori.tex`). -/
theorem circularCylinder_isParallelCMCWith {q : ℤ → ℝ} {M : ℕ} (hM : 2 < M)
    (hq : ∀ n, q n ≠ q (n + 1)) :
    IsParallelCMCWith (circularCylinder q M) (circularCylinderDual q M)
      (sorMuH M) (cylMuV q) (1 / 2) := by
  have hcmc := circularCylinder_isDiscreteCMCWith hM hq
  refine isDiscreteCMCWith_isParallelCMCWith hcmc (fun m n heq ↦ ?_) (fun m n _ ↦ ?_)
  · exfalso; have hcd := hcmc.isChristoffelDual.horiz_sub m n
    rw [dualFormH_def, circularCylinder_def, surfaceOfRev_horiz_sub, sorMuH_def,
      ← curveDualForm_def, discreteCircle_one_curveDualForm hM m] at hcd
    rw [circularCylinder_def, surfaceOfRev_horiz_sub] at heq
    set d := discreteCircle 1 M m - discreteCircle 1 M (m + 1)
    have h0 : (2 : ℝ) • d = 0 := by
      rw [two_smul]; nth_rw 2 [heq.symm.trans hcd]; exact add_neg_cancel d
    exact sub_ne_zero.mpr (discreteCircle_step_ne one_ne_zero hM m)
      ((smul_eq_zero.mp h0).resolve_left two_ne_zero)
  · rw [show circularCylinderDual q M (m, n) - circularCylinder q M (m, n) =
        (-2 : ℝ) • (quatJ * ((circleExp M m : ℂ) : ℍ)) by
        rw [circularCylinderDual_def, circularCylinder_apply, neg_smul, two_smul]; abel,
      show circularCylinder q M (m, n) - circularCylinder q M (m, n + 1) =
        (q n - q (n + 1)) • quatI by
        rw [circularCylinder_apply, circularCylinder_apply, sub_smul]; abel,
      smul_mul_assoc, mul_smul_comm]; simp
/-- Every discrete circular cylinder is a parallel cmc-`1/2` surface (`IsParallelCMC`). -/
theorem circularCylinder_isParallelCMC {q : ℤ → ℝ} {M : ℕ} (hM : 2 < M)
    (hq : ∀ n, q n ≠ q (n + 1)) :
    IsParallelCMC (circularCylinder q M) (sorMuH M) (cylMuV q) (1 / 2) :=
  (isParallelCMC_iff _ _ _ _).2 ⟨circularCylinderDual q M, circularCylinder_isParallelCMCWith hM hq⟩
/-- Horizontal Darboux cross-ratio `cr(f_i, f_j, f^*_j, f^*_i) = \frac{1}{4}|1 - e^{2\pi i/M}|^2`
(line 1174 of `CLO_discTori.tex`). -/
theorem circularCylinder_dual_horiz_crossRatio {q : ℤ → ℝ} {M : ℕ} (hM : 2 < M)
    (hq : ∀ n, q n ≠ q (n + 1)) (m n : ℤ) :
    quatCrossRatio (circularCylinder q M (m, n)) (circularCylinder q M (m + 1, n))
        (circularCylinderDual q M (m + 1, n)) (circularCylinderDual q M (m, n)) =
      (((1 / 4 : ℝ) * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℍ) := by
  rw [(circularCylinder_isParallelCMCWith hM hq).isDarbouxTransform.horiz_crossRatio m n,
    div_eq_mul_inv, sorMuH_inv]; norm_num
/-- Vertical Darboux cross-ratio `cr(f_i, f_\ell, f^*_\ell, f^*_i) = -\frac{1}{4}(q_n - q_{n+1})^2`
(line 1174 of `CLO_discTori.tex`). -/
theorem circularCylinder_dual_vert_crossRatio {q : ℤ → ℝ} {M : ℕ} (hM : 2 < M)
    (hq : ∀ n, q n ≠ q (n + 1)) (m n : ℤ) :
    quatCrossRatio (circularCylinder q M (m, n)) (circularCylinder q M (m, n + 1))
        (circularCylinderDual q M (m, n + 1)) (circularCylinderDual q M (m, n)) =
      ((-(1 / 4 : ℝ) * (q n - q (n + 1)) ^ 2 : ℝ) : ℍ) := by
  rw [(circularCylinder_isParallelCMCWith hM hq).isDarbouxTransform.vert_crossRatio m n,
    div_eq_mul_inv, cylMuV_inv]; congr 1; ring
/-- Obstruction to CMC Darboux transforms via  for `0 < k < \rho`
(lines 1210–1228 of `CLO_discTori.tex`). -/
theorem no_cmc_initial_dist_of_lt {M ρ k : ℕ} (hM : 2 < M) (hk0 : 0 < k) (hkρ : k < ρ) :
    4 * (1 - 1 / (4 * nuRes 1 M ρ k)) < 0 ∧ ∀ (q : ℤ → ℝ) (v : ℤ × ℤ) (p : ℍ),
      (p - circularCylinderDual q M v).normSq ≠ 4 * (1 - 1 / (4 * nuRes 1 M ρ k)) := by
  obtain ⟨hpos, hlt⟩ := nuRes_one_mem_Ioo_of_lt hM hk0 hkρ
  have hneg : 4 * (1 - 1 / (4 * nuRes 1 M ρ k)) < 0 := by
    have h4 : 1 < 1 / (4 * nuRes 1 M ρ k) := (one_lt_div (by positivity)).2 (by linarith); linarith
  exact ⟨hneg, fun q v p heq ↦
    by linarith [Quaternion.normSq_nonneg (a := p - circularCylinderDual q M v)]⟩
/-- Remark (lines 1261–1268): at `(M, \rho, k) = (3, 2, 5)`, `4 (1 - 1 / (4 \nu)) < 0`. -/
theorem no_cmc_initial_dist_remark_5_2_3 :
    4 * (1 - 1 / (4 * nuRes 1 3 2 5)) < 0 ∧ ∀ (q : ℤ → ℝ) (v : ℤ × ℤ) (p : ℍ),
      (p - circularCylinderDual q 3 v).normSq ≠ 4 * (1 - 1 / (4 * nuRes 1 3 2 5)) := by
  have hneg : 4 * (1 - 1 / (4 * nuRes 1 3 2 5)) < 0 := by rw [nuRes_remark_5_2_3]; norm_num
  exact ⟨hneg, fun q v p heq ↦
    by linarith [Quaternion.normSq_nonneg (a := p - circularCylinderDual q 3 v)]⟩

/-- Initial CMC distance identity at `(0, 0)` for `c_2 = cmcBubbletonC2 M ρ k s` (`s = ±1`,
, lines 1270–1282 of `CLO_discTori.tex`). -/
theorem cmcBubbleton_initial_dist_sq {M ρ : ℕ} {k N : ℤ} {s : ℝ}
    (hM : 2 < M) (hρ : 0 < ρ) (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0)
    (hν : nuRes 1 M ρ k < 0) (hs : s = 1 ∨ s = -1) :
    (cylDarboux M ρ k N quatJ (quatJ * ((cmcBubbletonC2 M ρ k s : ℂ) : ℍ)) (0, 0) -
        circularCylinderDual (fun n ↦ (n : ℝ) / N) M (0, 0)).normSq =
      4 * (1 - 1 / (4 * nuRes 1 M ρ k)) := by
  set c₂ : ℝ := cmcBubbletonC2 M ρ k s
  set sP : ℝ := Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M))
  set sM : ℝ := Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M))
  have hden : sM * c₂ + sP ≠ 0 := cmcBubbletonC2_denom_ne_zero hM hρ hcos hν hs
  have hden_c : Complex.exp (-(k * Real.pi * Complex.I * ((0 : ℤ) : ℂ) / (ρ * M))) *
      (sM : ℂ) * (c₂ : ℂ) + Complex.exp (k * Real.pi * Complex.I * ((0 : ℤ) : ℂ) / (ρ * M)) *
      (sP : ℂ) ≠ 0 := by
    simp only [Int.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, one_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hden
  have hf0 : cylDarboux M ρ k N quatJ (quatJ * ((c₂ : ℂ) : ℍ)) (0, 0) =
      (-(sP * c₂ + sM) / (sM * c₂ + sP) : ℝ) • quatJ := by
    rw [cylDarboux_zero_eq hM hcos hν, circleDarboux_planar_eq hρ (c₂ : ℂ) 0 hden_c]
    simp only [circleExp_zero, Int.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero,
      Complex.ofReal_one, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_div,
      Quaternion.coeComplex_coe, neg_mul]
    rw [mul_coe_real quatJ, Quaternion.coe_mul_eq_smul, ← neg_smul, neg_div]
  rw [hf0, show circularCylinderDual (fun n ↦ (n : ℝ) / N) M (0, 0) = (-1 : ℝ) • quatJ by
      simp [circularCylinderDual], ← sub_smul, quat_normSq_smul, quatJ_normSq, mul_one,
    bubbleton_initial_dist_sq hρ c₂ hden, cmcBubbletonC2_satisfies_dist_eq hM hρ hcos hν hs]
  have hν0 : nuRes 1 M ρ k ≠ 0 := hν.ne; field_simp [hν0]
/-- Discrete CMC bubbleton theorem (Section 4.4, lines 1270–1284 of `CLO_discTori.tex`):
for `c_2 = cmcBubbletonC2 M ρ k (±1)` and nowhere-vanishing `(cylSolA, cylSolB)`, `cylDarboux`
satisfies the initial CMC distance at `(0, 0)`, is parallel CMC-`1/2`, and is `\rho M`-periodic. -/
theorem cmcBubbleton_isParallelCMC_and_periodic {M ρ : ℕ} {k N : ℤ} {s : ℝ}
    (hM : 2 < M) (hρ : 0 < ρ) (hN : N ≠ 0) (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0)
    (hν : nuRes 1 M ρ k < 0) (hs : s = 1 ∨ s = -1) (hνN : nuRes 1 M ρ k ≠ -((N : ℝ) ^ 2))
    (ha : ∀ m n, cylSolA M ρ k N quatJ (quatJ * ((cmcBubbletonC2 M ρ k s : ℂ) : ℍ)) (m, n) ≠ 0)
    (hb : ∀ m n, cylSolB M ρ k N quatJ (quatJ * ((cmcBubbletonC2 M ρ k s : ℂ) : ℍ)) (m, n) ≠ 0) :
    let q : ℤ → ℝ := fun n ↦ (n : ℝ) / N
    let fhat := cylDarboux M ρ k N quatJ (quatJ * ((cmcBubbletonC2 M ρ k s : ℂ) : ℍ))
    (fhat (0, 0) - circularCylinderDual q M (0, 0)).normSq = 4 * (1 - 1 / (4 * nuRes 1 M ρ k)) ∧
      IsParallelCMC fhat (sorMuH M) (cylMuV q) (1 / 2) ∧
      ∀ m n, fhat (m + (ρ * M : ℕ), n) = fhat (m, n) := by
  intro q fhat; have hinit := cmcBubbleton_initial_dist_sq (N := N) hM hρ hcos hν hs
  exact ⟨hinit, isParallelCMC_darboux_of_initial_dist
      (circularCylinder_isParallelCMCWith hM (uniform_step_ne hN))
      (cylDarboux_isDarbouxTransform hM hρ hN hcos hν hνN ha hb)
      (cylDarboux_planar_mem_imagSpace hM hN hcos hν _) hν.ne
      (nuRes_ne_circlePol one_ne_zero hM hcos) (fun n ↦ by rw [cylMuV_uniform hN]; exact hνN)
      ⟨(0, 0), by rw [hinit]; ring⟩,
    cylDarboux_periodic_m hM hρ hcos _ _⟩
private lemma cmcBubbleton_AB_pos {M ρ k : ℕ} {s : ℝ} (hM : 2 < M) (hρ : 0 < ρ) (hρk : ρ < k)
    (hsmall : (k : ℝ) / (ρ * M) < 1 / 2) (hs : s = 1 ∨ s = -1) :
    Real.cos (((k : ℤ) : ℝ) * Real.pi / (ρ * M)) ≠ 0 ∧
      (∀ m, 0 < ‖expParA M ρ k (cmcBubbletonC2 M ρ k s : ℂ) m‖) ∧
      (∀ m, 0 < ‖expParB M ρ k (cmcBubbletonC2 M ρ k s : ℂ) m‖) := by
  have hν : nuRes 1 M ρ k < 0 := nuRes_one_lt_zero_of_gt hM hρ hρk hsmall
  set A : ℝ := Real.pi / M; set B : ℝ := ((k : ℤ) : ℝ) * Real.pi / (ρ * M)
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hA_pos : 0 < A := (pi_div_mem_Ioo hM).1
  have hA_lt_B : A < B := by
    have hkr : 1 < (k : ℝ) / ρ := (one_lt_div hρ0).2 (by exact_mod_cast hρk)
    rw [show B = (k : ℝ) / ρ * A by simp only [A, B]; push_cast; ring]; nlinarith
  have hB_lt : B < Real.pi / 2 := by
    rw [show B = ((k : ℝ) / (ρ * M)) * Real.pi by simp only [B]; push_cast; ring]
    nlinarith [Real.pi_pos]
  have hsinA : 0 < Real.sin A := sin_pi_div_pos_of_two_lt hM
  have hcosB_pos : 0 < Real.cos B := Real.cos_pos_of_mem_Ioo ⟨by linarith, hB_lt⟩
  have hsub_ang : ((ρ : ℝ) - (k : ℤ)) * Real.pi / (ρ * M) = A - B := by
    simp only [A, B]; field_simp [hρ0.ne']
  have hadd_ang : ((ρ : ℝ) + (k : ℤ)) * Real.pi / (ρ * M) = A + B := by
    simp only [A, B]; field_simp [hρ0.ne']
  have hsin_sub_neg : Real.sin (A - B) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])
  have hsin_add_pos : 0 < Real.sin (A + B) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set c₂ : ℝ := cmcBubbletonC2 M ρ k s
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hW_pos := cos_sub_cos_pos_of_nuRes_neg hM hcosB_pos.ne' hν
  have hW_sin : Real.cos (2 * Real.pi / M) - Real.cos (2 * (k : ℤ) * Real.pi / (ρ * M)) =
      2 * (Real.sin B ^ 2 - Real.sin A ^ 2) := by
    rw [show 2 * Real.pi / (M : ℝ) = 2 * A by simp only [A]; ring,
      show 2 * ((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M) = 2 * B by simp only [B]; ring,
      Real.cos_two_mul', Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq A, Real.sin_sq_add_cos_sq B]
  have hc2_sq : c₂ ^ 2 * Real.sin (A - B) ^ 2 = Real.sin B ^ 2 - Real.sin A ^ 2 := by
    rw [show c₂ = cmcBubbletonC2 M ρ k s from rfl, cmcBubbletonC2_def, hsub_ang, div_pow, mul_pow,
      mul_pow, hs2, one_mul, Real.sq_sqrt hW_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      hW_sin]; field_simp [hsin_sub_neg.ne]
  have hprod_sin : Real.sin (A - B) * Real.sin (A + B) = Real.sin A ^ 2 - Real.sin B ^ 2 := by
    rw [Real.sin_sub, Real.sin_add]
    linear_combination -Real.sin B ^ 2 * Real.sin_sq_add_cos_sq A +
      Real.sin A ^ 2 * Real.sin_sq_add_cos_sq B
  have hsum_sin : Real.sin (A - B) + Real.sin (A + B) = 2 * Real.sin A * Real.cos B := by
    rw [Real.sin_sub, Real.sin_add]; ring
  have hc2_gt_one : 1 < |c₂| := by
    have hdiff : (c₂ ^ 2 - 1) * Real.sin (A - B) ^ 2 =
        -(Real.sin (A - B)) * (2 * Real.sin A * Real.cos B) := by
      linear_combination hc2_sq + hprod_sin - Real.sin (A - B) * hsum_sin
    have : 0 < (c₂ ^ 2 - 1) * Real.sin (A - B) ^ 2 :=
      hdiff.symm ▸ mul_pos (by linarith) (by positivity)
    have h1 : 1 < c₂ ^ 2 := by nlinarith [sq_pos_of_ne_zero hsin_sub_neg.ne]
    nlinarith [sq_abs c₂, abs_nonneg c₂]
  have hB_dom : |Real.sin (A - B) * c₂| < |Real.sin (A + B)| := by
    have hdiff : Real.sin (A + B) ^ 2 - (Real.sin (A - B) * c₂) ^ 2 =
        Real.sin (A + B) * (2 * Real.sin A * Real.cos B) := by
      linear_combination -hc2_sq - hprod_sin + Real.sin (A + B) * hsum_sin
    have hpos : 0 < Real.sin (A + B) ^ 2 - (Real.sin (A - B) * c₂) ^ 2 := hdiff.symm ▸ by positivity
    nlinarith [sq_abs (Real.sin (A + B)), sq_abs (Real.sin (A - B) * c₂),
      abs_nonneg (Real.sin (A + B)), abs_nonneg (Real.sin (A - B) * c₂)]
  have htri : ∀ z w : ℂ, ‖w‖ < ‖z‖ → 0 < ‖z + w‖ := fun z w h ↦ by
    have h1 := norm_add_le (z + w) (-w); rw [add_neg_cancel_right, norm_neg] at h1; linarith
  have hexp : ∀ m : ℤ, ‖Complex.exp (((k : ℤ) : ℂ) * Real.pi * Complex.I * m / (ρ * M))‖ = 1 ∧
      ‖Complex.exp (-(((k : ℤ) : ℂ) * Real.pi * Complex.I * m / (ρ * M)))‖ = 1 := fun m ↦
    ⟨by rw [show ((k : ℤ) : ℂ) * Real.pi * Complex.I * m / (ρ * M) = (((B * m : ℝ) : ℂ) * Complex.I)
        by simp only [B]; push_cast; ring, Complex.norm_exp_ofReal_mul_I],
      by rw [show -(((k : ℤ) : ℂ) * Real.pi * Complex.I * m / (ρ * M)) =
        (((-(B * m) : ℝ) : ℂ) * Complex.I) by simp only [B]; push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]⟩
  refine ⟨hcosB_pos.ne', fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [expParA_def, add_comm]; refine htri _ _ ?_
    simp only [norm_mul, (hexp m).1, (hexp m).2, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hc2_gt_one
  · rw [expParB_def, hadd_ang, hsub_ang]; refine htri _ _ ?_
    rw [show ‖Complex.exp (-(((k : ℤ) : ℂ) * Real.pi * Complex.I * m / (ρ * M))) *
        (Real.sin (A - B) : ℂ) * (c₂ : ℂ)‖ = |Real.sin (A - B) * c₂| by
      rw [mul_assoc (Complex.exp _), norm_mul, (hexp m).2, one_mul, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs],
      show ‖Complex.exp (((k : ℤ) : ℂ) * Real.pi * Complex.I * m / (ρ * M)) *
        (Real.sin (A + B) : ℂ)‖ = |Real.sin (A + B)| by
      rw [norm_mul, (hexp m).1, one_mul, Complex.norm_real, Real.norm_eq_abs]]; exact hB_dom
/-- Unconditional existence of closed-form discrete CMC-`1/2` bubbletons (Section 4.4, lines
1230–1284 of `CLO_discTori.tex`): whenever `M > 2`, `0 < \rho < k`, `k / (\rho M) < 1 / 2`, and
`-\nu < N^2`, `expParSurface` defines a `\rho M`-periodic parallel CMC-`1/2` Darboux transform. -/
theorem cmcBubbleton_exists_of_gt {M ρ k : ℕ} {N : ℤ} {s : ℝ}
    (hM : 2 < M) (hρ : 0 < ρ) (hρk : ρ < k) (hsmall : (k : ℝ) / (ρ * M) < 1 / 2)
    (hN_bound : -nuRes 1 M ρ k < (N : ℝ) ^ 2) (hs : s = 1 ∨ s = -1) :
    let q : ℤ → ℝ := fun n ↦ (n : ℝ) / N
    let fhat := expParSurface M ρ k N (cmcBubbletonC2 M ρ k s : ℂ)
    nuRes 1 M ρ k < 0 ∧
      IsDarbouxTransform (circularCylinder q M) fhat (sorMuH M) (cylMuV q) (nuRes 1 M ρ k) ∧
      IsParallelCMC fhat (sorMuH M) (cylMuV q) (1 / 2) ∧
      ∀ m n, fhat (m + (ρ * M : ℕ), n) = fhat (m, n) := by
  intro q fhat; have hν : nuRes 1 M ρ k < 0 := nuRes_one_lt_zero_of_gt hM hρ hρk hsmall
  have hN : N ≠ 0 := fun h0 ↦ by simp [h0] at hN_bound; linarith
  have hνN : nuRes 1 M ρ k ≠ -((N : ℝ) ^ 2) := by linarith
  obtain ⟨hcosB, hAm_pos, hBm_pos⟩ := cmcBubbleton_AB_pos hM hρ hρk hsmall hs
  have hW_pos := cos_sub_cos_pos_of_nuRes_neg hM hcosB hν
  have hsum_pos : ∀ n : ℤ, 0 < (((N : ℝ) - Real.sqrt (-nuRes 1 M ρ k)) ^ n +
      ((N : ℝ) + Real.sqrt (-nuRes 1 M ρ k)) ^ n) ^ 2 := fun n ↦ by
    have hz : 0 < ((N : ℝ) - Real.sqrt (-nuRes 1 M ρ k)) ^ n *
        ((N : ℝ) + Real.sqrt (-nuRes 1 M ρ k)) ^ n := by
      rw [← mul_zpow]; refine zpow_pos ?_ n
      nlinarith [Real.sq_sqrt (show 0 ≤ -nuRes 1 M ρ k by linarith), hN_bound]
    nlinarith [sq_nonneg (((N : ℝ) - Real.sqrt (-nuRes 1 M ρ k)) ^ n),
      sq_nonneg (((N : ℝ) + Real.sqrt (-nuRes 1 M ρ k)) ^ n), hz]
  have hN2_pos : ∀ n : ℤ, 0 < (N : ℝ) ^ (2 * n) := fun n ↦ by
    rw [zpow_mul]; exact zpow_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hN)) n
  have hR2m_pos : ∀ m : ℤ,
      0 < (Real.cos (Real.pi / M) / Real.cos (((k : ℤ) : ℝ) * Real.pi / (ρ * M))) ^ (2 * m) :=
    fun m ↦ by
      rw [zpow_mul]; exact zpow_pos
        (sq_pos_of_ne_zero (div_ne_zero (cos_pi_div_pos_of_two_lt hM).ne' hcosB)) m
  have ha : ∀ m n, cylSolA M ρ k N quatJ (quatJ * ((cmcBubbletonC2 M ρ k s : ℂ) : ℍ)) (m, n) ≠ 0 :=
    fun m n h0 ↦ by
      have hns := cylSolA_planar_normSq hM hN hcosB hν (cmcBubbletonC2 M ρ k s : ℂ) m n
      dsimp only at hns; rw [h0, map_zero] at hns
      have hpref := div_pos (hR2m_pos m)
        (mul_pos (mul_pos (show (0 : ℝ) < 4 by norm_num) hW_pos) (hN2_pos n))
      have ht1 := mul_pos (mul_pos (hsum_pos n) (sq_pos_of_pos (hAm_pos m))) hW_pos
      have ht2 : 0 ≤ 2 * (((N : ℝ) - Real.sqrt (-nuRes 1 M ρ k)) ^ n -
          ((N : ℝ) + Real.sqrt (-nuRes 1 M ρ k)) ^ n) ^ 2 *
          ‖expParB M ρ k (cmcBubbletonC2 M ρ k s : ℂ) m‖ ^ 2 := by positivity
      linarith [mul_pos hpref (add_pos_of_pos_of_nonneg ht1 ht2)]
  have hb : ∀ m n, cylSolB M ρ k N quatJ (quatJ * ((cmcBubbletonC2 M ρ k s : ℂ) : ℍ)) (m, n) ≠ 0 :=
    fun m n h0 ↦ by
      have hns := cylSolB_planar_normSq hM hN hcosB hν (cmcBubbletonC2 M ρ k s : ℂ) m n
      dsimp only at hns; rw [h0, map_zero, expParC_def] at hns
      have hpref := div_pos (mul_pos (by linarith : 0 < -nuRes 1 M ρ k) (hR2m_pos m))
        (mul_pos (mul_pos (show (0 : ℝ) < 4 by norm_num) hW_pos) (hN2_pos n))
      have ht1 :=
        mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) (hsum_pos n)) (sq_pos_of_pos (hBm_pos m))
      have ht2 : 0 ≤ (((N : ℝ) - Real.sqrt (-nuRes 1 M ρ k)) ^ n -
          ((N : ℝ) + Real.sqrt (-nuRes 1 M ρ k)) ^ n) ^ 2 *
          ‖expParA M ρ k (cmcBubbletonC2 M ρ k s : ℂ) m‖ ^ 2 *
          (Real.cos (2 * Real.pi / M) - Real.cos (2 * (k : ℤ) * Real.pi / (ρ * M))) := by positivity
      linarith [mul_pos hpref (add_pos_of_pos_of_nonneg ht1 ht2)]
  rw [show fhat = cylDarboux M ρ k N quatJ (quatJ * ((cmcBubbletonC2 M ρ k s : ℂ) : ℍ)) by
    funext ⟨m, n⟩
    exact (cylDarboux_eq_expPar hM hN hcosB hν (cmcBubbletonC2 M ρ k s : ℂ) m n).symm]
  obtain ⟨_, hcmc, hper⟩ := cmcBubbleton_isParallelCMC_and_periodic hM hρ hN hcosB hν hs hνN ha hb
  exact ⟨hν, cylDarboux_isDarbouxTransform hM hρ hN hcosB hν hνN ha hb, hcmc, hper⟩
/-- Concrete non-vacuity witness at `(M, \rho, k, N) = (6, 1, 2, 2)`, `s = 1`: `nuRes 1 6 1 2 = -2`
and `expParSurface 6 1 2 2 (cmcBubbletonC2 6 1 2 1)` is a `6`-periodic parallel CMC-`1/2` Darboux
transform of the uniform circular cylinder. -/
theorem cmcBubbleton_example_6_1_2_2 :
    let q : ℤ → ℝ := fun n ↦ (n : ℝ) / (2 : ℤ)
    let fhat := expParSurface 6 1 2 2 (cmcBubbletonC2 6 1 2 1 : ℂ)
    nuRes 1 6 1 2 = -2 ∧ IsDarbouxTransform (circularCylinder q 6) fhat (sorMuH 6) (cylMuV q) (-2) ∧
      IsParallelCMC fhat (sorMuH 6) (cylMuV q) (1 / 2) ∧
      ∀ m n, fhat (m + (1 * 6 : ℕ), n) = fhat (m, n) := by
  intro q fhat; have hnu : nuRes 1 6 1 (2 : ℕ) = -2 := discreteCircle_example_hexagon.1
  have hres := cmcBubbleton_exists_of_gt (M := 6) (ρ := 1) (k := 2) (N := 2) (s := 1)
    (by decide) (by decide) (by decide) (by norm_num) (by rw [hnu]; norm_num) (Or.inl rfl)
  rw [hnu] at hres; exact ⟨hnu, hres.2.1, hres.2.2.1, hres.2.2.2⟩
end DiscreteCMCBubbletons
end Papers.arxiv_2401_06570
