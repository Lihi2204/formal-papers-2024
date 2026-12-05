module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291 (v3), https://arxiv.org/abs/2403.05291,
   DOI: https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05291.QuantizedDiscreteWinding
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Full-Lattice Non-Quantization vs. Quantization Witness for Discrete Winding

Formalization of Section II.B (`arXiv:2403.05291v3`, Eqs. (23)–(27)):
Unconditional full-lattice witness
`exists_lattice_unmodifiedFlux_not_quantized_and_modified_quantized` on a $3 \times 3 \times 3$
periodic cubic lattice with a $U(3)$ eigenframe field and smeared cube $\theta$-gap choice taking
three distinct values $\{0, \pi, 3\pi/2\}$ in $[0, 2\pi) \setminus I_c$ ($\beta = 1/2$), showing
that the modified discrete winding number $W_3^{\mathrm{dis}}$ is an exact integer while the
unmodified flux sum $\frac{1}{2\pi} \sum_p \Phi_p$ fails to be an integer.

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix
open scoped Real

section LatticeModified

variable {Lx Ly Lz N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-! ### 7. Unconditional Full-Lattice Non-Quantization vs. Quantization Witness -/

private noncomputable def witnessQ₁ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (3 : ℂ) / 5
    | 0, 1 => (4 : ℂ) / 5
    | 1, 0 => -(4 : ℂ) / 5
    | 1, 1 => (3 : ℂ) / 5
    | 2, 2 => 1
    | _, _ => 0

private noncomputable def witnessQ₂ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 1, 1 => (3 : ℂ) / 5
    | 1, 2 => ((4 : ℂ) / 5) * Complex.I
    | 2, 1 => ((4 : ℂ) / 5) * Complex.I
    | 2, 2 => (3 : ℂ) / 5
    | _, _ => 0

private noncomputable def witnessQ₃ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (3 : ℂ) / 5
    | 0, 2 => (4 : ℂ) / 5
    | 1, 1 => 1
    | 2, 0 => -(4 : ℂ) / 5
    | 2, 2 => (3 : ℂ) / 5
    | _, _ => 0

private lemma witnessQ₁_mem_unitaryGroup : witnessQ₁ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessQ₁, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, map_ofNat] <;>
    norm_num

private lemma witnessQ₂_mem_unitaryGroup : witnessQ₂ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessQ₂, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, map_ofNat,
      Complex.conj_I] <;> ring_nf <;> norm_num [Complex.I_sq]

private lemma witnessQ₃_mem_unitaryGroup : witnessQ₃ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessQ₃, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, map_ofNat] <;>
    norm_num

private noncomputable def witnessUnitary3 : Matrix.unitaryGroup (Fin 3) ℂ :=
  star (⟨witnessQ₃, witnessQ₃_mem_unitaryGroup⟩ *
    ⟨witnessQ₂, witnessQ₂_mem_unitaryGroup⟩ * ⟨witnessQ₁, witnessQ₁_mem_unitaryGroup⟩)

private noncomputable def witnessFrameA : VertexEigenframe 3 where
  eigvec := 1
  eigval := ![Complex.exp (Complex.I * (Real.pi / 2 : ℝ)),
    Complex.exp (Complex.I * (5 * Real.pi / 4 : ℝ)),
    Complex.exp (Complex.I * (7 * Real.pi / 4 : ℝ))]
  eigval_norm_one := by
    intro n
    have hexp (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    fin_cases n
    · simpa using hexp (Real.pi / 2)
    · simpa using hexp (5 * Real.pi / 4)
    · simpa using hexp (7 * Real.pi / 4)
  eigval_angle_mono := by
    have ha0 := branchArg_zero_eq_exp_I_mul (φ := Real.pi / 2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have ha1 := branchArg_zero_eq_exp_I_mul (φ := 5 * Real.pi / 4)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have ha2 := branchArg_zero_eq_exp_I_mul (φ := 7 * Real.pi / 4)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    intro i j hij; fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      linarith [Real.pi_pos]

private noncomputable def witnessFrameB : VertexEigenframe 3 where
  eigvec := witnessUnitary3
  eigval := witnessFrameA.eigval
  eigval_norm_one := witnessFrameA.eigval_norm_one
  eigval_angle_mono := witnessFrameA.eigval_angle_mono

private noncomputable def witnessFrameC : VertexEigenframe 3 where
  eigvec := ⟨witnessQ₂, witnessQ₂_mem_unitaryGroup⟩
  eigval := witnessFrameA.eigval
  eigval_norm_one := witnessFrameA.eigval_norm_one
  eigval_angle_mono := witnessFrameA.eigval_angle_mono

private noncomputable def witnessVertexField (v : LatticeVertex 3 3 3) : VertexEigenframe 3 :=
  if v = (1, 0, 0) then witnessFrameB
  else if v = (1, 1, 0) then witnessFrameC
  else witnessFrameA

private noncomputable def witnessThetaField (c : LatticeVertex 3 3 3) : ℝ :=
  if c = (0, 0, 0) then Real.pi
  else if c = (1, 0, 0) then 3 * Real.pi / 2
  else 0

private lemma witness_unmodifiedLink_congr {m m' : ℕ} {Eva Evb Eva' Evb' : VertexEigenframe N}
    {θ₁ θ₂ θ₁' θ₂' : ℝ} (hEa : Eva = Eva') (hEb : Evb = Evb')
    (hθ₁ : θ₁ = θ₁') (hθ₂ : θ₂ = θ₂') (hm : m = m')
    {ha : subCount Eva θ₁ θ₂ = m} {hb : subCount Evb θ₁ θ₂ = m}
    {ha' : subCount Eva' θ₁' θ₂' = m'} {hb' : subCount Evb' θ₁' θ₂' = m'} :
    unmodifiedLink Eva Evb θ₁ θ₂ ha hb = unmodifiedLink Eva' Evb' θ₁' θ₂' ha' hb' := by
  subst hEa hEb hθ₁ hθ₂ hm; rfl

private lemma witnessFrameA_eigval_args :
    branchArg 0 (witnessFrameA.eigval 0) = Real.pi / 2 ∧
    branchArg 0 (witnessFrameA.eigval 1) = 5 * Real.pi / 4 ∧
    branchArg 0 (witnessFrameA.eigval 2) = 7 * Real.pi / 4 :=
  ⟨branchArg_zero_eq_exp_I_mul (φ := Real.pi / 2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    branchArg_zero_eq_exp_I_mul (φ := 5 * Real.pi / 4)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    branchArg_zero_eq_exp_I_mul (φ := 7 * Real.pi / 4)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])⟩

private lemma circleDist_ge_of_abs_le {φ a : ℝ}
    (hlo : 1 / 6 ≤ |φ - a|) (hhi : |φ - a| ≤ 2 * Real.pi - 1 / 6) (k : ℤ) :
    1 / 6 ≤ |φ - a - 2 * Real.pi * k| := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hlo' : -(2 * Real.pi - 1 / 6) ≤ φ - a := (abs_le.mp hhi).1
  have hhi' : φ - a ≤ 2 * Real.pi - 1 / 6 := (abs_le.mp hhi).2
  rcases le_or_gt k (-1) with hk | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
    have hge : 1 / 6 ≤ φ - a - 2 * Real.pi * k := by nlinarith
    exact le_trans hge (le_abs_self _)
  · rcases le_or_gt 1 k with hk1 | hk1
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hle : φ - a - 2 * Real.pi * k ≤ -(1 / 6) := by nlinarith
      exact le_trans (by linarith) (neg_le_abs _)
    · have hk0 : k = 0 := by omega
      subst hk0
      simpa using hlo

private lemma witnessThetaField_mem_sdiff (c : LatticeVertex 3 3 3) :
    witnessThetaField c ∈
      Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet witnessVertexField (1 / 2) c := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi2 : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨ha0, ha1, ha2⟩ := witnessFrameA_eigval_args
  have heig_mem (v : LatticeVertex 3 3 3) (n : Fin 3) :
      branchArg 0 ((witnessVertexField v).eigval n) = Real.pi / 2 ∨
      branchArg 0 ((witnessVertexField v).eigval n) = 5 * Real.pi / 4 ∨
      branchArg 0 ((witnessVertexField v).eigval n) = 7 * Real.pi / 4 := by
    have heq : (witnessVertexField v).eigval n = witnessFrameA.eigval n := by
      dsimp [witnessVertexField]; split_ifs <;> rfl
    rw [heq]
    fin_cases n
    · exact Or.inl ha0
    · exact Or.inr (Or.inl ha1)
    · exact Or.inr (Or.inr ha2)
  have hval : witnessThetaField c = 0 ∨ witnessThetaField c = Real.pi ∨
      witnessThetaField c = 3 * Real.pi / 2 := by
    dsimp [witnessThetaField]; split_ifs <;> tauto
  have hIco : witnessThetaField c ∈ Set.Ico 0 (2 * Real.pi) := by
    rcases hval with h | h | h <;> rw [h] <;> constructor <;> linarith
  refine ⟨hIco, ?_⟩
  rw [mem_smearedEigenvalueSet_iff]
  rintro ⟨d, n, _, k, hk⟩
  have h12 : (1 / 2 : ℝ) / (2 * ((3 : ℕ) : ℝ)) = 1 / 12 := by norm_num
  rw [h12] at hk
  have hdist : 1 / 6 ≤ |witnessThetaField c -
      branchArg 0 ((witnessVertexField (cubeCorner c d)).eigval n) - 2 * Real.pi * k| := by
    rcases hval with hφ | hφ | hφ <;>
      rcases heig_mem (cubeCorner c d) n with ha | ha | ha <;>
      rw [hφ, ha]
    · refine circleDist_ge_of_abs_le ?_ ?_ k <;>
        [rw [abs_of_neg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
    · refine circleDist_ge_of_abs_le ?_ ?_ k <;>
        [rw [abs_of_neg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
    · refine circleDist_ge_of_abs_le ?_ ?_ k <;>
        [rw [abs_of_neg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
    · refine circleDist_ge_of_abs_le ?_ ?_ k <;>
        [rw [abs_of_pos (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
    · refine circleDist_ge_of_abs_le ?_ ?_ k <;>
        [rw [abs_of_neg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
    · refine circleDist_ge_of_abs_le ?_ ?_ k <;>
        [rw [abs_of_neg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
    · refine circleDist_ge_of_abs_le ?_ ?_ k <;>
        [rw [abs_of_pos (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
    · refine circleDist_ge_of_abs_le ?_ ?_ k <;>
        [rw [abs_of_pos (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
    · refine circleDist_ge_of_abs_le ?_ ?_ k <;>
        [rw [abs_of_neg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
  linarith

private lemma witness_subIndices_B (θ₁ θ₂ : ℝ) :
    subIndices witnessFrameB θ₁ θ₂ = subIndices witnessFrameA θ₁ θ₂ := by
  ext n; simp [mem_subIndices, witnessFrameB]

private lemma witness_subIndices_C (θ₁ θ₂ : ℝ) :
    subIndices witnessFrameC θ₁ θ₂ = subIndices witnessFrameA θ₁ θ₂ := by
  ext n; simp [mem_subIndices, witnessFrameC]

private lemma witness_subCount_eq_self (v : LatticeVertex 3 3 3) (θ₁ θ₂ : ℝ) :
    subCount (witnessVertexField v) θ₁ θ₂ = subCount witnessFrameA θ₁ θ₂ := by
  have heq : witnessVertexField v = witnessFrameA ∨
      witnessVertexField v = witnessFrameB ∨ witnessVertexField v = witnessFrameC := by
    dsimp [witnessVertexField]; split_ifs <;> simp
  rcases heq with h | h | h
  · rw [h]
  · rw [h, ← subCount_eq_card, ← subCount_eq_card, witness_subIndices_B]
  · rw [h, ← subCount_eq_card, ← subCount_eq_card, witness_subIndices_C]

private lemma witness_edgeSortedCountCompatible :
    EdgeSortedCountCompatible witnessVertexField witnessThetaField := by
  intro e j
  change subCount _ _ _ = subCount _ _ _
  rw [witness_subCount_eq_self, witness_subCount_eq_self]

private lemma witness_subIndices_zero_pi : subIndices witnessFrameA 0 Real.pi = {0} := by
  obtain ⟨ha0, ha1, ha2⟩ := witnessFrameA_eigval_args
  ext n; simp only [mem_subIndices, min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le,
    Finset.mem_singleton]
  fin_cases n
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    change 0 < branchArg 0 (witnessFrameA.eigval 0) ∧
      branchArg 0 (witnessFrameA.eigval 0) < Real.pi
    rw [ha0]; constructor <;> linarith [Real.pi_pos]
  · refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
    change 0 < branchArg 0 (witnessFrameA.eigval 1) ∧
      branchArg 0 (witnessFrameA.eigval 1) < Real.pi at h
    rw [ha1] at h; linarith [Real.pi_pos]
  · refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
    change 0 < branchArg 0 (witnessFrameA.eigval 2) ∧
      branchArg 0 (witnessFrameA.eigval 2) < Real.pi at h
    rw [ha2] at h; linarith [Real.pi_pos]

private lemma witness_subIndices_pi_three_pi_div_two :
    subIndices witnessFrameA Real.pi (3 * Real.pi / 2) = {1} := by
  obtain ⟨ha0, ha1, ha2⟩ := witnessFrameA_eigval_args
  have hlt : Real.pi < 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  ext n; simp only [mem_subIndices, min_eq_left hlt.le, max_eq_right hlt.le,
    Finset.mem_singleton]
  fin_cases n
  · refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
    change Real.pi < branchArg 0 (witnessFrameA.eigval 0) ∧
      branchArg 0 (witnessFrameA.eigval 0) < 3 * Real.pi / 2 at h
    rw [ha0] at h; linarith [Real.pi_pos]
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    change Real.pi < branchArg 0 (witnessFrameA.eigval 1) ∧
      branchArg 0 (witnessFrameA.eigval 1) < 3 * Real.pi / 2
    rw [ha1]; constructor <;> linarith [Real.pi_pos]
  · refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
    change Real.pi < branchArg 0 (witnessFrameA.eigval 2) ∧
      branchArg 0 (witnessFrameA.eigval 2) < 3 * Real.pi / 2 at h
    rw [ha2] at h; linarith [Real.pi_pos]

private lemma witness_subIndices_zero_three_pi_div_two :
    subIndices witnessFrameA 0 (3 * Real.pi / 2) = {0, 1} := by
  obtain ⟨ha0, ha1, ha2⟩ := witnessFrameA_eigval_args
  have hlt : (0 : ℝ) < 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  ext n; simp only [mem_subIndices, min_eq_left hlt.le, max_eq_right hlt.le,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases n
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
    change 0 < branchArg 0 (witnessFrameA.eigval 0) ∧
      branchArg 0 (witnessFrameA.eigval 0) < 3 * Real.pi / 2
    rw [ha0]; constructor <;> linarith [Real.pi_pos]
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ?_⟩
    change 0 < branchArg 0 (witnessFrameA.eigval 1) ∧
      branchArg 0 (witnessFrameA.eigval 1) < 3 * Real.pi / 2
    rw [ha1]; constructor <;> linarith [Real.pi_pos]
  · refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h⟩
    change 0 < branchArg 0 (witnessFrameA.eigval 2) ∧
      branchArg 0 (witnessFrameA.eigval 2) < 3 * Real.pi / 2 at h
    rw [ha2] at h; linarith [Real.pi_pos]

private lemma witness_orderEmb_B {θ₁ θ₂ : ℝ} {k : ℕ}
    (ha : subCount witnessFrameA θ₁ θ₂ = k) (hb : subCount witnessFrameB θ₁ θ₂ = k)
    (q : Fin k) :
    (subIndices witnessFrameB θ₁ θ₂).orderEmbOfFin ((subCount_eq_card _ _ _).trans hb) q =
      (subIndices witnessFrameA θ₁ θ₂).orderEmbOfFin ((subCount_eq_card _ _ _).trans ha) q := by
  have huniq := Finset.orderEmbOfFin_unique ((subCount_eq_card _ _ _).trans hb)
    (f := (subIndices witnessFrameA θ₁ θ₂).orderEmbOfFin ((subCount_eq_card _ _ _).trans ha))
    (fun q' ↦ by rw [witness_subIndices_B]; exact Finset.orderEmbOfFin_mem _ _ q')
    ((subIndices witnessFrameA θ₁ θ₂).orderEmbOfFin ((subCount_eq_card _ _ _).trans ha)).strictMono
  exact (congr_fun huniq q).symm

private lemma witness_orderEmb_C {θ₁ θ₂ : ℝ} {k : ℕ}
    (ha : subCount witnessFrameA θ₁ θ₂ = k) (hc : subCount witnessFrameC θ₁ θ₂ = k)
    (q : Fin k) :
    (subIndices witnessFrameC θ₁ θ₂).orderEmbOfFin ((subCount_eq_card _ _ _).trans hc) q =
      (subIndices witnessFrameA θ₁ θ₂).orderEmbOfFin ((subCount_eq_card _ _ _).trans ha) q := by
  have huniq := Finset.orderEmbOfFin_unique ((subCount_eq_card _ _ _).trans hc)
    (f := (subIndices witnessFrameA θ₁ θ₂).orderEmbOfFin ((subCount_eq_card _ _ _).trans ha))
    (fun q' ↦ by rw [witness_subIndices_C]; exact Finset.orderEmbOfFin_mem _ _ q')
    ((subIndices witnessFrameA θ₁ θ₂).orderEmbOfFin ((subCount_eq_card _ _ _).trans ha)).strictMono
  exact (congr_fun huniq q).symm

private lemma witness_AB_matrix_entries :
    (∑ r : Fin 3, star ((witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0) *
      (witnessFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0 = (45 - 64 * Complex.I) / 125) ∧
    (∑ r : Fin 3, star ((witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0) *
      (witnessFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1 = (60 + 48 * Complex.I) / 125) ∧
    (∑ r : Fin 3, star ((witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1) *
      (witnessFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0 = -12 / 25) ∧
    (∑ r : Fin 3, star ((witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1) *
      (witnessFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1 = 9 / 25) := by
  have hBstar : star (witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) =
      witnessQ₃ * witnessQ₂ * witnessQ₁ := by
    change star (star (witnessQ₃ * witnessQ₂ * witnessQ₁)) = _
    simp
  have hA1 : (witnessFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) = 1 := rfl
  have hdot (cB cA : Fin 3) :
      (∑ r : Fin 3, star ((witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r cB) *
        (witnessFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r cA) =
        (witnessQ₃ * witnessQ₂ * witnessQ₁) cB cA := by
    simp only [hA1, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    change (star (witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ)) cB cA = _
    rw [hBstar]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdot 0 0]; simp [witnessQ₁, witnessQ₂, witnessQ₃, Matrix.mul_apply,
    Fin.sum_univ_three]; ring
  · rw [hdot 0 1]; simp [witnessQ₁, witnessQ₂, witnessQ₃, Matrix.mul_apply,
    Fin.sum_univ_three]; ring
  · rw [hdot 1 0]; simp [witnessQ₁, witnessQ₂, witnessQ₃, Matrix.mul_apply,
    Fin.sum_univ_three]; ring
  · rw [hdot 1 1]; simp [witnessQ₁, witnessQ₂, witnessQ₃, Matrix.mul_apply,
    Fin.sum_univ_three]; ring

private lemma witness_AC_matrix_entries :
    (∑ r : Fin 3, star ((witnessFrameC.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0) *
      (witnessFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0 = 1) ∧
    (∑ r : Fin 3, star ((witnessFrameC.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0) *
      (witnessFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1 = 0) ∧
    (∑ r : Fin 3, star ((witnessFrameC.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1) *
      (witnessFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0 = 0) ∧
    (∑ r : Fin 3, star ((witnessFrameC.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1) *
      (witnessFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1 = 3 / 5) := by
  have hC : (witnessFrameC.eigvec : Matrix (Fin 3) (Fin 3) ℂ) = witnessQ₂ := rfl
  have hA : (witnessFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [hC, hA, witnessQ₂, Fin.sum_univ_three, map_ofNat]

private lemma witness_BC_matrix_entries :
    (∑ r : Fin 3, star ((witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0) *
      (witnessFrameC.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0 = (45 - 64 * Complex.I) / 125) ∧
    (∑ r : Fin 3, star ((witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0) *
      (witnessFrameC.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1 = (180 + 384 * Complex.I) / 625) ∧
    (∑ r : Fin 3, star ((witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1) *
      (witnessFrameC.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 0 = -12 / 25) ∧
    (∑ r : Fin 3, star ((witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1) *
      (witnessFrameC.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r 1 = -53 / 125) := by
  have hBstar : star (witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) =
      witnessQ₃ * witnessQ₂ * witnessQ₁ := by
    change star (star (witnessQ₃ * witnessQ₂ * witnessQ₁)) = _
    simp
  have hC : (witnessFrameC.eigvec : Matrix (Fin 3) (Fin 3) ℂ) = witnessQ₂ := rfl
  have hQ21 : (witnessQ₂ * witnessQ₁) 0 0 = 3 / 5 ∧ (witnessQ₂ * witnessQ₁) 1 0 = -12 / 25 ∧
      (witnessQ₂ * witnessQ₁) 2 0 = -16 * Complex.I / 25 ∧
      (witnessQ₂ * witnessQ₁) 0 1 = 4 / 5 ∧ (witnessQ₂ * witnessQ₁) 1 1 = 9 / 25 ∧
      (witnessQ₂ * witnessQ₁) 2 1 = 12 * Complex.I / 25 ∧
      (witnessQ₂ * witnessQ₁) 0 2 = 0 ∧ (witnessQ₂ * witnessQ₁) 1 2 = 4 * Complex.I / 5 ∧
      (witnessQ₂ * witnessQ₁) 2 2 = 3 / 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [witnessQ₁, witnessQ₂, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [witnessQ₁, witnessQ₂, Matrix.mul_apply, Fin.sum_univ_three]; ring
    · simp [witnessQ₁, witnessQ₂, Matrix.mul_apply, Fin.sum_univ_three]; ring
    · simp [witnessQ₁, witnessQ₂, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [witnessQ₁, witnessQ₂, Matrix.mul_apply, Fin.sum_univ_three]; ring
    · simp [witnessQ₁, witnessQ₂, Matrix.mul_apply, Fin.sum_univ_three]; ring
    · simp [witnessQ₁, witnessQ₂, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [witnessQ₁, witnessQ₂, Matrix.mul_apply, Fin.sum_univ_three]; ring
    · simp [witnessQ₁, witnessQ₂, Matrix.mul_apply, Fin.sum_univ_three]
  have hB00 : (witnessQ₃ * witnessQ₂ * witnessQ₁) 0 0 = (45 - 64 * Complex.I) / 125 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three, hQ21.1, hQ21.2.1, hQ21.2.2.1]
    simp [witnessQ₃]; ring
  have hB01 : (witnessQ₃ * witnessQ₂ * witnessQ₁) 0 1 = (60 + 48 * Complex.I) / 125 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three, hQ21.2.2.2.1, hQ21.2.2.2.2.1,
      hQ21.2.2.2.2.2.1]
    simp [witnessQ₃]; ring
  have hB02 : (witnessQ₃ * witnessQ₂ * witnessQ₁) 0 2 = 12 / 25 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three, hQ21.2.2.2.2.2.2.1,
      hQ21.2.2.2.2.2.2.2.1, hQ21.2.2.2.2.2.2.2.2]
    simp [witnessQ₃]; ring
  have hB10 : (witnessQ₃ * witnessQ₂ * witnessQ₁) 1 0 = -12 / 25 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three, hQ21.1, hQ21.2.1, hQ21.2.2.1]
    simp [witnessQ₃]
  have hB11 : (witnessQ₃ * witnessQ₂ * witnessQ₁) 1 1 = 9 / 25 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three, hQ21.2.2.2.1, hQ21.2.2.2.2.1,
      hQ21.2.2.2.2.2.1]
    simp [witnessQ₃]
  have hB12 : (witnessQ₃ * witnessQ₂ * witnessQ₁) 1 2 = 4 * Complex.I / 5 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three, hQ21.2.2.2.2.2.2.1,
      hQ21.2.2.2.2.2.2.2.1, hQ21.2.2.2.2.2.2.2.2]
    simp [witnessQ₃]
  have hdot (cB cC : Fin 3) :
      (∑ r : Fin 3, star ((witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r cB) *
        (witnessFrameC.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r cC) =
        ∑ r : Fin 3, (witnessQ₃ * witnessQ₂ * witnessQ₁) cB r * witnessQ₂ r cC := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : star ((witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r cB) =
        (witnessQ₃ * witnessQ₂ * witnessQ₁) cB r := by
      change (star (witnessFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ)) cB r = _
      rw [hBstar]
    rw [hr, hC]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdot 0 0, Fin.sum_univ_three, hB00]
    simp [witnessQ₂]
  · rw [hdot 0 1, Fin.sum_univ_three, hB01, hB02]
    simp [witnessQ₂]; ring
  · rw [hdot 1 0, Fin.sum_univ_three, hB10]
    simp [witnessQ₂]
  · rw [hdot 1 1, Fin.sum_univ_three, hB11, hB12]
    simp [witnessQ₂]; ring_nf; norm_num [Complex.I_sq]

private lemma witness_angle_lt_cases {ψ₁ ψ₂ : ℝ} (hψ : ψ₁ < ψ₂)
    (hψ₁ : ψ₁ = 0 ∨ ψ₁ = Real.pi ∨ ψ₁ = 3 * Real.pi / 2)
    (hψ₂ : ψ₂ = 0 ∨ ψ₂ = Real.pi ∨ ψ₂ = 3 * Real.pi / 2) :
    (ψ₁ = 0 ∧ ψ₂ = Real.pi) ∨ (ψ₁ = Real.pi ∧ ψ₂ = 3 * Real.pi / 2) ∨
      (ψ₁ = 0 ∧ ψ₂ = 3 * Real.pi / 2) := by
  rcases hψ₁ with rfl | rfl | rfl <;> rcases hψ₂ with rfl | rfl | rfl <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩) |
      exact Or.inr (Or.inr ⟨rfl, rfl⟩) | (exfalso; linarith [Real.pi_pos])

private lemma witness_subCount_zero_pi_eq_one : subCount witnessFrameA 0 Real.pi = 1 := by
  rw [← subCount_eq_card, witness_subIndices_zero_pi, Finset.card_singleton]

private lemma witness_orderEmb_zero_pi (ha : subCount witnessFrameA 0 Real.pi = 1) :
    (subIndices witnessFrameA 0 Real.pi).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans ha) 0 = 0 := by
  have h := Finset.orderEmbOfFin_mem (subIndices witnessFrameA 0 Real.pi)
    ((subCount_eq_card _ _ _).trans ha) 0
  have h' : (subIndices witnessFrameA 0 Real.pi).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans ha) 0 ∈ ({0} : Finset (Fin 3)) := by
    rwa [← witness_subIndices_zero_pi]
  exact Finset.mem_singleton.mp h'

private lemma witness_subCount_pi_three_pi_div_two_eq_one :
    subCount witnessFrameA Real.pi (3 * Real.pi / 2) = 1 := by
  rw [← subCount_eq_card, witness_subIndices_pi_three_pi_div_two, Finset.card_singleton]

private lemma witness_orderEmb_pi_three_pi_div_two
    (ha : subCount witnessFrameA Real.pi (3 * Real.pi / 2) = 1) :
    (subIndices witnessFrameA Real.pi (3 * Real.pi / 2)).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans ha) 0 = 1 := by
  have h := Finset.orderEmbOfFin_mem (subIndices witnessFrameA Real.pi (3 * Real.pi / 2))
    ((subCount_eq_card _ _ _).trans ha) 0
  have h' : (subIndices witnessFrameA Real.pi (3 * Real.pi / 2)).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans ha) 0 ∈ ({1} : Finset (Fin 3)) := by
    rwa [← witness_subIndices_pi_three_pi_div_two]
  exact Finset.mem_singleton.mp h'

private lemma witness_subCount_zero_three_pi_div_two_eq_two :
    subCount witnessFrameA 0 (3 * Real.pi / 2) = 2 := by
  rw [← subCount_eq_card, witness_subIndices_zero_three_pi_div_two]; decide

private lemma witness_orderEmb_zero_three_pi_div_two_0
    (ha : subCount witnessFrameA 0 (3 * Real.pi / 2) = 2) :
    (subIndices witnessFrameA 0 (3 * Real.pi / 2)).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans ha) 0 = 0 := by
  have h0 := Finset.orderEmbOfFin_mem
    (subIndices witnessFrameA 0 (3 * Real.pi / 2)) ((subCount_eq_card _ _ _).trans ha) 0
  have h1 := Finset.orderEmbOfFin_mem
    (subIndices witnessFrameA 0 (3 * Real.pi / 2)) ((subCount_eq_card _ _ _).trans ha) 1
  have h0' : (subIndices witnessFrameA 0 (3 * Real.pi / 2)).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans ha) 0 ∈ ({0, 1} : Finset (Fin 3)) := by
    rwa [← witness_subIndices_zero_three_pi_div_two]
  have h1' : (subIndices witnessFrameA 0 (3 * Real.pi / 2)).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans ha) 1 ∈ ({0, 1} : Finset (Fin 3)) := by
    rwa [← witness_subIndices_zero_three_pi_div_two]
  have hlt := ((subIndices witnessFrameA 0 (3 * Real.pi / 2)).orderEmbOfFin
    ((subCount_eq_card _ _ _).trans ha)).strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0' h1'
  rcases h0' with h | h <;> rcases h1' with h' | h' <;> omega

private lemma witness_orderEmb_zero_three_pi_div_two_1
    (ha : subCount witnessFrameA 0 (3 * Real.pi / 2) = 2) :
    (subIndices witnessFrameA 0 (3 * Real.pi / 2)).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans ha) 1 = 1 := by
  have h1 := Finset.orderEmbOfFin_mem
    (subIndices witnessFrameA 0 (3 * Real.pi / 2)) ((subCount_eq_card _ _ _).trans ha) 1
  have h1' : (subIndices witnessFrameA 0 (3 * Real.pi / 2)).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans ha) 1 ∈ ({0, 1} : Finset (Fin 3)) := by
    rwa [← witness_subIndices_zero_three_pi_div_two]
  have hlt := ((subIndices witnessFrameA 0 (3 * Real.pi / 2)).orderEmbOfFin
    ((subCount_eq_card _ _ _).trans ha)).strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1'
  rcases h1' with h | h <;> omega

private lemma witness_overlapMatrix_det_conj {m : ℕ} (F₁ F₂ : VertexEigenframe 3)
    (θ₁ θ₂ : ℝ) (h1 : subCount F₁ θ₁ θ₂ = m) (h2 : subCount F₂ θ₁ θ₂ = m) :
    (overlapMatrix F₂ F₁ θ₁ θ₂ h2 h1).det = star (overlapMatrix F₁ F₂ θ₁ θ₂ h1 h2).det := by
  have hstar : overlapMatrix F₂ F₁ θ₁ θ₂ h2 h1 = (overlapMatrix F₁ F₂ θ₁ θ₂ h1 h2)ᴴ := by
    ext r c
    simp only [overlapMatrix_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hstar, Matrix.det_conjTranspose]

private lemma witness_overlapMatrix_det_AB {ψ₁ ψ₂ : ℝ} (hψ : ψ₁ < ψ₂)
    (hψ₁ : ψ₁ = 0 ∨ ψ₁ = Real.pi ∨ ψ₁ = 3 * Real.pi / 2)
    (hψ₂ : ψ₂ = 0 ∨ ψ₂ = Real.pi ∨ ψ₂ = 3 * Real.pi / 2)
    {k : ℕ} (ha1 : subCount witnessFrameA ψ₁ ψ₂ = k)
    (hb1 : subCount witnessFrameB ψ₁ ψ₂ = k) :
    (ψ₁ = 0 ∧ ψ₂ = Real.pi ∧
      (overlapMatrix witnessFrameA witnessFrameB ψ₁ ψ₂ ha1 hb1).det =
        (45 - 64 * Complex.I) / 125) ∨
    (ψ₁ = Real.pi ∧ ψ₂ = 3 * Real.pi / 2 ∧
      (overlapMatrix witnessFrameA witnessFrameB ψ₁ ψ₂ ha1 hb1).det = 9 / 25) ∨
    (ψ₁ = 0 ∧ ψ₂ = 3 * Real.pi / 2 ∧
      (overlapMatrix witnessFrameA witnessFrameB ψ₁ ψ₂ ha1 hb1).det = 9 / 25) := by
  rcases witness_angle_lt_cases hψ hψ₁ hψ₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; refine ⟨rfl, rfl, ?_⟩
    obtain rfl : k = 1 := ha1.symm.trans witness_subCount_zero_pi_eq_one
    rw [Matrix.det_fin_one, overlapMatrix_apply, Fin.sum_univ_three]
    simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1, witness_orderEmb_zero_pi ha1]
    rw [← witness_AB_matrix_entries.1, Fin.sum_univ_three]
  · right; left; refine ⟨rfl, rfl, ?_⟩
    obtain rfl : k = 1 := ha1.symm.trans witness_subCount_pi_three_pi_div_two_eq_one
    rw [Matrix.det_fin_one, overlapMatrix_apply, Fin.sum_univ_three]
    simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1,
      witness_orderEmb_pi_three_pi_div_two ha1]
    rw [← witness_AB_matrix_entries.2.2.2, Fin.sum_univ_three]
  · right; right; refine ⟨rfl, rfl, ?_⟩
    obtain rfl : k = 2 := ha1.symm.trans witness_subCount_zero_three_pi_div_two_eq_two
    have h0 := witness_orderEmb_zero_three_pi_div_two_0 ha1
    have h1 := witness_orderEmb_zero_three_pi_div_two_1 ha1
    rw [Matrix.det_fin_two]
    have he00 : overlapMatrix witnessFrameA witnessFrameB 0 (3 * Real.pi / 2) ha1 hb1 0 0 =
        (45 - 64 * Complex.I) / 125 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1, h0]
      rw [← witness_AB_matrix_entries.1, Fin.sum_univ_three]
    have he01 : overlapMatrix witnessFrameA witnessFrameB 0 (3 * Real.pi / 2) ha1 hb1 0 1 =
        (60 + 48 * Complex.I) / 125 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1, h0, h1]
      rw [← witness_AB_matrix_entries.2.1, Fin.sum_univ_three]
    have he10 : overlapMatrix witnessFrameA witnessFrameB 0 (3 * Real.pi / 2) ha1 hb1 1 0 =
        -12 / 25 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1, h1, h0]
      rw [← witness_AB_matrix_entries.2.2.1, Fin.sum_univ_three]
    have he11 : overlapMatrix witnessFrameA witnessFrameB 0 (3 * Real.pi / 2) ha1 hb1 1 1 =
        9 / 25 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1, h1]
      rw [← witness_AB_matrix_entries.2.2.2, Fin.sum_univ_three]
    rw [he00, he01, he10, he11]; ring

private lemma witness_overlapMatrix_det_AC {ψ₁ ψ₂ : ℝ} (hψ : ψ₁ < ψ₂)
    (hψ₁ : ψ₁ = 0 ∨ ψ₁ = Real.pi ∨ ψ₁ = 3 * Real.pi / 2)
    (hψ₂ : ψ₂ = 0 ∨ ψ₂ = Real.pi ∨ ψ₂ = 3 * Real.pi / 2)
    {k : ℕ} (ha1 : subCount witnessFrameA ψ₁ ψ₂ = k)
    (hc1 : subCount witnessFrameC ψ₁ ψ₂ = k) :
    (ψ₁ = 0 ∧ ψ₂ = Real.pi ∧
      (overlapMatrix witnessFrameA witnessFrameC ψ₁ ψ₂ ha1 hc1).det = 1) ∨
    (ψ₁ = Real.pi ∧ ψ₂ = 3 * Real.pi / 2 ∧
      (overlapMatrix witnessFrameA witnessFrameC ψ₁ ψ₂ ha1 hc1).det = 3 / 5) ∨
    (ψ₁ = 0 ∧ ψ₂ = 3 * Real.pi / 2 ∧
      (overlapMatrix witnessFrameA witnessFrameC ψ₁ ψ₂ ha1 hc1).det = 3 / 5) := by
  rcases witness_angle_lt_cases hψ hψ₁ hψ₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; refine ⟨rfl, rfl, ?_⟩
    obtain rfl : k = 1 := ha1.symm.trans witness_subCount_zero_pi_eq_one
    rw [Matrix.det_fin_one, overlapMatrix_apply, Fin.sum_univ_three]
    simp only [subEigenframeOf_apply, witness_orderEmb_C ha1 hc1, witness_orderEmb_zero_pi ha1]
    rw [← witness_AC_matrix_entries.1, Fin.sum_univ_three]
  · right; left; refine ⟨rfl, rfl, ?_⟩
    obtain rfl : k = 1 := ha1.symm.trans witness_subCount_pi_three_pi_div_two_eq_one
    rw [Matrix.det_fin_one, overlapMatrix_apply, Fin.sum_univ_three]
    simp only [subEigenframeOf_apply, witness_orderEmb_C ha1 hc1,
      witness_orderEmb_pi_three_pi_div_two ha1]
    rw [← witness_AC_matrix_entries.2.2.2, Fin.sum_univ_three]
  · right; right; refine ⟨rfl, rfl, ?_⟩
    obtain rfl : k = 2 := ha1.symm.trans witness_subCount_zero_three_pi_div_two_eq_two
    have h0 := witness_orderEmb_zero_three_pi_div_two_0 ha1
    have h1 := witness_orderEmb_zero_three_pi_div_two_1 ha1
    rw [Matrix.det_fin_two]
    have he00 : overlapMatrix witnessFrameA witnessFrameC 0 (3 * Real.pi / 2) ha1 hc1 0 0 = 1 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_C ha1 hc1, h0]
      rw [← witness_AC_matrix_entries.1, Fin.sum_univ_three]
    have he01 : overlapMatrix witnessFrameA witnessFrameC 0 (3 * Real.pi / 2) ha1 hc1 0 1 = 0 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_C ha1 hc1, h0, h1]
      rw [← witness_AC_matrix_entries.2.1, Fin.sum_univ_three]
    have he10 : overlapMatrix witnessFrameA witnessFrameC 0 (3 * Real.pi / 2) ha1 hc1 1 0 = 0 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_C ha1 hc1, h1, h0]
      rw [← witness_AC_matrix_entries.2.2.1, Fin.sum_univ_three]
    have he11 : overlapMatrix witnessFrameA witnessFrameC 0 (3 * Real.pi / 2) ha1 hc1 1 1 =
        3 / 5 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_C ha1 hc1, h1]
      rw [← witness_AC_matrix_entries.2.2.2, Fin.sum_univ_three]
    rw [he00, he01, he10, he11]; ring

private lemma witness_overlapMatrix_det_CB {ψ₁ ψ₂ : ℝ} (hψ : ψ₁ < ψ₂)
    (hψ₁ : ψ₁ = 0 ∨ ψ₁ = Real.pi ∨ ψ₁ = 3 * Real.pi / 2)
    (hψ₂ : ψ₂ = 0 ∨ ψ₂ = Real.pi ∨ ψ₂ = 3 * Real.pi / 2)
    {k : ℕ} (ha1 : subCount witnessFrameA ψ₁ ψ₂ = k)
    (hc1 : subCount witnessFrameC ψ₁ ψ₂ = k)
    (hb1 : subCount witnessFrameB ψ₁ ψ₂ = k) :
    (ψ₁ = 0 ∧ ψ₂ = Real.pi ∧
      (overlapMatrix witnessFrameC witnessFrameB ψ₁ ψ₂ hc1 hb1).det =
        (45 - 64 * Complex.I) / 125) ∨
    (ψ₁ = Real.pi ∧ ψ₂ = 3 * Real.pi / 2 ∧
      (overlapMatrix witnessFrameC witnessFrameB ψ₁ ψ₂ hc1 hb1).det = -53 / 125) ∨
    (ψ₁ = 0 ∧ ψ₂ = 3 * Real.pi / 2 ∧
      (overlapMatrix witnessFrameC witnessFrameB ψ₁ ψ₂ hc1 hb1).det =
        (-9 + 320 * Complex.I) / 625) := by
  rcases witness_angle_lt_cases hψ hψ₁ hψ₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; refine ⟨rfl, rfl, ?_⟩
    obtain rfl : k = 1 := ha1.symm.trans witness_subCount_zero_pi_eq_one
    rw [Matrix.det_fin_one, overlapMatrix_apply, Fin.sum_univ_three]
    simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1, witness_orderEmb_C ha1 hc1,
      witness_orderEmb_zero_pi ha1]
    rw [← witness_BC_matrix_entries.1, Fin.sum_univ_three]
  · right; left; refine ⟨rfl, rfl, ?_⟩
    obtain rfl : k = 1 := ha1.symm.trans witness_subCount_pi_three_pi_div_two_eq_one
    rw [Matrix.det_fin_one, overlapMatrix_apply, Fin.sum_univ_three]
    simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1, witness_orderEmb_C ha1 hc1,
      witness_orderEmb_pi_three_pi_div_two ha1]
    rw [← witness_BC_matrix_entries.2.2.2, Fin.sum_univ_three]
  · right; right; refine ⟨rfl, rfl, ?_⟩
    obtain rfl : k = 2 := ha1.symm.trans witness_subCount_zero_three_pi_div_two_eq_two
    have h0 := witness_orderEmb_zero_three_pi_div_two_0 ha1
    have h1 := witness_orderEmb_zero_three_pi_div_two_1 ha1
    rw [Matrix.det_fin_two]
    have he00 : overlapMatrix witnessFrameC witnessFrameB 0 (3 * Real.pi / 2) hc1 hb1 0 0 =
        (45 - 64 * Complex.I) / 125 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1, witness_orderEmb_C ha1 hc1, h0]
      rw [← witness_BC_matrix_entries.1, Fin.sum_univ_three]
    have he01 : overlapMatrix witnessFrameC witnessFrameB 0 (3 * Real.pi / 2) hc1 hb1 0 1 =
        (180 + 384 * Complex.I) / 625 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1, witness_orderEmb_C ha1 hc1,
        h0, h1]
      rw [← witness_BC_matrix_entries.2.1, Fin.sum_univ_three]
    have he10 : overlapMatrix witnessFrameC witnessFrameB 0 (3 * Real.pi / 2) hc1 hb1 1 0 =
        -12 / 25 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1, witness_orderEmb_C ha1 hc1,
        h1, h0]
      rw [← witness_BC_matrix_entries.2.2.1, Fin.sum_univ_three]
    have he11 : overlapMatrix witnessFrameC witnessFrameB 0 (3 * Real.pi / 2) hc1 hb1 1 1 =
        -53 / 125 := by
      rw [overlapMatrix_apply, Fin.sum_univ_three]
      simp only [subEigenframeOf_apply, witness_orderEmb_B ha1 hb1, witness_orderEmb_C ha1 hc1, h1]
      rw [← witness_BC_matrix_entries.2.2.2, Fin.sum_univ_three]
    rw [he00, he01, he10, he11]; ring

private lemma witness_overlapMatrix_det_ne_zero (Eva Evb : VertexEigenframe 3)
    (hEa : Eva = witnessFrameA ∨ Eva = witnessFrameB ∨ Eva = witnessFrameC)
    (hEb : Evb = witnessFrameA ∨ Evb = witnessFrameB ∨ Evb = witnessFrameC) (θ₁ θ₂ : ℝ)
    (hθ₁ : θ₁ = 0 ∨ θ₁ = Real.pi ∨ θ₁ = 3 * Real.pi / 2)
    (hθ₂ : θ₂ = 0 ∨ θ₂ = Real.pi ∨ θ₂ = 3 * Real.pi / 2)
    {m : ℕ} (ha : subCount Eva θ₁ θ₂ = m) (hb : subCount Evb θ₁ θ₂ = m) :
    (overlapMatrix Eva Evb θ₁ θ₂ ha hb).det ≠ 0 := by
  have hunit (F : VertexEigenframe 3) (φ₁ φ₂ : ℝ) {k : ℕ}
      (h1 : subCount F φ₁ φ₂ = k) (h2 : subCount F φ₁ φ₂ = k) :
      (overlapMatrix F F φ₁ φ₂ h1 h2).det ≠ 0 := by
    have hone : overlapMatrix F F φ₁ φ₂ h1 h2 = 1 := by
      ext r c; simp only [overlapMatrix_apply, subEigenframeOf_apply, Matrix.one_apply]
      have hemb : ∀ q : Fin k,
          (subIndices F φ₁ φ₂).orderEmbOfFin ((subCount_eq_card F φ₁ φ₂).trans h1) q =
          (subIndices F φ₁ φ₂).orderEmbOfFin ((subCount_eq_card F φ₁ φ₂).trans h2) q :=
        fun q ↦ by congr 1
      simp_rw [hemb]
      set idx := (subIndices F φ₁ φ₂).orderEmbOfFin ((subCount_eq_card F φ₁ φ₂).trans h2)
      have hU := congr_fun (congr_fun (Matrix.UnitaryGroup.star_mul_self F.eigvec) (idx r)) (idx c)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hU
      rw [hU]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : idx r ≠ idx c := fun h ↦ hrc (idx.injective h)
        simp [hrc, hne]
    rw [hone, Matrix.det_one]; exact one_ne_zero
  have hswap : ∀ {F₁ F₂ : VertexEigenframe 3} {φ₁ φ₂ : ℝ} {k : ℕ}
      (h1 : subCount F₁ φ₁ φ₂ = k) (h2 : subCount F₂ φ₁ φ₂ = k),
      (overlapMatrix F₂ F₁ φ₁ φ₂ h2 h1).det = star (overlapMatrix F₁ F₂ φ₁ φ₂ h1 h2).det := by
    intro F₁ F₂ φ₁ φ₂ k h1 h2
    have hstar : overlapMatrix F₂ F₁ φ₁ φ₂ h2 h1 =
        (overlapMatrix F₁ F₂ φ₁ φ₂ h1 h2)ᴴ := by
      ext r c; simp [overlapMatrix_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [hstar, Matrix.det_conjTranspose]
  have hAB : ∀ (φ₁ φ₂ : ℝ), (φ₁ = 0 ∨ φ₁ = Real.pi ∨ φ₁ = 3 * Real.pi / 2) →
      (φ₂ = 0 ∨ φ₂ = Real.pi ∨ φ₂ = 3 * Real.pi / 2) → ∀ {k : ℕ}
      (ha' : subCount witnessFrameA φ₁ φ₂ = k) (hb' : subCount witnessFrameB φ₁ φ₂ = k),
      (overlapMatrix witnessFrameA witnessFrameB φ₁ φ₂ ha' hb').det ≠ 0 := by
    intro φ₁ φ₂ h1 h2 k ha' hb'
    rcases lt_trichotomy φ₁ φ₂ with hlt | rfl | hgt
    · rcases witness_overlapMatrix_det_AB hlt h1 h2 ha' hb' with ⟨_, _, hd⟩ | ⟨_, _, hd⟩ | ⟨_, _,
      hd⟩
      · rw [hd]; intro h0; have him := congr_arg Complex.im h0; simp at him
      · rw [hd]; norm_num
      · rw [hd]; norm_num
    · have hk0 : k = 0 := by rw [← ha', subCount_self]
      subst hk0; rw [Matrix.det_fin_zero]; exact one_ne_zero
    · rw [overlapMatrix_det_swap_angles witnessFrameA witnessFrameB φ₂ φ₁
        ((subCount_symm _ _ _).trans ha') ((subCount_symm _ _ _).trans hb') ha' hb']
      rcases witness_overlapMatrix_det_AB hgt h2 h1 _ _ with ⟨_, _, hd⟩ | ⟨_, _, hd⟩ | ⟨_, _, hd⟩
      · rw [hd]; intro h0; have him := congr_arg Complex.im h0; simp at him
      · rw [hd]; norm_num
      · rw [hd]; norm_num
  have hAC : ∀ (φ₁ φ₂ : ℝ), (φ₁ = 0 ∨ φ₁ = Real.pi ∨ φ₁ = 3 * Real.pi / 2) →
      (φ₂ = 0 ∨ φ₂ = Real.pi ∨ φ₂ = 3 * Real.pi / 2) → ∀ {k : ℕ}
      (ha' : subCount witnessFrameA φ₁ φ₂ = k) (hc' : subCount witnessFrameC φ₁ φ₂ = k),
      (overlapMatrix witnessFrameA witnessFrameC φ₁ φ₂ ha' hc').det ≠ 0 := by
    intro φ₁ φ₂ h1 h2 k ha' hc'
    rcases lt_trichotomy φ₁ φ₂ with hlt | rfl | hgt
    · rcases witness_overlapMatrix_det_AC hlt h1 h2 ha' hc' with ⟨_, _, hd⟩ | ⟨_, _, hd⟩ | ⟨_, _,
      hd⟩
      · rw [hd]; exact one_ne_zero
      · rw [hd]; norm_num
      · rw [hd]; norm_num
    · have hk0 : k = 0 := by rw [← ha', subCount_self]
      subst hk0; rw [Matrix.det_fin_zero]; exact one_ne_zero
    · rw [overlapMatrix_det_swap_angles witnessFrameA witnessFrameC φ₂ φ₁
        ((subCount_symm _ _ _).trans ha') ((subCount_symm _ _ _).trans hc') ha' hc']
      rcases witness_overlapMatrix_det_AC hgt h2 h1 _ _ with ⟨_, _, hd⟩ | ⟨_, _, hd⟩ | ⟨_, _, hd⟩
      · rw [hd]; exact one_ne_zero
      · rw [hd]; norm_num
      · rw [hd]; norm_num
  have hCB : ∀ (φ₁ φ₂ : ℝ), (φ₁ = 0 ∨ φ₁ = Real.pi ∨ φ₁ = 3 * Real.pi / 2) →
      (φ₂ = 0 ∨ φ₂ = Real.pi ∨ φ₂ = 3 * Real.pi / 2) → ∀ {k : ℕ}
      (hc' : subCount witnessFrameC φ₁ φ₂ = k) (hb' : subCount witnessFrameB φ₁ φ₂ = k),
      (overlapMatrix witnessFrameC witnessFrameB φ₁ φ₂ hc' hb').det ≠ 0 := by
    intro φ₁ φ₂ h1 h2 k hc' hb'
    have ha' : subCount witnessFrameA φ₁ φ₂ = k := by
      rw [← subCount_eq_card, ← witness_subIndices_B, subCount_eq_card]; exact hb'
    rcases lt_trichotomy φ₁ φ₂ with hlt | rfl | hgt
    · rcases witness_overlapMatrix_det_CB hlt h1 h2 ha' hc' hb' with
        ⟨_, _, hd⟩ | ⟨_, _, hd⟩ | ⟨_, _, hd⟩
      · rw [hd]; intro h0; have him := congr_arg Complex.im h0; simp at him
      · rw [hd]; norm_num
      · rw [hd]; intro h0; have him := congr_arg Complex.im h0; simp at him
    · have hk0 : k = 0 := by rw [← hc', subCount_self]
      subst hk0; rw [Matrix.det_fin_zero]; exact one_ne_zero
    · rw [overlapMatrix_det_swap_angles witnessFrameC witnessFrameB φ₂ φ₁
        ((subCount_symm _ _ _).trans hc') ((subCount_symm _ _ _).trans hb') hc' hb']
      rcases witness_overlapMatrix_det_CB hgt h2 h1
        ((subCount_symm _ _ _).trans ha') _ _ with ⟨_, _, hd⟩ | ⟨_, _, hd⟩ | ⟨_, _, hd⟩
      · rw [hd]; intro h0; have him := congr_arg Complex.im h0; simp at him
      · rw [hd]; norm_num
      · rw [hd]; intro h0; have him := congr_arg Complex.im h0; simp at him
  rcases hEa with rfl | rfl | rfl <;> rcases hEb with rfl | rfl | rfl
  · exact hunit witnessFrameA θ₁ θ₂ ha hb
  · exact hAB θ₁ θ₂ hθ₁ hθ₂ ha hb
  · exact hAC θ₁ θ₂ hθ₁ hθ₂ ha hb
  · rw [hswap hb ha]; intro h0; apply hAB θ₁ θ₂ hθ₁ hθ₂ hb ha; simpa using congrArg star h0
  · exact hunit witnessFrameB θ₁ θ₂ ha hb
  · rw [hswap hb ha]; intro h0; apply hCB θ₁ θ₂ hθ₁ hθ₂ hb ha; simpa using congrArg star h0
  · rw [hswap hb ha]; intro h0; apply hAC θ₁ θ₂ hθ₁ hθ₂ hb ha; simpa using congrArg star h0
  · exact hCB θ₁ θ₂ hθ₁ hθ₂ ha hb
  · exact hunit witnessFrameC θ₁ θ₂ ha hb

private lemma witness_sortedSubintervalLink_ne_zero (e : LatticeEdge 3 3 3) (j : Fin 3) :
    sortedSubintervalLink (witnessVertexField e.2) (witnessVertexField (stepPos e.1 e.2))
      (witnessThetaField (edgeCube e 0)) (witnessThetaField (edgeCube e 1))
      (witnessThetaField (edgeCube e 2)) (witnessThetaField (edgeCube e 3))
      j (witness_edgeSortedCountCompatible e j) ≠ 0 := by
  rw [sortedSubintervalLink_def]
  have hEa : witnessVertexField e.2 = witnessFrameA ∨
      witnessVertexField e.2 = witnessFrameB ∨ witnessVertexField e.2 = witnessFrameC := by
    dsimp [witnessVertexField]; split_ifs <;> simp
  have hEb : witnessVertexField (stepPos e.1 e.2) = witnessFrameA ∨
      witnessVertexField (stepPos e.1 e.2) = witnessFrameB ∨
      witnessVertexField (stepPos e.1 e.2) = witnessFrameC := by
    dsimp [witnessVertexField]; split_ifs <;> simp
  have hθ_val (v : LatticeVertex 3 3 3) :
      witnessThetaField v = 0 ∨ witnessThetaField v = Real.pi ∨
      witnessThetaField v = 3 * Real.pi / 2 := by
    dsimp [witnessThetaField]; split_ifs <;> tauto
  obtain ⟨ma, hma⟩ := sortFourAngles_mem_range
    (witnessThetaField (edgeCube e 0)) (witnessThetaField (edgeCube e 1))
    (witnessThetaField (edgeCube e 2)) (witnessThetaField (edgeCube e 3)) j.castSucc
  obtain ⟨mb, hmb⟩ := sortFourAngles_mem_range
    (witnessThetaField (edgeCube e 0)) (witnessThetaField (edgeCube e 1))
    (witnessThetaField (edgeCube e 2)) (witnessThetaField (edgeCube e 3)) j.succ
  have ha_val : sortFourAngles (witnessThetaField (edgeCube e 0))
      (witnessThetaField (edgeCube e 1)) (witnessThetaField (edgeCube e 2))
      (witnessThetaField (edgeCube e 3)) j.castSucc = witnessThetaField (edgeCube e ma) := by
    rw [hma]; fin_cases ma <;> rfl
  have hb_val : sortFourAngles (witnessThetaField (edgeCube e 0))
      (witnessThetaField (edgeCube e 1)) (witnessThetaField (edgeCube e 2))
      (witnessThetaField (edgeCube e 3)) j.succ = witnessThetaField (edgeCube e mb) := by
    rw [hmb]; fin_cases mb <;> rfl
  exact witness_overlapMatrix_det_ne_zero _ _ hEa hEb _ _
    (ha_val ▸ hθ_val (edgeCube e ma)) (hb_val ▸ hθ_val (edgeCube e mb))
    rfl (witness_edgeSortedCountCompatible e j).symm

private lemma witness_unmodifiedLink_self {k : ℕ} (F : VertexEigenframe 3) (θ₁ θ₂ : ℝ)
    (h1 h2 : subCount F θ₁ θ₂ = k) :
    unmodifiedLink F F θ₁ θ₂ h1 h2 = 1 := by
  have hone : overlapMatrix F F θ₁ θ₂ h1 h2 = 1 := by
    ext r c; simp only [overlapMatrix_apply, subEigenframeOf_apply, Matrix.one_apply]
    have hemb : ∀ q : Fin k,
        (subIndices F θ₁ θ₂).orderEmbOfFin ((subCount_eq_card F θ₁ θ₂).trans h1) q =
        (subIndices F θ₁ θ₂).orderEmbOfFin ((subCount_eq_card F θ₁ θ₂).trans h2) q :=
      fun q ↦ by congr 1
    simp_rw [hemb]
    set idx := (subIndices F θ₁ θ₂).orderEmbOfFin ((subCount_eq_card F θ₁ θ₂).trans h2)
    have hU := congr_fun (congr_fun (Matrix.UnitaryGroup.star_mul_self F.eigvec) (idx r)) (idx c)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hU
    rw [hU]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : idx r ≠ idx c := fun h ↦ hrc (idx.injective h)
      simp [hrc, hne]
  rw [unmodifiedLink_def, hone, Matrix.det_one]
  rcases lt_trichotomy (Real.sign (θ₁ - θ₂)) 0 with hs | hs | hs <;> simp [hs]

private lemma witnessThetaField_mem_zero_pi_of_ne {c : LatticeVertex 3 3 3}
    (h : c ≠ (1, 0, 0)) : witnessThetaField c = 0 ∨ witnessThetaField c = Real.pi := by
  by_cases h0 : c = (0, 0, 0) <;> simp [witnessThetaField, h0, h]

private lemma witnessThetaField_mem_zero_three_pi_div_two_of_ne {c : LatticeVertex 3 3 3}
    (h : c ≠ (0, 0, 0)) :
    witnessThetaField c = 0 ∨ witnessThetaField c = 3 * Real.pi / 2 := by
  by_cases h1 : c = (1, 0, 0) <;> simp [witnessThetaField, h, h1]

private lemma forall_fin_four_iff {P : Fin 4 → Prop} :
    (∀ k : Fin 4, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ k ↦ by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl <;> assumption⟩

private lemma witness_edge_two_gaps_or_special (e : LatticeEdge 3 3 3)
    (he0 : e ≠ ((1 : Fin 3), (1, 0, 0))) (he1 : e ≠ ((2 : Fin 3), (1, 0, 0)))
    (he2 : e ≠ ((1 : Fin 3), (1, 0, 1))) (he3 : e ≠ ((2 : Fin 3), (1, 1, 0))) :
    ∃ α β : ℝ, ∀ k : Fin 4,
      witnessThetaField (edgeCube e k) = α ∨ witnessThetaField (edgeCube e k) = β := by
  have hcases : (∀ k : Fin 4, edgeCube e k ≠ (1, 0, 0)) ∨
      (∀ k : Fin 4, edgeCube e k ≠ (0, 0, 0)) := by
    rcases e with ⟨d, x, y, z⟩
    have hd : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp
    rcases hd with rfl | rfl | rfl
    · by_cases hx : x = 0
      · left; rw [forall_fin_four_iff]
        simp only [edgeCube_zero, edgeCube_one, edgeCube_two, edgeCube_three, Fin.reduceAdd,
          stepNeg_one, stepNeg_two, hx, ne_eq, Prod.mk.injEq, zero_ne_one, false_and,
          not_false_eq_true, and_self]
      · right; rw [forall_fin_four_iff]
        simp only [edgeCube_zero, edgeCube_one, edgeCube_two, edgeCube_three, Fin.reduceAdd,
          stepNeg_one, stepNeg_two, ne_eq, Prod.mk.injEq, hx, false_and, not_false_eq_true,
          and_self]
    · by_cases hy : y = 0
      · subst hy
        by_cases hx0 : x = 0
        · left; rw [forall_fin_four_iff]
          simp only [edgeCube_zero, edgeCube_one, edgeCube_two, edgeCube_three, Fin.reduceAdd,
            stepNeg_two, stepNeg_zero, hx0, ne_eq]
          fin_cases z <;> decide
        · by_cases hx1 : x = 1
          · subst hx1
            have hz_cases : z = 0 ∨ z = 1 ∨ z = 2 := by fin_cases z <;> simp
            rcases hz_cases with rfl | rfl | rfl
            · exact absurd rfl he0
            · exact absurd rfl he2
            · left; rw [forall_fin_four_iff]
              simp only [edgeCube_zero, edgeCube_one, edgeCube_two, edgeCube_three, Fin.reduceAdd,
                stepNeg_two, stepNeg_zero, ne_eq]
              decide
          · right
            have hx2 : x = 2 := by omega
            subst hx2; rw [forall_fin_four_iff]
            simp only [edgeCube_zero, edgeCube_one, edgeCube_two, edgeCube_three, Fin.reduceAdd,
              stepNeg_two, stepNeg_zero, ne_eq]
            decide +revert
      · left; rw [forall_fin_four_iff]
        simp only [edgeCube_zero, edgeCube_one, edgeCube_two, edgeCube_three, Fin.reduceAdd,
          stepNeg_two, stepNeg_zero, ne_eq, Prod.mk.injEq, hy, and_false, false_and,
          not_false_eq_true, and_self]
    · by_cases hz : z = 0
      · subst hz
        by_cases hx0 : x = 0
        · left; rw [forall_fin_four_iff]
          simp only [edgeCube_zero, edgeCube_one, edgeCube_two, edgeCube_three, Fin.reduceAdd,
            stepNeg_zero, stepNeg_one, hx0, ne_eq]
          fin_cases y <;> decide
        · by_cases hx1 : x = 1
          · subst hx1
            have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 := by fin_cases y <;> simp
            rcases hy_cases with rfl | rfl | rfl
            · exact absurd rfl he1
            · exact absurd rfl he3
            · left; rw [forall_fin_four_iff]
              simp only [edgeCube_zero, edgeCube_one, edgeCube_two, edgeCube_three, Fin.reduceAdd,
                stepNeg_zero, stepNeg_one, ne_eq]
              decide
          · right
            have hx2 : x = 2 := by omega
            subst hx2; rw [forall_fin_four_iff]
            simp only [edgeCube_zero, edgeCube_one, edgeCube_two, edgeCube_three, Fin.reduceAdd,
              stepNeg_zero, stepNeg_one, ne_eq]
            decide +revert
      · left; rw [forall_fin_four_iff]
        simp only [edgeCube_zero, edgeCube_one, edgeCube_two, edgeCube_three, Fin.reduceAdd,
          stepNeg_zero, stepNeg_one, ne_eq, Prod.mk.injEq, hz, and_false, not_false_eq_true,
          and_self]
  rcases hcases with h | h
  · exact ⟨0, Real.pi, fun k ↦ witnessThetaField_mem_zero_pi_of_ne (h k)⟩
  · exact ⟨0, 3 * Real.pi / 2, fun k ↦ witnessThetaField_mem_zero_three_pi_div_two_of_ne (h k)⟩

private lemma witness_unmodifiedEdgeProduct_eq_one_of_ne (e : LatticeEdge 3 3 3)
    (he0 : e ≠ ((1 : Fin 3), (1, 0, 0))) (he1 : e ≠ ((2 : Fin 3), (1, 0, 0)))
    (m : LatticePlaquette 3 3 3 → ℕ)
    (hm : ∀ (p : LatticePlaquette 3 3 3) (a : Fin 4),
      subCount (witnessVertexField (plaquetteVertex p a))
        (witnessThetaField (plaquettePosCube p))
        (witnessThetaField (plaquetteNegCube p)) = m p) :
    unmodifiedEdgeProduct witnessVertexField witnessThetaField m hm e = 1 := by
  by_cases he2 : e = ((1 : Fin 3), (1, 0, 1))
  · subst he2
    have hEa : witnessVertexField ((1 : Fin 3), (1, 0, 1)).2 = witnessFrameA := by
      simp [witnessVertexField]
    have hEb : witnessVertexField (stepPos 1 (1, 0, 1)) = witnessFrameA := by
      simp [witnessVertexField, stepPos_one]
    have hlink (θ₁ θ₂ : ℝ) {k : ℕ}
        (ha : subCount (witnessVertexField (1, 0, 1)) θ₁ θ₂ = k)
        (hb : subCount (witnessVertexField (stepPos 1 (1, 0, 1))) θ₁ θ₂ = k) :
        unmodifiedLink (witnessVertexField (1, 0, 1)) (witnessVertexField (stepPos 1 (1, 0, 1)))
          θ₁ θ₂ ha hb = 1 := by
      have hA : subCount witnessFrameA θ₁ θ₂ = k := hEa ▸ ha
      rw [witness_unmodifiedLink_congr hEa hEb rfl rfl rfl (ha' := hA) (hb' := hA)]
      exact witness_unmodifiedLink_self witnessFrameA θ₁ θ₂ hA hA
    rw [unmodifiedEdgeProduct_def, unmodifiedFourCubeEdgeProduct_def, hlink, hlink, hlink, hlink,
      one_mul, one_mul, one_mul]
  · by_cases he3 : e = ((2 : Fin 3), (1, 1, 0))
    · subst he3
      have hEa : witnessVertexField (1, 1, 0) = witnessFrameC := by
        simp [witnessVertexField]
      have hEb : witnessVertexField (stepPos 2 (1, 1, 0)) = witnessFrameA := by
        simp [witnessVertexField, stepPos_two]
      have hc0 : witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 0) = 0 := by
        simp [witnessThetaField, edgeCube_zero, stepNeg_zero]
      have hc1 : witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 1) = 0 := by
        simp [witnessThetaField, edgeCube_one]
      have hc2 : witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 2) = 3 * Real.pi / 2 := by
        simp [witnessThetaField, edgeCube_two, stepNeg_one]
      have hc3 : witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 3) = Real.pi := by
        simp [witnessThetaField, edgeCube_three, stepNeg_zero, stepNeg_one]
      have hA02 : subCount witnessFrameA 0 (3 * Real.pi / 2) = 2 :=
        witness_subCount_zero_three_pi_div_two_eq_two
      have hC02 : subCount witnessFrameC 0 (3 * Real.pi / 2) = 2 := by
        rw [← subCount_eq_card, witness_subIndices_C, subCount_eq_card]; exact hA02
      have hA2π : subCount witnessFrameA (3 * Real.pi / 2) Real.pi = 1 :=
        (subCount_symm _ _ _).trans witness_subCount_pi_three_pi_div_two_eq_one
      have hC2π : subCount witnessFrameC (3 * Real.pi / 2) Real.pi = 1 := by
        rw [← subCount_eq_card, subIndices_symm, witness_subIndices_C, subIndices_symm,
          subCount_eq_card]; exact hA2π
      have hAπ0 : subCount witnessFrameA Real.pi 0 = 1 :=
        (subCount_symm _ _ _).trans witness_subCount_zero_pi_eq_one
      have hCπ0 : subCount witnessFrameC Real.pi 0 = 1 := by
        rw [← subCount_eq_card, subIndices_symm, witness_subIndices_C, subIndices_symm,
          subCount_eq_card]; exact hAπ0
      have hl01 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
          unmodifiedLink (witnessVertexField (1, 1, 0)) (witnessVertexField (stepPos 2 (1, 1, 0)))
            (witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 0))
            (witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 1)) ha hb = 1 :=
          fun {m'} ha hb ↦ by
        have hm' : m' = 0 := ha.symm.trans (by rw [hEa, hc0, hc1, subCount_self])
        rw [witness_unmodifiedLink_congr hEa hEb hc0 hc1 hm'
          (ha' := subCount_self _ _) (hb' := subCount_self _ _)]
        simp [unmodifiedLink_def]
      have hl12 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
          unmodifiedLink (witnessVertexField (1, 1, 0)) (witnessVertexField (stepPos 2 (1, 1, 0)))
            (witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 1))
            (witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 2)) ha hb = (3 / 5 : ℂ)⁻¹ :=
          fun {m'} ha hb ↦ by
        have hm' : m' = 2 := ha.symm.trans (by rw [hEa, hc1, hc2]; exact hC02)
        rw [witness_unmodifiedLink_congr hEa hEb hc1 hc2 hm' (ha' := hC02) (hb' := hA02),
          unmodifiedLink_def, Real.sign_of_neg (by linarith [Real.pi_pos]), complexUnitPow_neg_one,
          witness_overlapMatrix_det_conj]
        rcases witness_overlapMatrix_det_AC (by linarith [Real.pi_pos]) (Or.inl rfl)
          (Or.inr (Or.inr rfl)) hA02 hC02 with ⟨_, hπ, _⟩ | ⟨hπ, _, _⟩ | ⟨_, _, hd⟩
        · linarith [Real.pi_pos]
        · linarith [Real.pi_pos]
        · rw [hd]; simp
      have hl23 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
          unmodifiedLink (witnessVertexField (1, 1, 0)) (witnessVertexField (stepPos 2 (1, 1, 0)))
            (witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 2))
            (witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 3)) ha hb = 3 / 5 :=
          fun {m'} ha hb ↦ by
        have hm' : m' = 1 := ha.symm.trans (by rw [hEa, hc2, hc3]; exact hC2π)
        rw [witness_unmodifiedLink_congr hEa hEb hc2 hc3 hm' (ha' := hC2π) (hb' := hA2π),
          unmodifiedLink_def, Real.sign_of_pos (by linarith [Real.pi_pos]), complexUnitPow_one,
          witness_overlapMatrix_det_conj, overlapMatrix_det_swap_angles witnessFrameA witnessFrameC
          Real.pi (3 * Real.pi / 2) ((subCount_symm _ _ _).trans hA2π)
          ((subCount_symm _ _ _).trans hC2π) hA2π hC2π]
        rcases witness_overlapMatrix_det_AC (by linarith [Real.pi_pos]) (Or.inr (Or.inl rfl))
          (Or.inr (Or.inr rfl)) ((subCount_symm _ _ _).trans hA2π)
          ((subCount_symm _ _ _).trans hC2π) with ⟨h0, _, _⟩ | ⟨_, _, hd⟩ | ⟨h0, _, _⟩
        · linarith [Real.pi_pos]
        · rw [hd]; norm_num
        · linarith [Real.pi_pos]
      have hl30 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
          unmodifiedLink (witnessVertexField (1, 1, 0)) (witnessVertexField (stepPos 2 (1, 1, 0)))
            (witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 3))
            (witnessThetaField (edgeCube ((2 : Fin 3), (1, 1, 0)) 0)) ha hb = 1 :=
          fun {m'} ha hb ↦ by
        have hm' : m' = 1 := ha.symm.trans (by rw [hEa, hc3, hc0]; exact hCπ0)
        rw [witness_unmodifiedLink_congr hEa hEb hc3 hc0 hm' (ha' := hCπ0) (hb' := hAπ0),
          unmodifiedLink_def, Real.sign_of_pos (sub_pos.mpr Real.pi_pos), complexUnitPow_one,
          witness_overlapMatrix_det_conj, overlapMatrix_det_swap_angles witnessFrameA witnessFrameC
          0 Real.pi ((subCount_symm _ _ _).trans hAπ0)
          ((subCount_symm _ _ _).trans hCπ0) hAπ0 hCπ0]
        rcases witness_overlapMatrix_det_AC Real.pi_pos (Or.inl rfl) (Or.inr (Or.inl rfl))
          ((subCount_symm _ _ _).trans hAπ0) ((subCount_symm _ _ _).trans hCπ0) with
          ⟨_, _, hd⟩ | ⟨hπ, _, _⟩ | ⟨_, h32, _⟩
        · rw [hd]; simp
        · linarith [Real.pi_pos]
        · linarith [Real.pi_pos]
      rw [unmodifiedEdgeProduct_def, unmodifiedFourCubeEdgeProduct_def]
      dsimp only
      rw [hl01, hl12, hl23, hl30]
      norm_num
    · obtain ⟨α, β, htwo⟩ := witness_edge_two_gaps_or_special e he0 he1 he2 he3
      have htwo' : ∀ r : Fin 4,
          ![witnessThetaField (edgeCube e 0), witnessThetaField (edgeCube e 1),
            witnessThetaField (edgeCube e 2), witnessThetaField (edgeCube e 3)] r = α ∨
          ![witnessThetaField (edgeCube e 0), witnessThetaField (edgeCube e 1),
            witnessThetaField (edgeCube e 2), witnessThetaField (edgeCube e 3)] r = β :=
        fun r ↦ by fin_cases r <;> [exact htwo 0; exact htwo 1; exact htwo 2; exact htwo 3]
      have hlink0 : ∀ {m' : ℕ}
          (ha : subCount (witnessVertexField e.2) (witnessThetaField (edgeCube e 0))
            (witnessThetaField (edgeCube e 1)) = m')
          (hb : subCount (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 0)) (witnessThetaField (edgeCube e 1)) = m'),
          unmodifiedLink (witnessVertexField e.2) (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 0)) (witnessThetaField (edgeCube e 1)) ha hb =
          modifiedFourCubeLink (witnessVertexField e.2) (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 0)) (witnessThetaField (edgeCube e 1))
            (witnessThetaField (edgeCube e 2)) (witnessThetaField (edgeCube e 3))
            (witness_edgeSortedCountCompatible e) 0 := fun ha hb ↦
        (modifiedFourCubeLink_eq_unmodifiedLink_of_two_gaps _ _ _ _ _ _ ⟨α, β, htwo'⟩
          (witness_edgeSortedCountCompatible e) 0 ha hb).symm
      have hlink1 : ∀ {m' : ℕ}
          (ha : subCount (witnessVertexField e.2) (witnessThetaField (edgeCube e 1))
            (witnessThetaField (edgeCube e 2)) = m')
          (hb : subCount (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 1)) (witnessThetaField (edgeCube e 2)) = m'),
          unmodifiedLink (witnessVertexField e.2) (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 1)) (witnessThetaField (edgeCube e 2)) ha hb =
          modifiedFourCubeLink (witnessVertexField e.2) (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 0)) (witnessThetaField (edgeCube e 1))
            (witnessThetaField (edgeCube e 2)) (witnessThetaField (edgeCube e 3))
            (witness_edgeSortedCountCompatible e) 1 := fun ha hb ↦
        (modifiedFourCubeLink_eq_unmodifiedLink_of_two_gaps _ _ _ _ _ _ ⟨α, β, htwo'⟩
          (witness_edgeSortedCountCompatible e) 1 ha hb).symm
      have hlink2 : ∀ {m' : ℕ}
          (ha : subCount (witnessVertexField e.2) (witnessThetaField (edgeCube e 2))
            (witnessThetaField (edgeCube e 3)) = m')
          (hb : subCount (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 2)) (witnessThetaField (edgeCube e 3)) = m'),
          unmodifiedLink (witnessVertexField e.2) (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 2)) (witnessThetaField (edgeCube e 3)) ha hb =
          modifiedFourCubeLink (witnessVertexField e.2) (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 0)) (witnessThetaField (edgeCube e 1))
            (witnessThetaField (edgeCube e 2)) (witnessThetaField (edgeCube e 3))
            (witness_edgeSortedCountCompatible e) 2 := fun ha hb ↦
        (modifiedFourCubeLink_eq_unmodifiedLink_of_two_gaps _ _ _ _ _ _ ⟨α, β, htwo'⟩
          (witness_edgeSortedCountCompatible e) 2 ha hb).symm
      have hlink3 : ∀ {m' : ℕ}
          (ha : subCount (witnessVertexField e.2) (witnessThetaField (edgeCube e 3))
            (witnessThetaField (edgeCube e 0)) = m')
          (hb : subCount (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 3)) (witnessThetaField (edgeCube e 0)) = m'),
          unmodifiedLink (witnessVertexField e.2) (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 3)) (witnessThetaField (edgeCube e 0)) ha hb =
          modifiedFourCubeLink (witnessVertexField e.2) (witnessVertexField (stepPos e.1 e.2))
            (witnessThetaField (edgeCube e 0)) (witnessThetaField (edgeCube e 1))
            (witnessThetaField (edgeCube e 2)) (witnessThetaField (edgeCube e 3))
            (witness_edgeSortedCountCompatible e) 3 := fun ha hb ↦
        (modifiedFourCubeLink_eq_unmodifiedLink_of_two_gaps _ _ _ _ _ _ ⟨α, β, htwo'⟩
          (witness_edgeSortedCountCompatible e) 3 ha hb).symm
      rw [unmodifiedEdgeProduct_def, unmodifiedFourCubeEdgeProduct_def,
        hlink0 _ _, hlink1 _ _, hlink2 _ _, hlink3 _ _]
      have hprod := prod_modifiedFourCubeLink_eq_one (witnessVertexField e.2)
        (witnessVertexField (stepPos e.1 e.2)) (witnessThetaField (edgeCube e 0))
        (witnessThetaField (edgeCube e 1)) (witnessThetaField (edgeCube e 2))
        (witnessThetaField (edgeCube e 3)) (witness_edgeSortedCountCompatible e)
        (witness_sortedSubintervalLink_ne_zero e)
      simpa only [Fin.prod_univ_four] using hprod

/-- **Unconditional Full-Lattice Non-Quantization vs. Quantization Witness**: on a $3 \times 3
\times 3$ periodic cubic lattice, there exists an explicit $U(3)$ eigenframe field `E` and smeared
cube $\theta$-gap choice `θ` taking three distinct values $\{0, \pi, 3\pi/2\}$ in
$[0, 2\pi) \setminus I_c$ (with $\beta = 1/2$) and nontrivial eigenvalue counts ($m \in \{0, 1,
2\}$)
such that:
1. `EdgeSortedCountCompatible E θ` and nonzero sorted sub-interval link determinants hold on all
   edges, and the modified discrete winding number $W_3^{\mathrm{dis}}$ is an exact integer;
2. all unmodified plaquette eigenvalue counts `hm` and link determinants `hdet` are well-defined and
   nonzero, yet the unmodified flux sum $\frac{1}{2\pi} \sum_p \Phi_p$ fails to be an integer. -/
theorem exists_lattice_unmodifiedFlux_not_quantized_and_modified_quantized :
    ∃ (E : LatticeVertex 3 3 3 → VertexEigenframe 3)
      (θ : LatticeVertex 3 3 3 → ℝ)
      (_hθ : ∀ c : LatticeVertex 3 3 3,
        θ c ∈ Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E (1 / 2) c)
      (hcount : EdgeSortedCountCompatible E θ)
      (_hne : ∀ (e : LatticeEdge 3 3 3) (j : Fin 3),
        sortedSubintervalLink (E e.2) (E (stepPos e.1 e.2))
          (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
          j (hcount e j) ≠ 0)
      (m : LatticePlaquette 3 3 3 → ℕ)
      (hm : ∀ (p : LatticePlaquette 3 3 3) (a : Fin 4),
        subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p))
          (θ (plaquetteNegCube p)) = m p)
      (_hdet : ∀ (p : LatticePlaquette 3 3 3) (a : Fin 4),
        (overlapMatrix (E (plaquetteVertex p a)) (E (plaquetteVertex p (a + 1)))
          (θ (plaquettePosCube p)) (θ (plaquetteNegCube p))
          (hm p a) (hm p (a + 1))).det ≠ 0),
      (∃ n : ℤ, discreteWindingNumber E θ hcount = (n : ℝ)) ∧
      (∀ n : ℤ,
        (1 / (2 * Real.pi)) * ∑ p : LatticePlaquette 3 3 3,
          unmodifiedPlaquetteFlux E θ m hm p ≠ (n : ℝ)) := by
  let m : LatticePlaquette 3 3 3 → ℕ := fun p ↦
    subCount witnessFrameA (witnessThetaField (plaquettePosCube p))
      (witnessThetaField (plaquetteNegCube p))
  have hm : ∀ (p : LatticePlaquette 3 3 3) (a : Fin 4),
      subCount (witnessVertexField (plaquetteVertex p a))
        (witnessThetaField (plaquettePosCube p))
        (witnessThetaField (plaquetteNegCube p)) = m p := fun p a ↦
    witness_subCount_eq_self (plaquetteVertex p a) _ _
  have hθ_val (v : LatticeVertex 3 3 3) :
      witnessThetaField v = 0 ∨ witnessThetaField v = Real.pi ∨
      witnessThetaField v = 3 * Real.pi / 2 := by
    dsimp [witnessThetaField]; split_ifs <;> tauto
  have hdet : ∀ (p : LatticePlaquette 3 3 3) (a : Fin 4),
      (overlapMatrix (witnessVertexField (plaquetteVertex p a))
        (witnessVertexField (plaquetteVertex p (a + 1)))
        (witnessThetaField (plaquettePosCube p))
        (witnessThetaField (plaquetteNegCube p))
        (hm p a) (hm p (a + 1))).det ≠ 0 := by
    intro p a
    have hEa : witnessVertexField (plaquetteVertex p a) = witnessFrameA ∨
        witnessVertexField (plaquetteVertex p a) = witnessFrameB ∨
        witnessVertexField (plaquetteVertex p a) = witnessFrameC := by
      dsimp [witnessVertexField]; split_ifs <;> simp
    have hEb : witnessVertexField (plaquetteVertex p (a + 1)) = witnessFrameA ∨
        witnessVertexField (plaquetteVertex p (a + 1)) = witnessFrameB ∨
        witnessVertexField (plaquetteVertex p (a + 1)) = witnessFrameC := by
      dsimp [witnessVertexField]; split_ifs <;> simp
    exact witness_overlapMatrix_det_ne_zero _ _ hEa hEb _ _
      (hθ_val (plaquettePosCube p)) (hθ_val (plaquetteNegCube p)) (hm p a) (hm p (a + 1))
  refine ⟨witnessVertexField, witnessThetaField, witnessThetaField_mem_sdiff,
    witness_edgeSortedCountCompatible, witness_sortedSubintervalLink_ne_zero, m, hm, hdet,
    exists_int_discreteWindingNumber witnessVertexField witnessThetaField
      witness_edgeSortedCountCompatible witness_sortedSubintervalLink_ne_zero, ?_⟩
  intro n hn_eq
  have hexp1 : Complex.exp (Complex.I * ∑ p : LatticePlaquette 3 3 3,
      (unmodifiedPlaquetteFlux witnessVertexField witnessThetaField m hm p : ℂ)) = 1 := by
    have hpi : (2 : ℂ) * Real.pi ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hsum : Complex.I * ∑ p : LatticePlaquette 3 3 3,
        (unmodifiedPlaquetteFlux witnessVertexField witnessThetaField m hm p : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      have hnC := congr_arg (fun x : ℝ ↦ (x : ℂ)) hn_eq
      push_cast at hnC ⊢
      field_simp [hpi] at hnC
      calc Complex.I * ∑ p : LatticePlaquette 3 3 3,
            (unmodifiedPlaquetteFlux witnessVertexField witnessThetaField m hm p : ℂ)
          = Complex.I * ((n : ℂ) * (2 * (Real.pi : ℂ))) := by rw [hnC]; ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [hsum, Complex.exp_int_mul_two_pi_mul_I]
  rw [exp_I_mul_sum_unmodifiedPlaquetteFlux witnessVertexField witnessThetaField m hm hdet] at hexp1
  set ey0 : LatticeEdge 3 3 3 := ((1 : Fin 3), (1, 0, 0))
  set ez0 : LatticeEdge 3 3 3 := ((2 : Fin 3), (1, 0, 0))
  have hey_ne : ey0 ≠ ez0 := by decide
  have hprod_e : (∏ e : LatticeEdge 3 3 3,
      unmodifiedEdgeProduct witnessVertexField witnessThetaField m hm e /
        ‖unmodifiedEdgeProduct witnessVertexField witnessThetaField m hm e‖) =
      (unmodifiedEdgeProduct witnessVertexField witnessThetaField m hm ey0 /
        ‖unmodifiedEdgeProduct witnessVertexField witnessThetaField m hm ey0‖) *
      (unmodifiedEdgeProduct witnessVertexField witnessThetaField m hm ez0 /
        ‖unmodifiedEdgeProduct witnessVertexField witnessThetaField m hm ez0‖) := by
    have hsub : ({ey0, ez0} : Finset (LatticeEdge 3 3 3)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_insert, Finset.prod_singleton]
      simp [hey_ne]
    · intro e _ he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      rw [witness_unmodifiedEdgeProduct_eq_one_of_ne e he.1 he.2 m hm, norm_one,
        Complex.ofReal_one, div_one]
  rw [hprod_e] at hexp1
  set Z0 := unmodifiedEdgeProduct witnessVertexField witnessThetaField m hm ey0
  set Z1 := unmodifiedEdgeProduct witnessVertexField witnessThetaField m hm ez0
  have hZ0_val : Z0 = ((45 + 64 * Complex.I) / 125) * (-53 / 125) /
      ((-9 - 320 * Complex.I) / 625) := by
    have hEa : witnessVertexField ey0.2 = witnessFrameB := by simp [ey0, witnessVertexField]
    have hEb : witnessVertexField (stepPos ey0.1 ey0.2) = witnessFrameC := by
      simp [ey0, witnessVertexField, stepPos_one]
    have hc0 : witnessThetaField (edgeCube ey0 0) = 0 := by
      simp [ey0, witnessThetaField, edgeCube_zero, stepNeg_two]
    have hc1 : witnessThetaField (edgeCube ey0 1) = 3 * Real.pi / 2 := by
      simp [ey0, witnessThetaField, edgeCube_one]
    have hc2 : witnessThetaField (edgeCube ey0 2) = Real.pi := by
      simp [ey0, witnessThetaField, edgeCube_two, stepNeg_zero]
    have hc3 : witnessThetaField (edgeCube ey0 3) = 0 := by
      simp [ey0, witnessThetaField, edgeCube_three, stepNeg_zero, stepNeg_two]
    have hA02 : subCount witnessFrameA 0 (3 * Real.pi / 2) = 2 :=
      witness_subCount_zero_three_pi_div_two_eq_two
    have hB02 : subCount witnessFrameB 0 (3 * Real.pi / 2) = 2 := by
      rw [← subCount_eq_card, witness_subIndices_B, subCount_eq_card]; exact hA02
    have hC02 : subCount witnessFrameC 0 (3 * Real.pi / 2) = 2 := by
      rw [← subCount_eq_card, witness_subIndices_C, subCount_eq_card]; exact hA02
    have hA2π : subCount witnessFrameA (3 * Real.pi / 2) Real.pi = 1 :=
      (subCount_symm _ _ _).trans witness_subCount_pi_three_pi_div_two_eq_one
    have hB2π : subCount witnessFrameB (3 * Real.pi / 2) Real.pi = 1 := by
      rw [← subCount_eq_card, subIndices_symm, witness_subIndices_B, subIndices_symm,
        subCount_eq_card]; exact hA2π
    have hC2π : subCount witnessFrameC (3 * Real.pi / 2) Real.pi = 1 := by
      rw [← subCount_eq_card, subIndices_symm, witness_subIndices_C, subIndices_symm,
        subCount_eq_card]; exact hA2π
    have hAπ0 : subCount witnessFrameA Real.pi 0 = 1 :=
      (subCount_symm _ _ _).trans witness_subCount_zero_pi_eq_one
    have hBπ0 : subCount witnessFrameB Real.pi 0 = 1 := by
      rw [← subCount_eq_card, subIndices_symm, witness_subIndices_B, subIndices_symm,
        subCount_eq_card]; exact hAπ0
    have hCπ0 : subCount witnessFrameC Real.pi 0 = 1 := by
      rw [← subCount_eq_card, subIndices_symm, witness_subIndices_C, subIndices_symm,
        subCount_eq_card]; exact hAπ0
    have hl01 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
        unmodifiedLink (witnessVertexField ey0.2) (witnessVertexField (stepPos ey0.1 ey0.2))
          (witnessThetaField (edgeCube ey0 0)) (witnessThetaField (edgeCube ey0 1)) ha hb =
        ((-9 - 320 * Complex.I) / 625)⁻¹ := fun {m'} ha hb ↦ by
      have hm' : m' = 2 := ha.symm.trans (by rw [hEa, hc0, hc1]; exact hB02)
      rw [witness_unmodifiedLink_congr hEa hEb hc0 hc1 hm' (ha' := hB02) (hb' := hC02),
        unmodifiedLink_def, Real.sign_of_neg (by linarith [Real.pi_pos]), complexUnitPow_neg_one,
        witness_overlapMatrix_det_conj]
      rcases witness_overlapMatrix_det_CB (by linarith [Real.pi_pos]) (Or.inl rfl)
        (Or.inr (Or.inr rfl)) hA02 hC02 hB02 with ⟨_, hπ, _⟩ | ⟨hπ, _, _⟩ | ⟨_, _, hd⟩
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · rw [hd]; simp; ring
    have hl12 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
        unmodifiedLink (witnessVertexField ey0.2) (witnessVertexField (stepPos ey0.1 ey0.2))
          (witnessThetaField (edgeCube ey0 1)) (witnessThetaField (edgeCube ey0 2)) ha hb =
        -53 / 125 := fun {m'} ha hb ↦ by
      have hm' : m' = 1 := ha.symm.trans (by rw [hEa, hc1, hc2]; exact hB2π)
      rw [witness_unmodifiedLink_congr hEa hEb hc1 hc2 hm' (ha' := hB2π) (hb' := hC2π),
        unmodifiedLink_def, Real.sign_of_pos (by linarith [Real.pi_pos]), complexUnitPow_one,
        witness_overlapMatrix_det_conj, overlapMatrix_det_swap_angles witnessFrameC witnessFrameB
        Real.pi (3 * Real.pi / 2) ((subCount_symm _ _ _).trans hC2π)
        ((subCount_symm _ _ _).trans hB2π) hC2π hB2π]
      rcases witness_overlapMatrix_det_CB (by linarith [Real.pi_pos]) (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr rfl)) ((subCount_symm _ _ _).trans hA2π)
        ((subCount_symm _ _ _).trans hC2π) ((subCount_symm _ _ _).trans hB2π) with
        ⟨h0, _, _⟩ | ⟨_, _, hd⟩ | ⟨h0, _, _⟩
      · linarith [Real.pi_pos]
      · rw [hd]; norm_num
      · linarith [Real.pi_pos]
    have hl23 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
        unmodifiedLink (witnessVertexField ey0.2) (witnessVertexField (stepPos ey0.1 ey0.2))
          (witnessThetaField (edgeCube ey0 2)) (witnessThetaField (edgeCube ey0 3)) ha hb =
        (45 + 64 * Complex.I) / 125 := fun {m'} ha hb ↦ by
      have hm' : m' = 1 := ha.symm.trans (by rw [hEa, hc2, hc3]; exact hBπ0)
      rw [witness_unmodifiedLink_congr hEa hEb hc2 hc3 hm' (ha' := hBπ0) (hb' := hCπ0),
        unmodifiedLink_def, Real.sign_of_pos (sub_pos.mpr Real.pi_pos), complexUnitPow_one,
        witness_overlapMatrix_det_conj, overlapMatrix_det_swap_angles witnessFrameC witnessFrameB
        0 Real.pi ((subCount_symm _ _ _).trans hCπ0)
        ((subCount_symm _ _ _).trans hBπ0) hCπ0 hBπ0]
      rcases witness_overlapMatrix_det_CB Real.pi_pos (Or.inl rfl) (Or.inr (Or.inl rfl))
        ((subCount_symm _ _ _).trans hAπ0) ((subCount_symm _ _ _).trans hCπ0)
        ((subCount_symm _ _ _).trans hBπ0) with ⟨_, _, hd⟩ | ⟨hπ, _, _⟩ | ⟨_, h32, _⟩
      · rw [hd]; simp
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    have hl30 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
        unmodifiedLink (witnessVertexField ey0.2) (witnessVertexField (stepPos ey0.1 ey0.2))
          (witnessThetaField (edgeCube ey0 3)) (witnessThetaField (edgeCube ey0 0)) ha hb = 1 :=
        fun {m'} ha hb ↦ by
      have hm' : m' = 0 := ha.symm.trans (by rw [hEa, hc3, hc0, subCount_self])
      rw [witness_unmodifiedLink_congr hEa hEb hc3 hc0 hm'
        (ha' := subCount_self _ _) (hb' := subCount_self _ _)]
      simp [unmodifiedLink_def]
    dsimp only [Z0]
    rw [unmodifiedEdgeProduct_def, unmodifiedFourCubeEdgeProduct_def, hl01, hl12, hl23, hl30]
    rw [div_eq_mul_inv]; ring
  have hZ1_val : Z1 = ((45 + 64 * Complex.I) / 125)⁻¹ := by
    have hEa : witnessVertexField ez0.2 = witnessFrameB := by simp [ez0, witnessVertexField]
    have hEb : witnessVertexField (stepPos ez0.1 ez0.2) = witnessFrameA := by
      simp [ez0, witnessVertexField, stepPos_two]
    have hc0 : witnessThetaField (edgeCube ez0 0) = Real.pi := by
      simp [ez0, witnessThetaField, edgeCube_zero, stepNeg_zero]
    have hc1 : witnessThetaField (edgeCube ez0 1) = 3 * Real.pi / 2 := by
      simp [ez0, witnessThetaField, edgeCube_one]
    have hc2 : witnessThetaField (edgeCube ez0 2) = 0 := by
      simp [ez0, witnessThetaField, edgeCube_two, stepNeg_one]
    have hc3 : witnessThetaField (edgeCube ez0 3) = 0 := by
      simp [ez0, witnessThetaField, edgeCube_three, stepNeg_zero, stepNeg_one]
    have hAπ2 : subCount witnessFrameA Real.pi (3 * Real.pi / 2) = 1 :=
      witness_subCount_pi_three_pi_div_two_eq_one
    have hBπ2 : subCount witnessFrameB Real.pi (3 * Real.pi / 2) = 1 := by
      rw [← subCount_eq_card, witness_subIndices_B, subCount_eq_card]; exact hAπ2
    have hA20 : subCount witnessFrameA (3 * Real.pi / 2) 0 = 2 :=
      (subCount_symm _ _ _).trans witness_subCount_zero_three_pi_div_two_eq_two
    have hB20 : subCount witnessFrameB (3 * Real.pi / 2) 0 = 2 := by
      rw [← subCount_eq_card, subIndices_symm, witness_subIndices_B, subIndices_symm,
        subCount_eq_card]; exact hA20
    have hA0π : subCount witnessFrameA 0 Real.pi = 1 :=
      witness_subCount_zero_pi_eq_one
    have hB0π : subCount witnessFrameB 0 Real.pi = 1 := by
      rw [← subCount_eq_card, witness_subIndices_B, subCount_eq_card]; exact hA0π
    have hl01 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
        unmodifiedLink (witnessVertexField ez0.2) (witnessVertexField (stepPos ez0.1 ez0.2))
          (witnessThetaField (edgeCube ez0 0)) (witnessThetaField (edgeCube ez0 1)) ha hb =
        (9 / 25 : ℂ)⁻¹ := fun {m'} ha hb ↦ by
      have hm' : m' = 1 := ha.symm.trans (by rw [hEa, hc0, hc1]; exact hBπ2)
      rw [witness_unmodifiedLink_congr hEa hEb hc0 hc1 hm' (ha' := hBπ2) (hb' := hAπ2),
        unmodifiedLink_def, Real.sign_of_neg (by linarith [Real.pi_pos]), complexUnitPow_neg_one,
        witness_overlapMatrix_det_conj]
      rcases witness_overlapMatrix_det_AB (by linarith [Real.pi_pos]) (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr rfl)) hAπ2 hBπ2 with ⟨h0, _, _⟩ | ⟨_, _, hd⟩ | ⟨h0, _, _⟩
      · linarith [Real.pi_pos]
      · rw [hd]; norm_num
      · linarith [Real.pi_pos]
    have hl12 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
        unmodifiedLink (witnessVertexField ez0.2) (witnessVertexField (stepPos ez0.1 ez0.2))
          (witnessThetaField (edgeCube ez0 1)) (witnessThetaField (edgeCube ez0 2)) ha hb =
        9 / 25 := fun {m'} ha hb ↦ by
      have hm' : m' = 2 := ha.symm.trans (by rw [hEa, hc1, hc2]; exact hB20)
      rw [witness_unmodifiedLink_congr hEa hEb hc1 hc2 hm' (ha' := hB20) (hb' := hA20),
        unmodifiedLink_def, Real.sign_of_pos (by linarith [Real.pi_pos]), complexUnitPow_one,
        witness_overlapMatrix_det_conj, overlapMatrix_det_swap_angles witnessFrameA witnessFrameB
        0 (3 * Real.pi / 2) ((subCount_symm _ _ _).trans hA20)
        ((subCount_symm _ _ _).trans hB20) hA20 hB20]
      rcases witness_overlapMatrix_det_AB (by linarith [Real.pi_pos]) (Or.inl rfl)
        (Or.inr (Or.inr rfl)) ((subCount_symm _ _ _).trans hA20)
        ((subCount_symm _ _ _).trans hB20) with ⟨_, hπ, _⟩ | ⟨hπ, _, _⟩ | ⟨_, _, hd⟩
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · rw [hd]; norm_num
    have hl23 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
        unmodifiedLink (witnessVertexField ez0.2) (witnessVertexField (stepPos ez0.1 ez0.2))
          (witnessThetaField (edgeCube ez0 2)) (witnessThetaField (edgeCube ez0 3)) ha hb = 1 :=
        fun {m'} ha hb ↦ by
      have hm' : m' = 0 := ha.symm.trans (by rw [hEa, hc2, hc3, subCount_self])
      rw [witness_unmodifiedLink_congr hEa hEb hc2 hc3 hm'
        (ha' := subCount_self _ _) (hb' := subCount_self _ _)]
      simp [unmodifiedLink_def]
    have hl30 : ∀ {m' : ℕ} (ha : _ = m') (hb : _ = m'),
        unmodifiedLink (witnessVertexField ez0.2) (witnessVertexField (stepPos ez0.1 ez0.2))
          (witnessThetaField (edgeCube ez0 3)) (witnessThetaField (edgeCube ez0 0)) ha hb =
        ((45 + 64 * Complex.I) / 125)⁻¹ := fun {m'} ha hb ↦ by
      have hm' : m' = 1 := ha.symm.trans (by rw [hEa, hc3, hc0]; exact hB0π)
      rw [witness_unmodifiedLink_congr hEa hEb hc3 hc0 hm' (ha' := hB0π) (hb' := hA0π),
        unmodifiedLink_def, Real.sign_of_neg (sub_neg.mpr Real.pi_pos), complexUnitPow_neg_one,
        witness_overlapMatrix_det_conj]
      rcases witness_overlapMatrix_det_AB Real.pi_pos (Or.inl rfl) (Or.inr (Or.inl rfl))
        hA0π hB0π with ⟨_, _, hd⟩ | ⟨hπ, _, _⟩ | ⟨_, h32, _⟩
      · rw [hd]; simp
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    dsimp only [Z1]
    rw [unmodifiedEdgeProduct_def, unmodifiedFourCubeEdgeProduct_def, hl01, hl12, hl23, hl30]
    norm_num
  have hnum_ne : ((45 + 64 * Complex.I) / 125 : ℂ) ≠ 0 := by
    intro h0; have him := congr_arg Complex.im h0; simp at him
  have hden_ne : ((-9 - 320 * Complex.I) / 625 : ℂ) ≠ 0 := by
    intro h0; have him := congr_arg Complex.im h0; simp at him
  have hprod_val : Z0 * Z1 = (-53 / 125 : ℂ) / ((-9 - 320 * Complex.I) / 625) := by
    rw [hZ0_val, hZ1_val, div_mul_eq_mul_div, mul_right_comm, mul_inv_cancel₀ hnum_ne, one_mul]
  have hZ0_ne : Z0 ≠ 0 := by
    rw [hZ0_val]
    exact div_ne_zero (mul_ne_zero hnum_ne (by norm_num)) hden_ne
  have hZ1_ne : Z1 ≠ 0 := by
    rw [hZ1_val]; exact inv_ne_zero hnum_ne
  have hn0 : (‖Z0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hZ0_ne)
  have hn1 : (‖Z1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hZ1_ne)
  have hreal_eq : ((‖Z0‖ * ‖Z1‖ : ℝ) : ℂ) * ((-9 - 320 * Complex.I) / 625) = (-53 / 125 : ℂ) := by
    have hprod_real : Z0 * Z1 = ((‖Z0‖ * ‖Z1‖ : ℝ) : ℂ) := by
      calc Z0 * Z1 = ((Z0 / ‖Z0‖) * (Z1 / ‖Z1‖)) * ((‖Z0‖ : ℂ) * ‖Z1‖) := by
            field_simp [hn0, hn1]
        _ = 1 * ((‖Z0‖ : ℂ) * ‖Z1‖) := by rw [hexp1]
        _ = ((‖Z0‖ * ‖Z1‖ : ℝ) : ℂ) := by push_cast; ring
    rw [← hprod_real, hprod_val, div_mul_cancel₀ _ hden_ne]
  have him := congr_arg Complex.im hreal_eq
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_im,
    Complex.sub_im, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, neg_zero,
    Complex.div_ofNat_re, zero_sub] at him
  have hpos_norm : 0 < ‖Z0‖ * ‖Z1‖ :=
    mul_pos (norm_pos_iff.mpr hZ0_ne) (norm_pos_iff.mpr hZ1_ne)
  linarith

end LatticeModified

end Papers.arxiv_2403_05291
