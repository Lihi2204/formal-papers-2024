module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne,
"Dynamical and invariance algebras of the d-dimensional Dunkl-Coulomb problem",
arXiv:2410.07862 (v2; Rep. Math. Phys. 96 (2025) 147-158), https://arxiv.org/abs/2410.07862v2.
Original paper copyright (c) 2024-2025 Christiane Quesne, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2410_07862/README.md.
-/

public import Papers.arxiv_2410_07862.RadialSubalgebra

/-!
# Reflection-Deformed `𝔰𝔬(d + 1, 2)` Dynamical Algebra of the Dunkl-Coulomb Problem

Second part of Section 3 of `arXiv:2410.07862v2` in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)` under standard Lean axioms: undeformed
vector-vector commutators; reflection-deformed commutators; reflection parity relations; and the
unified
`(d + 3) × (d + 3)` deformed `𝔰𝔬(d + 1, 2)` presentation together with
its `μ = 0` specialization.

## Main declarations

- `\label{eq:com-3}` & `\label{eq:com-4}`:
  `Papers.arxiv_2410_07862.commutatorOp_dynA_dynA`,
  `Papers.arxiv_2410_07862.commutatorOp_dynM_dynM`,
  `Papers.arxiv_2410_07862.commutatorOp_dynGamma_dynGamma`,
  `Papers.arxiv_2410_07862.commutatorOp_dunklAngular_dynA`,
  `Papers.arxiv_2410_07862.commutatorOp_dunklAngular_dynM`,
  `Papers.arxiv_2410_07862.commutatorOp_dunklAngular_dynGamma`,
  `Papers.arxiv_2410_07862.commutatorOp_dynA_dynM`,
  `Papers.arxiv_2410_07862.commutatorOp_dynA_dynGamma`,
  `Papers.arxiv_2410_07862.commutatorOp_dynM_dynGamma`.
- `\label{eq:com-R}` & `\label{eq:so(d+1,2)}`:
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_dynA_of_ne`,
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_dynM_of_ne`,
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_dynGamma_of_ne`,
  `Papers.arxiv_2410_07862.anticommutatorOp_reflOp_dynA_self`,
  `Papers.arxiv_2410_07862.anticommutatorOp_reflOp_dynM_self`,
  `Papers.arxiv_2410_07862.anticommutatorOp_reflOp_dynGamma_self`,
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_dynGen_of_ne`,
  `Papers.arxiv_2410_07862.anticommutatorOp_reflOp_dynGen_of_eq`,
  `Papers.arxiv_2410_07862.commutatorOp_dynGen_right`,
  `Papers.arxiv_2410_07862.commutatorOp_dynGen`,
  `Papers.arxiv_2410_07862.commutatorOp_dynGen_zero_param`.

## Source correspondence

- `arXiv:2410.07862v2` (`Dunkl-Coulomb-d-2---copie.tex`, Section 3): `\label{eq:com-3}`, and
  `\label{eq:so(d+1,2)}` correspond one-to-one to the
  declarations listed under `Main declarations` above (together with
  `DunklCalculus.commutatorOp_dunklAngular_dunklAngular`).

## Formalization notes

- Minor typographical slips in Section 3: the prose before `\label{eq:so(d+1,2)}` prints
  `J_{ij} = - J_{ij}` for `J_{ij} = - J_{ji}`, and `\label{eq:so(d+1,2)}` prints `[L_{ab}, L_{cd}|`
  for `[L_{ab}, L_{cd}]`. Both the left-metric form
  (`Papers.arxiv_2410_07862.commutatorOp_dynGen`) and the right-metric form
  (`Papers.arxiv_2410_07862.commutatorOp_dynGen_right`) hold identically because whenever
  `a ≠ b`, `c ≠ m`, and `g_{uv} ≠ 0`, `u = v` is distinct from both indices of the paired
  generator `L_{xy}` and therefore commutes with it, while diagonal cases cancel by skew-symmetry.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_07862

open DunklCalculus QuantumInformation

private theorem eq_of_I_smul_eq {d : ℕ} {X Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (h : Complex.I • X = Complex.I • Y) : X = Y := by
  have h1 := congr_arg ((-Complex.I) • ·) h
  rwa [smul_smul, smul_smul, show (-Complex.I) * Complex.I = 1 by simp, one_smul, one_smul] at h1

private theorem upper_pair_cases {d : ℕ} {P : Fin (d + 3) → Fin (d + 3) → Prop}
    (h_self : ∀ a, P a a) (h_swap : ∀ a b, P b a → P a b)
    (hSS : ∀ i j, P (Fin.castAdd 3 i) (Fin.castAdd 3 j))
    (hS0 : ∀ i, P (Fin.castAdd 3 i) (Fin.natAdd d 0))
    (hS1 : ∀ i, P (Fin.castAdd 3 i) (Fin.natAdd d 1))
    (hS2 : ∀ i, P (Fin.castAdd 3 i) (Fin.natAdd d 2))
    (h01 : P (Fin.natAdd d 0) (Fin.natAdd d 1)) (h02 : P (Fin.natAdd d 0) (Fin.natAdd d 2))
    (h12 : P (Fin.natAdd d 1) (Fin.natAdd d 2)) (a b : Fin (d + 3)) : P a b := by
  refine fin_add_three_cases (P := fun x ↦ P x b) (fun i ↦ ?_) ?_ ?_ ?_ a
  · exact fin_add_three_cases (P := fun y ↦ P (Fin.castAdd 3 i) y)
      (fun j ↦ hSS i j) (hS0 i) (hS1 i) (hS2 i) b
  · exact fin_add_three_cases (P := fun y ↦ P (Fin.natAdd d 0) y)
      (fun j ↦ h_swap _ _ (hS0 j)) (h_self _) h01 h02 b
  · exact fin_add_three_cases (P := fun y ↦ P (Fin.natAdd d 1) y)
      (fun j ↦ h_swap _ _ (hS1 j)) (h_swap _ _ h01) (h_self _) h12 b
  · exact fin_add_three_cases (P := fun y ↦ P (Fin.natAdd d 2) y)
      (fun j ↦ h_swap _ _ (hS2 j)) (h_swap _ _ h02) (h_swap _ _ h12) (h_self _) b

private theorem commutatorOp_dunklEuler_add_reflSum_radialOp_mul_dunklOp {d : ℕ} [NeZero d]
    (μ : Fin d → ℝ) (i : Fin d) :
    commutatorOp (dunklEuler μ + reflSum μ) (radialOp d * dunklOp μ i) = 0 := by
  rw [commutatorOp_mul_right, commutatorOp_dunklEuler_add_reflSum_radialOp,
    commutatorOp_dunklEuler_add_reflSum_dunklOp, mul_neg, add_neg_cancel]

private theorem commutatorOp_dunklLaplacian_radialOp_mul_dunklOp {d : ℕ} [NeZero d]
    (μ : Fin d → ℝ) (i : Fin d) :
    commutatorOp (dunklLaplacian μ) (radialOp d * dunklOp μ i) =
      (2 : ℂ) • (radialInvOp d *
        (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ))) := by
  have hd : ((d : ℂ) - 3) / 2 + 1 = ((d : ℂ) - 1) / 2 := by ring
  rw [commutatorOp_mul_right, commutatorOp_dunklLaplacian_radialOp,
    commutatorOp_dunklLaplacian_dunklOp, mul_zero, add_zero, Algebra.smul_mul_assoc, mul_assoc,
    ← hd, ← dunklOp_mul_dunklEuler_add_reflSum]

/-! ### Vector-Vector and Angular-Vector Commutators (`\label{eq:com-3}` and `\label{eq:com-4}`) -/

section VectorAndAngularCommutators

/-- Undeformed commutator `[Γ_i, Γ_j] = -i J_{ij}` (`d ≥ 1`). -/
theorem commutatorOp_dynGamma_dynGamma {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (i j : Fin d) :
    commutatorOp (dynGamma μ i) (dynGamma μ j) = (-Complex.I) • dunklAngular μ i j := by
  have hprod : ∀ a b : Fin d,
      (radialOp d * dunklOp μ a) * (radialOp d * dunklOp μ b) =
        radialOp d ^ 2 * (dunklOp μ a * dunklOp μ b) + coordOp d a * dunklOp μ b := fun a b ↦ by
    have hdr : dunklOp μ a * radialOp d = radialOp d * dunklOp μ a + coordOp d a * radialInvOp d :=
      by rw [mul_eq_swap_add_commutatorOp, commutatorOp_dunklOp_radialOp]
    have hxr : radialOp d * coordOp d a = coordOp d a * radialOp d :=
      ((commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_coordOp_radialOp d a)).symm
    calc (radialOp d * dunklOp μ a) * (radialOp d * dunklOp μ b)
        = radialOp d * (dunklOp μ a * radialOp d) * dunklOp μ b := by simp only [mul_assoc]
      _ = (radialOp d ^ 2 * dunklOp μ a + radialOp d * coordOp d a * radialInvOp d) *
            dunklOp μ b := by rw [hdr, mul_add, ← mul_assoc, ← sq, ← mul_assoc]
      _ = radialOp d ^ 2 * (dunklOp μ a * dunklOp μ b) + coordOp d a * dunklOp μ b := by
          rw [hxr, mul_assoc (coordOp d a), radialOp_mul_radialInvOp, mul_one, add_mul, mul_assoc]
  rw [dynGamma_def, dynGamma_def, dunklAngular_def, commutatorOp_smul_left, commutatorOp_smul_right,
    smul_smul, smul_smul, show (-Complex.I) * (-Complex.I) = -1 by simp, neg_one_smul,
    neg_one_smul, commutatorOp_eq_mul_sub_mul, hprod i j, hprod j i, dunklOp_comm μ j i]; abel

/-- Reflection-deformed commutator
`[J_{ij}, Γ_k] = i (δ_{i,k} Γ_j - δ_{j,k} Γ_i) (1 + 2 μ_k R_k)` (`d ≥ 1`). -/
theorem commutatorOp_dunklAngular_dynGamma {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (i j k : Fin d) :
    commutatorOp (dunklAngular μ i j) (dynGamma μ k) =
      Complex.I • ((if i = k then dynGamma μ j else 0) - (if j = k then dynGamma μ i else 0)) *
        (1 + (2 * (μ k : ℂ)) • reflOp d k) := by
  by_cases hij : i = j
  · subst hij; rw [dunklAngular_self, commutatorOp_zero_left, sub_self, smul_zero, zero_mul]
  · have hterm : ∀ a b : Fin d, a ≠ b →
        commutatorOp (coordOp d a * dunklOp μ b) (dunklOp μ k) =
          -(if a = k then dunklOp μ b * (1 + (2 * (μ k : ℂ)) • reflOp d k) else 0) :=
      fun a b hab ↦ by
        rw [commutatorOp_mul_left, commutatorOp_dunklOp_dunklOp, mul_zero, zero_add,
          commutatorOp_skew (coordOp d a) (dunklOp μ k), commutatorOp_dunklOp_coordOp, neg_mul]
        congr 1; by_cases hak : a = k
        · subst hak; simp only [↓reduceIte]
          rw [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, mul_smul_comm,
            reflOp_mul_dunklOp_of_ne μ hab]
        · simp [hak, Ne.symm hak]
    have hI2 : Complex.I * (-Complex.I) = 1 := by simp
    rw [dynGamma_def μ k, commutatorOp_smul_right, commutatorOp_mul_right,
      commutatorOp_skew (dunklAngular μ i j) (radialOp d), commutatorOp_radialOp_dunklAngular,
      neg_zero, zero_mul, zero_add, dunklAngular_def, commutatorOp_smul_left, mul_smul_comm,
      smul_smul, show (-Complex.I) * (-Complex.I) = -1 by simp, neg_one_smul,
      commutatorOp_sub_left, hterm i j hij, hterm j i (Ne.symm hij), sub_neg_eq_add, mul_add,
      mul_neg, neg_add_rev, neg_neg]
    have hite : ∀ (P : Prop) [Decidable P] (b : Fin d),
        radialOp d * (if P then dunklOp μ b * (1 + (2 * (μ k : ℂ)) • reflOp d k) else 0) =
          (Complex.I • (if P then dynGamma μ b else 0)) * (1 + (2 * (μ k : ℂ)) • reflOp d k) :=
      fun P _ b ↦ by
        split_ifs
        · rw [dynGamma_def, smul_smul, hI2, one_smul, mul_assoc]
        · rw [mul_zero, smul_zero, zero_mul]
    rw [hite (i = k) j, hite (j = k) i, smul_sub, sub_mul]; abel

private theorem commutatorOp_coordOp_radialOp_mul_dunklOp {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    (i j : Fin d) : commutatorOp (coordOp d i) (radialOp d * dunklOp μ j) =
      -(if i = j then radialOp d * (1 + (2 * (μ i : ℂ)) • reflOp d i) else 0) := by
  rw [commutatorOp_mul_right, commutatorOp_coordOp_radialOp, zero_mul, zero_add,
    commutatorOp_skew (coordOp d i) (dunklOp μ j), commutatorOp_dunklOp_coordOp, mul_neg]
  congr 1; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Reflection-deformed commutator `[A_i, Γ_j] = i δ_{i,j} Γ_{d+1} (1 + 2 μ_i R_i)` (`d ≥ 1`). -/
theorem commutatorOp_dynA_dynGamma {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (i j : Fin d) :
    commutatorOp (dynA μ i) (dynGamma μ j) =
      if i = j then Complex.I • (radialGammaLast μ * (1 + (2 * (μ i : ℂ)) • reflOp d i)) else 0 :=
  by
  set G : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    1 + (2 * (μ i : ℂ)) • reflOp d i
  set H3 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ
  have hx := commutatorOp_coordOp_radialOp_mul_dunklOp μ i j
  have hdiff : commutatorOp (dynM μ i - dynA μ i) (radialOp d * dunklOp μ j) =
      -(if i = j then radialOp d * G else 0) := by rw [dynM_sub_dynA, hx]
  have hH3 : commutatorOp H3 (radialOp d * dunklOp μ j) = 0 := by
    dsimp only [H3]; rw [add_right_comm (dunklEuler μ), commutatorOp_add_left,
      commutatorOp_dunklEuler_add_reflSum_radialOp_mul_dunklOp, commutatorOp_smul_left,
      commutatorOp_one_left, smul_zero, add_zero]
  have hsum : commutatorOp (dynA μ i + dynM μ i) (radialOp d * dunklOp μ j) =
      if i = j then (radialOp d * dunklLaplacian μ) * G else 0 := by
    have hGΔ : G * dunklLaplacian μ = dunklLaplacian μ * G := by
      dsimp only [G]; rw [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
        mul_smul_comm, reflOp_mul_dunklLaplacian]
    have hp1 : commutatorOp (-(coordOp d i * dunklLaplacian μ)) (radialOp d * dunklOp μ j) =
        -(2 : ℂ) • (coordOp d i * radialInvOp d * dunklOp μ j * H3) +
          if i = j then (radialOp d * dunklLaplacian μ) * G else 0 := by
      rw [commutatorOp_neg_left, commutatorOp_mul_left,
        commutatorOp_dunklLaplacian_radialOp_mul_dunklOp, hx, mul_smul_comm,
        show radialInvOp d * (dunklOp μ j * H3) = radialInvOp d * dunklOp μ j * H3 from
          (mul_assoc _ _ _).symm,
        ← mul_assoc (coordOp d i) (radialInvOp d * dunklOp μ j) H3,
        ← mul_assoc (coordOp d i) (radialInvOp d) (dunklOp μ j),
        neg_add_rev, neg_mul, neg_neg, ← neg_smul, add_comm]
      congr 1; split_ifs
      · rw [mul_assoc, hGΔ, ← mul_assoc]
      · rw [zero_mul]
    have hp2 : commutatorOp ((2 : ℂ) • (dunklOp μ i * H3)) (radialOp d * dunklOp μ j) =
        (2 : ℂ) • (coordOp d i * radialInvOp d * dunklOp μ j * H3) := by
      rw [commutatorOp_smul_left, commutatorOp_mul_left, hH3, mul_zero, zero_add,
        commutatorOp_mul_right, commutatorOp_dunklOp_radialOp, commutatorOp_dunklOp_dunklOp,
        mul_zero, add_zero]
    rw [dynA_add_dynM, commutatorOp_add_left]
    change commutatorOp (-(coordOp d i * dunklLaplacian μ)) (radialOp d * dunklOp μ j) +
        commutatorOp ((2 : ℂ) • (dunklOp μ i * H3)) (radialOp d * dunklOp μ j) = _
    rw [hp1, hp2, neg_smul]; abel
  have h2A : dynA μ i = ((2 : ℂ)⁻¹) • ((dynA μ i + dynM μ i) - (dynM μ i - dynA μ i)) := by
    rw [show (dynA μ i + dynM μ i) - (dynM μ i - dynA μ i) = (2 : ℂ) • dynA μ i by
      rw [two_smul]; abel, smul_smul, show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul]
  rw [dynGamma_def, commutatorOp_smul_right]; nth_rw 1 [h2A]
  rw [commutatorOp_smul_left, commutatorOp_sub_left, hsum, hdiff, sub_neg_eq_add]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hgen : ∀ R L K : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
        ((2 : ℂ)⁻¹) • ((R * L) * K + R * K) = -(((2 : ℂ)⁻¹ • (R * (-L - 1))) * K) :=
      fun R L K ↦ by
        rw [Algebra.smul_mul_assoc, ← smul_neg, ← neg_mul, ← mul_neg,
          show -(-L - 1) = L + 1 by abel, mul_add, mul_one, add_mul]
    rw [hgen (radialOp d) (dunklLaplacian μ) G, ← radialGammaLast_def, smul_neg, neg_smul, neg_neg]
  · simp [hij]

/-- Reflection-deformed commutator `[M_i, Γ_j] = i δ_{i,j} Γ_0 (1 + 2 μ_i R_i)` (`d ≥ 1`). -/
theorem commutatorOp_dynM_dynGamma {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (i j : Fin d) :
    commutatorOp (dynM μ i) (dynGamma μ j) =
      if i = j then Complex.I • (radialGammaZero μ * (1 + (2 * (μ i : ℂ)) • reflOp d i)) else 0 :=
  by
  have hm : dynM μ i = dynA μ i + coordOp d i := by rw [← dynM_sub_dynA μ i]; abel
  rw [hm, commutatorOp_add_left, commutatorOp_dynA_dynGamma, dynGamma_def, commutatorOp_smul_right,
    commutatorOp_coordOp_radialOp_mul_dunklOp, smul_neg, neg_smul, neg_neg]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ← smul_add, ← add_mul]
    rw [show radialGammaLast μ + radialOp d = radialGammaZero μ by
      rw [← radialGammaZero_sub_radialGammaLast μ]; abel]
  · simp [hij]

/-- Reflection-deformed commutator `[A_i, M_j] = i δ_{i,j} T_μ (1 + 2 μ_i R_i)`. -/
theorem commutatorOp_dynA_dynM {d : ℕ} (μ : Fin d → ℝ) (i j : Fin d) :
    commutatorOp (dynA μ i) (dynM μ j) =
      if i = j then Complex.I • (radialDilation μ * (1 + (2 * (μ i : ℂ)) • reflOp d i)) else 0 := by
  have : NeZero d := ⟨(Fin.pos i).ne'⟩
  have hj := commutatorOp_jacobi (radialGammaZero μ) (dynA μ i) (dynGamma μ j)
  rw [commutatorOp_skew (dynGamma μ j) (radialGammaZero μ), commutatorOp_radialGammaZero_dynGamma,
    commutatorOp_neg_right, commutatorOp_smul_right, commutatorOp_radialGammaZero_dynA,
    commutatorOp_zero_right, add_zero] at hj
  by_cases hij : i = j
  · subst hij; rw [commutatorOp_dynA_dynGamma] at hj; simp only [↓reduceIte] at hj ⊢
    rw [commutatorOp_smul_right, commutatorOp_mul_right,
      commutatorOp_radialGammaZero_radialGammaLast, commutatorOp_add_right, commutatorOp_one_right,
      zero_add, commutatorOp_smul_right, commutatorOp_skew (radialGammaZero μ) (reflOp d i),
      commutatorOp_reflOp_radialGammaZero, neg_zero, smul_zero, mul_zero, add_zero] at hj
    exact eq_of_I_smul_eq (by
      rw [Algebra.smul_mul_assoc] at hj
      exact neg_inj.mp (eq_neg_of_add_eq_zero_right hj))
  · rw [commutatorOp_dynA_dynGamma] at hj
    simp only [hij, ↓reduceIte, commutatorOp_zero_right, zero_add, neg_eq_zero] at hj ⊢
    exact eq_of_I_smul_eq (hj.trans (smul_zero Complex.I).symm)
private theorem commutatorOp_vec_vec_of_gamma {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    {G : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    {V : Fin d → Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (s : ℂ) (i j : Fin d)
    (hGV : commutatorOp G (V i) = (s * Complex.I) • dynGamma μ i)
    (hGΓ : commutatorOp G (dynGamma μ j) = Complex.I • V j)
    (hVΓ : commutatorOp (V i) (dynGamma μ j) =
      if i = j then Complex.I • (G * (1 + (2 * (μ i : ℂ)) • reflOp d i)) else 0)
    (hRG : commutatorOp (reflOp d i) G = 0) :
    commutatorOp (V i) (V j) = (s * Complex.I) • dunklAngular μ i j := by
  have hj := commutatorOp_jacobi G (V i) (dynGamma μ j)
  have hmid : commutatorOp G (commutatorOp (V i) (dynGamma μ j)) = 0 := by
    rw [hVΓ]; split_ifs
    · rw [commutatorOp_smul_right, commutatorOp_mul_right, commutatorOp_self, zero_mul, zero_add,
        commutatorOp_add_right, commutatorOp_one_right, zero_add, commutatorOp_smul_right,
        commutatorOp_skew G (reflOp d i), hRG, neg_zero, smul_zero, mul_zero, smul_zero]
    · exact commutatorOp_zero_right _
  have hs1 : (s * Complex.I) * (-Complex.I) = s := by
    rw [mul_assoc, show Complex.I * (-Complex.I) = 1 by simp, mul_one]
  have hs2 : Complex.I * (s * Complex.I) = -s := by
    rw [← mul_assoc, mul_comm Complex.I s, mul_assoc, Complex.I_mul_I, mul_neg, mul_one]
  rw [hmid, zero_add, hGV, commutatorOp_smul_right, commutatorOp_skew (dynGamma μ j) (dynGamma μ i),
    commutatorOp_dynGamma_dynGamma, smul_neg, smul_smul, hs1,
    commutatorOp_skew (dynGamma μ j) G, hGΓ, commutatorOp_neg_right, commutatorOp_smul_right] at hj
  exact eq_of_I_smul_eq (by
    rw [smul_smul, hs2, neg_smul]
    exact neg_inj.mp (eq_neg_of_add_eq_zero_left hj))

/-- Undeformed commutator `[A_i, A_j] = i J_{ij}`. -/
theorem commutatorOp_dynA_dynA {d : ℕ} (μ : Fin d → ℝ) (i j : Fin d) :
    commutatorOp (dynA μ i) (dynA μ j) = Complex.I • dunklAngular μ i j := by
  have : NeZero d := ⟨(Fin.pos i).ne'⟩
  simpa only [one_mul] using commutatorOp_vec_vec_of_gamma μ (1 : ℂ) i j
    (by simpa only [one_mul] using commutatorOp_radialGammaLast_dynA μ i)
    (commutatorOp_radialGammaLast_dynGamma μ j) (commutatorOp_dynA_dynGamma μ i j)
    (commutatorOp_reflOp_radialGammaLast μ i)

/-- Undeformed commutator `[M_i, M_j] = -i J_{ij}`. -/
theorem commutatorOp_dynM_dynM {d : ℕ} (μ : Fin d → ℝ) (i j : Fin d) :
    commutatorOp (dynM μ i) (dynM μ j) = (-Complex.I) • dunklAngular μ i j := by
  have : NeZero d := ⟨(Fin.pos i).ne'⟩
  simpa only [neg_one_mul] using commutatorOp_vec_vec_of_gamma μ (-1 : ℂ) i j
    (by simpa only [neg_one_mul] using commutatorOp_radialGammaZero_dynM μ i)
    (commutatorOp_radialGammaZero_dynGamma μ j) (commutatorOp_dynM_dynGamma μ i j)
    (commutatorOp_reflOp_radialGammaZero μ i)
private theorem commutatorOp_dunklAngular_of_gamma {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    {G : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    {V : Fin d → Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (i j k : Fin d) (hGJ : commutatorOp G (dunklAngular μ i j) = 0)
    (hRG : commutatorOp (reflOp d k) G = 0)
    (hGΓ : ∀ b, commutatorOp G (dynGamma μ b) = Complex.I • V b) :
    commutatorOp (dunklAngular μ i j) (V k) =
      Complex.I • ((if i = k then V j else 0) - (if j = k then V i else 0)) *
        (1 + (2 * (μ k : ℂ)) • reflOp d k) := by
  have hj := commutatorOp_jacobi (dunklAngular μ i j) G (dynGamma μ k)
  have hite : ∀ (P : Prop) [Decidable P] (b : Fin d),
      commutatorOp G (if P then dynGamma μ b else 0) = Complex.I • (if P then V b else 0) :=
    fun P _ b ↦ by split_ifs; · exact hGΓ b
                   · rw [commutatorOp_zero_right, smul_zero]
  rw [hGΓ k, commutatorOp_smul_right, commutatorOp_skew (dynGamma μ k) (dunklAngular μ i j),
    commutatorOp_dunklAngular_dynGamma, commutatorOp_neg_right, commutatorOp_mul_right,
    commutatorOp_add_right, commutatorOp_one_right, zero_add, commutatorOp_smul_right,
    commutatorOp_smul_right, commutatorOp_skew G (reflOp d k), hRG, neg_zero, smul_zero, mul_zero,
    add_zero, commutatorOp_sub_right, hite (i = k) j, hite (j = k) i, ← smul_sub,
    Algebra.smul_mul_assoc, commutatorOp_skew (dunklAngular μ i j) G, hGJ, neg_zero,
    commutatorOp_zero_right, add_zero] at hj
  exact eq_of_I_smul_eq (by
    rw [Algebra.smul_mul_assoc]
    exact eq_neg_of_add_eq_zero_left hj |>.trans (neg_neg _))

/-- Reflection-deformed commutator `[J_{ij}, A_k] = i (δ_{i,k} A_j - δ_{j,k} A_i) (1 + 2 μ_k R_k)`.
-/
theorem commutatorOp_dunklAngular_dynA {d : ℕ} (μ : Fin d → ℝ) (i j k : Fin d) :
    commutatorOp (dunklAngular μ i j) (dynA μ k) =
      Complex.I • ((if i = k then dynA μ j else 0) - (if j = k then dynA μ i else 0)) *
        (1 + (2 * (μ k : ℂ)) • reflOp d k) := by
  have : NeZero d := ⟨(Fin.pos i).ne'⟩
  exact commutatorOp_dunklAngular_of_gamma μ i j k (commutatorOp_radialGammaLast_dunklAngular μ i j)
    (commutatorOp_reflOp_radialGammaLast μ k) (commutatorOp_radialGammaLast_dynGamma μ)

/-- Reflection-deformed commutator `[J_{ij}, M_k] = i (δ_{i,k} M_j - δ_{j,k} M_i) (1 + 2 μ_k R_k)`.
-/
theorem commutatorOp_dunklAngular_dynM {d : ℕ} (μ : Fin d → ℝ) (i j k : Fin d) :
    commutatorOp (dunklAngular μ i j) (dynM μ k) =
      Complex.I • ((if i = k then dynM μ j else 0) - (if j = k then dynM μ i else 0)) *
        (1 + (2 * (μ k : ℂ)) • reflOp d k) := by
  have : NeZero d := ⟨(Fin.pos i).ne'⟩
  exact commutatorOp_dunklAngular_of_gamma μ i j k (commutatorOp_radialGammaZero_dunklAngular μ i j)
    (commutatorOp_reflOp_radialGammaZero μ k) (commutatorOp_radialGammaZero_dynGamma μ)
end VectorAndAngularCommutators

/-! ### Reflection Commutation and Anticommutation Parity Relations -/

section ReflectionParity

/-- Reflection `R_i` commutes with `A_j` for `i ≠ j`. -/
theorem commutatorOp_reflOp_dynA_of_ne {d : ℕ} (μ : Fin d → ℝ) {i j : Fin d} (h : i ≠ j) :
    commutatorOp (reflOp d i) (dynA μ j) = 0 := by
  rw [dynA_def, commutatorOp_sub_right, commutatorOp_add_right, commutatorOp_smul_right,
    commutatorOp_smul_right, commutatorOp_mul_right, commutatorOp_mul_right,
    commutatorOp_reflOp_coordOp_of_ne h, commutatorOp_reflOp_dunklLaplacian,
    commutatorOp_reflOp_dunklOp_of_ne μ h, commutatorOp_add_right, commutatorOp_add_right,
    commutatorOp_reflOp_dunklEuler, commutatorOp_smul_right, commutatorOp_one_right,
    commutatorOp_reflOp_reflSum]; simp

/-- Reflection `R_i` commutes with `M_j` for `i ≠ j`. -/
theorem commutatorOp_reflOp_dynM_of_ne {d : ℕ} (μ : Fin d → ℝ) {i j : Fin d} (h : i ≠ j) :
    commutatorOp (reflOp d i) (dynM μ j) = 0 := by
  have hm : dynM μ j = dynA μ j + coordOp d j := by rw [← dynM_sub_dynA μ j]; abel
  rw [hm, commutatorOp_add_right, commutatorOp_reflOp_dynA_of_ne μ h,
    commutatorOp_reflOp_coordOp_of_ne h, add_zero]

/-- Reflection `R_i` commutes with `Γ_j` for `i ≠ j` (`d ≥ 1`). -/
theorem commutatorOp_reflOp_dynGamma_of_ne {d : ℕ} [NeZero d] (μ : Fin d → ℝ) {i j : Fin d}
    (h : i ≠ j) : commutatorOp (reflOp d i) (dynGamma μ j) = 0 := by
  rw [dynGamma_def, commutatorOp_smul_right, commutatorOp_mul_right, commutatorOp_reflOp_radialOp,
    commutatorOp_reflOp_dunklOp_of_ne μ h, zero_mul, mul_zero, add_zero, smul_zero]

/-- Reflection `R_i` anticommutes with `A_i`. -/
@[simp] theorem anticommutatorOp_reflOp_dynA_self {d : ℕ} (μ : Fin d → ℝ) (i : Fin d) :
    anticommutatorOp (reflOp d i) (dynA μ i) = 0 := by
  have hH3 : commutatorOp (reflOp d i)
      (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) = 0 := by
    rw [commutatorOp_add_right, commutatorOp_add_right, commutatorOp_reflOp_dunklEuler,
      commutatorOp_smul_right, commutatorOp_one_right, commutatorOp_reflOp_reflSum]; simp
  rw [dynA_def, anticommutatorOp_sub_right, anticommutatorOp_add_right, anticommutatorOp_smul_right,
    anticommutatorOp_smul_right,
    anticommutatorOp_mul_of_anticomm_of_comm (anticommutatorOp_reflOp_coordOp d i)
      (commutatorOp_reflOp_dunklLaplacian μ i),
    anticommutatorOp_mul_of_anticomm_of_comm (anticommutatorOp_reflOp_dunklOp μ i) hH3,
    anticommutatorOp_reflOp_coordOp, smul_zero, smul_zero, add_zero, sub_zero]

/-- Reflection `R_i` anticommutes with `M_i`. -/
@[simp] theorem anticommutatorOp_reflOp_dynM_self {d : ℕ} (μ : Fin d → ℝ) (i : Fin d) :
    anticommutatorOp (reflOp d i) (dynM μ i) = 0 := by
  have hm : dynM μ i = dynA μ i + coordOp d i := by rw [← dynM_sub_dynA μ i]; abel
  rw [hm, anticommutatorOp_add_right, anticommutatorOp_reflOp_dynA_self,
    anticommutatorOp_reflOp_coordOp, add_zero]

/-- Reflection `R_i` anticommutes with `Γ_i` (`d ≥ 1`). -/
@[simp] theorem anticommutatorOp_reflOp_dynGamma_self {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    (i : Fin d) : anticommutatorOp (reflOp d i) (dynGamma μ i) = 0 := by
  rw [dynGamma_def, anticommutatorOp_smul_right,
    anticommutatorOp_mul_of_comm_of_anticomm (commutatorOp_reflOp_radialOp d i)
      (anticommutatorOp_reflOp_dunklOp μ i), smul_zero]

/-- Unified reflection commutation `[R_i, L_{ab}] = 0` when `a ≠ i` and `b ≠ i` (`d ≥ 1`). -/
theorem commutatorOp_reflOp_dynGen_of_ne {d : ℕ} [NeZero d] (μ : Fin d → ℝ) {i : Fin d}
    {a b : Fin (d + 3)} (ha : a ≠ Fin.castAdd 3 i) (hb : b ≠ Fin.castAdd 3 i) :
    commutatorOp (reflOp d i) (dynGen μ a b) = 0 := by
  have hne : ∀ {j : Fin d}, Fin.castAdd 3 j ≠ Fin.castAdd 3 i → i ≠ j :=
    fun hj h ↦ hj (congr_arg (Fin.castAdd 3) h.symm)
  revert ha hb
  refine upper_pair_cases
    (P := fun x y ↦ x ≠ Fin.castAdd 3 i → y ≠ Fin.castAdd 3 i →
      commutatorOp (reflOp d i) (dynGen μ x y) = 0)
    (fun _ _ _ ↦ by simp)
    (fun x y h hx hy ↦ by rw [dynGen_swap, commutatorOp_neg_right, h hy hx, neg_zero])
    (fun j k hj hk ↦ by simpa using commutatorOp_reflOp_dunklAngular_of_ne μ (hne hj) (hne hk))
    (fun j hj _ ↦ by simpa using commutatorOp_reflOp_dynA_of_ne μ (hne hj))
    (fun j hj _ ↦ by simpa using commutatorOp_reflOp_dynM_of_ne μ (hne hj))
    (fun j hj _ ↦ by simpa using commutatorOp_reflOp_dynGamma_of_ne μ (hne hj))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) a b
private theorem anticommutatorOp_reflOp_dynGen_left {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (i : Fin d)
    (b : Fin (d + 3)) :
    anticommutatorOp (reflOp d i) (dynGen μ (Fin.castAdd 3 i) b) = 0 := by
  refine fin_add_three_cases
    (P := fun y ↦ anticommutatorOp (reflOp d i) (dynGen μ (Fin.castAdd 3 i) y) = 0)
    (fun k ↦ ?_) (by simp) (by simp) (by simp) b
  rw [dynGen_castAdd_castAdd]; exact anticommutatorOp_reflOp_dunklAngular_of_eq μ (.inl rfl)

/-- Unified reflection anticommutation `{R_i, L_{ab}} = 0` when `a = i` or `b = i` (`d ≥ 1`). -/
theorem anticommutatorOp_reflOp_dynGen_of_eq {d : ℕ} [NeZero d] (μ : Fin d → ℝ) {i : Fin d}
    {a b : Fin (d + 3)} (h : a = Fin.castAdd 3 i ∨ b = Fin.castAdd 3 i) :
    anticommutatorOp (reflOp d i) (dynGen μ a b) = 0 := by
  rcases h with rfl | rfl
  · exact anticommutatorOp_reflOp_dynGen_left μ i b
  · rw [dynGen_swap, anticommutatorOp_neg_right, anticommutatorOp_reflOp_dynGen_left, neg_zero]
end ReflectionParity

/-! ### Unified Deformed `𝔰𝔬(d + 1, 2)` Presentation -/

section UnifiedMetricSimp
private theorem deformedMetric_castAdd_castAdd {d : ℕ} (μ : Fin d → ℝ) (i j : Fin d) :
    deformedMetric μ (Fin.castAdd 3 i) (Fin.castAdd 3 j) =
      if i = j then 1 + (2 * (μ j : ℂ)) • reflOp d j else 0 := by
  by_cases h : i = j
  · subst h; simp
  · rw [deformedMetric_of_ne μ fun heq ↦ h (Fin.castAdd_inj.mp heq)]; simp [h]
@[simp] private theorem deformedMetric_castAdd_natAdd {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)
    (k : Fin 3) : deformedMetric μ (Fin.castAdd 3 i) (Fin.natAdd d k) = 0 := by
  refine deformedMetric_of_ne μ fun h ↦ ?_; have hv := congr_arg Fin.val h; simp at hv; omega
@[simp] private theorem deformedMetric_natAdd_castAdd {d : ℕ} (μ : Fin d → ℝ) (k : Fin 3)
    (i : Fin d) : deformedMetric μ (Fin.natAdd d k) (Fin.castAdd 3 i) = 0 := by
  rw [deformedMetric_comm, deformedMetric_castAdd_natAdd]
private theorem deformedMetric_natAdd_of_ne {d : ℕ} (μ : Fin d → ℝ) {k l : Fin 3} (h : k ≠ l) :
    deformedMetric μ (Fin.natAdd d k) (Fin.natAdd d l) = 0 :=
  deformedMetric_of_ne μ fun heq ↦ h (Fin.ext (by simpa using congr_arg Fin.val heq))
private theorem fin3_ne {a b : Fin 3} (h : a.1 ≠ b.1) : a ≠ b := Fin.ne_of_val_ne h
private theorem mul_ite_zero_right {d : ℕ} {P : Prop} [Decidable P]
    (X Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) :
    X * (if P then Y else 0) = if P then X * Y else 0 := by split_ifs <;> simp
variable {d : ℕ} (μ : Fin d → ℝ)
@[simp] private theorem dm_01 : deformedMetric μ (Fin.natAdd d 0) (Fin.natAdd d 1) = 0 :=
  deformedMetric_natAdd_of_ne μ (fin3_ne (by norm_num))
@[simp] private theorem dm_02 : deformedMetric μ (Fin.natAdd d 0) (Fin.natAdd d 2) = 0 :=
  deformedMetric_natAdd_of_ne μ (fin3_ne (by norm_num))
@[simp] private theorem dm_12 : deformedMetric μ (Fin.natAdd d 1) (Fin.natAdd d 2) = 0 :=
  deformedMetric_natAdd_of_ne μ (fin3_ne (by norm_num))
@[simp] private theorem dm_10 : deformedMetric μ (Fin.natAdd d 1) (Fin.natAdd d 0) = 0 :=
  deformedMetric_natAdd_of_ne μ (fin3_ne (by norm_num))
@[simp] private theorem dm_20 : deformedMetric μ (Fin.natAdd d 2) (Fin.natAdd d 0) = 0 :=
  deformedMetric_natAdd_of_ne μ (fin3_ne (by norm_num))
@[simp] private theorem dm_21 : deformedMetric μ (Fin.natAdd d 2) (Fin.natAdd d 1) = 0 :=
  deformedMetric_natAdd_of_ne μ (fin3_ne (by norm_num))
end UnifiedMetricSimp

section UnifiedAlgebra
variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
private def soRel (a b c m : Fin (d + 3)) : Prop :=
  commutatorOp (dynGen μ a b) (dynGen μ c m) =
    Complex.I • (dynGen μ b m * deformedMetric μ a c + dynGen μ c b * deformedMetric μ a m +
      dynGen μ m a * deformedMetric μ b c + dynGen μ a c * deformedMetric μ b m)
private theorem soRel_self_left (a c m : Fin (d + 3)) : soRel μ a a c m := by
  dsimp only [soRel]; rw [dynGen_self, commutatorOp_zero_left, dynGen_swap μ m a,
    dynGen_swap μ c a, neg_mul, neg_mul]
  rw [show dynGen μ a m * deformedMetric μ a c + -(dynGen μ a c * deformedMetric μ a m) +
    -(dynGen μ a m * deformedMetric μ a c) + dynGen μ a c * deformedMetric μ a m = 0 by abel,
    smul_zero]
private theorem soRel_self_pair (a b : Fin (d + 3)) : soRel μ a b a b := by
  dsimp only [soRel]; rw [commutatorOp_self, dynGen_self, dynGen_self, zero_mul, zero_mul,
    zero_add, add_zero, deformedMetric_comm μ b a, dynGen_swap μ b a, neg_mul, add_neg_cancel,
    smul_zero]
private theorem soRel_swap_left {a b c m : Fin (d + 3)} (h : soRel μ b a c m) : soRel μ a b c m :=
  by
  dsimp only [soRel] at h ⊢; rw [dynGen_swap μ a b, commutatorOp_neg_left, h, ← smul_neg,
    dynGen_swap μ a m, dynGen_swap μ c a, dynGen_swap μ m b, dynGen_swap μ b c]
  congr 1; simp only [neg_mul]; abel
private theorem soRel_symm_pairs {a b c m : Fin (d + 3)} (h : soRel μ c m a b) : soRel μ a b c m :=
  by
  dsimp only [soRel] at h ⊢; rw [commutatorOp_skew (dynGen μ a b) (dynGen μ c m), h, ← smul_neg,
    deformedMetric_comm μ c a, deformedMetric_comm μ c b, deformedMetric_comm μ m a,
    deformedMetric_comm μ m b, dynGen_swap μ m b, dynGen_swap μ a m, dynGen_swap μ b c,
    dynGen_swap μ c a]; congr 1; simp only [neg_mul]; abel
private theorem soRel_self_right (a b c : Fin (d + 3)) : soRel μ a b c c :=
  soRel_symm_pairs μ (soRel_self_left μ c a b)
private theorem soRel_swap_right {a b c m : Fin (d + 3)} (h : soRel μ a b m c) : soRel μ a b c m :=
  soRel_symm_pairs μ (soRel_swap_left μ (soRel_symm_pairs μ h))
private theorem soRel_SS_vec {V : Fin d → Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    {n : Fin 3} (i j k : Fin d)
    (h1 : ∀ a, dynGen μ (Fin.castAdd 3 a) (Fin.natAdd d n) = V a)
    (h2 : ∀ a, dynGen μ (Fin.natAdd d n) (Fin.castAdd 3 a) = -V a)
    (hc : commutatorOp (dunklAngular μ i j) (V k) =
      Complex.I • ((if i = k then V j else 0) - (if j = k then V i else 0)) *
        (1 + (2 * (μ k : ℂ)) • reflOp d k)) :
    soRel μ (Fin.castAdd 3 i) (Fin.castAdd 3 j) (Fin.castAdd 3 k) (Fin.natAdd d n) := by
  dsimp only [soRel]
  simp only [dynGen_castAdd_castAdd, h1, h2, deformedMetric_castAdd_castAdd,
    deformedMetric_castAdd_natAdd, mul_zero, add_zero, mul_ite_zero_right, neg_mul]
  rw [hc, Algebra.smul_mul_assoc, sub_mul]; congr 1; split_ifs <;> simp [sub_eq_add_neg]
private theorem soRel_SS (i j : Fin d) (c m : Fin (d + 3)) :
    soRel μ (Fin.castAdd 3 i) (Fin.castAdd 3 j) c m := by
  refine upper_pair_cases (P := soRel μ (Fin.castAdd 3 i) (Fin.castAdd 3 j))
    (soRel_self_right μ _ _) (fun _ _ ↦ soRel_swap_right μ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ c m
  · intro k l; dsimp only [soRel]
    simp only [dynGen_castAdd_castAdd, deformedMetric_castAdd_castAdd, mul_ite_zero_right]
    exact commutatorOp_dunklAngular_dunklAngular μ i j k l
  · exact fun k ↦ soRel_SS_vec μ i j k (dynGen_castAdd_natAdd_zero μ)
      (dynGen_natAdd_zero_castAdd μ) (commutatorOp_dunklAngular_dynA μ i j k)
  · exact fun k ↦ soRel_SS_vec μ i j k (dynGen_castAdd_natAdd_one μ)
      (dynGen_natAdd_one_castAdd μ) (commutatorOp_dunklAngular_dynM μ i j k)
  · exact fun k ↦ soRel_SS_vec μ i j k (dynGen_castAdd_natAdd_two μ)
      (dynGen_natAdd_two_castAdd μ) (commutatorOp_dunklAngular_dynGamma μ i j k)
  · dsimp only [soRel]; simp [commutatorOp_skew (dunklAngular μ i j) (radialDilation μ)]
  · dsimp only [soRel]; simp [commutatorOp_skew (dunklAngular μ i j) (radialGammaLast μ)]
  · dsimp only [soRel]; simp [commutatorOp_skew (dunklAngular μ i j) (radialGammaZero μ)]
private theorem soRel_S0 (i : Fin d) (c m : Fin (d + 3)) :
    soRel μ (Fin.castAdd 3 i) (Fin.natAdd d 0) c m := by
  refine upper_pair_cases (P := soRel μ (Fin.castAdd 3 i) (Fin.natAdd d 0))
    (soRel_self_right μ _ _) (fun _ _ ↦ soRel_swap_right μ)
    (fun k l ↦ soRel_symm_pairs μ (soRel_SS μ k l _ _)) ?_ ?_ ?_ ?_ ?_ ?_ c m
  · intro j; simp [soRel, commutatorOp_dynA_dynA]
  · intro j; by_cases hij : i = j <;>
      simp [soRel, deformedMetric_castAdd_castAdd, commutatorOp_dynA_dynM, hij]
  · intro j; by_cases hij : i = j <;>
      simp [soRel, deformedMetric_castAdd_castAdd, commutatorOp_dynA_dynGamma, hij]
  · simp [soRel, commutatorOp_skew (dynA μ i) (radialDilation μ), commutatorOp_radialDilation_dynA]
  · simp [soRel, commutatorOp_skew (dynA μ i) (radialGammaLast μ),
      commutatorOp_radialGammaLast_dynA]
  · simp [soRel, commutatorOp_skew (dynA μ i) (radialGammaZero μ)]
private theorem soRel_S1 (i : Fin d) (c m : Fin (d + 3)) :
    soRel μ (Fin.castAdd 3 i) (Fin.natAdd d 1) c m := by
  refine upper_pair_cases (P := soRel μ (Fin.castAdd 3 i) (Fin.natAdd d 1))
    (soRel_self_right μ _ _) (fun _ _ ↦ soRel_swap_right μ)
    (fun k l ↦ soRel_symm_pairs μ (soRel_SS μ k l _ _))
    (fun j ↦ soRel_symm_pairs μ (soRel_S0 μ j _ _)) ?_ ?_ ?_ ?_ ?_ c m
  · intro j; simp [soRel, commutatorOp_dynM_dynM, neg_smul]
  · intro j; by_cases hij : i = j <;>
      simp [soRel, deformedMetric_castAdd_castAdd, commutatorOp_dynM_dynGamma, hij]
  · simp [soRel, commutatorOp_skew (dynM μ i) (radialDilation μ), commutatorOp_radialDilation_dynM]
  · simp [soRel, commutatorOp_skew (dynM μ i) (radialGammaLast μ)]
  · simp [soRel, commutatorOp_skew (dynM μ i) (radialGammaZero μ),
      commutatorOp_radialGammaZero_dynM, neg_smul]
private theorem soRel_S2 (i : Fin d) (c m : Fin (d + 3)) :
    soRel μ (Fin.castAdd 3 i) (Fin.natAdd d 2) c m := by
  refine upper_pair_cases (P := soRel μ (Fin.castAdd 3 i) (Fin.natAdd d 2))
    (soRel_self_right μ _ _) (fun _ _ ↦ soRel_swap_right μ)
    (fun k l ↦ soRel_symm_pairs μ (soRel_SS μ k l _ _))
    (fun j ↦ soRel_symm_pairs μ (soRel_S0 μ j _ _)) (fun j ↦ soRel_symm_pairs μ (soRel_S1 μ j _ _))
    ?_ ?_ ?_ ?_ c m
  · intro j; simp [soRel, commutatorOp_dynGamma_dynGamma, neg_smul]
  · simp [soRel, commutatorOp_skew (dynGamma μ i) (radialDilation μ)]
  · simp [soRel, commutatorOp_skew (dynGamma μ i) (radialGammaLast μ),
      commutatorOp_radialGammaLast_dynGamma]
  · simp [soRel, commutatorOp_skew (dynGamma μ i) (radialGammaZero μ),
      commutatorOp_radialGammaZero_dynGamma]
private theorem soRel_01 (c m : Fin (d + 3)) :
    soRel μ (Fin.natAdd d 0) (Fin.natAdd d 1) c m := by
  refine upper_pair_cases (P := soRel μ (Fin.natAdd d 0) (Fin.natAdd d 1))
    (soRel_self_right μ _ _) (fun _ _ ↦ soRel_swap_right μ)
    (fun k l ↦ soRel_symm_pairs μ (soRel_SS μ k l _ _))
    (fun j ↦ soRel_symm_pairs μ (soRel_S0 μ j _ _)) (fun j ↦ soRel_symm_pairs μ (soRel_S1 μ j _ _))
    (fun j ↦ soRel_symm_pairs μ (soRel_S2 μ j _ _)) (soRel_self_pair μ _ _) ?_ ?_ c m
  · simp [soRel, commutatorOp_skew (radialDilation μ) (radialGammaLast μ),
      commutatorOp_radialGammaLast_radialDilation, neg_smul]
  · simp [soRel, commutatorOp_skew (radialDilation μ) (radialGammaZero μ),
      commutatorOp_radialGammaZero_radialDilation, neg_smul]
private theorem soRel_02 (c m : Fin (d + 3)) :
    soRel μ (Fin.natAdd d 0) (Fin.natAdd d 2) c m := by
  refine upper_pair_cases (P := soRel μ (Fin.natAdd d 0) (Fin.natAdd d 2))
    (soRel_self_right μ _ _) (fun _ _ ↦ soRel_swap_right μ)
    (fun k l ↦ soRel_symm_pairs μ (soRel_SS μ k l _ _))
    (fun j ↦ soRel_symm_pairs μ (soRel_S0 μ j _ _)) (fun j ↦ soRel_symm_pairs μ (soRel_S1 μ j _ _))
    (fun j ↦ soRel_symm_pairs μ (soRel_S2 μ j _ _)) (soRel_symm_pairs μ (soRel_01 μ _ _))
    (soRel_self_pair μ _ _) ?_ c m
  simp [soRel, commutatorOp_skew (radialGammaLast μ) (radialGammaZero μ),
    commutatorOp_radialGammaZero_radialGammaLast]
private theorem soRel_12 (c m : Fin (d + 3)) :
    soRel μ (Fin.natAdd d 1) (Fin.natAdd d 2) c m :=
  upper_pair_cases (P := soRel μ (Fin.natAdd d 1) (Fin.natAdd d 2))
    (soRel_self_right μ _ _) (fun _ _ ↦ soRel_swap_right μ)
    (fun k l ↦ soRel_symm_pairs μ (soRel_SS μ k l _ _))
    (fun j ↦ soRel_symm_pairs μ (soRel_S0 μ j _ _)) (fun j ↦ soRel_symm_pairs μ (soRel_S1 μ j _ _))
    (fun j ↦ soRel_symm_pairs μ (soRel_S2 μ j _ _)) (soRel_symm_pairs μ (soRel_01 μ _ _))
    (soRel_symm_pairs μ (soRel_02 μ _ _)) (soRel_self_pair μ _ _) c m

/-- Unified right-metric reflection-deformed `𝔰𝔬(d + 1, 2)` commutation relations:
`[L_{ab}, L_{cm}] = i (L_{bm} g_{ac} + L_{cb} g_{am} + L_{ma} g_{bc} + L_{ac} g_{bm})` (`d ≥ 1`). -/
theorem commutatorOp_dynGen_right (a b c m : Fin (d + 3)) :
    commutatorOp (dynGen μ a b) (dynGen μ c m) =
      Complex.I • (dynGen μ b m * deformedMetric μ a c + dynGen μ c b * deformedMetric μ a m +
        dynGen μ m a * deformedMetric μ b c + dynGen μ a c * deformedMetric μ b m) :=
  upper_pair_cases (P := fun x y ↦ soRel μ x y c m)
    (fun x ↦ soRel_self_left μ x c m) (fun _ _ ↦ soRel_swap_left μ)
    (fun i j ↦ soRel_SS μ i j c m) (fun i ↦ soRel_S0 μ i c m) (fun i ↦ soRel_S1 μ i c m)
    (fun i ↦ soRel_S2 μ i c m) (soRel_01 μ c m) (soRel_02 μ c m) (soRel_12 μ c m) a b
private theorem dynGen_mul_deformedMetric_eq {x y u v : Fin (d + 3)}
    (h : u = v → u ≠ x ∧ u ≠ y) :
    dynGen μ x y * deformedMetric μ u v = deformedMetric μ u v * dynGen μ x y := by
  by_cases huv : u = v
  · subst huv; obtain ⟨hux, huy⟩ := h rfl; rw [deformedMetric_self]; revert hux huy
    refine fin_add_three_cases
      (P := fun w ↦ w ≠ x → w ≠ y →
        dynGen μ x y * deformedMetricDiag μ w = deformedMetricDiag μ w * dynGen μ x y)
      (fun i hix hiy ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) u
    have hcomm := (commutatorOp_eq_zero_iff_mul _ _).mp
      (commutatorOp_reflOp_dynGen_of_ne μ (Ne.symm hix) (Ne.symm hiy))
    rw [deformedMetricDiag_castAdd, mul_add, add_mul, mul_one, one_mul, mul_smul_comm,
      Algebra.smul_mul_assoc, hcomm]
  · rw [deformedMetric_of_ne μ huv, mul_zero, zero_mul]

/-- Unified reflection-deformed `𝔰𝔬(d + 1, 2)` commutation relations:
`[L_{ab}, L_{cm}] = i (g_{ac} L_{bm} + g_{am} L_{cb} + g_{bc} L_{ma} + g_{bm} L_{ac})` (`d ≥ 1`). -/
theorem commutatorOp_dynGen (a b c m : Fin (d + 3)) :
    commutatorOp (dynGen μ a b) (dynGen μ c m) =
      Complex.I • (deformedMetric μ a c * dynGen μ b m + deformedMetric μ a m * dynGen μ c b +
        deformedMetric μ b c * dynGen μ m a + deformedMetric μ b m * dynGen μ a c) := by
  by_cases hab : a = b
  · subst hab; rw [dynGen_self, commutatorOp_zero_left, dynGen_swap μ m a, dynGen_swap μ c a,
      mul_neg, mul_neg, show deformedMetric μ a c * dynGen μ a m +
        -(deformedMetric μ a m * dynGen μ a c) + -(deformedMetric μ a c * dynGen μ a m) +
        deformedMetric μ a m * dynGen μ a c = 0 by abel, smul_zero]
  · by_cases hcm : c = m
    · subst hcm; rw [dynGen_self, commutatorOp_zero_right, dynGen_swap μ c b, dynGen_swap μ c a,
        mul_neg, mul_neg, show deformedMetric μ a c * dynGen μ b c +
          -(deformedMetric μ a c * dynGen μ b c) + -(deformedMetric μ b c * dynGen μ a c) +
          deformedMetric μ b c * dynGen μ a c = 0 by abel, smul_zero]
    · rw [commutatorOp_dynGen_right,
        dynGen_mul_deformedMetric_eq μ (fun hac ↦ ⟨hab, fun ham ↦ hcm (hac.symm.trans ham)⟩),
        dynGen_mul_deformedMetric_eq μ (fun ham ↦ ⟨fun hac ↦ hcm (hac.symm.trans ham), hab⟩),
        dynGen_mul_deformedMetric_eq μ
          (fun hbc ↦ ⟨fun hbm ↦ hcm (hbc.symm.trans hbm), Ne.symm hab⟩),
        dynGen_mul_deformedMetric_eq μ
          (fun hbm ↦ ⟨Ne.symm hab, fun hbc ↦ hcm (hbc.symm.trans hbm)⟩)]

end UnifiedAlgebra

/-- Classical `μ = 0` specialization of `commutatorOp_dynGen`, recovering the standard
`𝔰𝔬(d + 1, 2)` Lie algebra commutation relations with scalar metric `diag(1, …, 1, -1, -1)`
(`d ≥ 1`). -/
theorem commutatorOp_dynGen_zero_param {d : ℕ} [NeZero d] (a b c m : Fin (d + 3)) :
    commutatorOp (dynGen (0 : Fin d → ℝ) a b) (dynGen (0 : Fin d → ℝ) c m) =
      Complex.I • ((if a = c then (if a.1 < d + 1 then (1 : ℂ) else -1) •
            dynGen (0 : Fin d → ℝ) b m else 0) +
          (if a = m then (if a.1 < d + 1 then (1 : ℂ) else -1) •
            dynGen (0 : Fin d → ℝ) c b else 0) +
          (if b = c then (if b.1 < d + 1 then (1 : ℂ) else -1) •
            dynGen (0 : Fin d → ℝ) m a else 0) +
          (if b = m then (if b.1 < d + 1 then (1 : ℂ) else -1) •
            dynGen (0 : Fin d → ℝ) a c else 0)) := by
  have hterm : ∀ u v x y : Fin (d + 3),
      deformedMetric (0 : Fin d → ℝ) u v * dynGen (0 : Fin d → ℝ) x y =
        if u = v then (if u.1 < d + 1 then (1 : ℂ) else -1) • dynGen (0 : Fin d → ℝ) x y else 0 :=
    fun u v x y ↦ by rw [deformedMetric_zero_param]; split_ifs <;> simp
  rw [commutatorOp_dynGen, hterm a c b m, hterm a m c b, hterm b c m a, hterm b m a c]
end Papers.arxiv_2410_07862
