module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Aydin, Nazim I. Mahmudov, "Discrete
   delayed perturbation of Mittag-Leffler function and its application to linear fractional
   delayed difference system", arXiv:2401.03299v1, https://arxiv.org/abs/2401.03299v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03299.DelayedKernel

/-!
# Explicit Solutions of Linear Riemann--Liouville Fractional Delayed Difference Systems

This module formalizes the explicit solution formulas, uniqueness theorems, $M = 0$ reduction,
intended-domain inhabitation witness, and counterexample witnesses for Section 4 of Aydin and
Mahmudov's paper *Discrete delayed perturbation of Mittag-Leffler function and its application to
linear fractional delayed difference system* (`arXiv:2401.03299v1`), building on the discrete nabla
integral, truncated DPML kernel, and fundamental matrix equation in
`Papers.«arxiv-2401.03299».DelayedKernel`.

## Main declarations

* `Papers.«arxiv-2401.03299».homogeneousSolution`, `homogeneousSolution_initial`,
  `nablaRLDiffVec_homogeneousSolution`, `homogeneousSolution_unique`: repaired homogeneous
  solution formula on $k \ge 1 - r$ under `gelfandRadius M < 1`, satisfying initial data on
  $1 - r \le k \le 0$ and the homogeneous delayed difference equation on $k \ge 1$, together with
  uniqueness.
* `Papers.«arxiv-2401.03299».nonhomogeneousSolution`, `nonhomogeneousSolution_initial`,
  `nonhomogeneousSolution_of_pos`, `nablaRLDiffVec_nonhomogeneousSolution`,
  `nonhomogeneousSolution_unique`: repaired zero-initial nonhomogeneous solution formula,
  vanishing on $k \le 0$, satisfying the forced delayed equation on $k \ge 1$, and unique.
* `Papers.«arxiv-2401.03299».generalSolution`, `generalSolution_initial`,
  `nablaRLDiffVec_generalSolution`, `generalSolution_unique`, `generalSolution_iff_isSolution`,
  `generalSolution_zero_left`: repaired general solution, existence-and-uniqueness
  characterization, and reduction at $M = 0$.
* `Papers.«arxiv-2401.03299».delayedSystem_noncomm_inhabitation_witness`: noncommutative
  $2 \times 2$ intended-domain witness with `gelfandRadius M < 1`, $MN \ne NM$, and nontrivial
  solution at $k = 1$.
* `Papers.«arxiv-2401.03299».lemmanonhomogeneous_item1_erratum_witness`,
  `Papers.«arxiv-2401.03299».maintheoremhomogeneous2_erratum_witness`,
  `Papers.«arxiv-2401.03299».maintheoremnonhomogeneous_erratum_witness`,
  `Papers.«arxiv-2401.03299».mainlasttheorem_erratum_witness`: counterexamples refuting the
  printed Section 4 formulas when $(I - M)$ or kernel truncation at $-r$ is omitted.

## Source correspondence

* Section 4 (`The explicit solution of RL fractional retarded difference system`) of
  `F_D_Difference_System.tex` (`arXiv:2401.03299v1`):
  - Theorem 15 (`\label{maintheoremhomogeneous2}`, repaired) and Remark 16:
    `homogeneousSolution`, `homogeneousSolution_initial`, `nablaRLDiffVec_homogeneousSolution`,
    and `homogeneousSolution_unique`.
  - Theorem 18 (`\label{maintheoremnonhomogeneous}`, repaired) and Remark 19:
    `nonhomogeneousSolution`, `nonhomogeneousSolution_initial`, `nonhomogeneousSolution_of_pos`,
    `nablaRLDiffVec_nonhomogeneousSolution`, and `nonhomogeneousSolution_unique`.
  - Theorem 20 (`\label{mainlasttheorem}`, repaired) and Remark 21: `generalSolution`,
    `generalSolution_initial`, `nablaRLDiffVec_generalSolution`, `generalSolution_unique`,
    `generalSolution_iff_isSolution`, and `generalSolution_zero_left`.
-/

public section

namespace Papers.arxiv_2401_03299

section Solutions

open scoped Matrix Matrix.Norms.Operator

private lemma summable_mulVec_const {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Summable A) (v : Fin n → ℝ) :
    Summable (fun i : ℕ ↦ A i *ᵥ v) :=
  let L : Matrix (Fin n) (Fin n) ℝ →+ (Fin n → ℝ) :=
    { toFun := fun X ↦ X *ᵥ v
      map_add' := fun X Y ↦ Matrix.add_mulVec X Y v
      map_zero' := Matrix.zero_mulVec v }
  (hA.hasSum.map L (AddMonoidHomClass.continuous_of_bound L ‖v‖
    fun X ↦ (Matrix.linfty_opNorm_mulVec X v).trans (mul_comm _ _).le)).summable

private lemma summable_const_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {u : ℕ → Fin n → ℝ} (hu : Summable u) :
    Summable (fun i : ℕ ↦ M *ᵥ u i) :=
  let L := (Matrix.mulVecLin M).toAddMonoidHom
  (hu.hasSum.map L (AddMonoidHomClass.continuous_of_bound L ‖M‖
    fun x ↦ Matrix.linfty_opNorm_mulVec M x)).summable

private lemma tsum_mulVec {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Summable A) (v : Fin n → ℝ) :
    (∑' i : ℕ, A i) *ᵥ v = ∑' i : ℕ, (A i *ᵥ v) :=
  let L : Matrix (Fin n) (Fin n) ℝ →+ (Fin n → ℝ) :=
    { toFun := fun X ↦ X *ᵥ v
      map_add' := fun X Y ↦ Matrix.add_mulVec X Y v
      map_zero' := Matrix.zero_mulVec v }
  (hA.hasSum.map L (AddMonoidHomClass.continuous_of_bound L ‖v‖
    fun X ↦ (Matrix.linfty_opNorm_mulVec X v).trans (mul_comm _ _).le)).tsum_eq.symm

private lemma nablaSumVec_succ_taylorMonomial {a k : ℤ} {α β : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hk : a < k) :
    nablaSumVec (a + 1) β (fun s ↦ taylorMonomial (α - 1) s a) k =
      taylorMonomial (β + α - 1) k a - taylorMonomial (β - 1) k a := by
  have hmain := nablaSumVec_taylorMonomial hβ hα hk.le
  rw [nablaSumVec_def] at hmain
  simp only [hk, ↓reduceIte] at hmain
  have hsplit : Finset.Icc (a + 1) k = insert (a + 1) (Finset.Icc (a + 2) k) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : a + 1 ∉ Finset.Icc (a + 2) k := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnot, add_sub_cancel_right] at hmain
  have hΓα : Real.Gamma ((α - 1) + 1) ≠ 0 := by
    simpa using (Real.Gamma_pos_of_pos hα).ne'
  rw [taylorMonomial_succ_self hΓα a, smul_eq_mul, mul_one] at hmain
  have htail :
      ∑ s ∈ Finset.Icc (a + 2) k, taylorMonomial (β - 1) k (s - 1) •
          taylorMonomial (α - 1) s a =
        nablaSumVec (a + 1) β (fun s ↦ taylorMonomial (α - 1) s a) k := by
    rw [nablaSumVec_def]
    split_ifs with hlt
    · rw [show (a + 1) + 1 = a + 2 by ring]
    · rw [Finset.Icc_eq_empty_iff.mpr (by omega), Finset.sum_empty]
  rw [htail] at hmain; linarith

private lemma delayedSystem_diff_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) {d : ℤ → Fin n → ℝ}
    (hinit : ∀ k, 1 - (r : ℤ) ≤ k → k ≤ 0 → d k = 0)
    (heq : ∀ k, 1 ≤ k →
      nablaRLDiffVec (-(r : ℤ)) α d k = M *ᵥ d k + N *ᵥ d (k - (r : ℤ))) :
    ∀ k, 1 - (r : ℤ) ≤ k → d k = 0 := by
  have hnat : ∀ m : ℕ, d ((m : ℤ) + (1 - (r : ℤ))) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      set k : ℤ := (m : ℤ) + (1 - (r : ℤ))
      rcases le_or_gt k 0 with hk0 | hkpos
      · exact hinit k (by omega) hk0
      · have hprev : ∀ s, 1 - (r : ℤ) ≤ s → s < k → d s = 0 := fun s hs_lo hs_hi ↦ by
          have hs_eq : s = ((s - (1 - (r : ℤ))).toNat : ℤ) + (1 - (r : ℤ)) := by omega
          rw [hs_eq]; exact ih (s - (1 - (r : ℤ))).toNat (by omega)
        let d' : ℤ → Fin n → ℝ := fun s ↦ if s ≤ k - 1 then 0 else d s
        have hdiff : nablaRLDiffVec (-(r : ℤ)) α d k = d k := by
          have hc := nablaRLDiffVec_congr (a := -(r : ℤ)) (k := k) α (z₁ := d) (z₂ := d')
            fun s hs_gt hs_le ↦ by
              dsimp only [d']
              split_ifs with hle
              · exact hprev s (by omega) (by omega)
              · rfl
          have hsucc := nablaRLDiffVec_succ_self (k - 1) hα0 hα1 d'
          rw [sub_add_cancel] at hsucc
          rw [hc, nablaRLDiffVec_eq_of_le_of_vanish (by omega : -(r : ℤ) ≤ k - 1) α
              (fun s hs ↦ by dsimp only [d']; split_ifs; rfl), hsucc]
          dsimp only [d']; split_ifs <;> [omega; rfl]
        have hdel : d (k - (r : ℤ)) = 0 := hprev (k - (r : ℤ)) (by omega) (by omega)
        have hdk := heq k hkpos
        rw [hdiff, hdel, Matrix.mulVec_zero, add_zero] at hdk
        have h1sub : (1 - M) *ᵥ d k = 0 := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hdk, sub_self]
        calc
          d k = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ d k := (Matrix.one_mulVec (d k)).symm
          _ = ((∑' i : ℕ, M ^ i) * (1 - M)) *ᵥ d k := by
              rw [tsum_pow_mul_one_sub_of_gelfandRadius_lt_one hM]
          _ = (∑' i : ℕ, M ^ i) *ᵥ ((1 - M) *ᵥ d k) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h1sub, Matrix.mulVec_zero]
  intro k hk
  rw [show k = ((k - (1 - (r : ℤ))).toNat : ℤ) + (1 - (r : ℤ)) by omega]
  exact hnat (k - (1 - (r : ℤ))).toNat

/-- **Explicit homogeneous solution** of the linear Riemann--Liouville fractional delayed
difference system with initial history `φ`. -/
@[expose]
noncomputable def homogeneousSolution {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) (φ : ℤ → Fin n → ℝ) (k : ℤ) : Fin n → ℝ :=
  discreteDPMLTrunc M N α α r k *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))) +
    ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
      discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ
        (nablaRLDiffVec (-(r : ℤ)) α φ s - M *ᵥ φ s)

/-- Definitional unfolding of `homogeneousSolution`. -/
theorem homogeneousSolution_def {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) (φ : ℤ → Fin n → ℝ) (k : ℤ) :
    homogeneousSolution M N α r φ k =
      discreteDPMLTrunc M N α α r k *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))) +
        ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ
            (nablaRLDiffVec (-(r : ℤ)) α φ s - M *ᵥ φ s) :=
  rfl

/-- **Initial-history satisfaction for `homogeneousSolution`**: for `gelfandRadius M < 1`,
`0 < α < 1`, `0 < r`, and `1 - r ≤ k ≤ 0`, `homogeneousSolution M N α r φ k = φ k`. -/
theorem homogeneousSolution_initial {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) (φ : ℤ → Fin n → ℝ)
    {k : ℤ} (hk1 : 1 - (r : ℤ) ≤ k) (hk0 : k ≤ 0) :
    homogeneousSolution M N α r φ k = φ k := by
  rw [homogeneousSolution_def]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have h1 :
        discreteDPMLTrunc M N α α r (1 - (r : ℤ)) *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))) =
          φ (1 - (r : ℤ)) := by
      rw [Matrix.mulVec_mulVec, discreteDPMLTrunc_succ_neg_r_mul_one_sub N hM hα0.le hα0 hr,
        Matrix.one_mulVec]
    have h2 :
        ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
            discreteDPMLTrunc M N α α r ((1 - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ
              (nablaRLDiffVec (-(r : ℤ)) α φ s - M *ᵥ φ s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        simp only [Finset.mem_Icc] at hs
        rw [discreteDPMLTrunc_of_le M N α α r (by omega), Matrix.zero_mulVec]
    rw [h1, h2, add_zero]
  · let c : ℕ → ℝ := fun i ↦ taylorMonomial ((i : ℝ) * α + α - 1) k (-(r : ℤ))
    have hsum_c : Summable (fun i : ℕ ↦ c i • M ^ i) := by
      simpa [c] using summable_taylorMonomial_smul_pow hM hα0.le hα0 k (-(r : ℤ))
    have hsum_c_shift : Summable (fun i : ℕ ↦ c (i + 1) • M ^ (i + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_c
    have hsum_c_mul : Summable (fun i : ℕ ↦ c i • M ^ (i + 1)) := by
      simpa [smul_mul_assoc, pow_succ] using hsum_c.mul_right M
    have hT1 :
        discreteDPMLTrunc M N α α r k *ᵥ ((1 - M) *ᵥ φ (1 - (r : ℤ))) =
          c 0 • φ (1 - (r : ℤ)) +
            ∑' i : ℕ, (c (i + 1) - c i) • (M ^ (i + 1) *ᵥ φ (1 - (r : ℤ))) := by
      rw [Matrix.mulVec_mulVec, discreteDPMLTrunc_initial M N α α r (by omega) hk0,
        nablaMatrixML_def,
        show (∑' i : ℕ, taylorMonomial ((i : ℝ) * α + (α - 1)) k (-(r : ℤ)) • M ^ i) =
          ∑' i : ℕ, c i • M ^ i from tsum_congr fun i ↦ by dsimp [c]; rw [add_sub_assoc]]
      have hmat :
          (∑' i : ℕ, c i • M ^ i) * (1 - M) =
            c 0 • (1 : Matrix (Fin n) (Fin n) ℝ) +
              ∑' i : ℕ, (c (i + 1) - c i) • M ^ (i + 1) := by
        rw [mul_sub, mul_one, ← hsum_c.tsum_mul_right M, hsum_c.tsum_eq_zero_add,
          show (fun i : ℕ ↦ (c i • M ^ i) * M) = fun i : ℕ ↦ c i • M ^ (i + 1) from
            funext fun i ↦ by ext p q; simp [pow_succ],
          pow_zero, add_sub_assoc, ← hsum_c_shift.tsum_sub hsum_c_mul]
        congr 1; exact tsum_congr fun i ↦ (sub_smul (c (i + 1)) (c i) (M ^ (i + 1))).symm
      have hsum_tot : Summable (fun i : ℕ ↦ (c (i + 1) - c i) • M ^ (i + 1)) :=
        (hsum_c_shift.sub hsum_c_mul).congr fun i ↦ (sub_smul _ _ _).symm
      rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, tsum_mulVec hsum_tot]
      congr 1; exact tsum_congr fun i ↦ Matrix.smul_mulVec _ _ _
    let g : ℤ → Fin n → ℝ := fun s ↦ nablaRLDiffVec (-(r : ℤ)) α φ s - M *ᵥ φ s
    let a0 : ℤ := 1 - (r : ℤ)
    have ha0_lt : a0 < k := by omega
    let t : ℕ → Fin n → ℝ := fun i ↦ M ^ i *ᵥ nablaSumVec a0 (((i + 1 : ℕ) : ℝ) * α) g k
    have hT2 :
        ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
            discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ g s =
          ∑' i : ℕ, t i := by
      have hrestrict :
          ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
              discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ g s =
            ∑ s ∈ Finset.Icc (2 - (r : ℤ)) k,
              discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ g s := by
        symm
        refine Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hsn ↦ ?_)
        · simp only [Finset.mem_Icc] at hs ⊢; omega
        · simp only [Finset.mem_Icc] at hs hsn
          rw [discreteDPMLTrunc_of_le M N α α r (by omega), Matrix.zero_mulVec]
      have hsum_s : ∀ s ∈ Finset.Icc (2 - (r : ℤ)) k,
          Summable (fun i : ℕ ↦ taylorMonomial ((i : ℝ) * α + α - 1) k (s - 1) • M ^ i) :=
        fun s _ ↦ summable_taylorMonomial_smul_pow hM hα0.le hα0 k (s - 1)
      have hstep :
          ∑ s ∈ Finset.Icc (2 - (r : ℤ)) k,
              discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ g s =
            ∑ s ∈ Finset.Icc (2 - (r : ℤ)) k,
              ∑' i : ℕ, (taylorMonomial ((i : ℝ) * α + α - 1) k (s - 1) • M ^ i) *ᵥ g s := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_icc := hs; simp only [Finset.mem_Icc] at hs
        rw [discreteDPMLTrunc_initial M N α α r (by omega) (by omega), nablaMatrixML_def]
        have hshift :
            (fun i : ℕ ↦ taylorMonomial ((i : ℝ) * α + (α - 1)) (k - (r : ℤ) - (s - 1))
                (-(r : ℤ)) • M ^ i) =
              fun i : ℕ ↦ taylorMonomial ((i : ℝ) * α + α - 1) k (s - 1) • M ^ i := by
          funext i
          have hs' := taylorMonomial_shift ((i : ℝ) * α + α - 1)
            (k - (r : ℤ) - (s - 1)) (-(r : ℤ)) ((r : ℤ) + (s - 1))
          rw [show k - (r : ℤ) - (s - 1) + ((r : ℤ) + (s - 1)) = k by ring,
            show -(r : ℤ) + ((r : ℤ) + (s - 1)) = s - 1 by ring] at hs'
          rw [← add_sub_assoc, hs']
        rw [hshift, tsum_mulVec (hsum_s s hs_icc)]
      rw [hrestrict, hstep, ← Summable.tsum_finsetSum fun s hs ↦
          summable_mulVec_const (hsum_s s hs) (g s)]
      refine tsum_congr fun i ↦ ?_
      dsimp only [t]; rw [nablaSumVec_def]
      simp only [ha0_lt, ↓reduceIte, show a0 + 1 = 2 - (r : ℤ) by dsimp [a0]; ring,
        Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul]; congr 1; push_cast; ring_nf
    let u : ℕ → Fin n → ℝ :=
      fun i ↦ M ^ (i + 1) *ᵥ nablaSumVec a0 (((i + 1 : ℕ) : ℝ) * α) φ k
    have hsum_u : Summable u := by
      have hterm_s : ∀ s ∈ Finset.Icc (2 - (r : ℤ)) k,
          Summable (fun i : ℕ ↦
            M *ᵥ ((taylorMonomial ((i : ℝ) * α + α - 1) k (s - 1) • M ^ i) *ᵥ φ s)) :=
        fun s _ ↦ summable_const_mulVec M
          (summable_mulVec_const (summable_taylorMonomial_smul_pow hM hα0.le hα0 k (s - 1))
            (φ s))
      refine (summable_sum hterm_s).congr fun i ↦ ?_
      dsimp only [u]; rw [nablaSumVec_def]
      simp only [ha0_lt, ↓reduceIte, show a0 + 1 = 2 - (r : ℤ) by dsimp [a0]; ring,
        Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mulVec_smul, pow_succ', ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_smul]
      congr 2; push_cast; ring_nf
    have hsum_u_shift : Summable (fun i : ℕ ↦ u (i + 1)) := (summable_nat_add_iff 1).mpr hsum_u
    have hsum_cphi :
        Summable (fun i : ℕ ↦ (c (i + 1) - c i) • (M ^ (i + 1) *ᵥ φ (1 - (r : ℤ)))) :=
      (summable_mulVec_const (hsum_c_shift.sub hsum_c_mul) (φ (1 - (r : ℤ)))).congr fun i ↦ by
        rw [sub_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    have ht0 : t 0 = φ k - c 0 • φ (1 - (r : ℤ)) - u 0 := by
      dsimp only [t, g, u]
      simp only [pow_zero, Matrix.one_mulVec, Nat.cast_one, zero_add, one_mul, pow_one,
        nablaSumVec_sub, nablaSumVec_mulVec]
      have hcomp := nablaSumVec_nablaRLDiffVec hα0 hα1 φ ha0_lt
      rw [show a0 - 1 = -(r : ℤ) by dsimp [a0]; ring] at hcomp
      rw [hcomp]; simp only [c, Nat.cast_zero, zero_mul, zero_add, a0]
    have ht_succ : ∀ i : ℕ,
        t (i + 1) = (u i - u (i + 1)) -
          (c (i + 1) - c i) • (M ^ (i + 1) *ᵥ φ (1 - (r : ℤ))) := by
      intro i
      dsimp only [t, g, u]
      have hpow : M ^ (i + 1 + 1) = M ^ (i + 1) * M := pow_succ M (i + 1)
      rw [nablaSumVec_sub, nablaSumVec_mulVec, Matrix.mulVec_sub,
        hpow, ← Matrix.mulVec_mulVec _ (M ^ (i + 1)) M]
      have hord : (((i + 1 + 1 : ℕ) : ℝ) * α) = (((i + 1 : ℕ) : ℝ) * α) + α := by
        push_cast; ring
      have hpos1 : 0 < (((i + 1 : ℕ) : ℝ) * α) := by positivity
      rw [hord, ← nablaSumVec_comp hpos1 hα0 _ ha0_lt.le]
      have hcongr :
          nablaSumVec a0 (((i + 1 : ℕ) : ℝ) * α)
              (nablaSumVec a0 α (nablaRLDiffVec (-(r : ℤ)) α φ)) k =
            nablaSumVec a0 (((i + 1 : ℕ) : ℝ) * α)
              (fun s ↦ φ s - taylorMonomial (α - 1) s (-(r : ℤ)) • φ (1 - (r : ℤ))) k :=
        nablaSumVec_congr _ fun s hs _ ↦ by
          have hcomp := nablaSumVec_nablaRLDiffVec hα0 hα1 φ hs
          rwa [show a0 - 1 = -(r : ℤ) by dsimp [a0]; ring] at hcomp
      have ha0_r : a0 = -(r : ℤ) + 1 := by dsimp [a0]; ring
      rw [hcongr, nablaSumVec_sub, nablaSumVec_smul_const, ha0_r,
        nablaSumVec_succ_taylorMonomial hpos1 hα0 (by omega : -(r : ℤ) < k),
        show taylorMonomial (((i + 1 : ℕ) : ℝ) * α + α - 1) k (-(r : ℤ)) = c (i + 1) from rfl,
        show taylorMonomial (((i + 1 : ℕ) : ℝ) * α - 1) k (-(r : ℤ)) = c i from by
          dsimp only [c]; congr 1; push_cast; ring,
        Matrix.mulVec_sub, Matrix.mulVec_smul, ← ha0_r]
      abel
    have hsum_t : Summable t :=
      (summable_nat_add_iff 1).mp
        (((hsum_u.sub hsum_u_shift).sub hsum_cphi).congr fun i ↦ (ht_succ i).symm)
    have hT2_eq :
        ∑' i : ℕ, t i =
          φ k - c 0 • φ (1 - (r : ℤ)) -
            ∑' i : ℕ, (c (i + 1) - c i) • (M ^ (i + 1) *ᵥ φ (1 - (r : ℤ))) := by
      rw [hsum_t.tsum_eq_zero_add, ht0,
        show (fun i : ℕ ↦ t (i + 1)) =
          fun i : ℕ ↦ (u i - u (i + 1)) -
            (c (i + 1) - c i) • (M ^ (i + 1) *ᵥ φ (1 - (r : ℤ))) from funext ht_succ,
        (hsum_u.sub hsum_u_shift).tsum_sub hsum_cphi, hsum_u.tsum_sub hsum_u_shift,
        hsum_u.tsum_eq_zero_add, add_sub_cancel_right]
      abel
    rw [hT1, hT2, hT2_eq]; abel

/-- **Difference equation for `homogeneousSolution`**: for `gelfandRadius M < 1`, `0 < α < 1`,
`0 < r`, and `1 ≤ k`,
`nablaRLDiffVec (-r) α (homogeneousSolution M N α r φ) k =
  M *ᵥ homogeneousSolution M N α r φ k + N *ᵥ homogeneousSolution M N α r φ (k - r)`. -/
theorem nablaRLDiffVec_homogeneousSolution {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) (φ : ℤ → Fin n → ℝ)
    {k : ℤ} (hk : 1 ≤ k) :
    nablaRLDiffVec (-(r : ℤ)) α (homogeneousSolution M N α r φ) k =
      M *ᵥ homogeneousSolution M N α r φ k +
        N *ᵥ homogeneousSolution M N α r φ (k - (r : ℤ)) := by
  let v₀ : Fin n → ℝ := (1 - M) *ᵥ φ (1 - (r : ℤ))
  let g : ℤ → Fin n → ℝ := fun s ↦ nablaRLDiffVec (-(r : ℤ)) α φ s - M *ᵥ φ s
  have hfun : homogeneousSolution M N α r φ =
      fun m ↦ discreteDPMLTrunc M N α α r m *ᵥ v₀ +
        ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) *ᵥ g s :=
    funext fun m ↦ homogeneousSolution_def M N α r φ m
  rw [hfun, nablaRLDiffVec_add, nablaRLDiffVec_mulVec_const, nablaRLDiffVec_sum]
  have hterm1 :
      nablaRLDiffVec (-(r : ℤ)) α (discreteDPMLTrunc M N α α r) k *ᵥ v₀ =
        M *ᵥ (discreteDPMLTrunc M N α α r k *ᵥ v₀) +
          N *ᵥ (discreteDPMLTrunc M N α α r (k - (r : ℤ)) *ᵥ v₀) := by
    have hne : k ≠ 1 - (r : ℤ) := by omega
    rw [nablaRLDiffVec_discreteDPMLTrunc N hM hα0 hα1 hr (by omega : -(r : ℤ) < k)]
    simp [hne, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have hterm2 :
      ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          nablaRLDiffVec (-(r : ℤ)) α
            (fun m ↦ discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) *ᵥ g s) k =
        M *ᵥ (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
            discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ g s) +
          N *ᵥ (∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
            discreteDPMLTrunc M N α α r ((k - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ g s) := by
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    rw [nablaRLDiffVec_mulVec_const,
      nablaRLDiffVec_discreteDPMLTrunc_shift M N α r hs.1 (by omega),
      nablaRLDiffVec_discreteDPMLTrunc N hM hα0 hα1 hr
        (by omega : -(r : ℤ) < k - (r : ℤ) - (s - 1))]
    simp [show k - (r : ℤ) - (s - 1) ≠ 1 - (r : ℤ) by omega,
      Matrix.add_mulVec, Matrix.mulVec_mulVec,
      show k - (r : ℤ) - (s - 1) - (r : ℤ) = (k - (r : ℤ)) - (r : ℤ) - (s - 1) by ring]
  rw [hterm1, hterm2]
  simp only [Matrix.mulVec_add]; abel

/-- **Uniqueness of the homogeneous solution**: any sequence agreeing with `φ` on `[1 - r, 0]` and
satisfying the homogeneous delayed equation on `k ≥ 1` coincides with `homogeneousSolution`. -/
theorem homogeneousSolution_unique {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) (φ z : ℤ → Fin n → ℝ)
    (hinit : ∀ k, 1 - (r : ℤ) ≤ k → k ≤ 0 → z k = φ k)
    (heq : ∀ k, 1 ≤ k →
      nablaRLDiffVec (-(r : ℤ)) α z k = M *ᵥ z k + N *ᵥ z (k - (r : ℤ))) :
    ∀ k, 1 - (r : ℤ) ≤ k → z k = homogeneousSolution M N α r φ k :=
  fun k hk ↦ sub_eq_zero.mp (delayedSystem_diff_eq_zero N hM hα0 hα1 hr
    (d := fun m ↦ z m - homogeneousSolution M N α r φ m)
    (fun m hm1 hm0 ↦ by
      rw [hinit m hm1 hm0, homogeneousSolution_initial N hM hα0 hα1 hr φ hm1 hm0, sub_self])
    (fun m hm ↦ by
      rw [nablaRLDiffVec_sub, heq m hm, nablaRLDiffVec_homogeneousSolution N hM hα0 hα1 hr φ hm,
        Matrix.mulVec_sub, Matrix.mulVec_sub]; abel) k hk)

/-- **Explicit zero-initial nonhomogeneous solution** of the linear Riemann--Liouville fractional
delayed difference system with forcing `f`. -/
@[expose]
noncomputable def nonhomogeneousSolution {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) (f : ℤ → Fin n → ℝ) (k : ℤ) : Fin n → ℝ :=
  nablaInt 0 k (fun s ↦ discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ f s)

/-- Definitional unfolding of `nonhomogeneousSolution`. -/
theorem nonhomogeneousSolution_def {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) (f : ℤ → Fin n → ℝ) (k : ℤ) :
    nonhomogeneousSolution M N α r f k =
      nablaInt 0 k (fun s ↦ discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ f s) :=
  rfl

/-- **Initial-interval vanishing for `nonhomogeneousSolution`** for all `k ≤ 0`. -/
theorem nonhomogeneousSolution_initial {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) (f : ℤ → Fin n → ℝ) {k : ℤ} (hk : k ≤ 0) :
    nonhomogeneousSolution M N α r f k = 0 := by
  rw [nonhomogeneousSolution_def]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · exact nablaInt_eq_zero_of_lt hlt fun s hs _ ↦ by
      rw [discreteDPMLTrunc_of_le M N α α r (by omega), Matrix.zero_mulVec]

/-- Explicit finite-sum evaluation of `nonhomogeneousSolution` for `0 < k`. -/
theorem nonhomogeneousSolution_of_pos {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) (f : ℤ → Fin n → ℝ) {k : ℤ} (hk : 0 < k) :
    nonhomogeneousSolution M N α r f k =
      ∑ s ∈ Finset.Icc 1 k,
        discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ f s :=
  nablaInt_of_le hk.le _

/-- **Difference equation for `nonhomogeneousSolution`**: for `gelfandRadius M < 1`, `0 < α < 1`,
`0 < r`, and `1 ≤ k`,
`nablaRLDiffVec (-r) α (nonhomogeneousSolution M N α r f) k =
  M *ᵥ nonhomogeneousSolution M N α r f k + N *ᵥ nonhomogeneousSolution M N α r f (k - r) + f k`. -/
theorem nablaRLDiffVec_nonhomogeneousSolution {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) (f : ℤ → Fin n → ℝ)
    {k : ℤ} (hk : 1 ≤ k) :
    nablaRLDiffVec (-(r : ℤ)) α (nonhomogeneousSolution M N α r f) k =
      M *ᵥ nonhomogeneousSolution M N α r f k +
        N *ᵥ nonhomogeneousSolution M N α r f (k - (r : ℤ)) + f k := by
  have hk_gt : -(r : ℤ) < k := by omega
  rw [nablaRLDiffVec_def]
  simp only [hk_gt, ↓reduceIte]
  have hrestrict :
      ∑ m ∈ Finset.Icc (-(r : ℤ) + 1) k,
          taylorMonomial (-α - 1) k (m - 1) • nonhomogeneousSolution M N α r f m =
        ∑ m ∈ Finset.Icc 1 k, taylorMonomial (-α - 1) k (m - 1) •
          ∑ s ∈ Finset.Icc 1 m, discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) *ᵥ f s := by
    have h1 :
        ∑ m ∈ Finset.Icc (-(r : ℤ) + 1) k,
            taylorMonomial (-α - 1) k (m - 1) • nonhomogeneousSolution M N α r f m =
          ∑ m ∈ Finset.Icc 1 k,
            taylorMonomial (-α - 1) k (m - 1) • nonhomogeneousSolution M N α r f m := by
      symm
      refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hmn ↦ ?_)
      · simp only [Finset.mem_Icc] at hm ⊢; omega
      · simp only [Finset.mem_Icc] at hm hmn
        rw [nonhomogeneousSolution_initial M N α r f (by omega : m ≤ 0), smul_zero]
    rw [h1]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Icc] at hm
    rw [nonhomogeneousSolution_of_pos M N α r f hm.1]
  rw [hrestrict]
  simp_rw [Finset.smul_sum]
  have hswap :
      ∑ m ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc 1 m,
          taylorMonomial (-α - 1) k (m - 1) •
            (discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) *ᵥ f s) =
        ∑ s ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Icc s k,
          taylorMonomial (-α - 1) k (m - 1) •
            (discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) *ᵥ f s) := by
    rw [Finset.sum_sigma' (Finset.Icc 1 k) (fun m ↦ Finset.Icc 1 m)
        (fun m s ↦ taylorMonomial (-α - 1) k (m - 1) •
          (discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) *ᵥ f s)),
      Finset.sum_sigma' (Finset.Icc 1 k) (fun s ↦ Finset.Icc s k)
        (fun s m ↦ taylorMonomial (-α - 1) k (m - 1) •
          (discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) *ᵥ f s))]
    exact Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1⟩) (fun q _ ↦ ⟨q.2, q.1⟩)
      (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
      (fun q hq ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hswap]
  have hinner :
      ∀ s ∈ Finset.Icc 1 k,
        ∑ m ∈ Finset.Icc s k, taylorMonomial (-α - 1) k (m - 1) •
            (discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) *ᵥ f s) =
          (M *ᵥ (discreteDPMLTrunc M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ f s) +
            N *ᵥ (discreteDPMLTrunc M N α α r ((k - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ f s)) +
            (if s = k then f k else 0) := by
    intro s hs
    simp only [Finset.mem_Icc] at hs
    have hextend :
        ∑ m ∈ Finset.Icc s k, taylorMonomial (-α - 1) k (m - 1) •
            (discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) *ᵥ f s) =
          nablaRLDiffVec (-(r : ℤ)) α
            (fun m ↦ discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) *ᵥ f s) k := by
      rw [nablaRLDiffVec_def]
      simp only [hk_gt, ↓reduceIte]
      refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hmn ↦ ?_)
      · simp only [Finset.mem_Icc] at hm ⊢; omega
      · simp only [Finset.mem_Icc] at hm hmn
        rw [discreteDPMLTrunc_of_le M N α α r (by omega), Matrix.zero_mulVec, smul_zero]
    rw [hextend, nablaRLDiffVec_mulVec_const,
      nablaRLDiffVec_discreteDPMLTrunc_shift M N α r (by omega) hs.2,
      nablaRLDiffVec_discreteDPMLTrunc N hM hα0 hα1 hr
        (by omega : -(r : ℤ) < k - (r : ℤ) - (s - 1)),
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show k - (r : ℤ) - (s - 1) - (r : ℤ) = (k - (r : ℤ)) - (r : ℤ) - (s - 1) by ring]
    split_ifs with h1 h2 h2
    · obtain rfl : s = k := by omega
      rw [Matrix.one_mulVec]
    · exfalso; apply h2; omega
    · exfalso; apply h1; omega
    · rw [Matrix.zero_mulVec]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Matrix.mulVec_sum, ← Matrix.mulVec_sum, ← nonhomogeneousSolution_of_pos M N α r f hk]
  have hdelta : ∑ s ∈ Finset.Icc 1 k, (if s = k then f k else 0) = f k := by
    rw [Finset.sum_ite_eq']; simp [Finset.mem_Icc.mpr ⟨hk, le_rfl⟩]
  have hN :
      N *ᵥ (∑ s ∈ Finset.Icc 1 k,
          discreteDPMLTrunc M N α α r ((k - (r : ℤ)) - (r : ℤ) - (s - 1)) *ᵥ f s) =
        N *ᵥ nonhomogeneousSolution M N α r f (k - (r : ℤ)) := by
    congr 1
    rcases le_or_gt (k - (r : ℤ)) 0 with hle | hpos
    · rw [nonhomogeneousSolution_initial M N α r f hle]
      exact Finset.sum_eq_zero fun s hs ↦ by
        simp only [Finset.mem_Icc] at hs
        rw [discreteDPMLTrunc_of_le M N α α r (by omega), Matrix.zero_mulVec]
    · rw [nonhomogeneousSolution_of_pos M N α r f hpos]
      symm
      refine Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hsn ↦ ?_)
      · simp only [Finset.mem_Icc] at hs ⊢; omega
      · simp only [Finset.mem_Icc] at hs hsn
        rw [discreteDPMLTrunc_of_le M N α α r (by omega), Matrix.zero_mulVec]
  rw [hdelta, hN]

/-- **Uniqueness of the zero-initial nonhomogeneous solution**. -/
theorem nonhomogeneousSolution_unique {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) (f z : ℤ → Fin n → ℝ)
    (hinit : ∀ k, 1 - (r : ℤ) ≤ k → k ≤ 0 → z k = 0)
    (heq : ∀ k, 1 ≤ k →
      nablaRLDiffVec (-(r : ℤ)) α z k = M *ᵥ z k + N *ᵥ z (k - (r : ℤ)) + f k) :
    ∀ k, 1 - (r : ℤ) ≤ k → z k = nonhomogeneousSolution M N α r f k :=
  fun k hk ↦ sub_eq_zero.mp (delayedSystem_diff_eq_zero N hM hα0 hα1 hr
    (d := fun m ↦ z m - nonhomogeneousSolution M N α r f m)
    (fun m hm1 hm0 ↦ by
      rw [hinit m hm1 hm0, nonhomogeneousSolution_initial M N α r f hm0, sub_self])
    (fun m hm ↦ by
      rw [nablaRLDiffVec_sub, heq m hm, nablaRLDiffVec_nonhomogeneousSolution N hM hα0 hα1 hr f hm,
        Matrix.mulVec_sub, Matrix.mulVec_sub]; abel) k hk)

/-- **Explicit general solution** of the linear nonhomogeneous Riemann--Liouville fractional
delayed difference system with initial history `φ` and forcing `f`. -/
@[expose]
noncomputable def generalSolution {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) (φ f : ℤ → Fin n → ℝ) (k : ℤ) : Fin n → ℝ :=
  homogeneousSolution M N α r φ k + nonhomogeneousSolution M N α r f k

/-- Definitional unfolding of `generalSolution`. -/
theorem generalSolution_def {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) (φ f : ℤ → Fin n → ℝ) (k : ℤ) :
    generalSolution M N α r φ f k =
      homogeneousSolution M N α r φ k + nonhomogeneousSolution M N α r f k :=
  rfl

/-- **Initial-history satisfaction for `generalSolution`** on `1 - r ≤ k ≤ 0`. -/
theorem generalSolution_initial {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) (φ f : ℤ → Fin n → ℝ)
    {k : ℤ} (hk1 : 1 - (r : ℤ) ≤ k) (hk0 : k ≤ 0) :
    generalSolution M N α r φ f k = φ k := by
  rw [generalSolution_def, homogeneousSolution_initial N hM hα0 hα1 hr φ hk1 hk0,
    nonhomogeneousSolution_initial M N α r f hk0, add_zero]

/-- **Difference equation for `generalSolution`** on `1 ≤ k`. -/
theorem nablaRLDiffVec_generalSolution {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) (φ f : ℤ → Fin n → ℝ)
    {k : ℤ} (hk : 1 ≤ k) :
    nablaRLDiffVec (-(r : ℤ)) α (generalSolution M N α r φ f) k =
      M *ᵥ generalSolution M N α r φ f k +
        N *ᵥ generalSolution M N α r φ f (k - (r : ℤ)) + f k := by
  have hfun : generalSolution M N α r φ f =
      fun m ↦ homogeneousSolution M N α r φ m + nonhomogeneousSolution M N α r f m :=
    funext fun m ↦ generalSolution_def M N α r φ f m
  rw [hfun, nablaRLDiffVec_add, nablaRLDiffVec_homogeneousSolution N hM hα0 hα1 hr φ hk,
    nablaRLDiffVec_nonhomogeneousSolution N hM hα0 hα1 hr f hk,
    Matrix.mulVec_add, Matrix.mulVec_add]
  abel

/-- **Uniqueness of `generalSolution`**. -/
theorem generalSolution_unique {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) (φ f z : ℤ → Fin n → ℝ)
    (hinit : ∀ k, 1 - (r : ℤ) ≤ k → k ≤ 0 → z k = φ k)
    (heq : ∀ k, 1 ≤ k →
      nablaRLDiffVec (-(r : ℤ)) α z k = M *ᵥ z k + N *ᵥ z (k - (r : ℤ)) + f k) :
    ∀ k, 1 - (r : ℤ) ≤ k → z k = generalSolution M N α r φ f k :=
  fun k hk ↦ sub_eq_zero.mp (delayedSystem_diff_eq_zero N hM hα0 hα1 hr
    (d := fun m ↦ z m - generalSolution M N α r φ f m)
    (fun m hm1 hm0 ↦ by
      rw [hinit m hm1 hm0, generalSolution_initial N hM hα0 hα1 hr φ f hm1 hm0, sub_self])
    (fun m hm ↦ by
      rw [nablaRLDiffVec_sub, heq m hm, nablaRLDiffVec_generalSolution N hM hα0 hα1 hr φ f hm,
        Matrix.mulVec_sub, Matrix.mulVec_sub]; abel) k hk)

/-- **Characterization of solutions** of the nonhomogeneous delayed system. -/
theorem generalSolution_iff_isSolution {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r)
    (φ f z : ℤ → Fin n → ℝ) :
    ((∀ k, 1 - (r : ℤ) ≤ k → k ≤ 0 → z k = φ k) ∧
      (∀ k, 1 ≤ k →
        nablaRLDiffVec (-(r : ℤ)) α z k =
          M *ᵥ z k + N *ᵥ z (k - (r : ℤ)) + f k)) ↔
      (∀ k, 1 - (r : ℤ) ≤ k → z k = generalSolution M N α r φ f k) := by
  constructor
  · rintro ⟨hinit, heq⟩; exact generalSolution_unique N hM hα0 hα1 hr φ f z hinit heq
  · intro hz
    refine ⟨fun k hk1 hk0 ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hz k hk1, generalSolution_initial N hM hα0 hα1 hr φ f hk1 hk0]
    · have hcongr := nablaRLDiffVec_congr (a := -(r : ℤ)) (k := k) α
        (z₁ := z) (z₂ := generalSolution M N α r φ f) fun s hs_gt _ ↦ hz s (by omega)
      rw [hcongr, nablaRLDiffVec_generalSolution N hM hα0 hα1 hr φ f hk,
        hz k (by omega), hz (k - (r : ℤ)) (by omega)]

/-- Reduction of `generalSolution` when `M = 0` (pure-delay case). -/
theorem generalSolution_zero_left {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) (φ f : ℤ → Fin n → ℝ) (k : ℤ) :
    generalSolution (0 : Matrix (Fin n) (Fin n) ℝ) N α r φ f k =
      discreteDPMLTrunc 0 N α α r k *ᵥ φ (1 - (r : ℤ)) +
        ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          discreteDPMLTrunc 0 N α α r (k - (r : ℤ) - (s - 1)) *ᵥ
            nablaRLDiffVec (-(r : ℤ)) α φ s +
        nablaInt 0 k (fun s ↦
          discreteDPMLTrunc 0 N α α r (k - (r : ℤ) - (s - 1)) *ᵥ f s) := by
  simp [generalSolution_def, homogeneousSolution_def, nonhomogeneousSolution_def]

end Solutions

section Witnesses

open scoped Matrix Matrix.Norms.Operator

private lemma erratum_phi_diff_zero :
    nablaRLDiffVec (-(2 : ℤ)) (1 / 2 : ℝ) (fun _ (_ : Fin 1) ↦ (1 : ℝ)) 0 -
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (fun _ ↦ 1) = 0 := by
  have hdiff :
      nablaRLDiffVec (-(2 : ℤ)) (1 / 2 : ℝ) (fun _ (_ : Fin 1) ↦ (1 : ℝ)) 0 =
        (1 / 2 : ℝ) • (1 : Fin 1 → ℝ) := by
    rw [nablaRLDiffVec_eq_sum_Icc_cesaroKernel (by norm_num) (by norm_num)]
    have hlt : (-2 : ℤ) < 0 := by omega
    simp only [hlt, ↓reduceIte]
    have hIcc : Finset.Icc ((-2 : ℤ) + 1) 0 = {-1, 0} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : (0 - (-1 : ℤ)).toNat = 1 := by omega
    have h2 : (0 - (0 : ℤ)).toNat = 0 := by omega
    rw [h1, h2, DiscreteFractional.cesaroKernel_one_right,
      DiscreteFractional.cesaroKernel_zero_right]
    ext i
    simp [Pi.add_apply, Pi.smul_apply]
    norm_num
  rw [hdiff]
  ext i
  simp [Matrix.smul_mulVec]

/-- **Concrete noncommutative $2 \times 2$ intended-domain inhabitation witness**:
with `M = ![![1 / 2, 1 / 4], ![0, 0]]`, `N = ![![0, 1], ![0, 0]]`, `α = 1 / 2`, `r = 2`,
`φ = fun _ ↦ ![1, 0]`, and `f = fun _ ↦ ![1, 0]`, all hypotheses hold jointly, `generalSolution`
solves the initial-value problem, and `generalSolution M N α r φ f 1 ≠ 0`. -/
theorem delayedSystem_noncomm_inhabitation_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 2, 1 / 4], ![0, 0]]
    let N : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
    let α : ℝ := 1 / 2
    let r : ℕ := 2
    let φ : ℤ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let f : ℤ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    gelfandRadius M < 1 ∧ M * N ≠ N * M ∧ 0 < α ∧ α < 1 ∧ 0 < r ∧
      (∀ k, 1 - (r : ℤ) ≤ k → k ≤ 0 → generalSolution M N α r φ f k = φ k) ∧
      (∀ k, 1 ≤ k →
        nablaRLDiffVec (-(r : ℤ)) α (generalSolution M N α r φ f) k =
          M *ᵥ generalSolution M N α r φ f k +
            N *ᵥ generalSolution M N α r φ f (k - (r : ℤ)) + f k) ∧
      generalSolution M N α r φ f 1 ≠ 0 := by
  intro M N α r φ f
  have hM_norm : ‖M‖ ≤ (3 / 4 : ℝ) := by
    rw [Matrix.linfty_opNorm_def]
    have hsup : (Finset.univ : Finset (Fin 2)).sup (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) ≤
        (3 / 4 : NNReal) := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe]
      fin_cases i <;>
        · simp only [Fin.sum_univ_two, Fin.isValue, NNReal.coe_add, coe_nnNorm, M]
          norm_num
    exact_mod_cast hsup
  have hM : gelfandRadius M < 1 :=
    lt_of_le_of_lt ((gelfandRadius_le_norm M).trans hM_norm) (by norm_num)
  have hnoncomm : M * N ≠ N * M := by
    intro h
    have h01 : (∑ j : Fin 2, M 0 j * N j 1) = ∑ j : Fin 2, N 0 j * M j 1 :=
      congrFun (congrFun h 0) 1
    simp [M, N, Fin.sum_univ_two] at h01
  have hα0 : 0 < α := by norm_num
  have hα1 : α < 1 := by norm_num
  have hr : 0 < r := by omega
  refine ⟨hM, hnoncomm, hα0, hα1, hr,
    fun k hk1 hk0 ↦ generalSolution_initial N hM hα0 hα1 hr φ f hk1 hk0,
    fun k hk ↦ nablaRLDiffVec_generalSolution N hM hα0 hα1 hr φ f hk, ?_⟩
  intro hz1
  have heq1 := nablaRLDiffVec_generalSolution N hM hα0 hα1 hr φ f (k := 1) le_rfl
  have hinit_neg1 : generalSolution M N α r φ f (-1) = φ (-1) :=
    generalSolution_initial N hM hα0 hα1 hr φ f (k := -1) (by omega) (by omega)
  have hinit_0 : generalSolution M N α r φ f 0 = φ 0 :=
    generalSolution_initial N hM hα0 hα1 hr φ f (k := 0) (by omega) (by omega)
  have hLHS0 :
      nablaRLDiffVec (-(r : ℤ)) α (generalSolution M N α r φ f) 1 0 = -(5 / 8 : ℝ) := by
    rw [show -(r : ℤ) = -2 from rfl, nablaRLDiffVec_eq_sum_Icc_cesaroKernel hα0 hα1]
    simp only [show (-2 : ℤ) < 1 by omega, ↓reduceIte]
    rw [show Finset.Icc ((-2 : ℤ) + 1) 1 = {-1, 0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hinit_neg1, hinit_0, hz1, Pi.zero_apply,
      mul_zero, add_zero]
    have hc2 : DiscreteFractional.cesaroKernel (-α) (1 - (-1 : ℤ)).toNat = -(1 / 8 : ℝ) := by
      rw [show (1 - (-1 : ℤ)).toNat = 2 by omega,
        DiscreteFractional.cesaroKernel_succ_right, DiscreteFractional.cesaroKernel_one_right]
      dsimp only [α]; norm_num
    have hc1 : DiscreteFractional.cesaroKernel (-α) (1 - (0 : ℤ)).toNat = -(1 / 2 : ℝ) := by
      rw [show (1 - (0 : ℤ)).toNat = 1 by omega, DiscreteFractional.cesaroKernel_one_right]
    rw [hc2, hc1]; dsimp only [φ]; norm_num
  have hRHS0 :
      (M *ᵥ generalSolution M N α r φ f 1 +
          N *ᵥ generalSolution M N α r φ f (1 - (r : ℤ)) + f 1) 0 = 1 := by
    rw [hz1, Matrix.mulVec_zero, zero_add, show (1 - (r : ℤ) : ℤ) = -1 from rfl, hinit_neg1]
    simp [N, φ, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 := congrFun heq1 0
  rw [hLHS0, hRHS0] at h0; norm_num at h0

/-- **Erratum witness for the double-integral vanishing claim**: for `M = N = 0`, `α = 1 / 2`,
`r = 2`, `k = 1`, and `f _ _ = 1`, the un-truncated `discreteDPML` sum equals `-(3 / 8) • 1 ≠ 0`. -/
theorem lemmanonhomogeneous_item1_erratum_witness :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 0
    let N : Matrix (Fin 1) (Fin 1) ℝ := 0
    let α : ℝ := 1 / 2
    let r : ℕ := 2
    let k : ℤ := 1
    let f : ℤ → Fin 1 → ℝ := fun _ _ ↦ 1
    ∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
        taylorMonomial (-α) k (s - 1) •
          nablaInt 0 s (fun t ↦
            discreteDPML M N α α r (s - (r : ℤ) - (t - 1)) *ᵥ f t) =
      -(3 / 8 : ℝ) • (1 : Fin 1 → ℝ) ∧
    -(3 / 8 : ℝ) • (1 : Fin 1 → ℝ) ≠ 0 := by
  intro M N α r k f
  refine ⟨?_, fun h0 ↦ by have h00 := congrFun h0 0; simp at h00⟩
  rw [show Finset.Icc (1 - (r : ℤ)) 0 = {-1, 0} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hs_neg1 :
      nablaInt 0 (-1) (fun t ↦ discreteDPML M N α α r (-1 - (r : ℤ) - (t - 1)) *ᵥ f t) =
        -(1 : Fin 1 → ℝ) := by
    rw [nablaInt_of_lt (by omega : (-1 : ℤ) < 0),
      show Finset.Icc ((-1 : ℤ) + 1) 0 = {0} by decide, Finset.sum_singleton,
      show (-1 : ℤ) - (r : ℤ) - (0 - 1) = -(r : ℤ) by omega,
      discreteDPML_at_neg_r, Matrix.one_mulVec]
    rfl
  have hmon : taylorMonomial (-α) k (-1 - 1) = (3 / 8 : ℝ) := by
    have hΓ : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [show -α = (1 / 2 : ℝ) - 1 by dsimp [α]; norm_num,
      taylorMonomial_eq_cesaroKernel hΓ (k := k) (a := -1 - 1) (n := 2) (by omega),
      DiscreteFractional.cesaroKernel_succ_right, DiscreteFractional.cesaroKernel_one_right]
    norm_num
  rw [nablaInt_self 0 _, smul_zero, add_zero, hs_neg1, hmon, smul_neg, neg_smul]

/-- **Erratum witness for the printed homogeneous solution formula**: for `M = (1 / 2) • 1`,
`N = 0`, `α = 1 / 2`, `r = 2`, and `φ _ _ = 1`, the un-repaired formula violates the initial
condition at `k = -1`. -/
theorem maintheoremhomogeneous2_erratum_witness :
    let M : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let N : Matrix (Fin 1) (Fin 1) ℝ := 0
    let α : ℝ := 1 / 2
    let r : ℕ := 2
    let φ : ℤ → Fin 1 → ℝ := fun _ _ ↦ 1
    let printed : ℤ → Fin 1 → ℝ := fun k ↦
      discreteDPML M N α α r k *ᵥ φ (1 - (r : ℤ)) +
        ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          discreteDPML M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ
            (nablaRLDiffVec (-(r : ℤ)) α φ s - M *ᵥ φ s)
    gelfandRadius M < 1 ∧ 0 < α ∧ α < 1 ∧ 0 < r ∧ printed (-1) ≠ φ (-1) := by
  intro M N α r φ printed
  have hM : gelfandRadius M < 1 := by
    dsimp only [M]
    rw [gelfandRadius_smul, gelfandRadius_one, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨hM, by norm_num, by norm_num, by omega, fun heq ↦ ?_⟩
  have hprinted :
      printed (-1) = discreteDPML M N α α r (1 - (r : ℤ)) *ᵥ (1 : Fin 1 → ℝ) := by
    dsimp only [printed, M, α, r, φ]
    simp only [Nat.cast_ofNat]
    rw [show Finset.Icc (2 - (2 : ℤ)) 0 = {0} by decide, Finset.sum_singleton,
      erratum_phi_diff_zero, Matrix.mulVec_zero, add_zero]
    rfl
  rw [hprinted] at heq
  have hmul := congrArg ((1 - M) *ᵥ ·) heq
  rw [Matrix.mulVec_mulVec,
    one_sub_mul_discreteDPML_succ_neg_r N hM (by norm_num) (by norm_num) (by omega),
    Matrix.one_mulVec] at hmul
  have h00 := congrFun hmul 0
  simp [M, φ, Matrix.sub_mulVec, Matrix.smul_mulVec] at h00
  norm_num at h00

/-- **Erratum witness for the printed zero-initial nonhomogeneous solution formula**: for
`M = N = 0`, `α = 1 / 2`, `r = 2`, and `f _ _ = 1`, the un-truncated integral evaluates to
`-(1 : Fin 1 → ℝ) ≠ 0` at `k = -1`. -/
theorem maintheoremnonhomogeneous_erratum_witness :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 0
    let N : Matrix (Fin 1) (Fin 1) ℝ := 0
    let α : ℝ := 1 / 2
    let r : ℕ := 2
    let f : ℤ → Fin 1 → ℝ := fun _ _ ↦ 1
    let printed : ℤ → Fin 1 → ℝ := fun k ↦
      nablaInt 0 k (fun s ↦ discreteDPML M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ f s)
    gelfandRadius M < 1 ∧ 0 < α ∧ α < 1 ∧ 0 < r ∧ printed (-1) ≠ 0 := by
  intro M N α r f printed
  refine ⟨by simp [M], by norm_num, by norm_num, by omega, ?_⟩
  have hval : printed (-1) = -(1 : Fin 1 → ℝ) := by
    dsimp only [printed]
    rw [nablaInt_of_lt (by omega : (-1 : ℤ) < 0),
      show Finset.Icc ((-1 : ℤ) + 1) 0 = {0} by decide, Finset.sum_singleton,
      show (-1 : ℤ) - (r : ℤ) - (0 - 1) = -(r : ℤ) by omega,
      discreteDPML_at_neg_r, Matrix.one_mulVec]
    rfl
  rw [hval]
  intro h0; have h00 := congrFun h0 0; simp at h00

/-- **Erratum witness for the printed general nonhomogeneous solution formula**: for
`M = (1 / 2) • 1`, `N = 0`, `α = 1 / 2`, `r = 2`, `φ _ _ = 1`, and `f _ _ = 2`, the un-repaired
formula violates the initial condition at `k = -1`. -/
theorem mainlasttheorem_erratum_witness :
    let M : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let N : Matrix (Fin 1) (Fin 1) ℝ := 0
    let α : ℝ := 1 / 2
    let r : ℕ := 2
    let φ : ℤ → Fin 1 → ℝ := fun _ _ ↦ 1
    let f : ℤ → Fin 1 → ℝ := fun _ _ ↦ 2
    let printed : ℤ → Fin 1 → ℝ := fun k ↦
      discreteDPML M N α α r k *ᵥ φ (1 - (r : ℤ)) +
        ∑ s ∈ Finset.Icc (2 - (r : ℤ)) 0,
          discreteDPML M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ
            (nablaRLDiffVec (-(r : ℤ)) α φ s - M *ᵥ φ s) +
        nablaInt 0 k (fun s ↦ discreteDPML M N α α r (k - (r : ℤ) - (s - 1)) *ᵥ f s)
    gelfandRadius M < 1 ∧ 0 < α ∧ α < 1 ∧ 0 < r ∧ printed (-1) ≠ φ (-1) := by
  intro M N α r φ f printed
  have hM : gelfandRadius M < 1 := by
    dsimp only [M]
    rw [gelfandRadius_smul, gelfandRadius_one, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨hM, by norm_num, by norm_num, by omega, fun heq ↦ ?_⟩
  have hint_neg1 :
      nablaInt 0 (-1) (fun s ↦ discreteDPML M N α α r (-1 - (r : ℤ) - (s - 1)) *ᵥ f s) =
        -(2 : ℝ) • (1 : Fin 1 → ℝ) := by
    rw [nablaInt_of_lt (by omega : (-1 : ℤ) < 0),
      show Finset.Icc ((-1 : ℤ) + 1) 0 = {0} by decide, Finset.sum_singleton,
      show (-1 : ℤ) - (r : ℤ) - (0 - 1) = -(r : ℤ) by omega,
      discreteDPML_at_neg_r, Matrix.one_mulVec]
    ext i; simp [f]
  have hprinted :
      printed (-1) =
        discreteDPML M N α α r (1 - (r : ℤ)) *ᵥ (1 : Fin 1 → ℝ) - (2 : ℝ) • (1 : Fin 1 → ℝ) := by
    dsimp only [printed]
    rw [show Finset.Icc (2 - (r : ℤ)) 0 = {0} by decide, Finset.sum_singleton,
      hint_neg1, neg_smul, ← sub_eq_add_neg,
      show nablaRLDiffVec (-(r : ℤ)) α φ 0 - M *ᵥ φ 0 = 0 from by
        dsimp only [M, α, r, φ]; simp only [Nat.cast_ofNat]; exact erratum_phi_diff_zero,
      Matrix.mulVec_zero, add_zero]; rfl
  rw [hprinted] at heq
  have hmul := congrArg ((1 - M) *ᵥ ·) heq
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    one_sub_mul_discreteDPML_succ_neg_r N hM (by norm_num) (by norm_num) (by omega),
    Matrix.one_mulVec] at hmul
  have h00 := congrFun hmul 0
  simp [M, φ, Matrix.sub_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec] at h00
  norm_num at h00

end Witnesses

end Papers.arxiv_2401_03299
