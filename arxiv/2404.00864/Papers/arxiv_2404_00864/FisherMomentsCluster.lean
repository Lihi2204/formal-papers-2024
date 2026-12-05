module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00864.FisherMomentsBase
public import Papers.arxiv_2404_00864.HomogeneousMoments

import Mathlib.Probability.Independence.Integration

/-!
# Single-Cluster and Factorized Base Moments for Fisher Information

Supporting module for Section 3.2 (`thm:ExpecScoreHess`, `Convolt.tex` lines 1019–1063 and
Appendix lines 2263–2600) of Hansen and Tong (2024, `arXiv:2404.00864v1`) under standard
Lean axioms: homogeneous $t$-weight power moments, logarithmic coordinate integrability, and
single-cluster/factorized `baseEk` expectation identities under `convTBaseMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Matrix Kronecker BigOperators

namespace Papers.arxiv_2404_00864

open scoped Matrix.Norms.L2Operator

section MeasureAndMoments

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-! #### Single-Cluster & Factorized Base Moments -/

theorem moment_rpow_hom {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (k : κ) {p q : ℝ}
    (hp : -ν k < p) (hq : q < ν k + p) {g : EuclideanSpace ℝ (ι k) → ℝ}
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ z, g (c • z) = c ^ q * g z)
    (hg_int : Integrable g (multivariateGaussian 0 (1 : Matrix (ι k) (ι k) ℝ))) :
    Integrable
        (fun x => convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ (p / 2) *
          g ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x))
        (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
      ∫ x, convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ (p / 2) *
          g ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x)
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) =
        zetaPQ (ν k) (Fintype.card (ι k)) p q *
          ∫ z, g z ∂(multivariateGaussian 0 (1 : Matrix (ι k) (ι k) ℝ)) := by
  have hν' : ∀ j, (0 : WithTop ℝ) < (ν j : WithTop ℝ) := fun j => WithTop.coe_pos.mpr (hν j)
  exact ⟨integrable_convTWeight_rpow_mul_homogeneous_convTBaseMeasure ι hν' k rfl hp hq
      hg_hom hg_int,
    integral_convTWeight_rpow_mul_homogeneous_convTBaseMeasure ι hν' k rfl hp hq hg_hom hg_int⟩

theorem moment_tWeight_base {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (k : κ) :
    Integrable (fun x => convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x))
        (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
      ∫ x, convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x)
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) = 1 := by
  have ⟨hi, he⟩ := moment_rpow_hom ι hν k (p := 2) (q := 0) (by linarith [hν k])
    (by linarith [hν k]) (g := fun _ => 1) (fun _ _ _ => by simp) (integrable_const 1)
  rw [zetaPQ_two_zero (hν k)] at he; exact ⟨by simpa using hi, by simpa using he⟩

theorem moment_tWeight_sq_base {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (k : κ) :
    Integrable (fun x => convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ 2)
        (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
      ∫ x, convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ 2
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) =
        (ν k + 2) * (ν k + Fintype.card (ι k)) /
          (ν k * (ν k + Fintype.card (ι k) + 2)) := by
  have ⟨hi, he⟩ := moment_rpow_hom ι hν k (p := 4) (q := 0) (by linarith [hν k])
    (by linarith [hν k]) (g := fun _ => 1) (fun _ _ _ => by simp) (integrable_const 1)
  have hpow (w : ℝ) : w ^ ((4 : ℝ) / 2) = w ^ 2 := by
    rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [zetaPQ_four_zero (hν k)] at he; simp_rw [hpow, mul_one] at hi he
  exact ⟨hi, by simpa using he⟩

theorem moment_tWeight_rpow_two_coord {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (k : κ)
    {p : ℝ} (hp : -ν k < p) (hq : 2 < ν k + p) (a b : ι k) :
    Integrable
        (fun x => convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ (p / 2) *
          ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x a * (eBlock (ι := ι) k)ᵀ.toEuclideanLin x b))
        (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
      ∫ x, convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ (p / 2) *
          ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x a * (eBlock (ι := ι) k)ᵀ.toEuclideanLin x b)
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) =
        zetaPQ (ν k) (Fintype.card (ι k)) p 2 * if a = b then 1 else 0 := by
  have ⟨hi, he⟩ := moment_rpow_hom ι hν k hp hq
    (fun c _ z => by simp only [PiLp.smul_apply, smul_eq_mul, Real.rpow_two]; ring)
    (integrable_two_coord_stdGaussian a b)
  rw [integral_two_coord_stdGaussian a b] at he; exact ⟨hi, he⟩

theorem moment_tWeight_sq_mul_four_coord {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k : κ) (a b c d : ι k) :
    Integrable
        (fun x => convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ 2 *
          ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x a * (eBlock (ι := ι) k)ᵀ.toEuclideanLin x b *
            (eBlock (ι := ι) k)ᵀ.toEuclideanLin x c * (eBlock (ι := ι) k)ᵀ.toEuclideanLin x d))
        (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
      ∫ x, convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ 2 *
          ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x a * (eBlock (ι := ι) k)ᵀ.toEuclideanLin x b *
            (eBlock (ι := ι) k)ᵀ.toEuclideanLin x c * (eBlock (ι := ι) k)ᵀ.toEuclideanLin x d)
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) =
        fisherPhi ι ν k * ((if a = b ∧ c = d then 1 else 0) +
          (if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0)) := by
  have ⟨hi, he⟩ := moment_rpow_hom ι hν k (p := 4) (q := 4) (by linarith [hν k])
    (by linarith [hν k]) (fun r _ z => by
      simp only [PiLp.smul_apply, smul_eq_mul, show (4 : ℝ) = (4 : ℕ) by norm_num,
        Real.rpow_natCast]; ring)
    (integrable_four_coord_stdGaussian a b c d)
  have hpow (w : ℝ) : w ^ ((4 : ℝ) / 2) = w ^ 2 := by
    rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [zetaPQ_four_four (hν k), ← fisherPhi_def ι ν k,
    integral_four_coord_stdGaussian a b c d] at he
  simp_rw [hpow] at hi he; exact ⟨hi, he⟩

theorem integrable_coord_base {ν : κ → ℝ}
    (hν0 : ∀ j, 0 < ν j) {k : κ} (hνk : 1 < ν k) (a : ι k) :
    Integrable (fun x => (eBlock (ι := ι) k)ᵀ.toEuclideanLin x a)
      (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) := by
  have hg : Integrable (fun z : EuclideanSpace ℝ (ι k) => z a)
      (multivariateGaussian 0 (1 : Matrix (ι k) (ι k) ℝ)) := by
    simpa using integrable_coord_pow_stdGaussian a 1
  simpa using (moment_rpow_hom ι hν0 k (p := 0) (q := 1) (by linarith) (by linarith)
    (fun c _ z => by simp [PiLp.smul_apply, smul_eq_mul]) hg).1

theorem integrable_log_mul_coord_base {ν : κ → ℝ}
    (hν0 : ∀ j, 0 < ν j) {k : κ} (hνk : 1 < ν k) (a : ι k) :
    Integrable
      (fun x => Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / ν k) *
        (eBlock (ι := ι) k)ᵀ.toEuclideanLin x a)
      (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) := by
  let δ : ℝ := (ν k - 1) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hg1 : Integrable (fun z : EuclideanSpace ℝ (ι k) => z a)
      (multivariateGaussian 0 (1 : Matrix (ι k) (ι k) ℝ)) := by
    simpa using integrable_coord_pow_stdGaussian a 1
  have hdom0 := (moment_rpow_hom ι hν0 k (p := -(2 * δ)) (q := 1) (by dsimp [δ]; linarith)
    (by dsimp [δ]; linarith) (g := fun z => |z a|) (fun c hc z => by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, Real.rpow_one])
    (by simpa [Real.norm_eq_abs] using hg1.norm)).1
  let C : ℝ := (1 / δ) * ((ν k + Fintype.card (ι k)) / ν k) ^ δ
  have hm : Measurable fun x : EuclideanSpace ℝ ((j : κ) × ι j) =>
      Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / ν k) *
        (eBlock (ι := ι) k)ᵀ.toEuclideanLin x a := by fun_prop
  refine (hdom0.const_mul C).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x; set z := (eBlock (ι := ι) k)ᵀ.toEuclideanLin x
  have hr : 0 < ν k := hν0 k
  have hy_ge : 1 ≤ 1 + ‖z‖ ^ 2 / ν k := le_add_of_nonneg_right (by positivity)
  have hy_pos : 0 < 1 + ‖z‖ ^ 2 / ν k := lt_of_lt_of_le zero_lt_one hy_ge
  have hlog_le : Real.log (1 + ‖z‖ ^ 2 / ν k) ≤ (1 / δ) * (1 + ‖z‖ ^ 2 / ν k) ^ δ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos δ)
    rw [Real.log_rpow hy_pos] at h1; rw [one_div_mul_eq_div, le_div_iff₀' hδ]; linarith
  have hw_eq : (1 + ‖z‖ ^ 2 / ν k) ^ δ =
      ((ν k + Fintype.card (ι k)) / ν k) ^ δ * convTWeight ι (ν k) z ^ (-(2 * δ) / 2) := by
    have hw : 1 + ‖z‖ ^ 2 / ν k =
        ((ν k + Fintype.card (ι k)) / ν k) * (convTWeight ι (ν k) z)⁻¹ := by
      rw [convTWeight_def]; field_simp [hr.ne',
        (by positivity : ν k + ‖z‖ ^ 2 ≠ 0), (by positivity : ν k + Fintype.card (ι k) ≠ 0)]
    have hw_pos := convTWeight_pos ι hr z
    rw [hw, Real.mul_rpow (by positivity) (inv_nonneg.mpr hw_pos.le),
      Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, show -(2 * δ) / 2 = -δ by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hy_ge)]
  calc Real.log (1 + ‖z‖ ^ 2 / ν k) * |z a|
      ≤ ((1 / δ) * (1 + ‖z‖ ^ 2 / ν k) ^ δ) * |z a| := by gcongr
    _ = C * (convTWeight ι (ν k) z ^ (-(2 * δ) / 2) * |z a|) := by rw [hw_eq]; dsimp [C]; ring

/-- Rank-one cluster coordinate outer product $e_k x_k x\\top$. -/
def baseEk (x : EuclideanSpace ℝ ((j : κ) × ι j)) (k : κ) :
    Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ :=
  eBlock (ι := ι) k * Matrix.vecMulVec ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x).ofLp x.ofLp

theorem baseEk_apply (x : EuclideanSpace ℝ ((j : κ) × ι j)) (k : κ)
    (p q : (j : κ) × ι j) :
    baseEk ι x k p q = if p.1 = k then x p * x q else 0 := by
  rcases p with ⟨a, r⟩
  simp only [baseEk, Matrix.mul_apply, eBlock_apply, Matrix.vecMulVec_apply,
    toEuclideanLin_transpose_eBlock, WithLp.ofLp_toLp]
  by_cases hak : a = k
  · subst hak; simp only [↓reduceIte]; rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir
      simp [show (⟨a, r⟩ : (j : κ) × ι j) ≠ ⟨a, i⟩ from
        fun h => hir (eq_of_heq (Sigma.mk.inj h).2).symm]
    · intro h; exact False.elim (h (Finset.mem_univ r))
  · simp only [hak, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ => ?_
    simp [show (⟨a, r⟩ : (j : κ) × ι j) ≠ ⟨k, i⟩ from fun h => hak (congrArg Sigma.fst h)]

theorem moment_cluster_baseEk {ν : κ → ℝ} (hν : ∀ j, 1 < ν j) {k l : κ} (hkl : k ≠ l)
    {f : EuclideanSpace ℝ (ι k) → ℝ} {g : EuclideanSpace ℝ (ι l) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hgeven : ∀ z, g (-z) = g z)
    (hf_int : Integrable (fun x => f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x))
      (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))))
    (c : ℝ) (hg_diag : ∀ i j : ι l,
      Integrable (fun x => g ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x) *
          ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x i * (eBlock (ι := ι) l)ᵀ.toEuclideanLin x j))
        (convTBaseMeasure ι (fun m => (ν m : WithTop ℝ))) ∧
      (∫ x, f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x)
          ∂(convTBaseMeasure ι (fun m => (ν m : WithTop ℝ)))) *
        (∫ x, g ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x) *
            ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x i *
              (eBlock (ι := ι) l)ᵀ.toEuclideanLin x j)
            ∂(convTBaseMeasure ι (fun m => (ν m : WithTop ℝ)))) =
        if i = j then c else 0)
    (hf_prod : ∀ j : ι k, Integrable
      (fun x => f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
        (eBlock (ι := ι) k)ᵀ.toEuclideanLin x j)
      (convTBaseMeasure ι (fun m => (ν m : WithTop ℝ))))
    (hg_bdd : ∃ C, ∀ z (i : ι l), |g z * z i| ≤ C) :
    Integrable (fun x => (f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
          g ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x)) • baseEk ι x l)
        (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
      ∫ x, (f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
          g ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x)) • baseEk ι x l
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) = c • JBlock (ι := ι) l := by
  have hν0 : ∀ j, 0 < ν j := fun j => zero_lt_one.trans (hν j)
  have hν' : ∀ j, (0 : WithTop ℝ) < (ν j : WithTop ℝ) := fun j => WithTop.coe_pos.mpr (hν0 j)
  obtain ⟨Cg, hCg⟩ := hg_bdd
  have hint_entry (p q : (j : κ) × ι j) :
      Integrable (fun x => ((f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
          g ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x)) • baseEk ι x l) p q)
        (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
        ∫ x, ((f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
            g ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x)) • baseEk ι x l) p q
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) = (c • JBlock (ι := ι) l) p q := by
    rcases p with ⟨a, i⟩; rcases q with ⟨b, j⟩
    simp only [Matrix.smul_apply, smul_eq_mul, baseEk_apply, JBlock_apply]
    by_cases hal : a = l
    · subst hal; simp only [↓reduceIte, and_true]
      by_cases hba : b = a
      · subst hba
        have heq : (fun x : EuclideanSpace ℝ ((m : κ) × ι m) =>
            f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
              g ((eBlock (ι := ι) b)ᵀ.toEuclideanLin x) * (x ⟨b, i⟩ * x ⟨b, j⟩)) =
            fun x => f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
              (g ((eBlock (ι := ι) b)ᵀ.toEuclideanLin x) *
                ((eBlock (ι := ι) b)ᵀ.toEuclideanLin x i *
                  (eBlock (ι := ι) b)ᵀ.toEuclideanLin x j)) := by
          funext x; simp [toEuclideanLin_transpose_eBlock, mul_assoc]
        rw [heq]
        have hm_g : Measurable (fun z : EuclideanSpace ℝ (ι b) => g z * (z i * z j)) :=
          hg_meas.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurable)
        refine ⟨integrable_mul_clusters ι hν0 hkl hf_meas hm_g hf_int (hg_diag i j).1, ?_⟩
        rw [integral_mul_clusters ι hν0 hkl hf_meas hm_g, (hg_diag i j).2]
        by_cases hij' : i = j
        · subst hij'; simp
        · have hne : (⟨b, i⟩ : (m : κ) × ι m) ≠ ⟨b, j⟩ :=
            fun h => hij' (eq_of_heq (Sigma.mk.inj h).2)
          simp [hij', hne]
      · have hne : (⟨a, i⟩ : (m : κ) × ι m) ≠ ⟨b, j⟩ :=
          fun h => hba (congrArg Sigma.fst h).symm
        simp only [hne, ↓reduceIte, mul_zero]
        have heq : (fun x : EuclideanSpace ℝ ((m : κ) × ι m) =>
            f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
              g ((eBlock (ι := ι) a)ᵀ.toEuclideanLin x) * (x ⟨a, i⟩ * x ⟨b, j⟩)) =
            fun x => (g ((eBlock (ι := ι) a)ᵀ.toEuclideanLin x) *
                (eBlock (ι := ι) a)ᵀ.toEuclideanLin x i) *
              (f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
                (eBlock (ι := ι) b)ᵀ.toEuclideanLin x j) := by
          funext x; simp [toEuclideanLin_transpose_eBlock]; ring
        rw [heq]
        have hm_ga : Measurable fun x : EuclideanSpace ℝ ((m : κ) × ι m) =>
            g ((eBlock (ι := ι) a)ᵀ.toEuclideanLin x) * (eBlock (ι := ι) a)ᵀ.toEuclideanLin x i :=
          (hg_meas.comp
            (eBlock (ι := ι) a)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
              (eBlock (ι := ι) a)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable)
        have hint_fb : Integrable (fun x => f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
            (eBlock (ι := ι) b)ᵀ.toEuclideanLin x j)
            (convTBaseMeasure ι (fun m => (ν m : WithTop ℝ))) := by
          by_cases hbk : b = k
          · subst hbk; exact hf_prod j
          · exact integrable_mul_clusters ι hν0 (Ne.symm hbk) hf_meas
              (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable hf_int
              (integrable_coord_base ι hν0 (hν b) j)
        have hint_entry_int := integrable_bdd_mul_real hm_ga (fun x => hCg _ i) hint_fb
        refine ⟨hint_entry_int, ?_⟩
        refine integral_eq_zero_of_singleCluster_odd ι hν' a hint_entry_int fun x => ?_
        rw [singleClusterFlip_ne ι hkl, singleClusterFlip_same ι a,
          singleClusterFlip_ne ι hba, hgeven]; simp only [PiLp.neg_apply]; ring
    · simp [hal]
  have hint := integrable_matrix_iff.mpr fun p q => (hint_entry p q).1
  exact ⟨hint, Matrix.ext fun p q => (integral_matrix_apply hint p q).trans (hint_entry p q).2⟩

theorem moment_diag_baseEk {ν : κ → ℝ} (hν : ∀ j, 1 < ν j) (k : κ)
    {g : EuclideanSpace ℝ (ι k) → ℝ} (hg_meas : Measurable g) (c : ℝ)
    (hg_diag : ∀ i j : ι k,
      Integrable (fun x => g ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
          ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x i * (eBlock (ι := ι) k)ᵀ.toEuclideanLin x j))
        (convTBaseMeasure ι (fun m => (ν m : WithTop ℝ))) ∧
      ∫ x, g ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
          ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x i * (eBlock (ι := ι) k)ᵀ.toEuclideanLin x j)
          ∂(convTBaseMeasure ι (fun m => (ν m : WithTop ℝ))) = if i = j then c else 0)
    (hg_bdd : ∃ C, ∀ z (i : ι k), |g z * z i| ≤ C) :
    Integrable (fun x => g ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) • baseEk ι x k)
        (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
      ∫ x, g ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) • baseEk ι x k
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) = c • JBlock (ι := ι) k := by
  have hν0 : ∀ j, 0 < ν j := fun j => zero_lt_one.trans (hν j)
  have hν' : ∀ j, (0 : WithTop ℝ) < (ν j : WithTop ℝ) := fun j => WithTop.coe_pos.mpr (hν0 j)
  obtain ⟨Cg, hCg⟩ := hg_bdd
  have hint_entry (p q : (j : κ) × ι j) :
      Integrable (fun x => (g ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) • baseEk ι x k) p q)
        (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
        ∫ x, (g ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) • baseEk ι x k) p q
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) = (c • JBlock (ι := ι) k) p q := by
    rcases p with ⟨a, i⟩; rcases q with ⟨b, j⟩
    simp only [Matrix.smul_apply, smul_eq_mul, baseEk_apply, JBlock_apply]
    by_cases hak : a = k
    · subst hak; simp only [↓reduceIte, and_true]
      by_cases hba : b = a
      · subst hba
        have heq : (fun x : EuclideanSpace ℝ ((m : κ) × ι m) =>
            g ((eBlock (ι := ι) b)ᵀ.toEuclideanLin x) * (x ⟨b, i⟩ * x ⟨b, j⟩)) =
            fun x => g ((eBlock (ι := ι) b)ᵀ.toEuclideanLin x) *
              ((eBlock (ι := ι) b)ᵀ.toEuclideanLin x i *
                (eBlock (ι := ι) b)ᵀ.toEuclideanLin x j) := by
          funext x; simp [toEuclideanLin_transpose_eBlock]
        rw [heq]
        refine ⟨(hg_diag i j).1, (hg_diag i j).2.trans ?_⟩
        by_cases hij' : i = j
        · subst hij'; simp
        · have hne : (⟨b, i⟩ : (m : κ) × ι m) ≠ ⟨b, j⟩ :=
            fun h => hij' (eq_of_heq (Sigma.mk.inj h).2)
          simp [hij', hne]
      · have hne : (⟨a, i⟩ : (m : κ) × ι m) ≠ ⟨b, j⟩ :=
          fun h => hba (congrArg Sigma.fst h).symm
        simp only [hne, ↓reduceIte, mul_zero]
        have heq : (fun x : EuclideanSpace ℝ ((m : κ) × ι m) =>
            g ((eBlock (ι := ι) a)ᵀ.toEuclideanLin x) * (x ⟨a, i⟩ * x ⟨b, j⟩)) =
            fun x => (g ((eBlock (ι := ι) a)ᵀ.toEuclideanLin x) *
                (eBlock (ι := ι) a)ᵀ.toEuclideanLin x i) *
              (eBlock (ι := ι) b)ᵀ.toEuclideanLin x j := by
          funext x; simp [toEuclideanLin_transpose_eBlock, mul_assoc]
        rw [heq]
        have hm_ga : Measurable fun x : EuclideanSpace ℝ ((m : κ) × ι m) =>
            g ((eBlock (ι := ι) a)ᵀ.toEuclideanLin x) * (eBlock (ι := ι) a)ᵀ.toEuclideanLin x i :=
          (hg_meas.comp
            (eBlock (ι := ι) a)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
              (eBlock (ι := ι) a)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable)
        have hint_entry_int := integrable_bdd_mul_real hm_ga (fun x => hCg _ i)
          (integrable_coord_base ι hν0 (hν b) j)
        refine ⟨hint_entry_int, ?_⟩
        refine integral_eq_zero_of_singleCluster_odd ι hν' b hint_entry_int fun x => ?_
        rw [singleClusterFlip_ne ι (Ne.symm hba), singleClusterFlip_same ι b]
        simp only [PiLp.neg_apply]; ring
    · simp [hak]
  have hint := integrable_matrix_iff.mpr fun p q => (hint_entry p q).1
  exact ⟨hint, Matrix.ext fun p q => (integral_matrix_apply hint p q).trans (hint_entry p q).2⟩

theorem moment_tWeight_baseEk {ν : κ → ℝ} (hν : ∀ j, 1 < ν j) (k : κ) :
    Integrable (fun x => convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) •
        baseEk ι x k) (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
      ∫ x, convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) • baseEk ι x k
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) = JBlock (ι := ι) k := by
  have hν0 : ∀ j, 0 < ν j := fun j => zero_lt_one.trans (hν j)
  have hpow (w : ℝ) : w ^ ((2 : ℝ) / 2) = w := by rw [div_self two_ne_zero, Real.rpow_one]
  simpa using moment_diag_baseEk ι hν k (g := convTWeight ι (ν k)) (by fun_prop) 1
    (fun i j => by
      have h0 := moment_tWeight_rpow_two_coord ι hν0 k (p := 2) (by linarith [hν0 k])
        (by linarith [hν0 k]) i j
      rw [zetaPQ_two_two (hν0 k), one_mul] at h0; simp_rw [hpow] at h0; exact h0)
    ⟨(ν k + Fintype.card (ι k)) / (2 * √(ν k)),
      fun z i => convTWeight_mul_abs_coord_le ι (hν0 k) z i⟩

theorem moment_tWeight_sq_baseEk {ν : κ → ℝ} (hν : ∀ j, 1 < ν j) (k : κ) :
    Integrable (fun x => convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ 2 •
        baseEk ι x k) (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
      ∫ x, convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ 2 • baseEk ι x k
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) =
        fisherPhi ι ν k • JBlock (ι := ι) k := by
  have hν0 : ∀ j, 0 < ν j := fun j => zero_lt_one.trans (hν j)
  have hpow (w : ℝ) : w ^ ((4 : ℝ) / 2) = w ^ 2 := by
    rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  exact moment_diag_baseEk ι hν k (g := fun z => convTWeight ι (ν k) z ^ 2) (by fun_prop)
    (fisherPhi ι ν k) (fun i j => by
      have h0 := moment_tWeight_rpow_two_coord ι hν0 k (p := 4) (by linarith [hν0 k])
        (by linarith [hν0 k]) i j
      rw [zetaPQ_four_two (hν0 k), ← fisherPhi_def ι ν k] at h0; simp_rw [hpow] at h0
      refine ⟨h0.1, h0.2.trans ?_⟩; split_ifs <;> simp)
    ⟨((ν k + Fintype.card (ι k)) / ν k) * ((ν k + Fintype.card (ι k)) / (2 * √(ν k))),
      fun z i => convTWeight_sq_mul_abs_coord_le ι (hν0 k) z i⟩

theorem moment_tWeight_other_baseEk {ν : κ → ℝ} (hν : ∀ j, 1 < ν j) {k l : κ}
    (hkl : k ≠ l) :
    Integrable (fun x => (convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
          convTWeight ι (ν l) ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x)) • baseEk ι x l)
        (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
      ∫ x, (convTWeight ι (ν k) ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
          convTWeight ι (ν l) ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x)) • baseEk ι x l
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) = JBlock (ι := ι) l := by
  have hν0 : ∀ j, 0 < ν j := fun j => zero_lt_one.trans (hν j)
  have hpow (w : ℝ) : w ^ ((2 : ℝ) / 2) = w := by rw [div_self two_ne_zero, Real.rpow_one]
  simpa using moment_cluster_baseEk ι hν hkl (f := convTWeight ι (ν k))
    (g := convTWeight ι (ν l)) (by fun_prop) (by fun_prop)
    (fun z => by rw [convTWeight_def, convTWeight_def, norm_neg])
    (moment_tWeight_base ι hν0 k).1 1 (fun i j => by
      have h0 := moment_tWeight_rpow_two_coord ι hν0 l (p := 2) (by linarith [hν0 l])
        (by linarith [hν0 l]) i j
      rw [zetaPQ_two_two (hν0 l), one_mul] at h0; simp_rw [hpow] at h0
      exact ⟨h0.1, by rw [(moment_tWeight_base ι hν0 k).2, one_mul]; exact h0.2⟩)
    (fun j => integrable_bdd_mul_real (by fun_prop) (fun x => by
      rw [abs_of_pos (convTWeight_pos ι (hν0 k) _)]; exact convTWeight_le ι (hν0 k) _)
      (integrable_coord_base ι hν0 (hν k) j))
    ⟨(ν l + Fintype.card (ι l)) / (2 * √(ν l)),
      fun z i => convTWeight_mul_abs_coord_le ι (hν0 l) z i⟩

theorem moment_log_baseEk {ν : κ → ℝ} (hν : ∀ j, 1 < ν j) (k l : κ) :
    let d := if l = k then
      Real.digamma ((ν k + Fintype.card (ι k)) / 2 + 1) - Real.digamma (ν k / 2)
    else Real.digamma ((ν k + Fintype.card (ι k)) / 2) - Real.digamma (ν k / 2)
    Integrable (fun x => (Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / ν k) *
          convTWeight ι (ν l) ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x)) • baseEk ι x l)
        (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) ∧
      ∫ x, (Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / ν k) *
          convTWeight ι (ν l) ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x)) • baseEk ι x l
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) = d • JBlock (ι := ι) l := by
  intro d
  have hν0 : ∀ j, 0 < ν j := fun j => zero_lt_one.trans (hν j)
  have hν' : ∀ j, (0 : WithTop ℝ) < (ν j : WithTop ℝ) := fun j => WithTop.coe_pos.mpr (hν0 j)
  have hL := integral_log_one_add_cluster_norm_sq_div_convTBaseMeasure ι hν' k rfl
  by_cases hlk : l = k
  · subst hlk; dsimp only [d]; simp only [↓reduceIte]
    exact moment_diag_baseEk ι hν l
      (g := fun z => Real.log (1 + ‖z‖ ^ 2 / ν l) * convTWeight ι (ν l) z) (by fun_prop) _
      (fun i j => by
        have hm := integral_convTWeight_mul_log_mul_coord_convTBaseMeasure ι hν' l rfl i j
        have heq : (fun x => (Real.log (1 + ‖(eBlock (ι := ι) l)ᵀ.toEuclideanLin x‖ ^ 2 / ν l) *
                convTWeight ι (ν l) ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x)) *
                ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x i *
                  (eBlock (ι := ι) l)ᵀ.toEuclideanLin x j)) =
            fun x => convTWeight ι (ν l) ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x) *
              Real.log (1 + ‖(eBlock (ι := ι) l)ᵀ.toEuclideanLin x‖ ^ 2 / ν l) *
              ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x i *
                (eBlock (ι := ι) l)ᵀ.toEuclideanLin x j) := by funext x; ring
        rw [heq]; refine ⟨hm.1, hm.2.trans ?_⟩; split_ifs <;> simp)
      ⟨2 * ((ν l + Fintype.card (ι l)) / ν l) * √(ν l),
        fun z i => log_mul_convTWeight_mul_abs_coord_le ι (hν0 l) z i⟩
  · dsimp only [d]; simp only [hlk, ↓reduceIte]
    have hpow (w : ℝ) : w ^ ((2 : ℝ) / 2) = w := by rw [div_self two_ne_zero, Real.rpow_one]
    exact moment_cluster_baseEk ι hν (Ne.symm hlk)
      (f := fun z => Real.log (1 + ‖z‖ ^ 2 / ν k)) (g := convTWeight ι (ν l))
      (by fun_prop) (by fun_prop)
      (fun z => by rw [convTWeight_def, convTWeight_def, norm_neg]) hL.1 _
      (fun i j => by
        have h0 := moment_tWeight_rpow_two_coord ι hν0 l (p := 2) (by linarith [hν0 l])
          (by linarith [hν0 l]) i j
        rw [zetaPQ_two_two (hν0 l), one_mul] at h0; simp_rw [hpow] at h0
        refine ⟨h0.1, ?_⟩; rw [hL.2.1, h0.2]; split_ifs <;> simp)
      (fun j => integrable_log_mul_coord_base ι hν0 (hν k) j)
      ⟨(ν l + Fintype.card (ι l)) / (2 * √(ν l)),
        fun z i => convTWeight_mul_abs_coord_le ι (hν0 l) z i⟩

end MeasureAndMoments

end Papers.arxiv_2404_00864
