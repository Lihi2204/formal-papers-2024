module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Multivariate Mond-Pecaric
   Method with Applications to Hypercomplex Function Sobolev Embedding", arXiv:2405.17203,
   https://arxiv.org/abs/2405.17203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17203.Defs

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Fundamental Multivariate Mond-Pecaric Inequalities (`arXiv:2405.17203v2`)

Fundamental operator-monotone bounds, linear-difference bounds, and power, logarithmic, and
exponential specializations for multivariate functional calculus under weighted unital positive
linear maps.

## Main declarations

- `fundamental_bounds`: upper and lower Loewner bounds for an operator-monotone bivariate lift
  applied to weighted positive-map evaluations and a joint functional calculus term.
- `fundamental_linear_diff`: specialization to the linear difference `F(u, v) = u - α v`.
- `special_g_power`, `special_g_log`, `special_g_exp`: specializations of the linear-difference
  bounds to power, logarithmic, and exponential functionals of nonnegative linear combinations of
  averaged operators.
- `fundamental_nonvacuity_witness`: concrete nontrivial realization on `EuclideanSpace ℂ (Fin 2)`
  with non-scalar commuting diagonal operators and nontrivial probability weights.

## Source correspondence

Formalizes Section 3 of `MultivariateMP_Linear_v2.tex`
(`arXiv:2405.17203v2`):
- `thm: main 2.3`: `fundamental_bounds` and `fundamental_nonvacuity_witness`.
- `thm:main 2.4`: `fundamental_linear_diff`.
- `cor: special cases of g func` (Parts I--III): `special_g_power`, `special_g_log`,
  `special_g_exp`.

Note: Includes pairwise commutativity (`hA_comm`, `hB_comm`), domain-positivity guards
(`hq_pos`, `hβ_pos`) in `special_g_power` and `special_g_log`, and the lower-bound proof using the
lower affine envelope coefficients `a_i, b` (see `README.md#formalization-notes` and
`Counterexamples.lean`).
-/

public section

namespace Papers.arxiv_2405_17203

section FundamentalTheorems

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Fundamental multivariate Mond-Pecaric upper and lower bounds for a bivariate operator lift
`F_op` that is operator-monotone in its first argument and agrees with the scalar function `F`
on the affine envelope elements of the averaged operators. -/
theorem fundamental_bounds {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)}
    (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ}
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))}
    (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    {f g : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (box m M))
    {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d)
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂))
    (F_op : (K →L[ℂ] K) → (K →L[ℂ] K) → (K →L[ℂ] K))
    (F : ℝ → ℝ → ℝ)
    (hF_mono : ∀ ⦃u₁ u₂ v : K →L[ℂ] K⦄,
      IsSelfAdjoint u₁ → IsSelfAdjoint u₂ → IsSelfAdjoint v → u₁ ≤ u₂ → F_op u₁ v ≤ F_op u₂ v)
    (hF_compat_hi :
      F_op ((∑ i, c i • avgOp A Φ w i) + d • (1 : K →L[ℂ] K))
          (CStarAlgebra.jointCfc g (avgOp A Φ w)) =
        CStarAlgebra.jointCfc (fun x ↦ F ((∑ i, c i * x i) + d) (g x)) (avgOp A Φ w))
    (hF_compat_lo :
      F_op ((∑ i, a i • avgOp A Φ w i) + b • (1 : K →L[ℂ] K))
          (CStarAlgebra.jointCfc g (avgOp A Φ w)) =
        CStarAlgebra.jointCfc (fun x ↦ F ((∑ i, a i * x i) + b) (g x)) (avgOp A Φ w))
    (hF_cont_hi : ContinuousOn (fun x ↦ F ((∑ i, c i * x i) + d) (g x)) (box m M))
    (hF_cont_lo : ContinuousOn (fun x ↦ F ((∑ i, a i * x i) + b) (g x)) (box m M)) :
    F_op (avgEval f A Φ w) (CStarAlgebra.jointCfc g (avgOp A Φ w)) ≤
        boxMax (fun x ↦ F ((∑ i, c i * x i) + d) (g x)) m M • (1 : K →L[ℂ] K) ∧
      boxMin (fun x ↦ F ((∑ i, a i * x i) + b) (g x)) m M • (1 : K →L[ℂ] K) ≤
        F_op (avgEval f A Φ w) (CStarAlgebra.jointCfc g (avgOp A Φ w)) := by
  have hB_sa : ∀ i, IsSelfAdjoint (avgOp A Φ w i) := isSelfAdjoint_avgOp hA_sa Φ w
  have hsp : CStarAlgebra.jointSpectrum (avgOp A Φ w) ⊆ box m M :=
    jointSpectrum_avgOp_subset_box hA_sa hA_spec hΦ hw
  have hbounds := avgEval_bounds hA_sa hA_comm hA_spec hΦ hw hf_cont hf_bounds
  have hsa_eval : IsSelfAdjoint (avgEval f A Φ w) := isSelfAdjoint_avgEval f A Φ w
  have hsa_g : IsSelfAdjoint (CStarAlgebra.jointCfc g (avgOp A Φ w)) :=
    CStarAlgebra.isSelfAdjoint_jointCfc g (avgOp A Φ w)
  have hsa_hi : IsSelfAdjoint ((∑ i, c i • avgOp A Φ w i) + d • (1 : K →L[ℂ] K)) := by
    rw [← jointCfc_affine_eval c d hB_sa hB_comm]
    exact CStarAlgebra.isSelfAdjoint_jointCfc _ _
  have hsa_lo : IsSelfAdjoint ((∑ i, a i • avgOp A Φ w i) + b • (1 : K →L[ℂ] K)) := by
    rw [← jointCfc_affine_eval a b hB_sa hB_comm]
    exact CStarAlgebra.isSelfAdjoint_jointCfc _ _
  have hub : F_op (avgEval f A Φ w) (CStarAlgebra.jointCfc g (avgOp A Φ w)) ≤
      boxMax (fun x ↦ F ((∑ i, c i * x i) + d) (g x)) m M • (1 : K →L[ℂ] K) := by
    refine le_trans (hF_mono hsa_eval hsa_hi hsa_g hbounds.2) ?_
    rw [hF_compat_hi]
    exact CStarAlgebra.jointCfc_le_smul_one hB_sa hB_comm (hF_cont_hi.mono hsp)
      fun x hx ↦ le_boxMax hF_cont_hi (hsp hx)
  have hlb : boxMin (fun x ↦ F ((∑ i, a i * x i) + b) (g x)) m M • (1 : K →L[ℂ] K) ≤
      F_op (avgEval f A Φ w) (CStarAlgebra.jointCfc g (avgOp A Φ w)) := by
    refine le_trans ?_ (hF_mono hsa_lo hsa_eval hsa_g hbounds.1)
    rw [hF_compat_lo]
    exact CStarAlgebra.smul_one_le_jointCfc hB_sa hB_comm (hF_cont_lo.mono hsp)
      fun x hx ↦ boxMin_le hF_cont_lo (hsp hx)
  exact ⟨hub, hlb⟩

/-- Fundamental linear-difference bounds obtained by taking `F(u, v) = u - α v` in
`fundamental_bounds`. -/
theorem fundamental_linear_diff {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)}
    (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ}
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))}
    (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    {f g : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (box m M))
    (hg_cont : ContinuousOn g (box m M))
    {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d)
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂))
    (α : ℝ) :
    avgEval f A Φ w ≤
        α • CStarAlgebra.jointCfc g (avgOp A Φ w) +
          boxMax (fun x ↦ (∑ i, c i * x i) + d - α * g x) m M • (1 : K →L[ℂ] K) ∧
      α • CStarAlgebra.jointCfc g (avgOp A Φ w) +
          boxMin (fun x ↦ (∑ i, a i * x i) + b - α * g x) m M • (1 : K →L[ℂ] K) ≤
        avgEval f A Φ w := by
  have hB_sa : ∀ i, IsSelfAdjoint (avgOp A Φ w i) := isSelfAdjoint_avgOp hA_sa Φ w
  have hsp : CStarAlgebra.jointSpectrum (avgOp A Φ w) ⊆ box m M :=
    jointSpectrum_avgOp_subset_box hA_sa hA_spec hΦ hw
  have hcont_lin : ∀ coeff : Fin n → ℝ, ∀ const : ℝ,
      ContinuousOn (fun x : Fin n → ℝ ↦ (∑ i, coeff i * x i) + const) (box m M) :=
    fun coeff _ ↦ (continuousOn_linear_sum coeff (box m M)).add continuousOn_const
  have hcont_smul :
      ContinuousOn (fun x : Fin n → ℝ ↦ α * g x) (CStarAlgebra.jointSpectrum (avgOp A Φ w)) :=
    continuousOn_const.mul (hg_cont.mono hsp)
  have hcompat : ∀ coeff : Fin n → ℝ, ∀ const : ℝ,
      ((∑ i, coeff i • avgOp A Φ w i) + const • (1 : K →L[ℂ] K)) -
          α • CStarAlgebra.jointCfc g (avgOp A Φ w) =
        CStarAlgebra.jointCfc (fun x ↦ (∑ i, coeff i * x i) + const - α * g x)
          (avgOp A Φ w) := by
    intro coeff const
    rw [← jointCfc_affine_eval coeff const hB_sa hB_comm,
      ← CStarAlgebra.jointCfc_smul α hB_sa hB_comm (hg_cont.mono hsp)]
    exact (CStarAlgebra.jointCfc_sub hB_sa hB_comm ((hcont_lin coeff const).mono hsp)
      hcont_smul).symm
  have hfund := fundamental_bounds hA_sa hA_comm hA_spec hΦ hw hf_cont hf_bounds
    hB_comm (fun u v ↦ u - α • v) (fun u v ↦ u - α * v)
    (by intro _ _ _ _ _ _ huv; exact sub_le_sub_right huv _) (hcompat c d) (hcompat a b)
    ((hcont_lin c d).sub (continuousOn_const.mul hg_cont))
    ((hcont_lin a b).sub (continuousOn_const.mul hg_cont))
  exact ⟨sub_le_iff_le_add'.mp hfund.1, le_sub_iff_add_le'.mp hfund.2⟩

/-- Specialization of `fundamental_linear_diff` to power functionals `g(x) = (∑ β_i x_i) ^ q`,
assuming either `0 ≤ q` or strict positivity `0 < ∑ β_i x_i` on `box m M`. -/
theorem special_g_power {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)}
    (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ}
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))}
    (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (box m M))
    {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d)
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂))
    (α : ℝ) (β : Fin n → ℝ) (hβ : ∀ i, 0 ≤ β i) (hm_nonneg : ∀ i, 0 ≤ m i) (q : ℝ)
    (hq_pos : 0 ≤ q ∨ ∀ x ∈ box m M, 0 < ∑ i, β i * x i) :
    avgEval f A Φ w ≤
        α • (∑ i, β i • avgOp A Φ w i) ^ q +
          boxMax (fun x ↦ (∑ i, c i * x i) + d - α * (∑ i, β i * x i) ^ q) m M •
            (1 : K →L[ℂ] K) ∧
      α • (∑ i, β i • avgOp A Φ w i) ^ q +
          boxMin (fun x ↦ (∑ i, a i * x i) + b - α * (∑ i, β i * x i) ^ q) m M •
            (1 : K →L[ℂ] K) ≤
        avgEval f A Φ w := by
  have hB_sa : ∀ i, IsSelfAdjoint (avgOp A Φ w i) := isSelfAdjoint_avgOp hA_sa Φ w
  have hsp : CStarAlgebra.jointSpectrum (avgOp A Φ w) ⊆ box m M :=
    jointSpectrum_avgOp_subset_box hA_sa hA_spec hΦ hw
  have hg_cont : ContinuousOn (fun x : Fin n → ℝ ↦ (∑ i, β i * x i) ^ q) (box m M) :=
    continuousOn_rpow_linear_sum β q hq_pos
  have hrpow_eq : (∑ i, β i • avgOp A Φ w i) ^ q =
      CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ (∑ i, β i * x i) ^ q) (avgOp A Φ w) := by
    rcases hq_pos with hq | hpos
    · refine rpow_jointCfc_linear_sum_of_nonneg β hq hB_sa hB_comm fun x hx ↦ ?_
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hxi : m i ≤ x i := ((mem_box_iff m M x).mp (hsp hx) i).1
      exact mul_nonneg (hβ i) ((hm_nonneg i).trans hxi)
    · exact rpow_jointCfc_linear_sum β q hB_sa hB_comm fun x hx ↦ hpos x (hsp hx)
  simpa only [hrpow_eq] using
    fundamental_linear_diff hA_sa hA_comm hA_spec hΦ hw hf_cont hg_cont hf_bounds hB_comm α

/-- Specialization of `fundamental_linear_diff` to logarithmic functionals
`g(x) = Real.log (∑ β_i x_i)` on a strictly positive box with `∃ i, 0 < β i`. -/
theorem special_g_log {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)}
    (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ}
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))}
    (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (box m M))
    {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d)
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂))
    (α : ℝ) (β : Fin n → ℝ) (hβ : ∀ i, 0 ≤ β i) (hm_pos : ∀ i, 0 < m i)
    (hβ_pos : ∃ i, 0 < β i) :
    avgEval f A Φ w ≤
        α • CFC.log (∑ i, β i • avgOp A Φ w i) +
          boxMax (fun x ↦ (∑ i, c i * x i) + d - α * Real.log (∑ i, β i * x i)) m M •
            (1 : K →L[ℂ] K) ∧
      α • CFC.log (∑ i, β i • avgOp A Φ w i) +
          boxMin (fun x ↦ (∑ i, a i * x i) + b - α * Real.log (∑ i, β i * x i)) m M •
            (1 : K →L[ℂ] K) ≤
        avgEval f A Φ w := by
  have hB_sa : ∀ i, IsSelfAdjoint (avgOp A Φ w i) := isSelfAdjoint_avgOp hA_sa Φ w
  have hsp : CStarAlgebra.jointSpectrum (avgOp A Φ w) ⊆ box m M :=
    jointSpectrum_avgOp_subset_box hA_sa hA_spec hΦ hw
  have hpos : ∀ x ∈ box m M, 0 < ∑ i, β i * x i :=
    fun x hx ↦ pos_linear_sum_of_exists_pos hβ hm_pos hβ_pos hx
  have hg_cont : ContinuousOn (fun x : Fin n → ℝ ↦ Real.log (∑ i, β i * x i)) (box m M) :=
    continuousOn_log_linear_sum β hpos
  have hlog_eq : CFC.log (∑ i, β i • avgOp A Φ w i) =
      CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ Real.log (∑ i, β i * x i)) (avgOp A Φ w) :=
    cfcLog_jointCfc_linear_sum β hB_sa hB_comm fun x hx ↦ hpos x (hsp hx)
  simpa only [hlog_eq] using
    fundamental_linear_diff hA_sa hA_comm hA_spec hΦ hw hf_cont hg_cont hf_bounds hB_comm α

/-- Specialization of `fundamental_linear_diff` to exponential functionals
`g(x) = Real.exp (∑ β_i x_i)`. -/
theorem special_g_exp {n : ℕ} {k : Fin n → ℕ}
    {A : (i : Fin n) → Fin (k i) → (H →L[ℂ] H)}
    (hA_sa : ∀ i l, IsSelfAdjoint (A i l))
    (hA_comm : ∀ j : (i : Fin n) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)))
    {m M : Fin n → ℝ}
    (hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i))
    {Φ : ((i : Fin n) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K))}
    (hΦ : ∀ j, Φ j 1 = 1)
    {w : (i : Fin n) → Fin (k i) → ℝ} (hw : ∀ i, IsProbVec (w i))
    {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (box m M))
    {a c : Fin n → ℝ} {b d : ℝ}
    (hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d)
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂))
    (α : ℝ) (β : Fin n → ℝ) :
    avgEval f A Φ w ≤
        α • NormedSpace.exp (∑ i, β i • avgOp A Φ w i) +
          boxMax (fun x ↦ (∑ i, c i * x i) + d - α * Real.exp (∑ i, β i * x i)) m M •
            (1 : K →L[ℂ] K) ∧
      α • NormedSpace.exp (∑ i, β i • avgOp A Φ w i) +
          boxMin (fun x ↦ (∑ i, a i * x i) + b - α * Real.exp (∑ i, β i * x i)) m M •
            (1 : K →L[ℂ] K) ≤
        avgEval f A Φ w := by
  have hB_sa : ∀ i, IsSelfAdjoint (avgOp A Φ w i) := isSelfAdjoint_avgOp hA_sa Φ w
  have hg_cont : ContinuousOn (fun x : Fin n → ℝ ↦ Real.exp (∑ i, β i * x i)) (box m M) :=
    continuousOn_exp_linear_sum β (box m M)
  have hexp_eq : NormedSpace.exp (∑ i, β i • avgOp A Φ w i) =
      CStarAlgebra.jointCfc (fun x : Fin n → ℝ ↦ Real.exp (∑ i, β i * x i)) (avgOp A Φ w) :=
    exp_jointCfc_linear_sum β hB_sa hB_comm
  simpa only [hexp_eq] using
    fundamental_linear_diff hA_sa hA_comm hA_spec hΦ hw hf_cont hg_cont hf_bounds hB_comm α

end FundamentalTheorems

section NonVacuity

private noncomputable def diagFinTwoC (d₀ d₁ : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![(d₀ : ℂ) * x 0, (d₁ : ℂ) * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma diagFinTwoC_apply (d₀ d₁ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagFinTwoC d₀ d₁ x = WithLp.toLp 2 ![(d₀ : ℂ) * x 0, (d₁ : ℂ) * x 1] := rfl

private lemma isSelfAdjoint_diagFinTwoC (d₀ d₁ : ℝ) :
    IsSelfAdjoint (diagFinTwoC d₀ d₁) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, diagFinTwoC_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
    map_mul, Complex.conj_ofReal]
  ring

private lemma commute_diagFinTwoC (d₀ d₁ e₀ e₁ : ℝ) :
    Commute (diagFinTwoC d₀ d₁) (diagFinTwoC e₀ e₁) := by
  ext x i
  fin_cases i <;> simp [ContinuousLinearMap.mul_def, diagFinTwoC_apply, mul_left_comm]

private lemma re_mul_ofReal_mul_conj_nonneg (z : ℂ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ RCLike.re (z * ((d : ℂ) * starRingEnd ℂ z)) := by
  have hsq : (z * ((d : ℂ) * starRingEnd ℂ z)).re = d * (z.re ^ 2 + z.im ^ 2) := by
    simp; ring
  change 0 ≤ (z * ((d : ℂ) * starRingEnd ℂ z)).re
  rw [hsq]
  positivity

private lemma diagFinTwoC_nonneg {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    0 ≤ diagFinTwoC d₀ d₁ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_diagFinTwoC d₀ d₁, fun x ↦ ?_⟩
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, diagFinTwoC_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
    map_mul, Complex.conj_ofReal, map_add]
  exact add_nonneg (re_mul_ofReal_mul_conj_nonneg _ hd₀) (re_mul_ofReal_mul_conj_nonneg _ hd₁)

private lemma spectrum_diagFinTwoC_subset_Icc {d₀ d₁ m M : ℝ}
    (hd₀ : m ≤ d₀ ∧ d₀ ≤ M) (hd₁ : m ≤ d₁ ∧ d₁ ≤ M) :
    spectrum ℝ (diagFinTwoC d₀ d₁) ⊆ Set.Icc m M := by
  rw [← ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
    (isSelfAdjoint_diagFinTwoC d₀ d₁) m M]
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
    have hdiff : diagFinTwoC d₀ d₁ - m • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) =
        diagFinTwoC (d₀ - m) (d₁ - m) := by
      ext x i
      fin_cases i <;> simp [diagFinTwoC_apply] <;> ring
    rw [hdiff]
    exact diagFinTwoC_nonneg (sub_nonneg.mpr hd₀.1) (sub_nonneg.mpr hd₁.1)
  · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
    have hdiff : M • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) - diagFinTwoC d₀ d₁ =
        diagFinTwoC (M - d₀) (M - d₁) := by
      ext x i
      fin_cases i <;> simp [diagFinTwoC_apply] <;> ring
    rw [hdiff]
    exact diagFinTwoC_nonneg (sub_nonneg.mpr hd₀.2) (sub_nonneg.mpr hd₁.2)

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` showing the hypotheses of
`fundamental_bounds` and `fundamental_linear_diff` are jointly satisfiable by non-scalar commuting
diagonal operators, nontrivial probability weights, and a nonlinear continuous function `f`. -/
theorem fundamental_nonvacuity_witness :
    ∃ (k : Fin 2 → ℕ) (hk : ∀ i, 0 < k i)
      (A : (i : Fin 2) → Fin (k i) →
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (Φ : ((i : Fin 2) → Fin (k i)) →
        ((EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₚ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))))
      (w : (i : Fin 2) → Fin (k i) → ℝ)
      (m M : Fin 2 → ℝ) (f g : (Fin 2 → ℝ) → ℝ) (a c : Fin 2 → ℝ) (b d : ℝ),
      (∀ i l, IsSelfAdjoint (A i l)) ∧
      (∀ j : (i : Fin 2) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂))) ∧
      (∀ i, m i < M i) ∧
      (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i)) ∧
      (∀ j, Φ j 1 = 1) ∧
      (∀ i, IsProbVec (w i)) ∧
      ContinuousOn f (box m M) ∧
      ContinuousOn g (box m M) ∧
      (∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d) ∧
      (∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) ∧
      (∀ r : ℝ, A 0 ⟨0, hk 0⟩ ≠ r • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _)) ∧
      (avgEval f A Φ w - CStarAlgebra.jointCfc g (avgOp A Φ w) ≤
          boxMax (fun x ↦ (∑ i, c i * x i) + d - g x) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ∧
        boxMin (fun x ↦ (∑ i, a i * x i) + b - g x) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ≤
          avgEval f A Φ w - CStarAlgebra.jointCfc g (avgOp A Φ w)) ∧
      (avgEval f A Φ w ≤
          (1 : ℝ) • CStarAlgebra.jointCfc g (avgOp A Φ w) +
            boxMax (fun x ↦ (∑ i, c i * x i) + d - 1 * g x) m M •
              (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ∧
        (1 : ℝ) • CStarAlgebra.jointCfc g (avgOp A Φ w) +
            boxMin (fun x ↦ (∑ i, a i * x i) + b - 1 * g x) m M •
              (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ≤
          avgEval f A Φ w) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let k : Fin 2 → ℕ := fun _ ↦ 2
  have hk : ∀ i, 0 < k i := fun _ ↦ by norm_num [k]
  let A : (i : Fin 2) → Fin (k i) → (E →L[ℂ] E) := fun i l ↦
    if i = 0 then (if l = 0 then diagFinTwoC 1 2 else diagFinTwoC (3 / 2) (3 / 2))
    else (if l = 0 then diagFinTwoC (5 / 4) (7 / 4) else diagFinTwoC (3 / 2) (5 / 4))
  let Φ : ((i : Fin 2) → Fin (k i)) → ((E →L[ℂ] E) →ₚ[ℂ] (E →L[ℂ] E)) :=
    fun _ ↦ PositiveLinearMap.id ℂ (E →L[ℂ] E)
  let w : (i : Fin 2) → Fin (k i) → ℝ := fun i ↦
    if i = 0 then ![1 / 2, 1 / 2] else ![1 / 3, 2 / 3]
  let m : Fin 2 → ℝ := ![1, 1]
  let M : Fin 2 → ℝ := ![2, 2]
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 + x 1
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.exp (x 0 + x 1)
  let a : Fin 2 → ℝ := ![2, 1]
  let c : Fin 2 → ℝ := ![3, 1]
  let b : ℝ := -1
  let d : ℝ := -2
  have hA_sa : ∀ i l, IsSelfAdjoint (A i l) := by
    intro i l
    fin_cases i <;> fin_cases l <;> exact isSelfAdjoint_diagFinTwoC _ _
  have hA_diag : ∀ i l, ∃ d₀ d₁, A i l = diagFinTwoC d₀ d₁ := by
    intro i l
    fin_cases i <;> fin_cases l
    · exact ⟨1, 2, rfl⟩
    · exact ⟨3 / 2, 3 / 2, rfl⟩
    · exact ⟨5 / 4, 7 / 4, rfl⟩
    · exact ⟨3 / 2, 5 / 4, rfl⟩
  have hA_comm : ∀ j : (i : Fin 2) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)) := by
    intro j i₁ i₂
    obtain ⟨d₀, d₁, hd⟩ := hA_diag i₁ (j i₁)
    obtain ⟨e₀, e₁, he⟩ := hA_diag i₂ (j i₂)
    rw [hd, he]
    exact commute_diagFinTwoC d₀ d₁ e₀ e₁
  have hmM : ∀ i, m i < M i := by intro i; fin_cases i <;> norm_num [m, M]
  have hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i) := by
    intro i l
    fin_cases i <;> fin_cases l <;>
      exact spectrum_diagFinTwoC_subset_Icc (by norm_num [m, M]) (by norm_num [m, M])
  have hΦ : ∀ j, Φ j 1 = 1 := fun _ ↦ rfl
  have hw : ∀ i, IsProbVec (w i) := by
    intro i
    rw [isProbVec_iff]
    fin_cases i
    · refine ⟨fun l ↦ by fin_cases l <;> norm_num [w], ?_⟩
      dsimp only [w]
      rw [Fin.sum_univ_two]
      split_ifs <;> norm_num
    · refine ⟨fun l ↦ by fin_cases l <;> norm_num [w], ?_⟩
      dsimp only [w]
      rw [Fin.sum_univ_two]
      split_ifs <;> norm_num
  have hf_cont : ContinuousOn f (box m M) :=
    ((continuous_apply 0).pow 2).add (continuous_apply 1) |>.continuousOn
  have hg_cont : ContinuousOn g (box m M) :=
    Real.continuous_exp.continuousOn.comp
      (((continuous_apply 0).add (continuous_apply 1)).continuousOn) fun _ _ ↦ Set.mem_univ _
  have hf_bounds : ∀ x ∈ box m M, (∑ i, a i * x i) + b ≤ f x ∧ f x ≤ (∑ i, c i * x i) + d := by
    intro x hx
    have hx0 := (mem_box_iff m M x).mp hx 0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, f, a, b, c, d, m, M]
      at hx0 ⊢
    constructor <;> nlinarith [hx0.1, hx0.2]
  have hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂) := by
    intro i₁ i₂
    simp only [avgOp_apply]
    refine Commute.sum_left _ _ _ fun j₁ _ ↦ Commute.sum_right _ _ _ fun j₂ _ ↦ ?_
    obtain ⟨d₀, d₁, hd⟩ := hA_diag i₁ (j₁ i₁)
    obtain ⟨e₀, e₁, he⟩ := hA_diag i₂ (j₂ i₂)
    simp only [Φ, PositiveLinearMap.id_apply, hd, he, ← Complex.coe_smul]
    exact Commute.smul_right (Commute.smul_left (commute_diagFinTwoC d₀ d₁ e₀ e₁) _) _
  have hnonscalar : ∀ r : ℝ, A 0 ⟨0, hk 0⟩ ≠ r • (1 : E →L[ℂ] E) := by
    intro r hr
    let e₀ : E := WithLp.toLp 2 ![(1 : ℂ), 0]
    let e₁ : E := WithLp.toLp 2 ![0, (1 : ℂ)]
    have he₀ : e₀ ≠ 0 := fun h ↦ by
      have hz := congrArg (fun v : E ↦ v 0) h
      simp [e₀] at hz
    have he₁ : e₁ ≠ 0 := fun h ↦ by
      have hz := congrArg (fun v : E ↦ v 1) h
      simp [e₁] at hz
    have hA00 : A 0 ⟨0, hk 0⟩ = diagFinTwoC 1 2 := rfl
    have h0 : (1 : ℝ) • e₀ = r • e₀ := by
      have h := DFunLike.congr_fun (hA00.symm.trans hr) e₀
      have hl : diagFinTwoC 1 2 e₀ = (1 : ℝ) • e₀ := by
        ext i; fin_cases i <;> simp [diagFinTwoC_apply, e₀]
      rwa [hl, smul_apply, one_apply_eq_self] at h
    have hr1 : r = 1 := (smul_left_injective ℝ he₀ h0).symm
    have h1 := congrArg (fun v : E ↦ v 1) (DFunLike.congr_fun (hA00.symm.trans hr) e₁)
    dsimp only [E] at h1
    rw [hr1, one_smul, one_apply_eq_self, diagFinTwoC_apply] at h1
    simp [e₁] at h1
  have hB_sa := isSelfAdjoint_avgOp hA_sa Φ w
  have hsp := jointSpectrum_avgOp_subset_box hA_sa hA_spec hΦ hw
  have hcont_hi : ContinuousOn (fun x ↦ (∑ i, c i * x i) + d - g x) (box m M) :=
    ((continuousOn_linear_sum c (box m M)).add continuousOn_const).sub hg_cont
  have hcont_lo : ContinuousOn (fun x ↦ (∑ i, a i * x i) + b - g x) (box m M) :=
    ((continuousOn_linear_sum a (box m M)).add continuousOn_const).sub hg_cont
  have hcompat : ∀ coeff : Fin 2 → ℝ, ∀ const : ℝ,
      ((∑ i, coeff i • avgOp A Φ w i) + const • (1 : E →L[ℂ] E)) -
          CStarAlgebra.jointCfc g (avgOp A Φ w) =
        CStarAlgebra.jointCfc (fun x ↦ (∑ i, coeff i * x i) + const - g x) (avgOp A Φ w) := by
    intro coeff const
    rw [← jointCfc_affine_eval coeff const hB_sa hB_comm]
    exact (CStarAlgebra.jointCfc_sub hB_sa hB_comm
      (((continuousOn_linear_sum coeff (box m M)).add continuousOn_const).mono hsp)
      (hg_cont.mono hsp)).symm
  refine ⟨k, hk, A, Φ, w, m, M, f, g, a, c, b, d, hA_sa, hA_comm, hmM, hA_spec, hΦ, hw,
    hf_cont, hg_cont, hf_bounds, hB_comm, hnonscalar, ?_, ?_⟩
  · exact fundamental_bounds hA_sa hA_comm hA_spec hΦ hw hf_cont hf_bounds hB_comm
      (fun u v ↦ u - v) (fun u v ↦ u - v)
      (by intro _ _ _ _ _ _ huv; exact sub_le_sub_right huv _)
      (hcompat c d) (hcompat a b) hcont_hi hcont_lo
  · exact fundamental_linear_diff hA_sa hA_comm hA_spec hΦ hw hf_cont hg_cont hf_bounds
      hB_comm 1

end NonVacuity

end Papers.arxiv_2405_17203
