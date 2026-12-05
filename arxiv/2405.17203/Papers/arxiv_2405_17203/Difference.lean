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

public import Papers.arxiv_2405_17203.Fundamental

/-!
# Difference-Type Multivariate Mond-Pecaric Inequalities (`arXiv:2405.17203v2`)

Difference-kind upper and lower operator bounds obtained from `fundamental_linear_diff` with
unit weight (`α = 1`), together with power, logarithmic, and exponential specializations and a
concrete non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `diff_bound`: general difference-type upper and lower bounds for `avgEval f A Φ w - jointCfc g`.
- `diff_power`: power specialization without extraneous scalar coordinate factors inside the
  operator argument, guarded for nonpositive exponents.
- `diff_log`: logarithmic specialization on strictly positive hyperrectangles.
- `diff_exp`: exponential specialization.
- `diff_nonvacuity_witness`: concrete nontrivial realization on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

Formalizes Section 5 ("Difference Kind") of
`MultivariateMP_Linear_v2.tex` (`arXiv:2405.17203v2`):
- `thm: cor 2.15`: `diff_bound` and `diff_nonvacuity_witness`.
- `cor: 2.17 ext` (Parts I--III): `diff_power`, `diff_log`, `diff_exp`.

Note: Includes pairwise commutativity (`hA_comm`, `hB_comm`), domain-positivity guards
(`hq_pos`, `hβ_pos`), and the amended operator sums in `diff_power`, `diff_log`, and `diff_exp`
omitting the extraneous coordinate factor `x_i` (see `README.md#formalization-notes` and
`Counterexamples.lean`).
-/

public section

namespace Papers.arxiv_2405_17203

section DifferenceTheorems

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Difference-kind multivariate Mond-Pecaric upper and lower bounds obtained by setting `α = 1`
in `fundamental_linear_diff`. -/
theorem diff_bound {n : ℕ} {k : Fin n → ℕ}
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
    (hB_comm : ∀ i₁ i₂, Commute (avgOp A Φ w i₁) (avgOp A Φ w i₂)) :
    avgEval f A Φ w - CStarAlgebra.jointCfc g (avgOp A Φ w) ≤
        boxMax (fun x ↦ (∑ i, c i * x i) + d - g x) m M • (1 : K →L[ℂ] K) ∧
      boxMin (fun x ↦ (∑ i, a i * x i) + b - g x) m M • (1 : K →L[ℂ] K) ≤
        avgEval f A Φ w - CStarAlgebra.jointCfc g (avgOp A Φ w) := by
  obtain ⟨hub, hlb⟩ := fundamental_linear_diff hA_sa hA_comm hA_spec hΦ hw hf_cont hg_cont
    hf_bounds hB_comm 1
  simp only [one_smul, one_mul] at hub hlb
  exact ⟨sub_le_iff_le_add'.mpr hub, le_sub_iff_add_le'.mpr hlb⟩

/-- Difference-kind specialization to power functionals `g(x) = (∑ β_i x_i) ^ q`, assuming
either `0 ≤ q` or strict positivity `0 < ∑ β_i x_i` on `box m M`. -/
theorem diff_power {n : ℕ} {k : Fin n → ℕ}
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
    (β : Fin n → ℝ) (hβ : ∀ i, 0 ≤ β i) (hm_nonneg : ∀ i, 0 ≤ m i) (q : ℝ)
    (hq_pos : 0 ≤ q ∨ ∀ x ∈ box m M, 0 < ∑ i, β i * x i) :
    avgEval f A Φ w - (∑ i, β i • avgOp A Φ w i) ^ q ≤
        boxMax (fun x ↦ (∑ i, c i * x i) + d - (∑ i, β i * x i) ^ q) m M •
          (1 : K →L[ℂ] K) ∧
      boxMin (fun x ↦ (∑ i, a i * x i) + b - (∑ i, β i * x i) ^ q) m M •
          (1 : K →L[ℂ] K) ≤
        avgEval f A Φ w - (∑ i, β i • avgOp A Φ w i) ^ q := by
  obtain ⟨hub, hlb⟩ := special_g_power hA_sa hA_comm hA_spec hΦ hw hf_cont hf_bounds hB_comm
    1 β hβ hm_nonneg q hq_pos
  simp only [one_smul, one_mul] at hub hlb
  exact ⟨sub_le_iff_le_add'.mpr hub, le_sub_iff_add_le'.mpr hlb⟩

/-- Difference-kind specialization to logarithmic functionals `g(x) = Real.log (∑ β_i x_i)` on
a strictly positive hyperrectangle with `∃ i, 0 < β i`. -/
theorem diff_log {n : ℕ} {k : Fin n → ℕ}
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
    (β : Fin n → ℝ) (hβ : ∀ i, 0 ≤ β i) (hm_pos : ∀ i, 0 < m i) (hβ_pos : ∃ i, 0 < β i) :
    avgEval f A Φ w - CFC.log (∑ i, β i • avgOp A Φ w i) ≤
        boxMax (fun x ↦ (∑ i, c i * x i) + d - Real.log (∑ i, β i * x i)) m M •
          (1 : K →L[ℂ] K) ∧
      boxMin (fun x ↦ (∑ i, a i * x i) + b - Real.log (∑ i, β i * x i)) m M •
          (1 : K →L[ℂ] K) ≤
        avgEval f A Φ w - CFC.log (∑ i, β i • avgOp A Φ w i) := by
  obtain ⟨hub, hlb⟩ := special_g_log hA_sa hA_comm hA_spec hΦ hw hf_cont hf_bounds hB_comm
    1 β hβ hm_pos hβ_pos
  simp only [one_smul, one_mul] at hub hlb
  exact ⟨sub_le_iff_le_add'.mpr hub, le_sub_iff_add_le'.mpr hlb⟩

/-- Difference-kind specialization to exponential functionals `g(x) = Real.exp (∑ β_i x_i)`. -/
theorem diff_exp {n : ℕ} {k : Fin n → ℕ}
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
    (β : Fin n → ℝ) :
    avgEval f A Φ w - NormedSpace.exp (∑ i, β i • avgOp A Φ w i) ≤
        boxMax (fun x ↦ (∑ i, c i * x i) + d - Real.exp (∑ i, β i * x i)) m M •
          (1 : K →L[ℂ] K) ∧
      boxMin (fun x ↦ (∑ i, a i * x i) + b - Real.exp (∑ i, β i * x i)) m M •
          (1 : K →L[ℂ] K) ≤
        avgEval f A Φ w - NormedSpace.exp (∑ i, β i • avgOp A Φ w i) := by
  obtain ⟨hub, hlb⟩ := special_g_exp hA_sa hA_comm hA_spec hΦ hw hf_cont hf_bounds hB_comm
    1 β
  simp only [one_smul, one_mul] at hub hlb
  exact ⟨sub_le_iff_le_add'.mpr hub, le_sub_iff_add_le'.mpr hlb⟩

end DifferenceTheorems

section NonVacuity

private noncomputable def diagOp2 (d₀ d₁ : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![(d₀ : ℂ) * x 0, (d₁ : ℂ) * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma diagOp2_apply (d₀ d₁ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagOp2 d₀ d₁ x = WithLp.toLp 2 ![(d₀ : ℂ) * x 0, (d₁ : ℂ) * x 1] := rfl

private lemma isSelfAdjoint_diagOp2 (d₀ d₁ : ℝ) : IsSelfAdjoint (diagOp2 d₀ d₁) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, diagOp2_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
    map_mul, Complex.conj_ofReal]
  ring

private lemma commute_diagOp2 (d₀ d₁ e₀ e₁ : ℝ) :
    Commute (diagOp2 d₀ d₁) (diagOp2 e₀ e₁) := by
  ext x i
  fin_cases i <;> simp [ContinuousLinearMap.mul_def, diagOp2_apply, mul_left_comm]

private lemma re_mul_ofReal_mul_conj_nonneg (z : ℂ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ RCLike.re (z * ((d : ℂ) * starRingEnd ℂ z)) := by
  have hsq : (z * ((d : ℂ) * starRingEnd ℂ z)).re = d * (z.re ^ 2 + z.im ^ 2) := by
    simp; ring
  change 0 ≤ (z * ((d : ℂ) * starRingEnd ℂ z)).re
  rw [hsq]
  positivity

private lemma diagOp2_nonneg {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    0 ≤ diagOp2 d₀ d₁ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_diagOp2 d₀ d₁, fun x ↦ ?_⟩
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, diagOp2_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
    map_mul, Complex.conj_ofReal, map_add]
  exact add_nonneg (re_mul_ofReal_mul_conj_nonneg _ hd₀) (re_mul_ofReal_mul_conj_nonneg _ hd₁)

private lemma spectrum_diagOp2_subset_Icc {d₀ d₁ m M : ℝ}
    (hd₀ : m ≤ d₀ ∧ d₀ ≤ M) (hd₁ : m ≤ d₁ ∧ d₁ ≤ M) :
    spectrum ℝ (diagOp2 d₀ d₁) ⊆ Set.Icc m M := by
  rw [← ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
    (isSelfAdjoint_diagOp2 d₀ d₁) m M]
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
    have hdiff : diagOp2 d₀ d₁ - m • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) =
        diagOp2 (d₀ - m) (d₁ - m) := by
      ext x i
      fin_cases i <;> simp [diagOp2_apply] <;> ring
    rw [hdiff]
    exact diagOp2_nonneg (sub_nonneg.mpr hd₀.1) (sub_nonneg.mpr hd₁.1)
  · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
    have hdiff : M • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) - diagOp2 d₀ d₁ =
        diagOp2 (M - d₀) (M - d₁) := by
      ext x i
      fin_cases i <;> simp [diagOp2_apply] <;> ring
    rw [hdiff]
    exact diagOp2_nonneg (sub_nonneg.mpr hd₀.2) (sub_nonneg.mpr hd₁.2)

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` showing that `diff_bound`, `diff_power`
(both positive and negative exponents), `diff_log`, and `diff_exp` are jointly satisfied on a
nontrivial non-scalar commuting configuration. -/
theorem diff_nonvacuity_witness :
    ∃ (k : Fin 2 → ℕ) (hk : ∀ i, 0 < k i)
      (A : (i : Fin 2) → Fin (k i) →
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (Φ : ((i : Fin 2) → Fin (k i)) →
        ((EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₚ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))))
      (w : (i : Fin 2) → Fin (k i) → ℝ)
      (m M : Fin 2 → ℝ) (f g : (Fin 2 → ℝ) → ℝ) (a c β : Fin 2 → ℝ) (b d : ℝ),
      (∀ i, 0 ≤ β i) ∧ (∀ i, 0 < m i) ∧ (∃ i, 0 < β i) ∧
      (∀ r : ℝ, A 0 ⟨0, hk 0⟩ ≠ r • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _)) ∧
      (avgEval f A Φ w - CStarAlgebra.jointCfc g (avgOp A Φ w) ≤
          boxMax (fun x ↦ (∑ i, c i * x i) + d - g x) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ∧
        boxMin (fun x ↦ (∑ i, a i * x i) + b - g x) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ≤
          avgEval f A Φ w - CStarAlgebra.jointCfc g (avgOp A Φ w)) ∧
      (avgEval f A Φ w - (∑ i, β i • avgOp A Φ w i) ^ (1 / 2 : ℝ) ≤
          boxMax (fun x ↦ (∑ i, c i * x i) + d - (∑ i, β i * x i) ^ (1 / 2 : ℝ)) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ∧
        boxMin (fun x ↦ (∑ i, a i * x i) + b - (∑ i, β i * x i) ^ (1 / 2 : ℝ)) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ≤
          avgEval f A Φ w - (∑ i, β i • avgOp A Φ w i) ^ (1 / 2 : ℝ)) ∧
      (avgEval f A Φ w - (∑ i, β i • avgOp A Φ w i) ^ (-1 : ℝ) ≤
          boxMax (fun x ↦ (∑ i, c i * x i) + d - (∑ i, β i * x i) ^ (-1 : ℝ)) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ∧
        boxMin (fun x ↦ (∑ i, a i * x i) + b - (∑ i, β i * x i) ^ (-1 : ℝ)) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ≤
          avgEval f A Φ w - (∑ i, β i • avgOp A Φ w i) ^ (-1 : ℝ)) ∧
      (avgEval f A Φ w - CFC.log (∑ i, β i • avgOp A Φ w i) ≤
          boxMax (fun x ↦ (∑ i, c i * x i) + d - Real.log (∑ i, β i * x i)) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ∧
        boxMin (fun x ↦ (∑ i, a i * x i) + b - Real.log (∑ i, β i * x i)) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ≤
          avgEval f A Φ w - CFC.log (∑ i, β i • avgOp A Φ w i)) ∧
      (avgEval f A Φ w - NormedSpace.exp (∑ i, β i • avgOp A Φ w i) ≤
          boxMax (fun x ↦ (∑ i, c i * x i) + d - Real.exp (∑ i, β i * x i)) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ∧
        boxMin (fun x ↦ (∑ i, a i * x i) + b - Real.exp (∑ i, β i * x i)) m M •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ≤
          avgEval f A Φ w - NormedSpace.exp (∑ i, β i • avgOp A Φ w i)) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let k : Fin 2 → ℕ := fun _ ↦ 2
  have hk : ∀ i, 0 < k i := fun _ ↦ by norm_num [k]
  let A : (i : Fin 2) → Fin (k i) → (E →L[ℂ] E) := fun i l ↦
    if i = 0 then (if l = 0 then diagOp2 1 2 else diagOp2 (3 / 2) (3 / 2))
    else (if l = 0 then diagOp2 (3 / 2) (5 / 4) else diagOp2 (7 / 4) (3 / 2))
  let Φ : ((i : Fin 2) → Fin (k i)) → ((E →L[ℂ] E) →ₚ[ℂ] (E →L[ℂ] E)) :=
    fun _ ↦ PositiveLinearMap.id ℂ (E →L[ℂ] E)
  let w : (i : Fin 2) → Fin (k i) → ℝ := fun i ↦
    if i = 0 then ![1 / 2, 1 / 2] else ![1 / 3, 2 / 3]
  let m : Fin 2 → ℝ := ![1, 1]
  let M : Fin 2 → ℝ := ![2, 2]
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 + x 1
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
  let a : Fin 2 → ℝ := ![2, 1]
  let c : Fin 2 → ℝ := ![3, 1]
  let b : ℝ := -1
  let d : ℝ := -2
  let β : Fin 2 → ℝ := ![1, 1]
  have hA_sa : ∀ i l, IsSelfAdjoint (A i l) := by
    intro i l
    fin_cases i <;> fin_cases l <;> exact isSelfAdjoint_diagOp2 _ _
  have hA_diag : ∀ i l, ∃ d₀ d₁, A i l = diagOp2 d₀ d₁ := by
    intro i l
    fin_cases i <;> fin_cases l
    · exact ⟨1, 2, rfl⟩
    · exact ⟨3 / 2, 3 / 2, rfl⟩
    · exact ⟨3 / 2, 5 / 4, rfl⟩
    · exact ⟨7 / 4, 3 / 2, rfl⟩
  have hA_comm : ∀ j : (i : Fin 2) → Fin (k i), ∀ i₁ i₂, Commute (A i₁ (j i₁)) (A i₂ (j i₂)) := by
    intro j i₁ i₂
    obtain ⟨d₀, d₁, hd⟩ := hA_diag i₁ (j i₁)
    obtain ⟨e₀, e₁, he⟩ := hA_diag i₂ (j i₂)
    rw [hd, he]
    exact commute_diagOp2 d₀ d₁ e₀ e₁
  have hmM : ∀ i, m i < M i := by intro i; fin_cases i <;> norm_num [m, M]
  have hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i) := by
    intro i l
    fin_cases i <;> fin_cases l <;>
      exact spectrum_diagOp2_subset_Icc (by norm_num [m, M]) (by norm_num [m, M])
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
    ((continuous_apply 0).add (continuous_apply 1)).continuousOn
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
    exact Commute.smul_right (Commute.smul_left (commute_diagOp2 d₀ d₁ e₀ e₁) _) _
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
    have hA00 : A 0 ⟨0, hk 0⟩ = diagOp2 1 2 := rfl
    have h0 : (1 : ℝ) • e₀ = r • e₀ := by
      have h := DFunLike.congr_fun (hA00.symm.trans hr) e₀
      have hl : diagOp2 1 2 e₀ = (1 : ℝ) • e₀ := by
        ext i; fin_cases i <;> simp [diagOp2_apply, e₀]
      rwa [hl, smul_apply, one_apply_eq_self] at h
    have hr1 : r = 1 := (smul_left_injective ℝ he₀ h0).symm
    have h1 := congrArg (fun v : E ↦ v 1) (DFunLike.congr_fun (hA00.symm.trans hr) e₁)
    dsimp only [E] at h1
    rw [hr1, one_smul, one_apply_eq_self, diagOp2_apply] at h1
    simp [e₁] at h1
  have hβ : ∀ i, 0 ≤ β i := by intro i; fin_cases i <;> norm_num [β]
  have hm_nonneg : ∀ i, 0 ≤ m i := by intro i; fin_cases i <;> norm_num [m]
  have hm_pos : ∀ i, 0 < m i := by intro i; fin_cases i <;> norm_num [m]
  have hβ_pos : ∃ i, 0 < β i := ⟨0, by norm_num [β]⟩
  have hsum_pos : ∀ x ∈ box m M, 0 < ∑ i, β i * x i :=
    fun x hx ↦ pos_linear_sum_of_exists_pos hβ hm_pos hβ_pos hx
  refine ⟨k, hk, A, Φ, w, m, M, f, g, a, c, β, b, d, hβ, hm_pos, hβ_pos, hnonscalar,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact diff_bound hA_sa hA_comm hA_spec hΦ hw hf_cont hg_cont hf_bounds hB_comm
  · exact diff_power hA_sa hA_comm hA_spec hΦ hw hf_cont hf_bounds hB_comm β hβ hm_nonneg
      (1 / 2) (Or.inl (by norm_num))
  · exact diff_power hA_sa hA_comm hA_spec hΦ hw hf_cont hf_bounds hB_comm β hβ hm_nonneg
      (-1) (Or.inr hsum_pos)
  · exact diff_log hA_sa hA_comm hA_spec hΦ hw hf_cont hf_bounds hB_comm β hβ hm_pos
      hβ_pos
  · exact diff_exp hA_sa hA_comm hA_spec hΦ hw hf_cont hf_bounds hB_comm β

end NonVacuity

end Papers.arxiv_2405_17203
