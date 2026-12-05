module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Rane, "Joint spectrum of matrix and
   operator tuples on spaces over bi complex numbers", arXiv:2409.09038 (v1),
   https://arxiv.org/abs/2409.09038v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09038.OperatorJointSpectrum

/-!
# Operator Spectral Witnesses and Section 3 Discrepancy Counterexamples

Concrete non-degenerate finite- and infinite-dimensional witnesses and discrepancy counterexamples
for Section 3 of Akshay Rane, *Joint spectrum of matrix and operator tuples on spaces over bi
complex numbers* (`arXiv:2409.09038v1`).

## Main declarations

- `operator_spectrum_finite_witness`: non-degenerate commuting operator pair on
  `WithLp 2 (Fin 2 → BC)` exhibiting nonempty joint point, approximate point, and Taylor spectra
  while its complex idempotent component spectra remain bounded.
- `operator_spectrum_infinite_dim_witness`: unilateral right-shift operator pairs on
  `lp (fun _ : ℕ ↦ BC) 2` and `BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)`
  exhibiting nonempty bicomplex joint residual spectrum and points outside the joint spectrum.
- `exists_not_isBounded_bcJointApproxPointSpectrum`: counterexample showing that the bicomplex
  joint approximate point spectrum `σ_ap(T₁, T₂)` can be unbounded for a commuting pair on
  `WithLp 2 (Fin 2 → BC)`, contradicting the preprint's claim that `σ_ap` is bounded.
- `exists_not_bcJointResidualSpectrum_eq_union`: infinite-dimensional commuting counterexample on
  `BicomplexHilbertSum` showing that neither the preprint's literal union formula nor the naive
  componentwise residual-spectrum union equals `bcJointResidualSpectrum T₁ T₂`.

## Source correspondence

- Section 1 and Section 3 (`arXiv:2409.09038v1`): `operator_spectrum_finite_witness`,
  `operator_spectrum_infinite_dim_witness`, `exists_not_isBounded_bcJointApproxPointSpectrum`,
  `exists_not_bcJointResidualSpectrum_eq_union`.

## Formalization Notes

1. `exists_not_isBounded_bcJointApproxPointSpectrum` witnesses that `σ_ap(T₁, T₂)` is unbounded for
   commuting operators on `WithLp 2 (Fin 2 → BC)`.
2. `exists_not_bcJointResidualSpectrum_eq_union` witnesses that omitting `\ σ_p(T₁, T₂)` in the
   Section 3 residual-spectrum union fails on a commuting bounded pair `(B₁, B₂)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_09038

open ContinuousLinearMap

/-! ### Finite-Dimensional and Infinite-Dimensional Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def mkDiagFin2 (d : Fin 2 → BC) :
    WithLp 2 (Fin 2 → BC) →L[BC] WithLp 2 (Fin 2 → BC) :=
  LinearMap.mkContinuous
    ({ toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ d i * x i)
       map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ mul_add (d i) (x i) (y i)
       map_smul' := fun α x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
         change d i * (α * x i) = α * (d i * x i); ring } :
       WithLp 2 (Fin 2 → BC) →ₗ[BC] WithLp 2 (Fin 2 → BC))
    (Real.sqrt 2 * (‖d 0‖ + ‖d 1‖)) fun x ↦ by
      change ‖WithLp.toLp 2 (fun i ↦ d i * x i)‖ ≤ Real.sqrt 2 * (‖d 0‖ + ‖d 1‖) * ‖x‖
      rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (fun i ↦ d i * x i))),
        ← Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg x)),
        PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
      apply Real.sqrt_le_sqrt
      have hbound : ∀ i : Fin 2, ‖d i * x i‖ ^ 2 ≤
          (Real.sqrt 2 * (‖d 0‖ + ‖d 1‖)) ^ 2 * ‖x i‖ ^ 2 := fun i ↦ by
        have hmul : ‖d i * x i‖ ≤ Real.sqrt 2 * ‖d i‖ * ‖x i‖ := by
          simpa only [bc_norm_eq_bcEuclidNorm] using bcEuclidNorm_mul_le (d i) (x i)
        have hdle : ‖d i‖ ≤ ‖d 0‖ + ‖d 1‖ := by
          fin_cases i
          · exact le_add_of_nonneg_right (norm_nonneg (d 1))
          · exact le_add_of_nonneg_left (norm_nonneg (d 0))
        have hmul' : ‖d i * x i‖ ≤ Real.sqrt 2 * (‖d 0‖ + ‖d 1‖) * ‖x i‖ :=
          hmul.trans (by gcongr)
        calc ‖d i * x i‖ ^ 2
            ≤ (Real.sqrt 2 * (‖d 0‖ + ‖d 1‖) * ‖x i‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hmul' 2
          _ = (Real.sqrt 2 * (‖d 0‖ + ‖d 1‖)) ^ 2 * ‖x i‖ ^ 2 := by ring
      calc ∑ i : Fin 2, ‖d i * x i‖ ^ 2
          ≤ ∑ i : Fin 2, (Real.sqrt 2 * (‖d 0‖ + ‖d 1‖)) ^ 2 * ‖x i‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hbound i
        _ = (Real.sqrt 2 * (‖d 0‖ + ‖d 1‖)) ^ 2 * ∑ i : Fin 2, ‖x i‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm

/-- Non-degenerate finite-dimensional witness on `WithLp 2 (Fin 2 → BC)`: diagonal commuting
operators `T₁ = diag(e₁ + 2e₂, 3e₁ + 4e₂)` and `T₂ = diag(5e₁ + 6e₂, 7e₁ + 8e₂)` have
unbounded joint point/approximate/Taylor spectra and bounded complex component spectra. -/
theorem operator_spectrum_finite_witness :
    ∃ T₁ T₂ : WithLp 2 (Fin 2 → BC) →L[BC] WithLp 2 (Fin 2 → BC),
      T₁ ∘L T₂ = T₂ ∘L T₁ ∧
      (e₁ + (5 : ℂ) • e₂, (5 : ℂ) • e₁ + (100 : ℂ) • e₂) ∈ bcJointPointSpectrum T₁ T₂ ∧
      ((1 : ℂ) • e₁ + (200 : ℂ) • e₂, (5 : ℂ) • e₁ + (300 : ℂ) • e₂) ∈
        bcJointApproxPointSpectrum T₁ T₂ ∧
      ((1 : ℂ) • e₁ + (400 : ℂ) • e₂, (5 : ℂ) • e₁ + (500 : ℂ) • e₂) ∈
        bcJointSpectrum T₁ T₂ ∧
      Bornology.IsBounded (complexJointSpectrum (idemOp₁ T₁) (idemOp₁ T₂)) := by
  let d1 : Fin 2 → BC := ![e₁ + (2 : ℂ) • e₂, (3 : ℂ) • e₁ + (4 : ℂ) • e₂]
  let d2 : Fin 2 → BC := ![(5 : ℂ) • e₁ + (6 : ℂ) • e₂, (7 : ℂ) • e₁ + (8 : ℂ) • e₂]
  let T₁ := mkDiagFin2 d1
  let T₂ := mkDiagFin2 d2
  have hcomm : T₁ ∘L T₂ = T₂ ∘L T₁ :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
      change d1 i * (d2 i * x i) = d2 i * (d1 i * x i)
      ring
  let v : WithLp 2 (Fin 2 → BC) := WithLp.toLp 2 ![e₁, 0]
  have hvne : v ≠ 0 := fun hz ↦ e₁_ne_zero (by simpa [v] using congrFun (congrArg WithLp.ofLp hz) 0)
  have hv_mem : ∀ c₂ c₄ : ℂ,
      (e₁ + c₂ • e₂, (5 : ℂ) • e₁ + c₄ • e₂) ∈ bcJointPointSpectrum T₁ T₂ := by
    intro c₂ c₄
    refine ⟨v, hvne, ?_, ?_⟩
    · apply WithLp.ofLp_injective 2; funext i; fin_cases i
      · change (e₁ + (2 : ℂ) • e₂) * e₁ = (e₁ + c₂ • e₂) * e₁
        rw [add_mul, add_mul, e₁_mul_self, smul_mul_assoc, e₂_mul_e₁, smul_zero, add_zero,
          smul_mul_assoc, e₂_mul_e₁, smul_zero, add_zero]
      · change (d1 1) * 0 = (e₁ + c₂ • e₂) * 0; simp
    · apply WithLp.ofLp_injective 2; funext i; fin_cases i
      · change ((5 : ℂ) • e₁ + (6 : ℂ) • e₂) * e₁ = ((5 : ℂ) • e₁ + c₄ • e₂) * e₁
        rw [add_mul, add_mul, smul_mul_assoc, e₁_mul_self, smul_mul_assoc, e₂_mul_e₁, smul_zero,
          add_zero, smul_mul_assoc, e₂_mul_e₁, smul_zero, add_zero]
      · change (d2 1) * 0 = ((5 : ℂ) • e₁ + c₄ • e₂) * 0; simp
  have hap : ((1 : ℂ) • e₁ + (200 : ℂ) • e₂, (5 : ℂ) • e₁ + (300 : ℂ) • e₂) ∈
      bcJointApproxPointSpectrum T₁ T₂ :=
    bcJointPointSpectrum_subset_approx T₁ T₂ (by simpa using hv_mem 200 300)
  have hsp : ((1 : ℂ) • e₁ + (400 : ℂ) • e₂, (5 : ℂ) • e₁ + (500 : ℂ) • e₂) ∈
      bcJointSpectrum T₁ T₂ := by
    rw [mem_bcJointSpectrum_iff_not_isKoszulExact _ _ hcomm]
    left
    rintro ⟨hinj, -, -⟩
    let u : idemSubspace₁ (WithLp 2 (Fin 2 → BC)) := ⟨v, by
      rw [mem_idemSubspace₁_iff]; apply WithLp.ofLp_injective 2; funext i; fin_cases i
      · change e₁ * e₁ = e₁; exact e₁_mul_self
      · change e₁ * 0 = 0; simp⟩
    have hune : u ≠ 0 := fun hz ↦ hvne (congrArg Subtype.val hz)
    let id₁ : idemSubspace₁ (WithLp 2 (Fin 2 → BC)) →L[ℂ]
        idemSubspace₁ (WithLp 2 (Fin 2 → BC)) := 1
    let S₁ := idem₁ ((1 : ℂ) • e₁ + (400 : ℂ) • e₂) • id₁ - idemOp₁ T₁
    let S₂ := idem₁ ((5 : ℂ) • e₁ + (500 : ℂ) • e₂) • id₁ - idemOp₁ T₂
    have h01 : S₁ u = 0 := by
      apply Subtype.ext
      change (idem₁ ((1 : ℂ) • e₁ + (400 : ℂ) • e₂)) • u.1 - T₁ u.1 = 0
      have hid : idem₁ ((1 : ℂ) • e₁ + (400 : ℂ) • e₂) = 1 := by simp
      rw [hid, one_smul, sub_eq_zero]
      apply WithLp.ofLp_injective 2; funext i; fin_cases i
      · change e₁ = (e₁ + (2 : ℂ) • e₂) * e₁
        rw [add_mul, e₁_mul_self, smul_mul_assoc, e₂_mul_e₁, smul_zero, add_zero]
      · change (0 : BC) = (d1 1) * 0; simp
    have h02 : S₂ u = 0 := by
      apply Subtype.ext
      change (idem₁ ((5 : ℂ) • e₁ + (500 : ℂ) • e₂)) • u.1 - T₂ u.1 = 0
      have hid : idem₁ ((5 : ℂ) • e₁ + (500 : ℂ) • e₂) = 5 := by simp
      rw [hid, sub_eq_zero]
      apply WithLp.ofLp_injective 2; funext i; fin_cases i
      · change (5 : ℂ) • e₁ = ((5 : ℂ) • e₁ + (6 : ℂ) • e₂) * e₁
        rw [add_mul, smul_mul_assoc, e₁_mul_self, smul_mul_assoc, e₂_mul_e₁, smul_zero, add_zero]
      · change (5 : ℂ) • (0 : BC) = (d2 1) * 0; simp
    exact hune (eq_zero_of_koszulD0_injective S₁ S₂ hinj h01 h02)
  have hc1 : idemOp₁ T₁ ∘L idemOp₁ T₂ = idemOp₁ T₂ ∘L idemOp₁ T₁ := by
    have h := congrArg (fun M ↦ (bcOperatorEquiv (WithLp 2 (Fin 2 → BC)) M).1) hcomm
    change idemOp₁ (T₁ ∘L T₂) = idemOp₁ (T₂ ∘L T₁) at h
    exact h
  exact ⟨T₁, T₂, hcomm, by simpa using hv_mem 5 100, hap, hsp,
    isBounded_complexJointSpectrum (idemOp₁ T₁) (idemOp₁ T₂) hc1⟩

private def shiftRaw {α : Type*} [Zero α] (f : ℕ → α) : ℕ → α
  | 0 => 0
  | k + 1 => f k

private lemma shiftRaw_zero {α : Type*} [Zero α] (f : ℕ → α) : shiftRaw f 0 = 0 := rfl

private lemma shiftRaw_succ {α : Type*} [Zero α] (f : ℕ → α) (k : ℕ) :
    shiftRaw f (k + 1) = f k := rfl

private lemma shiftRaw_memℓp {E : Type*} [NormedAddCommGroup E] (f : lp (fun _ : ℕ ↦ E) 2) :
    Memℓp (shiftRaw f) 2 := by
  refine memℓp_gen ?_
  have hs : Summable fun k : ℕ ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal := f.2.summable (by norm_num)
  exact (summable_nat_add_iff 1).mp (by simpa [shiftRaw_succ] using hs)

private def shiftSeqBC (f : lp (fun _ : ℕ ↦ BC) 2) : lp (fun _ : ℕ ↦ BC) 2 :=
  ⟨shiftRaw f, shiftRaw_memℓp f⟩

private lemma shiftSeqBC_zero (f : lp (fun _ : ℕ ↦ BC) 2) : shiftSeqBC f 0 = 0 := rfl

private lemma shiftSeq_norm_eq {E : Type*} [NormedAddCommGroup E] (f : lp (fun _ : ℕ ↦ E) 2)
    (g : lp (fun _ : ℕ ↦ E) 2) (hg : (g : ℕ → E) = shiftRaw f) : ‖g‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg g) (norm_nonneg f)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := ENNReal.toReal_ofNat 2
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; norm_num
  have hg_sum := lp.norm_rpow_eq_tsum hpos g
  have hf_sum := lp.norm_rpow_eq_tsum hpos f
  rw [h2] at hg_sum hf_sum
  simp_rw [Real.rpow_two] at hg_sum hf_sum
  have hs : Summable fun n : ℕ ↦ ‖g n‖ ^ 2 := by
    simpa [h2, Real.rpow_two] using g.2.summable hpos
  have htsum : (∑' n : ℕ, ‖g n‖ ^ 2) = ∑' n : ℕ, ‖f n‖ ^ 2 := by
    rw [hs.tsum_eq_zero_add]
    have h0 : ‖g 0‖ ^ 2 = 0 := by
      have hg0 : g 0 = 0 := by simpa [shiftRaw_zero] using congrFun hg 0
      simp [hg0]
    have hsucc : (fun k : ℕ ↦ ‖g (k + 1)‖ ^ 2) = fun k : ℕ ↦ ‖f k‖ ^ 2 := funext fun k ↦ by
      have hgk : g (k + 1) = f k := by simpa [shiftRaw_succ] using congrFun hg (k + 1)
      rw [hgk]
    rw [h0, zero_add, hsucc]
  calc ‖g‖ ^ 2 = ∑' n : ℕ, ‖g n‖ ^ 2 := hg_sum
    _ = ∑' n : ℕ, ‖f n‖ ^ 2 := htsum
    _ = ‖f‖ ^ 2 := hf_sum.symm

private def shiftOpBC : lp (fun _ : ℕ ↦ BC) 2 →L[BC] lp (fun _ : ℕ ↦ BC) 2 :=
  LinearMap.mkContinuous
    ({ toFun := shiftSeqBC
       map_add' := fun f g ↦ lp.ext <| funext fun n ↦ by
         cases n with
         | zero =>
           change shiftSeqBC (f + g) 0 = (shiftSeqBC f + shiftSeqBC g) 0
           rw [lp.coeFn_add, Pi.add_apply, shiftSeqBC_zero, shiftSeqBC_zero,
             shiftSeqBC_zero, add_zero]
         | succ k => rfl
       map_smul' := fun α f ↦ lp.ext <| funext fun n ↦ by
         cases n with
         | zero =>
           change shiftSeqBC (α • f) 0 = (α • shiftSeqBC f) 0
           rw [shiftSeqBC_zero, lp2_bc_smul_apply, shiftSeqBC_zero, mul_zero]
         | succ k => rfl } :
       lp (fun _ : ℕ ↦ BC) 2 →ₗ[BC] lp (fun _ : ℕ ↦ BC) 2)
    1 fun f ↦ by
      rw [one_mul]
      exact le_of_eq (shiftSeq_norm_eq f (shiftSeqBC f) rfl)

private def shiftSeqℂ (f : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨shiftRaw f, shiftRaw_memℓp f⟩

private lemma shiftSeqℂ_zero (f : lp (fun _ : ℕ ↦ ℂ) 2) : shiftSeqℂ f 0 = 0 := rfl

private def shiftOpBicomplexSum :
    BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) →L[BC]
      BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) :=
  LinearMap.mkContinuous
    ({ toFun := fun g ↦ ⟨shiftSeqℂ g.fst, shiftSeqℂ g.snd⟩
       map_add' := fun g₁ g₂ ↦ BicomplexHilbertSum.ext
         (lp.ext <| funext fun n ↦ by
           cases n with
           | zero =>
             change shiftSeqℂ (g₁.fst + g₂.fst) 0 = (shiftSeqℂ g₁.fst + shiftSeqℂ g₂.fst) 0
             rw [lp.coeFn_add, Pi.add_apply, shiftSeqℂ_zero, shiftSeqℂ_zero,
               shiftSeqℂ_zero, add_zero]
           | succ k => rfl)
         (lp.ext <| funext fun n ↦ by
           cases n with
           | zero =>
             change shiftSeqℂ (g₁.snd + g₂.snd) 0 = (shiftSeqℂ g₁.snd + shiftSeqℂ g₂.snd) 0
             rw [lp.coeFn_add, Pi.add_apply, shiftSeqℂ_zero, shiftSeqℂ_zero,
               shiftSeqℂ_zero, add_zero]
           | succ k => rfl)
       map_smul' := fun α g ↦ BicomplexHilbertSum.ext
         (lp.ext <| funext fun n ↦ by
           cases n with
           | zero =>
             change shiftSeqℂ (idem₁ α • g.fst) 0 = (idem₁ α • shiftSeqℂ g.fst) 0
             rw [lp.coeFn_smul, Pi.smul_apply, shiftSeqℂ_zero, shiftSeqℂ_zero, smul_zero]
           | succ k => rfl)
         (lp.ext <| funext fun n ↦ by
           cases n with
           | zero =>
             change shiftSeqℂ (idem₂ α • g.snd) 0 = (idem₂ α • shiftSeqℂ g.snd) 0
             rw [lp.coeFn_smul, Pi.smul_apply, shiftSeqℂ_zero, shiftSeqℂ_zero, smul_zero]
           | succ k => rfl) } :
       BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[BC]
         BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2))
    1 fun g ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), bicomplexSum_norm_eq,
        bicomplexSum_norm_eq]
      have h1 : ‖shiftSeqℂ g.fst‖ = ‖g.fst‖ := shiftSeq_norm_eq g.fst (shiftSeqℂ g.fst) rfl
      have h2 : ‖shiftSeqℂ g.snd‖ = ‖g.snd‖ := shiftSeq_norm_eq g.snd (shiftSeqℂ g.snd) rfl
      change ((1 / Real.sqrt 2) * Real.sqrt (‖shiftSeqℂ g.fst‖ ^ 2 +
          ‖shiftSeqℂ g.snd‖ ^ 2)) ^ 2 ≤ _
      rw [h1, h2]

private lemma bcInner_lp2_single_right (f : lp (fun _ : ℕ ↦ BC) 2) (n : ℕ) :
    bcInner f (lp.single (E := fun _ : ℕ ↦ BC) 2 n (1 : BC)) = f n := by
  let s : lp (fun _ : ℕ ↦ BC) 2 := lp.single (E := fun _ : ℕ ↦ BC) 2 n (1 : BC)
  have hdef : bcInner f s = ∑' m : ℕ, f m * starConj (s m) := rfl
  rw [hdef]
  have hfun : (fun m : ℕ ↦ f m * starConj (s m)) =
      fun m : ℕ ↦ if m = n then f n else 0 := funext fun m ↦ by
    by_cases hm : m = n
    · subst hm
      simp [s, lp.single_apply]
    · simp [s, lp.single_apply, hm]
  rw [hfun, tsum_ite_eq]

private lemma lp2_single_zero_apply_succ (m : ℕ) :
    (lp.single (E := fun _ : ℕ ↦ BC) 2 0 e₁) (m + 1) = 0 := by
  simp [lp.single_apply]

private lemma lp2ℂ_inner_single_right (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), f⟫_ℂ = f n := by
  let s : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)
  change ⟪s, f⟫_ℂ = f n
  rw [lp.inner_eq_tsum]
  have hfun : (fun m : ℕ ↦ ⟪s m, f m⟫_ℂ) =
      fun m : ℕ ↦ if m = n then f n else 0 := funext fun m ↦ by
    by_cases hm : m = n
    · subst hm
      simp [s, lp.single_apply]
    · simp [s, lp.single_apply, hm]
  rw [hfun, tsum_ite_eq]

private lemma shiftOpBC_adjoint_single (w : lp (fun _ : ℕ ↦ BC) 2) (hw : ∀ m, w (m + 1) = 0) :
    bcAdjoint shiftOpBC w = 0 := by
  apply lp.ext; funext n
  change (bcAdjoint shiftOpBC w) n = 0
  let s : lp (fun _ : ℕ ↦ BC) 2 := lp.single (E := fun _ : ℕ ↦ BC) 2 n (1 : BC)
  have hbc : bcInner (bcAdjoint shiftOpBC w) s = 0 := by
    rw [bcInner_bcAdjoint_left]
    have hdef : bcInner w (shiftOpBC s) = ∑' m : ℕ, w m * starConj (shiftOpBC s m) := rfl
    rw [hdef]
    have hfun : (fun m : ℕ ↦ w m * starConj (shiftOpBC s m)) = 0 := by
      funext m
      cases m with
      | zero =>
        have hs0 : shiftOpBC s 0 = 0 := rfl
        rw [hs0, map_zero, mul_zero]; rfl
      | succ m =>
        rw [hw m, zero_mul]; rfl
    rw [hfun]; exact tsum_zero
  rwa [bcInner_lp2_single_right (bcAdjoint shiftOpBC w) n] at hbc

private lemma bicomplexSum_shift_fst_adjoint_single
    (T : BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) →L[BC]
      BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2))
    (hT_fst : ∀ g, (T g).fst = shiftSeqℂ g.fst)
    (hT_snd : ∀ g : BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2),
      g.snd = 0 → (T g).snd = 0) :
    bcAdjoint T ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), 0⟩ = 0 := by
  let z₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  let wb : BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨z₀, 0⟩
  change bcAdjoint T wb = 0
  apply BicomplexHilbertSum.ext
  · apply lp.ext; funext n
    change (bcAdjoint T wb).fst n = 0
    let sn : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)
    have hbc : bcInner (bcAdjoint T wb) ⟨sn, 0⟩ = 0 := by
      rw [bcInner_bcAdjoint_left]
      have his0 : ⟪(T ⟨sn, 0⟩).fst, z₀⟫_ℂ = 0 := by
        rw [hT_fst, lp.inner_eq_tsum]
        have hfun : (fun m : ℕ ↦ ⟪shiftSeqℂ sn m, z₀ m⟫_ℂ) = 0 := by
          funext m
          cases m with
          | zero =>
            have h0 : shiftSeqℂ sn 0 = 0 := rfl
            simp [h0]
          | succ m => simp [z₀, lp.single_apply]
        rw [hfun]; exact tsum_zero
      have hsnd0 : (T ⟨sn, 0⟩).snd = 0 := hT_snd ⟨sn, 0⟩ rfl
      change ⟪(T ⟨sn, 0⟩).fst, wb.fst⟫_ℂ • e₁ + ⟪(T ⟨sn, 0⟩).snd, wb.snd⟫_ℂ • e₂ = 0
      rw [hsnd0, inner_zero_left, zero_smul, add_zero]
      change ⟪(T ⟨sn, 0⟩).fst, z₀⟫_ℂ • e₁ = 0
      rw [his0, zero_smul]
    have hsingle : idem₁ (bcInner (bcAdjoint T wb) ⟨sn, 0⟩) = (bcAdjoint T wb).fst n := by
      change idem₁ (⟪sn, (bcAdjoint T wb).fst⟫_ℂ • e₁ +
        ⟪(0 : lp (fun _ : ℕ ↦ ℂ) 2), (bcAdjoint T wb).snd⟫_ℂ • e₂) = _
      rw [map_add, map_smul, map_smul, idem₁_e₁, idem₁_e₂, smul_zero, add_zero,
        smul_eq_mul, mul_one, lp2ℂ_inner_single_right]
    have hzero_idem := congrArg idem₁ hbc
    rw [hsingle, map_zero] at hzero_idem
    exact hzero_idem
  · apply lp.ext; funext n
    change (bcAdjoint T wb).snd n = 0
    let sn : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)
    have hbc : bcInner (bcAdjoint T wb) ⟨0, sn⟩ = 0 := by
      rw [bcInner_bcAdjoint_left]
      have hfst0 : (T ⟨0, sn⟩).fst = shiftSeqℂ (0 : lp (fun _ : ℕ ↦ ℂ) 2) := hT_fst ⟨0, sn⟩
      have hzero0 : shiftSeqℂ (0 : lp (fun _ : ℕ ↦ ℂ) 2) = 0 :=
        lp.ext <| funext fun m ↦ by cases m <;> rfl
      change ⟪(T ⟨0, sn⟩).fst, wb.fst⟫_ℂ • e₁ + ⟪(T ⟨0, sn⟩).snd, wb.snd⟫_ℂ • e₂ = 0
      rw [hfst0, hzero0, inner_zero_left, zero_smul, zero_add]
      change ⟪(T ⟨0, sn⟩).snd, (0 : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ • e₂ = 0
      rw [inner_zero_right, zero_smul]
    have hsingle : idem₂ (bcInner (bcAdjoint T wb) ⟨0, sn⟩) = (bcAdjoint T wb).snd n := by
      change idem₂ (⟪(0 : lp (fun _ : ℕ ↦ ℂ) 2), (bcAdjoint T wb).fst⟫_ℂ • e₁ +
        ⟪sn, (bcAdjoint T wb).snd⟫_ℂ • e₂) = _
      rw [map_add, map_smul, map_smul, idem₂_e₁, idem₂_e₂, smul_zero, zero_add,
        smul_eq_mul, mul_one, lp2ℂ_inner_single_right]
    have hzero_idem := congrArg idem₂ hbc
    rw [hsingle, map_zero] at hzero_idem
    exact hzero_idem

/-- Non-degenerate infinite-dimensional witness on `lp (fun _ : ℕ ↦ BC) 2` and
`BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)`: the unilateral right-shift
pair `(S, (e₁ + 2e₂) • 1)` has nonempty residual spectrum over `BC` and admits non-spectral points
outside `σ(S, (e₁ + 2e₂) • 1)`, while the shift pair on `BicomplexHilbertSum` exhibits nonempty
joint residual spectrum directly via the direct-sum model. -/
theorem operator_spectrum_infinite_dim_witness :
    (∃ T₁ T₂ : lp (fun _ : ℕ ↦ BC) 2 →L[BC] lp (fun _ : ℕ ↦ BC) 2,
      T₁ ∘L T₂ = T₂ ∘L T₁ ∧
      (0, e₁ + (10 : ℂ) • e₂) ∈ bcJointResidualSpectrum T₁ T₂ ∧
      ((2 : ℂ) • e₁ + (50 : ℂ) • e₂, (2 : ℂ) • e₁ + (70 : ℂ) • e₂) ∉
        bcJointSpectrum T₁ T₂) ∧
    (∃ B₁ B₂ :
        BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) →L[BC]
          BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2),
      B₁ ∘L B₂ = B₂ ∘L B₁ ∧
      (0, e₁ + (10 : ℂ) • e₂) ∈ bcJointResidualSpectrum B₁ B₂) := by
  let S := shiftOpBC
  let T₂ : lp (fun _ : ℕ ↦ BC) 2 →L[BC] lp (fun _ : ℕ ↦ BC) 2 :=
    (e₁ + (2 : ℂ) • e₂) • (1 : lp (fun _ : ℕ ↦ BC) 2 →L[BC] lp (fun _ : ℕ ↦ BC) 2)
  have hcomm : S ∘L T₂ = T₂ ∘L S :=
    ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun n ↦ by
      change (S ((e₁ + (2 : ℂ) • e₂) • f)) n = ((e₁ + (2 : ℂ) • e₂) • S f) n
      rw [S.map_smul]
  let w : lp (fun _ : ℕ ↦ BC) 2 := lp.single (E := fun _ : ℕ ↦ BC) 2 0 e₁
  have hwne : w ≠ 0 := by
    intro hz
    have h0 : e₁ = 0 := by
      have := congrArg (fun g : lp (fun _ : ℕ ↦ BC) 2 ↦ g 0) hz
      simpa [w, lp.single_apply] using this
    exact e₁_ne_zero h0
  have hSw : bcAdjoint S w = 0 := shiftOpBC_adjoint_single w lp2_single_zero_apply_succ
  have hres : (0, e₁ + (10 : ℂ) • e₂) ∈ bcJointResidualSpectrum S T₂ := by
    rw [mem_bcJointResidualSpectrum_iff]
    refine ⟨?_, ?_⟩
    · refine ⟨w, hwne, ?_, ?_⟩
      · simp [hSw]
      · have hT2adj : bcAdjoint T₂ = starConj (e₁ + (2 : ℂ) • e₂) • 1 := by simp [T₂]
        rw [hT2adj]
        apply lp.ext; funext n
        change (starConj (e₁ + (2 : ℂ) • e₂) • w) n = (starConj (e₁ + (10 : ℂ) • e₂) • w) n
        by_cases hn : n = 0
        · subst hn
          have hw0 : w 0 = e₁ := by simp [w, lp.single_apply]
          simp only [lp2_bc_smul_apply, hw0, map_add, starConj_complex_smul, starConj_e₁,
            starConj_e₂, star_ofNat]
          rw [add_mul, add_mul, e₁_mul_self, smul_mul_assoc, e₂_mul_e₁, smul_zero, add_zero,
            smul_mul_assoc, e₂_mul_e₁, smul_zero, add_zero]
        · simp [w, lp.single_apply, hn]
    · rintro ⟨x, hx0, hxS, -⟩
      rw [zero_smul] at hxS
      apply hx0
      apply lp.ext; funext n
      exact congrArg (fun g : lp (fun _ : ℕ ↦ BC) 2 ↦ g (n + 1)) hxS
  have hnot : ((2 : ℂ) • e₁ + (50 : ℂ) • e₂, (2 : ℂ) • e₁ + (70 : ℂ) • e₂) ∉
      bcJointSpectrum S T₂ := by
    rw [mem_bcJointSpectrum_iff_not_isKoszulExact _ _ hcomm, not_or, not_not, not_not]
    let id₁ : idemSubspace₁ (lp (fun _ : ℕ ↦ BC) 2) →L[ℂ]
        idemSubspace₁ (lp (fun _ : ℕ ↦ BC) 2) := 1
    let id₂ : idemSubspace₂ (lp (fun _ : ℕ ↦ BC) 2) →L[ℂ]
        idemSubspace₂ (lp (fun _ : ℕ ↦ BC) 2) := 1
    have hT2_1 : idemOp₁ T₂ = id₁ := by
      ext u : 2
      change ((e₁ + (2 : ℂ) • e₂) • u.1) = u.1
      rw [smul_eq_idem₁_smul_of_mem u.2]
      simp [one_smul]
    have hT2_2 : idemOp₂ T₂ = (2 : ℂ) • id₂ := by
      ext u : 2
      change ((e₁ + (2 : ℂ) • e₂) • u.1) = ((2 : ℂ) • id₂ u : lp (fun _ : ℕ ↦ BC) 2)
      rw [smul_eq_idem₂_smul_of_mem u.2]
      simp [id₂]
    have hlam1 : idem₁ ((2 : ℂ) • e₁ + (70 : ℂ) • e₂) = 2 := by simp
    have hlam2 : idem₂ ((2 : ℂ) • e₁ + (70 : ℂ) • e₂) = 70 := by simp
    have hid1 : idem₁ ((2 : ℂ) • e₁ + (70 : ℂ) • e₂) • id₁ - idemOp₁ T₂ = id₁ := by
      rw [hT2_1, hlam1]
      exact ContinuousLinearMap.ext fun u ↦ by
        change (2 : ℂ) • id₁ u - id₁ u = id₁ u
        rw [two_smul, add_sub_cancel_right]
    have hid2 : idem₂ ((2 : ℂ) • e₁ + (70 : ℂ) • e₂) • id₂ - idemOp₂ T₂ = (68 : ℂ) • id₂ := by
      rw [hT2_2, hlam2]
      exact ContinuousLinearMap.ext fun u ↦ by
        change (70 : ℂ) • id₂ u - (2 : ℂ) • id₂ u = (68 : ℂ) • id₂ u
        rw [← sub_smul]
        norm_num
    have hc1 : (idem₁ ((2 : ℂ) • e₁ + (50 : ℂ) • e₂) • id₁ - idemOp₁ S) ∘L
        (idem₁ ((2 : ℂ) • e₁ + (70 : ℂ) • e₂) • id₁ - idemOp₁ T₂) =
        (idem₁ ((2 : ℂ) • e₁ + (70 : ℂ) • e₂) • id₁ - idemOp₁ T₂) ∘L
        (idem₁ ((2 : ℂ) • e₁ + (50 : ℂ) • e₂) • id₁ - idemOp₁ S) := by
      rw [hid1]; rfl
    have hc2 : (idem₂ ((2 : ℂ) • e₁ + (50 : ℂ) • e₂) • id₂ - idemOp₂ S) ∘L
        (idem₂ ((2 : ℂ) • e₁ + (70 : ℂ) • e₂) • id₂ - idemOp₂ T₂) =
        (idem₂ ((2 : ℂ) • e₁ + (70 : ℂ) • e₂) • id₂ - idemOp₂ T₂) ∘L
        (idem₂ ((2 : ℂ) • e₁ + (50 : ℂ) • e₂) • id₂ - idemOp₂ S) := by
      rw [hid2]
      exact ContinuousLinearMap.ext fun u ↦ by
        change idem₂ ((2 : ℂ) • e₁ + (50 : ℂ) • e₂) • ((68 : ℂ) • u) -
            idemOp₂ S ((68 : ℂ) • u) =
          (68 : ℂ) • (idem₂ ((2 : ℂ) • e₁ + (50 : ℂ) • e₂) • u - idemOp₂ S u)
        rw [smul_sub, (idemOp₂ S).map_smul, smul_comm (68 : ℂ)]
    have hunit1 : IsUnit (idem₁ ((2 : ℂ) • e₁ + (70 : ℂ) • e₂) • id₁ - idemOp₁ T₂) := by
      rw [hid1]; exact isUnit_one
    have hunit2 : IsUnit (idem₂ ((2 : ℂ) • e₁ + (70 : ℂ) • e₂) • id₂ - idemOp₂ T₂) := by
      rw [hid2]
      exact (Units.mk ((68 : ℂ) • id₂) (((68 : ℂ)⁻¹) • id₂)
        (ContinuousLinearMap.ext fun u ↦ by
          change (68 : ℂ) • ((68 : ℂ)⁻¹ • id₂ u) = u
          rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]; rfl)
        (ContinuousLinearMap.ext fun u ↦ by
          change (68 : ℂ)⁻¹ • ((68 : ℂ) • id₂ u) = u
          rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]; rfl)).isUnit
    exact ⟨isKoszulExact_of_isUnit_right _ _ hc1 hunit1,
      isKoszulExact_of_isUnit_right _ _ hc2 hunit2⟩
  let BShift := shiftOpBicomplexSum
  let B₂ :
      BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) →L[BC]
        BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) :=
    (e₁ + (2 : ℂ) • e₂) • 1
  have hBcomm : BShift ∘L B₂ = B₂ ∘L BShift :=
    ContinuousLinearMap.ext fun g ↦ BicomplexHilbertSum.ext
      (lp.ext <| funext fun n ↦ by
        change (BShift ((e₁ + (2 : ℂ) • e₂) • g)).fst n = ((e₁ + (2 : ℂ) • e₂) • BShift g).fst n
        rw [BShift.map_smul])
      (lp.ext <| funext fun n ↦ by
        change (BShift ((e₁ + (2 : ℂ) • e₂) • g)).snd n = ((e₁ + (2 : ℂ) • e₂) • BShift g).snd n
        rw [BShift.map_smul])
  let z₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  let wb : BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨z₀, 0⟩
  have hwbne : wb ≠ 0 := by
    intro hz
    have h0 := congrArg (fun g : BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2)
        (lp (fun _ : ℕ ↦ ℂ) 2) ↦ g.fst 0) hz
    simp only [wb, z₀, lp.single_apply] at h0
    change (1 : ℂ) = 0 at h0
    exact one_ne_zero h0
  have hBw : bcAdjoint BShift wb = 0 :=
    bicomplexSum_shift_fst_adjoint_single BShift (fun _ ↦ rfl) fun g hg ↦
      lp.ext <| funext fun n ↦ by
        change shiftSeqℂ g.snd n = 0
        cases n with | zero => rfl | succ k => simp [shiftSeqℂ, shiftRaw, hg]
  have hBres : (0, e₁ + (10 : ℂ) • e₂) ∈ bcJointResidualSpectrum BShift B₂ := by
    rw [mem_bcJointResidualSpectrum_iff]
    refine ⟨⟨wb, hwbne, by simp [hBw], ?_⟩, ?_⟩
    · have hB2adj : bcAdjoint B₂ = starConj (e₁ + (2 : ℂ) • e₂) • 1 := by simp [B₂]
      rw [hB2adj]
      apply BicomplexHilbertSum.ext
      · change idem₁ (starConj (e₁ + (2 : ℂ) • e₂)) • wb.fst =
          idem₁ (starConj (e₁ + (10 : ℂ) • e₂)) • wb.fst
        simp
      · change idem₂ (starConj (e₁ + (2 : ℂ) • e₂)) • wb.snd =
          idem₂ (starConj (e₁ + (10 : ℂ) • e₂)) • wb.snd
        simp [wb]
    · rintro ⟨x, hx0, hxS, -⟩
      rw [zero_smul] at hxS
      apply hx0
      exact BicomplexHilbertSum.ext
        (lp.ext <| funext fun n ↦
          congrArg (fun g : BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2)
            (lp (fun _ : ℕ ↦ ℂ) 2) ↦ g.fst (n + 1)) hxS)
        (lp.ext <| funext fun n ↦
          congrArg (fun g : BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2)
            (lp (fun _ : ℕ ↦ ℂ) 2) ↦ g.snd (n + 1)) hxS)
  exact ⟨⟨S, T₂, hcomm, hres, hnot⟩, ⟨BShift, B₂, hBcomm, hBres⟩⟩

end NonVacuityWitnesses

/-! ### Section 3 Errata Counterexamples -/

section ErrataCounterexamples

/-- Counterexample refuting the preprint's claim that `σ_ap(T₁, T₂)` is bounded: diagonal
commuting operators `(diag(1, 2), diag(3, 4))` on `WithLp 2 (Fin 2 → BC)` have unbounded
`bcJointApproxPointSpectrum`. -/
theorem exists_not_isBounded_bcJointApproxPointSpectrum :
    ∃ T₁ T₂ : WithLp 2 (Fin 2 → BC) →L[BC] WithLp 2 (Fin 2 → BC),
      T₁ ∘L T₂ = T₂ ∘L T₁ ∧ ¬Bornology.IsBounded (bcJointApproxPointSpectrum T₁ T₂) := by
  let d1 : Fin 2 → BC := ![1, 2]
  let d2 : Fin 2 → BC := ![3, 4]
  let T₁ := mkDiagFin2 d1
  let T₂ := mkDiagFin2 d2
  have hcomm : T₁ ∘L T₂ = T₂ ∘L T₁ :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
      change d1 i * (d2 i * x i) = d2 i * (d1 i * x i)
      ring
  let v : WithLp 2 (Fin 2 → BC) := WithLp.toLp 2 ![1, 0]
  have hvne : v ≠ 0 := fun hz ↦
    (one_ne_zero : (1 : BC) ≠ 0) (by simpa [v] using congrFun (congrArg WithLp.ofLp hz) 0)
  have hv_mem : (1, 3) ∈ bcJointApproxPointSpectrum T₁ T₂ := by
    refine bcJointPointSpectrum_subset_approx T₁ T₂ ⟨v, hvne, ?_, ?_⟩
    · apply WithLp.ofLp_injective 2; funext i; fin_cases i
      · change (1 : BC) * 1 = (1 : BC) * 1; rfl
      · change (2 : BC) * 0 = (1 : BC) * 0; simp
    · apply WithLp.ofLp_injective 2; funext i; fin_cases i
      · change (3 : BC) * 1 = (3 : BC) * 1; rfl
      · change (4 : BC) * 0 = (3 : BC) * 0; simp
  refine ⟨T₁, T₂, hcomm, fun hbdd ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨lam, hlam, hgt⟩ :=
    bcJointApproxPointSpectrum_unbounded T₁ T₂ ⟨(1, 3), hv_mem⟩ (2 * max C 0)
  have hle : ‖lam‖ ≤ C := hC lam hlam
  have h1 : ‖lam.1‖ ≤ max C 0 := (le_max_left ‖lam.1‖ ‖lam.2‖).trans (hle.trans (le_max_left C 0))
  have h2 : ‖lam.2‖ ≤ max C 0 := (le_max_right ‖lam.1‖ ‖lam.2‖).trans (hle.trans (le_max_left C 0))
  linarith

private def shiftLeftIdSum :
    BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) →L[BC]
      BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) :=
  LinearMap.mkContinuous
    ({ toFun := fun g ↦ ⟨shiftSeqℂ g.fst, g.snd⟩
       map_add' := fun g₁ g₂ ↦ BicomplexHilbertSum.ext
         (lp.ext <| funext fun n ↦ by
           cases n with
           | zero =>
             change shiftSeqℂ (g₁.fst + g₂.fst) 0 = (shiftSeqℂ g₁.fst + shiftSeqℂ g₂.fst) 0
             rw [lp.coeFn_add, Pi.add_apply, shiftSeqℂ_zero, shiftSeqℂ_zero,
               shiftSeqℂ_zero, add_zero]
           | succ k => rfl)
         rfl
       map_smul' := fun α g ↦ BicomplexHilbertSum.ext
         (lp.ext <| funext fun n ↦ by
           cases n with
           | zero =>
             change shiftSeqℂ (idem₁ α • g.fst) 0 = (idem₁ α • shiftSeqℂ g.fst) 0
             rw [lp.coeFn_smul, Pi.smul_apply, shiftSeqℂ_zero, shiftSeqℂ_zero, smul_zero]
           | succ k => rfl)
         rfl } :
       BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[BC]
         BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2))
    1 fun g ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), bicomplexSum_norm_eq,
        bicomplexSum_norm_eq]
      have h1 : ‖shiftSeqℂ g.fst‖ = ‖g.fst‖ := shiftSeq_norm_eq g.fst (shiftSeqℂ g.fst) rfl
      change ((1 / Real.sqrt 2) * Real.sqrt (‖shiftSeqℂ g.fst‖ ^ 2 + ‖g.snd‖ ^ 2)) ^ 2 ≤ _
      rw [h1]

/-- Counterexample refuting both the preprint's literal residual-spectrum union and the naive
componentwise residual-spectrum union: on `BicomplexHilbertSum (lp 2 ℂ) (lp 2 ℂ)`, the commuting
pair `(shiftLeftIdSum, 0)` has `lam = (e₂, 0)` in `(σ_r(B₁', B₂') e₁ + ℂ² e₂)` (hence also in
`σ_p(B₁'*, B₂'*)^* e₁ + ℂ² e₂`), yet `lam ∈ σ_p(B₁, B₂)` and hence `lam ∉ σ_r(B₁, B₂)`. -/
theorem exists_not_bcJointResidualSpectrum_eq_union :
    ∃ B₁ B₂ :
        BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) →L[BC]
          BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2),
      B₁ ∘L B₂ = B₂ ∘L B₁ ∧
      bcJointResidualSpectrum B₁ B₂ ≠
        ({ lam | ∃ mu : ℂ × ℂ,
              (star mu.1, star mu.2) ∈
                complexJointPointSpectrum (idemOp₁ B₁).adjoint (idemOp₁ B₂).adjoint ∧
              ∃ gam : ℂ × ℂ, lam = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) } ∪
          { lam | ∃ mu : ℂ × ℂ, ∃ gam : ℂ × ℂ,
              (star gam.1, star gam.2) ∈
                complexJointPointSpectrum (idemOp₂ B₁).adjoint (idemOp₂ B₂).adjoint ∧
              lam = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) }) ∧
      bcJointResidualSpectrum B₁ B₂ ≠
        ({ lam | (idem₁ lam.1, idem₁ lam.2) ∈
            complexJointResidualSpectrum (idemOp₁ B₁) (idemOp₁ B₂) } ∪
          { lam | (idem₂ lam.1, idem₂ lam.2) ∈
            complexJointResidualSpectrum (idemOp₂ B₁) (idemOp₂ B₂) }) := by
  let H := BicomplexHilbertSum (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)
  let B₁ : H →L[BC] H := shiftLeftIdSum
  let B₂ : H →L[BC] H := 0
  have hcomm : B₁ ∘L B₂ = B₂ ∘L B₁ := by ext g <;> simp [B₂]
  let z₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  let wb : H := ⟨z₀, 0⟩
  have hwb_mem₁ : wb ∈ idemSubspace₁ H := by
    rw [mem_idemSubspace₁_iff]
    exact BicomplexHilbertSum.ext (by change idem₁ e₁ • z₀ = z₀; simp)
      (by change idem₂ e₁ • (0 : lp (fun _ : ℕ ↦ ℂ) 2) = 0; simp)
  let u₁ : idemSubspace₁ H := ⟨wb, hwb_mem₁⟩
  have hu₁_ne : u₁ ≠ 0 := by
    intro hz
    have h0 := congrArg (fun g : idemSubspace₁ H ↦ g.1.fst 0) hz
    have hu0 : u₁.1.fst 0 = (1 : ℂ) := by simp [u₁, wb, z₀, lp.single_apply]
    have hz0 : (0 : idemSubspace₁ H).1.fst 0 = 0 := rfl
    rw [h0, hz0] at hu0
    exact one_ne_zero hu0.symm
  have hBw : bcAdjoint B₁ wb = 0 :=
    bicomplexSum_shift_fst_adjoint_single B₁ (fun _ ↦ rfl) fun g hg ↦ hg
  have hadj_mem : (0, 0) ∈ complexJointPointSpectrum (idemOp₁ B₁).adjoint (idemOp₁ B₂).adjoint := by
    refine ⟨u₁, hu₁_ne, ?_, ?_⟩
    · rw [← idemOp₁_bcAdjoint, zero_smul]
      exact Subtype.ext hBw
    · rw [← idemOp₁_bcAdjoint, zero_smul]
      apply Subtype.ext
      change (bcAdjoint B₂) wb = (0 : H)
      simp [B₂]
  have hnot_eig₁ : (0, 0) ∉ complexJointPointSpectrum (idemOp₁ B₁) (idemOp₁ B₂) := by
    rintro ⟨u, hu0, hu1, -⟩
    apply hu0
    apply Subtype.ext
    have hu1' : (idemOp₁ B₁ u : H) = 0 := by
      have hval := congrArg Subtype.val hu1
      simpa only [zero_smul, ZeroMemClass.coe_zero] using hval
    have hfst : u.1.fst = 0 := lp.ext <| funext fun n ↦
      congrArg (fun g : H ↦ g.fst (n + 1)) hu1'
    have hsnd : u.1.snd = 0 := by
      have he1 := congrArg BicomplexHilbertSum.snd ((mem_idemSubspace₁_iff u.1).mp u.2)
      change idem₂ e₁ • u.1.snd = u.1.snd at he1
      simpa using he1.symm
    exact BicomplexHilbertSum.ext hfst hsnd
  have hres₁ : (0, 0) ∈ complexJointResidualSpectrum (idemOp₁ B₁) (idemOp₁ B₂) :=
    ⟨by simpa using hadj_mem, hnot_eig₁⟩
  let lam : BC × BC := (e₂, 0)
  have hlam_eig : lam ∈ bcJointPointSpectrum B₁ B₂ := by
    let v : H := ⟨0, z₀⟩
    have hvne : v ≠ 0 := by
      intro hz
      have h0 := congrArg (fun g : H ↦ g.snd 0) hz
      have hv0 : v.snd 0 = (1 : ℂ) := by simp [v, z₀, lp.single_apply]
      have hz0 : (0 : H).snd 0 = 0 := rfl
      rw [h0, hz0] at hv0
      exact one_ne_zero hv0.symm
    refine ⟨v, hvne, ?_, ?_⟩
    · apply BicomplexHilbertSum.ext
      · change shiftSeqℂ (0 : lp (fun _ : ℕ ↦ ℂ) 2) = idem₁ e₂ • (0 : lp (fun _ : ℕ ↦ ℂ) 2)
        rw [smul_zero]; exact lp.ext <| funext fun n ↦ by cases n <;> rfl
      · change z₀ = idem₂ e₂ • z₀; simp
    · simp [B₂, lam]
  have hlam_not_res : lam ∉ bcJointResidualSpectrum B₁ B₂ := fun h ↦ h.2 hlam_eig
  have hlam_lit : lam ∈
      ({ p : BC × BC | ∃ mu : ℂ × ℂ,
            (star mu.1, star mu.2) ∈
              complexJointPointSpectrum (idemOp₁ B₁).adjoint (idemOp₁ B₂).adjoint ∧
            ∃ gam : ℂ × ℂ, p = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) } ∪
        { p : BC × BC | ∃ mu : ℂ × ℂ, ∃ gam : ℂ × ℂ,
            (star gam.1, star gam.2) ∈
              complexJointPointSpectrum (idemOp₂ B₁).adjoint (idemOp₂ B₂).adjoint ∧
            p = (mu.1 • e₁ + gam.1 • e₂, mu.2 • e₁ + gam.2 • e₂) }) :=
    Or.inl ⟨(0, 0), by simpa using hadj_mem, (1, 0),
      Prod.ext (by simp [lam]) (by simp [lam])⟩
  have hlam_comp : lam ∈
      ({ p : BC × BC | (idem₁ p.1, idem₁ p.2) ∈
          complexJointResidualSpectrum (idemOp₁ B₁) (idemOp₁ B₂) } ∪
        { p : BC × BC | (idem₂ p.1, idem₂ p.2) ∈
          complexJointResidualSpectrum (idemOp₂ B₁) (idemOp₂ B₂) }) :=
    Or.inl (by simpa [lam] using hres₁)
  refine ⟨B₁, B₂, hcomm, ?_, ?_⟩
  · intro heq; rw [← heq] at hlam_lit; exact hlam_not_res hlam_lit
  · intro heq; rw [← heq] at hlam_comp; exact hlam_not_res hlam_comp

end ErrataCounterexamples

end Papers.arxiv_2409_09038

end
