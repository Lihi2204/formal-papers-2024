module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Popescu, "Noncommutative domains,
   universal operator models, and operator algebras, II", arXiv:2404.09073,
   https://arxiv.org/abs/2404.09073. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09073.UniversalModel

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact

/-!
# Regular-Domain Completely Positive Map and Purity Equivalence

Formalization of the regular-domain completely positive map $\Phi_{g^{-1}, T}$ and the purity
characterization for tuples in regular noncommutative domains from Section 2 of Gelu Popescu,
*Noncommutative domains, universal operator models, and operator algebras, II* (`arXiv:2404.09073`),
verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder ENNReal NNReal

universe u v

/-! ### Operator, Positivity, and Convergence Helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem re_inner_self_sq (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

theorem ofCLM_sum' {ι : Type*} (s : Finset ι) (f : ι → (H →L[ℂ] H)) :
    ContinuousLinearMapWOT.ofCLM (∑ i ∈ s, f i) = ∑ i ∈ s, ContinuousLinearMapWOT.ofCLM (f i) :=
  map_sum ContinuousLinearMapWOT.addEquiv.symm f s

theorem summable_of_tsum_ofReal_eq {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {L : ℝ}
    (hL : 0 ≤ L) (h : ∑' i, ENNReal.ofReal (f i) = ENNReal.ofReal L) :
    Summable f ∧ ∑' i, f i = L := by
  have hsum : Summable f := summable_of_sum_le hf fun s ↦ (ENNReal.ofReal_le_ofReal_iff hL).mp <|
    (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf i).symm ▸ h ▸
      CompleteLattice.summable.sum_le_tsum s fun _ _ ↦ zero_le
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hsum] at h
  exact ⟨hsum, (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf) hL).mp h⟩

theorem summable_of_tsum_ofReal_le {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {L : ℝ}
    (hL : 0 ≤ L) (h : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal L) :
    Summable f ∧ ∑' i, f i ≤ L := by
  have hsum : Summable f := summable_of_sum_le hf fun s ↦ (ENNReal.ofReal_le_ofReal_iff hL).mp <|
    (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf i).symm ▸
      (CompleteLattice.summable.sum_le_tsum s fun _ _ ↦ zero_le).trans h
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hsum] at h
  exact ⟨hsum, (ENNReal.ofReal_le_ofReal_iff hL).mp h⟩

private theorem nonneg_real_smul_one {r : ℝ} (hr : 0 ≤ r) : 0 ≤ (r : ℂ) • (1 : H →L[ℂ] H) :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr <|
    ContinuousLinearMap.isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hr)

theorem re_inner_le_of_le {A B : H →L[ℂ] H} (h : A ≤ B) (x : H) :
    (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re := by
  have hp := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right x
  simpa only [RCLike.re_to_complex, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] using hp

variable [CompleteSpace H]

theorem norm_sqrt_apply_sq {Δ : H →L[ℂ] H} (hΔ : 0 ≤ Δ) (y : H) :
    ‖CFC.sqrt Δ y‖ ^ 2 = (⟪y, Δ y⟫_ℂ).re := by
  have hsq := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Δ)).isSelfAdjoint
  have h1 : ⟪CFC.sqrt Δ y, CFC.sqrt Δ y⟫_ℂ = ⟪y, Δ y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.isSelfAdjoint_iff'.mp hsq,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, CFC.sqrt_mul_sqrt_self Δ hΔ]
  rw [← h1, re_inner_self_sq]

private theorem re_inner_nonneg_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) (x : H) :
    0 ≤ (⟪x, A x⟫_ℂ).re := by
  rw [← norm_sqrt_apply_sq hA x]; exact sq_nonneg _

private theorem isSelfAdjoint_real_smul_one (r : ℝ) :
    IsSelfAdjoint ((r : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]

theorem isPositive_conj_adjoint {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Δ : H →L[ℂ] H} (hΔ : 0 ≤ Δ) (V : H →L[ℂ] K) : 0 ≤ V ∘L Δ ∘L V† := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  have hΔp := ContinuousLinearMap.nonneg_iff_isPositive.mp hΔ
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hΔp.isSelfAdjoint,
      ContinuousLinearMap.comp_assoc]
  · change 0 ≤ RCLike.re ⟪(V ∘L Δ ∘L V†) x, x⟫_ℂ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right]
    exact hΔp.re_inner_nonneg_left (V.adjoint x)

theorem le_of_re_inner_le {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ x : H, (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re) : A ≤ B := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨hB.sub hA, fun x ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪(B - A) x, x⟫_ℂ
  rw [inner_re_symm, RCLike.re_to_complex, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]
  exact h x

private theorem selfAdjoint_le_norm_smul_one {Y : H →L[ℂ] H} (hY : IsSelfAdjoint Y) :
    Y ≤ (‖Y‖ : ℂ) • (1 : H →L[ℂ] H) := by
  refine le_of_re_inner_le hY (isSelfAdjoint_real_smul_one ‖Y‖) fun x ↦ ?_
  rw [smul_apply, one_apply_eq_self, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, re_inner_self_sq]
  have h1 : (⟪x, Y x⟫_ℂ).re ≤ ‖x‖ * ‖Y x‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 := mul_le_mul_of_nonneg_left (Y.le_opNorm x) (norm_nonneg x)
  linarith [sq ‖x‖]

private theorem norm_apply_sq_le_re_inner {A : H →L[ℂ] H} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (x : H) :
    ‖A x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re := by
  have hsqrt : ‖CFC.sqrt A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    have hsq : ‖CFC.sqrt A y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [norm_sqrt_apply_sq hA0 y]
      simpa only [one_apply_eq_self, re_inner_self_sq] using re_inner_le_of_le hA1 y
    rw [one_mul]; nlinarith [norm_nonneg (CFC.sqrt A y), norm_nonneg y]
  have hle : ‖A x‖ ≤ ‖CFC.sqrt A x‖ := by
    have hmul : A x = CFC.sqrt A (CFC.sqrt A x) := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        CFC.sqrt_mul_sqrt_self A hA0]
    rw [hmul]
    exact (CFC.sqrt A).le_opNorm _ |>.trans (mul_le_of_le_one_left (norm_nonneg _) hsqrt)
  rw [← norm_sqrt_apply_sq hA0 x]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle

theorem tendsto_zero_of_re_inner_le {A : ℕ → (H →L[ℂ] H)} (h0 : ∀ k, 0 ≤ A k)
    (h1 : ∀ k, A k ≤ 1) {x : H} (hre : Tendsto (fun k ↦ (⟪x, A k x⟫_ℂ).re) atTop (𝓝 0)) :
    Tendsto (fun k ↦ A k x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖A k x‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ norm_apply_sq_le_re_inner (h0 k) (h1 k) x) hre
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

omit [CompleteSpace H] in
theorem tendsto_apply_zero_of_dense_norm_le {A : ℕ → (H →L[ℂ] H)} {S : Set H} {C : ℝ}
    (hS : Dense S) (hC : ∀ k, ‖A k‖ ≤ C) (hlim : ∀ s ∈ S, Tendsto (fun k ↦ A k s) atTop (𝓝 0))
    (x : H) : Tendsto (fun k ↦ A k x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := max C 0 + 1
  have hM : 0 < M := by positivity
  obtain ⟨u, hxu, hu⟩ := Metric.dense_iff.mp hS x (ε / (2 * M)) (by positivity)
  have hdist : ‖x - u‖ < ε / (2 * M) := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact Metric.mem_ball.mp hxu
  filter_upwards [Metric.tendsto_nhds.mp (hlim u hu) (ε / 2) (by positivity)] with k hk
  rw [dist_zero_right] at hk ⊢
  have h1 : ‖A k (x - u)‖ ≤ max C 0 * ‖x - u‖ :=
    ((A k).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hC k).trans (le_max_left _ _))
      (norm_nonneg _))
  have h2 : max C 0 * ‖x - u‖ < ε / 2 :=
    (mul_le_mul_of_nonneg_right (show max C 0 ≤ M by linarith) (norm_nonneg _)).trans_lt <| by
      have := mul_lt_mul_of_pos_left hdist hM
      rwa [show M * (ε / (2 * M)) = ε / 2 by field_simp] at this
  have hsplit : A k x = A k (x - u) + A k u := by rw [map_sub, sub_add_cancel]
  rw [hsplit]; exact (norm_add_le _ _).trans_lt (by linarith)

theorem isPureTuple_of_isometry_intertwine_any {n : ℕ} {b : FreeMonoid (Fin n) → ℝ}
    {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : Fin n → (H₁ →L[ℂ] H₁)} {S : Fin n → (H₂ →L[ℂ] H₂)} (hS : IsPureTuple b S)
    (V : H₁ →ₗᵢ[ℂ] H₂)
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† = (S i)† ∘L V.toContinuousLinearMap) :
    IsPureTuple b T := by
  let Vc := V.toContinuousLinearMap
  have hVword : ∀ α, Vc ∘L (wordOp T α)† = (wordOp S α)† ∘L Vc := fun α ↦ by
    induction α using FreeMonoid.mulRecOn with
    | one => ext x; simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
    | of_mul i α ih =>
      rw [wordOp_adjoint_mul, wordOp_adjoint_mul, wordOp_of, wordOp_of]
      calc Vc ∘L ((wordOp T α)† * (T i)†) = (Vc ∘L (wordOp T α)†) ∘L (T i)† := by
            rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
        _ = (wordOp S α)† ∘L (Vc ∘L (T i)†) := by rw [ih, ContinuousLinearMap.comp_assoc]
        _ = ((wordOp S α)† * (S i)†) ∘L Vc := by
            rw [hV i, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hconj : ∀ (A : H₂ →L[ℂ] H₂) (α : FreeMonoid (Fin n)),
      wordOp T α * (Vc† ∘L A ∘L Vc) * (wordOp T α)† =
        Vc† ∘L (wordOp S α * A * (wordOp S α)†) ∘L Vc := fun A α ↦ by
    have hVword' : wordOp T α ∘L Vc† = Vc† ∘L wordOp S α := by
      have h := congrArg ContinuousLinearMap.adjoint (hVword α)
      simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using h
    calc wordOp T α * (Vc† ∘L A ∘L Vc) * (wordOp T α)†
        = (wordOp T α ∘L Vc†) ∘L A ∘L (Vc ∘L (wordOp T α)†) := by
          simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = Vc† ∘L (wordOp S α * A * (wordOp S α)†) ∘L Vc := by
          rw [hVword', hVword α]
          simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  let ΔT := Vc† ∘L defectOp b S ∘L Vc
  have hΔT : HasDefectOp b T ΔT := (hasDefectOp_iff_inner b T ΔT).mpr fun x y ↦ by
    have hlim := (hasDefectOp_iff_inner b S (defectOp b S)).mp hS.inNoncommDomain.hasDefectOp
      (V x) (V y)
    have hEq : ⟪V x, defectOp b S (V y)⟫_ℂ = ⟪x, ΔT y⟫_ℂ := by
      change ⟪Vc x, defectOp b S (Vc y)⟫_ℂ = ⟪x, Vc.adjoint (defectOp b S (Vc y))⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [hEq] at hlim
    refine hlim.congr fun k ↦ ?_
    simp only [defectPartialSum_def, sum_apply, inner_sum, smul_apply, inner_smul_right]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun α _ ↦ congrArg _ ?_
    have h1 := hconj 1 α
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, V.adjoint_comp_self,
      ← ContinuousLinearMap.one_def, mul_one, mul_one] at h1
    rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]; rfl
  have hΔT0 : 0 ≤ ΔT := by
    have h := isPositive_conj_adjoint hS.inNoncommDomain.defectOp_nonneg (Vc†)
    rwa [ContinuousLinearMap.adjoint_adjoint] at h
  have hsum : HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
      ((b α : ℂ) • (wordOp T α * ΔT * (wordOp T α)†)))
      (ContinuousLinearMapWOT.ofCLM (1 : H₁ →L[ℂ] H₁)) := by
    refine (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun x y ↦ ?_).congr
      fun s ↦ ofCLM_sum' s _
    have hinner := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
      ((isPureTuple_iff b S).mp hS).2) (V x) (V y)
    have h1 : ⟪V y, (ContinuousLinearMapWOT.ofCLM (1 : H₂ →L[ℂ] H₂)) (V x)⟫_ℂ =
        ⟪y, (ContinuousLinearMapWOT.ofCLM (1 : H₁ →L[ℂ] H₁)) x⟫_ℂ := by
      simp only [ContinuousLinearMapWOT.ofCLM_apply, one_apply_eq_self, V.inner_map_map]
    rw [h1] at hinner
    refine hinner.congr fun s ↦ ?_; rw [← ofCLM_sum']
    simp only [ContinuousLinearMapWOT.ofCLM_apply, sum_apply, inner_sum, smul_apply,
      inner_smul_right]
    refine Finset.sum_congr rfl fun α _ ↦ congrArg _ ?_
    rw [hconj (defectOp b S) α, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]; rfl
  refine (isPureTuple_iff b T).mpr
    ⟨(inNoncommDomain_iff b T).mpr ⟨ΔT, hΔT, hΔT0, 1, le_rfl, hsum⟩, ?_⟩
  rwa [defectOp_eq_of_hasDefectOp hΔT]

end Helpers

/-! ### Section 1: Regular-Domain CP Map `regularPhi` and Purity Equivalence -/

section RegularPhi

variable {n : ℕ}

/-- The $k$-th Cauchy power $c^{*k}$ of a formal power series `c : FreeMonoid (Fin n) → ℝ`. -/
def seriesPow (c : FreeMonoid (Fin n) → ℝ) : ℕ → FreeMonoid (Fin n) → ℝ
  | 0, γ => if γ = 1 then 1 else 0
  | k + 1, γ => seriesMul c (seriesPow c k) γ

theorem seriesPow_zero (c : FreeMonoid (Fin n) → ℝ) (γ : FreeMonoid (Fin n)) :
    seriesPow c 0 γ = if γ = 1 then 1 else 0 := by rfl

theorem seriesPow_succ (c : FreeMonoid (Fin n) → ℝ) (k : ℕ) (γ : FreeMonoid (Fin n)) :
    seriesPow c (k + 1) γ = seriesMul c (seriesPow c k) γ := by rfl

theorem seriesPow_nonneg {c : FreeMonoid (Fin n) → ℝ} (hc : ∀ α, 0 ≤ c α) :
    ∀ k γ, 0 ≤ seriesPow c k γ
  | 0, γ => by rw [seriesPow_zero]; split_ifs <;> norm_num
  | k + 1, γ => by
    rw [seriesPow_succ, seriesMul_def]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hc _) (seriesPow_nonneg hc k _)

theorem seriesPow_eq_zero_of_lt {c : FreeMonoid (Fin n) → ℝ} (hc1 : c 1 = 0) :
    ∀ {k : ℕ} {γ : FreeMonoid (Fin n)}, γ.toList.length < k → seriesPow c k γ = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, γ, h => by
    rw [seriesPow_succ, seriesMul_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [hc1]
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hlen0 : γ.toList.length = 0 := by omega
        have htake : FreeMonoid.ofList (γ.toList.take j) = 1 := by
          rw [List.eq_nil_of_length_eq_zero hlen0, List.take_nil]; rfl
        rw [htake, hc1, zero_mul]
      · rw [seriesPow_eq_zero_of_lt hc1 (by simp only [List.length_drop]; omega), mul_zero]

/-- Telescoping series identity: $b_\gamma = \sum_{k=0}^{|\gamma|} c^{*k}_\gamma$ where
$c_\alpha = -\mathrm{formalInv}(b)_\alpha$ for $\alpha \ne 1$. -/
theorem regular_series_coeff_eq {b : FreeMonoid (Fin n) → ℝ} (hb1 : b 1 = 1)
    (γ : FreeMonoid (Fin n)) :
    b γ = ∑ k ∈ Finset.range (γ.toList.length + 1),
      seriesPow (fun α ↦ if α = 1 then 0 else -formalInv b α) k γ := by
  let c : FreeMonoid (Fin n) → ℝ := fun α ↦ if α = 1 then 0 else -formalInv b α
  have hc1 : c 1 = 0 := by simp [c]
  let s : FreeMonoid (Fin n) → ℝ := fun w ↦ ∑ k ∈ Finset.range (w.toList.length + 1),
    seriesPow c k w
  have hs_ge : ∀ (w : FreeMonoid (Fin n)) (M : ℕ), w.toList.length ≤ M →
      s w = ∑ k ∈ Finset.range (M + 1), seriesPow c k w := fun w M hM ↦
    Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hM 1)) fun k hk hnot ↦ by
      rw [Finset.mem_range] at hk hnot; exact seriesPow_eq_zero_of_lt hc1 (by omega)
  suffices hinv : ∀ w, seriesMul (formalInv b) s w = if w = 1 then 1 else 0 by
    have hEq := formalInv_unique_right (formalInv_one b) hinv γ
    rw [formalInv_formalInv hb1 γ] at hEq; exact hEq.symm
  intro w; set L := w.toList.length
  have ha : ∀ α, formalInv b α = (if α = 1 then 1 else 0) - c α := fun α ↦ by
    dsimp [c]; split_ifs with h <;> simp [h]
  have hsplit : seriesMul (formalInv b) s w = s w - seriesMul c s w := by
    rw [seriesMul_def, seriesMul_def]; simp_rw [ha, sub_mul, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      have hjl : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : FreeMonoid.ofList (w.toList.take j) ≠ 1 := fun h ↦ by
        have := congrArg (fun z : FreeMonoid (Fin n) ↦ z.toList.length) h
        simp only [List.length_take_of_le hjl, FreeMonoid.toList_one, List.length_nil] at this
        omega
      simp [hne]
    · simp
  have hcs : seriesMul c s w = ∑ k ∈ Finset.range L, seriesPow c (k + 1) w := by
    rw [seriesMul_def,
      Finset.sum_congr rfl fun j _ ↦ by rw [hs_ge _ L (by simp [L]), Finset.mul_sum],
      Finset.sum_comm, Finset.sum_range_succ,
      show ∑ j ∈ Finset.range (L + 1), c (FreeMonoid.ofList (w.toList.take j)) *
          seriesPow c L (FreeMonoid.ofList (w.toList.drop j)) = 0 from by
        rw [← seriesMul_def, ← seriesPow_succ]
        exact seriesPow_eq_zero_of_lt hc1 (Nat.lt_succ_self L), add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [seriesPow_succ, seriesMul_def]
  rw [hsplit, hcs]; dsimp [s]; rw [Finset.sum_range_succ', seriesPow_zero]; ring

/-- Equivalence between split positions in a word `γ : FreeMonoid (Fin n)` and pairs of words
`(α, β)` with `α * β = γ`. -/
def wordSplitEquiv (n : ℕ) :
    ((γ : FreeMonoid (Fin n)) × Fin (γ.toList.length + 1)) ≃
      FreeMonoid (Fin n) × FreeMonoid (Fin n) where
  toFun p := (FreeMonoid.ofList (p.1.toList.take p.2.1),
    FreeMonoid.ofList (p.1.toList.drop p.2.1))
  invFun q := ⟨q.1 * q.2, ⟨q.1.toList.length, by simp⟩⟩
  left_inv := fun ⟨γ, j⟩ ↦ by
    have hj : j.1 ≤ γ.toList.length := Nat.lt_succ_iff.mp j.2
    have hγ : FreeMonoid.ofList (γ.toList.take j.1) * FreeMonoid.ofList (γ.toList.drop j.1) = γ :=
      FreeMonoid.ext_iff.mpr (by simp)
    refine Sigma.ext hγ ((Fin.heq_ext_iff ?_).mpr (by simp [hj]))
    change (FreeMonoid.ofList (γ.toList.take j.1) *
      FreeMonoid.ofList (γ.toList.drop j.1)).toList.length + 1 = γ.toList.length + 1; rw [hγ]
  right_inv := fun ⟨_, _⟩ ↦
    Prod.ext (FreeMonoid.ext_iff.mpr (by simp)) (FreeMonoid.ext_iff.mpr (by simp))

theorem wordSplitEquiv_apply (n : ℕ) (γ : FreeMonoid (Fin n)) (j : Fin (γ.toList.length + 1)) :
    wordSplitEquiv n ⟨γ, j⟩ =
      (FreeMonoid.ofList (γ.toList.take j.1), FreeMonoid.ofList (γ.toList.drop j.1)) := by
  rfl

private theorem wordsOfLength_disjoint (n : ℕ) {p q : ℕ} (hpq : p ≠ q) :
    Disjoint (wordsOfLength n p) (wordsOfLength n q) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hpq ((mem_wordsOfLength_iff.mp h1).symm.trans (mem_wordsOfLength_iff.mp h2))

theorem sum_range_wordsOfLength {M : Type*} [AddCommMonoid M]
    (f : FreeMonoid (Fin n) → M) (hf1 : f 1 = 0) (k : ℕ) :
    ∑ α ∈ (Finset.range (k + 1)).biUnion (wordsOfLength n), f α =
      ∑ p ∈ Finset.Icc 1 k, ∑ α ∈ wordsOfLength n p, f α := by
  rw [Finset.sum_biUnion fun p _ q _ hpq ↦ wordsOfLength_disjoint n hpq]
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), wordsOfLength_zero, Finset.sum_singleton, hf1, zero_add]

section OperatorPhi

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The $k$-th partial sum $\sum_{1 \le |\alpha| \le k} c_\alpha T_\alpha Y T_\alpha^*$ of the
regular-domain completely positive map, with $c_\alpha = -\mathrm{formalInv}(b)_\alpha$. -/
noncomputable def regularPhiPartialSum (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H))
    (Y : H →L[ℂ] H) (k : ℕ) : H →L[ℂ] H :=
  ∑ p ∈ Finset.Icc 1 k,
    ∑ α ∈ wordsOfLength n p, ((-formalInv b α : ℝ) : ℂ) • (wordOp T α * Y * (wordOp T α)†)

theorem regularPhiPartialSum_def (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H))
    (Y : H →L[ℂ] H) (k : ℕ) :
    regularPhiPartialSum b T Y k = ∑ p ∈ Finset.Icc 1 k,
      ∑ α ∈ wordsOfLength n p, ((-formalInv b α : ℝ) : ℂ) • (wordOp T α * Y * (wordOp T α)†) := by
  rfl

/-- Defect partial sums relate to `regularPhiPartialSum` by $\Delta_k(T, T^*) = I - \Phi_k(I)$. -/
theorem defectPartialSum_eq_one_sub_regularPhiPartialSum (b : FreeMonoid (Fin n) → ℝ)
    (T : Fin n → (H →L[ℂ] H)) (k : ℕ) :
    defectPartialSum (formalInv b) T k = 1 - regularPhiPartialSum b T 1 k := by
  rw [defectPartialSum_def, regularPhiPartialSum_def]
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), wordsOfLength_zero, Finset.sum_singleton,
    formalInv_one, wordOp_one, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id,
    ← ContinuousLinearMap.one_def, mul_one, Complex.ofReal_one, one_smul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [mul_one, Complex.ofReal_neg, neg_smul, neg_neg]

/-- The completely positive map $\Phi_{g^{-1}, T}(Y) = \sum_{|\alpha| \ge 1} c_\alpha T_\alpha Y
T_\alpha^*$ associated with a regular domain $\mathcal{D}_{g^{-1}}$. -/
noncomputable def regularPhi (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H))
    (Y : H →L[ℂ] H) : H →L[ℂ] H :=
  let _ := Classical.propDecidable (∃ L : H →L[ℂ] H,
    Tendsto (fun k ↦ ContinuousLinearMapWOT.ofCLM (regularPhiPartialSum b T Y k))
      atTop (𝓝 (ContinuousLinearMapWOT.ofCLM L)))
  if h : ∃ L : H →L[ℂ] H,
    Tendsto (fun k ↦ ContinuousLinearMapWOT.ofCLM (regularPhiPartialSum b T Y k))
      atTop (𝓝 (ContinuousLinearMapWOT.ofCLM L)) then h.choose else 0

theorem regularPhi_eq_of_tendsto {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    {Y L : H →L[ℂ] H}
    (hL : Tendsto (fun k ↦ ContinuousLinearMapWOT.ofCLM (regularPhiPartialSum b T Y k))
      atTop (𝓝 (ContinuousLinearMapWOT.ofCLM L))) : regularPhi b T Y = L := by
  have hspec : Tendsto (fun k ↦ ContinuousLinearMapWOT.ofCLM (regularPhiPartialSum b T Y k))
      atTop (𝓝 (ContinuousLinearMapWOT.ofCLM (regularPhi b T Y))) := by
    unfold regularPhi; dsimp only; split_ifs with h
    · exact h.choose_spec
    · exact absurd ⟨L, hL⟩ h
  exact ContinuousLinearMapWOT.ofCLM_injective (tendsto_nhds_unique hspec hL)

theorem regularPhi_tendsto_of_hasSum {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    {Y L : H →L[ℂ] H}
    (hL : HasSum (fun α : FreeMonoid (Fin n) ↦
      ContinuousLinearMapWOT.ofCLM (if α = 1 then (0 : H →L[ℂ] H)
        else ((-formalInv b α : ℝ) : ℂ) • (wordOp T α * Y * (wordOp T α)†)))
      (ContinuousLinearMapWOT.ofCLM L)) :
    Tendsto (fun k ↦ ContinuousLinearMapWOT.ofCLM (regularPhiPartialSum b T Y k))
      atTop (𝓝 (ContinuousLinearMapWOT.ofCLM L)) := by
  have hStend : Tendsto (fun k ↦ (Finset.range (k + 1)).biUnion (wordsOfLength n)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun t ↦ Filter.eventually_atTop.mpr
      ⟨t.sup (fun α ↦ α.toList.length), fun k hk α hα ↦ Finset.mem_biUnion.mpr
        ⟨α.toList.length, Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Finset.le_sup (f := fun w : FreeMonoid (Fin n) ↦ w.toList.length) hα).trans hk)),
          mem_wordsOfLength_iff.mpr rfl⟩⟩
  refine (hL.comp hStend).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← ofCLM_sum', sum_range_wordsOfLength _ (by simp) k]; congr 1
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun α hα ↦
    ite_eq_right_iff.mpr fun h1 ↦ by
      have hlen := mem_wordsOfLength_iff.mp hα
      rw [h1, FreeMonoid.toList_one, List.length_nil] at hlen
      have := (Finset.mem_Icc.mp hp).1; omega

/-- A tuple in a regular domain satisfies the quadratic bound
$\sum_{\alpha \ne 1} c_\alpha \|T_\alpha^* x\|^2 \le \|x\|^2$. -/
theorem regular_sum_le_of_inNoncommDomain {b : FreeMonoid (Fin n) → ℝ} (hreg : IsRegular b)
    {T : Fin n → (H →L[ℂ] H)} (hT : InNoncommDomain b T) (x : H)
    (s : Finset (FreeMonoid (Fin n))) :
    ∑ α ∈ s.filter (· ≠ 1), (-formalInv b α) * ‖(wordOp T α).adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hreg' := (isRegular_iff b).mp hreg
  let K : ℕ := s.sup fun α ↦ α.toList.length
  have hmono : ∀ m, K ≤ m →
      ∑ α ∈ s.filter (· ≠ 1), (-formalInv b α) * ‖(wordOp T α).adjoint x‖ ^ 2 ≤
        (⟪x, regularPhiPartialSum b T 1 m x⟫_ℂ).re := fun m hm ↦ by
    rw [regularPhiPartialSum_def, sum_apply, inner_sum, Complex.re_sum]
    have hre : ∀ p ∈ Finset.Icc 1 m,
        (⟪x, (∑ α ∈ wordsOfLength n p, ((-formalInv b α : ℝ) : ℂ) •
          (wordOp T α * 1 * (wordOp T α)†)) x⟫_ℂ).re =
        ∑ α ∈ wordsOfLength n p, (-formalInv b α) * ‖(wordOp T α).adjoint x‖ ^ 2 := fun p _ ↦ by
      rw [sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [mul_one, smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left, re_inner_self_sq]
    rw [Finset.sum_congr rfl hre,
      ← Finset.sum_biUnion fun p _ q _ hpq ↦ wordsOfLength_disjoint n hpq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun α hα ↦ ?_) (fun α hα _ ↦ ?_)
    · rw [Finset.mem_filter] at hα
      have hlen1 : 1 ≤ α.toList.length := by
        by_contra hlt
        exact hα.2 (FreeMonoid.ext_iff.mpr (List.eq_nil_of_length_eq_zero (by omega)))
      exact Finset.mem_biUnion.mpr ⟨α.toList.length, Finset.mem_Icc.mpr ⟨hlen1,
        (Finset.le_sup (f := fun w : FreeMonoid (Fin n) ↦ w.toList.length) hα.1).trans hm⟩,
        mem_wordsOfLength_iff.mpr rfl⟩
    · rcases Finset.mem_biUnion.mp hα with ⟨p, hp, hαp⟩
      have hne : α ≠ 1 := fun h1 ↦ by
        have hlen := mem_wordsOfLength_iff.mp hαp
        rw [h1, FreeMonoid.toList_one, List.length_nil] at hlen
        have := (Finset.mem_Icc.mp hp).1; omega
      exact mul_nonneg (neg_nonneg.mpr (hreg'.2.2.1 α hne)) (sq_nonneg _)
  have htend : Tendsto (fun m ↦ (⟪x, regularPhiPartialSum b T 1 m x⟫_ℂ).re) atTop
      (𝓝 (‖x‖ ^ 2 - (⟪x, defectOp b T x⟫_ℂ).re)) := by
    have hdef := Complex.reCLM.continuous.continuousAt.tendsto.comp
      ((hasDefectOp_iff_inner b T (defectOp b T)).mp hT.hasDefectOp x x)
    refine ((tendsto_const_nhds (x := ‖x‖ ^ 2)).sub hdef).congr fun m ↦ ?_
    simp only [Function.comp_apply, Complex.reCLM_apply,
      defectPartialSum_eq_one_sub_regularPhiPartialSum, sub_apply, one_apply_eq_self,
      inner_sub_right, Complex.sub_re, re_inner_self_sq]; ring
  linarith [ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨K, hmono⟩),
    re_inner_nonneg_of_nonneg hT.defectOp_nonneg x]

section WithBound

variable {b : FreeMonoid (Fin n) → ℝ} (hreg : IsRegular b) {T : Fin n → (H →L[ℂ] H)}
  (hbound : ∀ (x : H) (s : Finset (FreeMonoid (Fin n))),
    ∑ α ∈ s.filter (· ≠ 1), (-formalInv b α) * ‖(wordOp T α).adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2)
include hreg hbound

private theorem regularPhi_hasSum_wot_of_nonneg {Y : H →L[ℂ] H} (hY : 0 ≤ Y) :
    HasSum (fun α : FreeMonoid (Fin n) ↦
      ContinuousLinearMapWOT.ofCLM (if α = 1 then (0 : H →L[ℂ] H)
        else ((-formalInv b α : ℝ) : ℂ) • (wordOp T α * Y * (wordOp T α)†)))
      (ContinuousLinearMapWOT.ofCLM (regularPhi b T Y)) ∧
    regularPhi b T Y ≤ (‖Y‖ : ℂ) • (1 : H →L[ℂ] H) ∧ 0 ≤ regularPhi b T Y := by
  have hreg' := (isRegular_iff b).mp hreg
  let c : FreeMonoid (Fin n) → ℝ := fun α ↦ if α = 1 then 0 else -formalInv b α
  have hc0 : ∀ α, 0 ≤ c α := fun α ↦ by
    dsimp [c]; split_ifs with h
    · exact le_rfl
    · exact neg_nonneg.mpr (hreg'.2.2.1 α h)
  let P : FreeMonoid (Fin n) → (H →L[ℂ] H) := fun α ↦
    if α = 1 then 0 else ((-formalInv b α : ℝ) : ℂ) • (wordOp T α * Y * (wordOp T α)†)
  have hP0 : ∀ α, 0 ≤ P α := fun α ↦ by
    dsimp [P]; split_ifs with h
    · exact le_rfl
    · rw [ContinuousLinearMap.nonneg_iff_isPositive]
      have hp : (wordOp T α * Y * (wordOp T α)†).IsPositive := by
        simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
          (ContinuousLinearMap.nonneg_iff_isPositive.mp hY).conj_adjoint (wordOp T α)
      exact hp.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (neg_nonneg.mpr (hreg'.2.2.1 α h)))
  have hPre : ∀ α x, (⟪x, P α x⟫_ℂ).re = c α * ‖CFC.sqrt Y ((wordOp T α).adjoint x)‖ ^ 2 :=
    fun α x ↦ by
      dsimp only [P, c]; split_ifs with h
      · simp
      · rw [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, mul_apply_eq_comp, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_left, norm_sqrt_apply_sq hY]
  have hYbound : ∀ (x : H) (s : Finset (FreeMonoid (Fin n))),
      ∑ α ∈ s, c α * ‖CFC.sqrt Y ((wordOp T α).adjoint x)‖ ^ 2 ≤ ‖Y‖ * ‖x‖ ^ 2 := fun x s ↦ by
    have h1 : ∑ α ∈ s, c α * ‖CFC.sqrt Y ((wordOp T α).adjoint x)‖ ^ 2 ≤
        ∑ α ∈ s, ‖Y‖ * (c α * ‖(wordOp T α).adjoint x‖ ^ 2) :=
      Finset.sum_le_sum fun α _ ↦ by
        rw [norm_sqrt_apply_sq hY, ← mul_assoc, mul_comm ‖Y‖, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hc0 α)
        simpa only [smul_apply, one_apply_eq_self, inner_smul_right, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_inner_self_sq] using
          re_inner_le_of_le (selfAdjoint_le_norm_smul_one
            (ContinuousLinearMap.nonneg_iff_isPositive.mp hY).isSelfAdjoint)
            ((wordOp T α).adjoint x)
    refine h1.trans ?_
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg Y)
    rw [show ∑ α ∈ s, c α * ‖(wordOp T α).adjoint x‖ ^ 2 =
        ∑ α ∈ s.filter (· ≠ 1), (-formalInv b α) * ‖(wordOp T α).adjoint x‖ ^ 2 by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun α _ ↦ by dsimp [c]; split_ifs <;> simp]
    exact hbound x s
  let A : Finset (FreeMonoid (Fin n)) → (H →L[ℂ] H) := fun s ↦ ∑ α ∈ s, P α
  have hA0 : ∀ s, 0 ≤ A s := fun s ↦ ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_sum s fun α _ ↦
      ContinuousLinearMap.nonneg_iff_isPositive.mp (hP0 α))
  have hAY : ∀ s, A s ≤ (‖Y‖ : ℂ) • (1 : H →L[ℂ] H) := fun s ↦
    le_of_re_inner_le (ContinuousLinearMap.nonneg_iff_isPositive.mp (hA0 s)).isSelfAdjoint
      (isSelfAdjoint_real_smul_one ‖Y‖) fun x ↦ by
        simp only [A, sum_apply, inner_sum, Complex.re_sum, hPre, smul_apply, one_apply_eq_self,
          inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, re_inner_self_sq]; exact hYbound x s
  have hAnorm : ∀ s, ‖A s‖ ≤ ‖Y‖ := fun s ↦
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg (hAY s) (hA0 s)).trans <| by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Y)]
      exact mul_le_of_le_one_right (norm_nonneg Y) ContinuousLinearMap.norm_id_le
  have hsumm_diag : ∀ u : H, Summable fun α ↦ ⟪u, P α u⟫_ℂ := fun u ↦ by
    have hsr := summable_of_sum_le (fun α ↦ mul_nonneg (hc0 α) (sq_nonneg _)) (hYbound u)
    refine (Complex.ofRealCLM.summable hsr).congr fun α ↦ ?_
    have hsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp (hP0 α)).isSymmetric
    have hsym_u : ⟪P α u, u⟫_ℂ = ⟪u, P α u⟫_ℂ := hsym u u
    have hre_eq : ((⟪P α u, u⟫_ℂ).re : ℂ) = ⟪P α u, u⟫_ℂ := by
      simpa using hsym.coe_re_inner_apply_self u
    change ((c α * ‖CFC.sqrt Y ((wordOp T α).adjoint u)‖ ^ 2 : ℝ) : ℂ) = ⟪u, P α u⟫_ℂ
    rw [← hPre, ← hsym_u, hre_eq]
  have hlim : ∀ x y : H, ∃ z : ℂ, Tendsto (fun s ↦ ⟪y, A s x⟫_ℂ) atTop (𝓝 z) := fun x y ↦ by
    have hsumm : Summable fun α ↦ ⟪y, P α x⟫_ℂ := by
      have hpol : ∀ α, ⟪y, P α x⟫_ℂ =
          (⟪y + x, P α (y + x)⟫_ℂ - ⟪y - x, P α (y - x)⟫_ℂ -
            Complex.I * ⟪y + Complex.I • x, P α (y + Complex.I • x)⟫_ℂ +
            Complex.I * ⟪y - Complex.I • x, P α (y - Complex.I • x)⟫_ℂ) / 4 := fun α ↦ by
        have hsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp (hP0 α)).isSymmetric
        have hsym' : ∀ u v, ⟪P α u, v⟫_ℂ = ⟪u, P α v⟫_ℂ := fun u v ↦ hsym u v
        simpa only [ContinuousLinearMap.coe_coe, hsym'] using
          inner_map_polarization' (P α).toLinearMap y x
      simp_rw [hpol]
      exact ((((hsumm_diag (y + x)).sub (hsumm_diag (y - x))).sub
        ((hsumm_diag (y + Complex.I • x)).mul_left Complex.I)).add
        ((hsumm_diag (y - Complex.I • x)).mul_left Complex.I)).div_const 4
    exact ⟨∑' α, ⟪y, P α x⟫_ℂ, hsumm.hasSum.congr fun s ↦ by simp [A, inner_sum]⟩
  obtain ⟨L, -, hLtend⟩ := ContinuousLinearMapWOT.exists_norm_le_tendsto_of_tendsto_inner
    (Eventually.of_forall hAnorm) hlim
  have hLsum : HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM (P α))
      (ContinuousLinearMapWOT.ofCLM L) := hLtend.congr fun s ↦ ofCLM_sum' s P
  have hL0 : 0 ≤ L := by
    rcases ContinuousLinearMapWOT.isClosed_image_ofCLM_Ici.mem_of_tendsto hLtend
        (Eventually.of_forall fun s ↦ ⟨A s, hA0 s, rfl⟩) with ⟨L', hL'0, hL'eq⟩
    rwa [← ContinuousLinearMapWOT.ofCLM_injective hL'eq]
  have hLY : L ≤ (‖Y‖ : ℂ) • (1 : H →L[ℂ] H) := by
    rcases ContinuousLinearMapWOT.isClosed_image_ofCLM_Iic.mem_of_tendsto hLtend
        (Eventually.of_forall fun s ↦ ⟨A s, hAY s, rfl⟩) with ⟨L', hL'Y, hL'eq⟩
    rwa [← ContinuousLinearMapWOT.ofCLM_injective hL'eq]
  rw [regularPhi_eq_of_tendsto (regularPhi_tendsto_of_hasSum hLsum)]; exact ⟨hLsum, hLY, hL0⟩

/-- For a tuple satisfying the regular-domain quadratic bound, the series
$\sum_{|\alpha| \ge 1} c_\alpha T_\alpha Y T_\alpha^*$ converges in WOT to `regularPhi b T Y`. -/
theorem hasSum_wot_regularPhi (Y : H →L[ℂ] H) :
    HasSum (fun α : FreeMonoid (Fin n) ↦
      ContinuousLinearMapWOT.ofCLM (if α = 1 then (0 : H →L[ℂ] H)
        else ((-formalInv b α : ℝ) : ℂ) • (wordOp T α * Y * (wordOp T α)†)))
      (ContinuousLinearMapWOT.ofCLM (regularPhi b T Y)) := by
  let ReY : H →L[ℂ] H := ((2 : ℂ)⁻¹) • (Y + Y†)
  let ImY : H →L[ℂ] H := ((2 * Complex.I : ℂ)⁻¹) • (Y - Y†)
  have hReSA : IsSelfAdjoint ReY := by
    rw [IsSelfAdjoint, star_smul, star_add, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint, add_comm]
    congr 1; simp
  have hImSA : IsSelfAdjoint ImY := by
    rw [IsSelfAdjoint, star_smul, star_sub, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
    rw [show star ((2 * Complex.I : ℂ)⁻¹) = -((2 * Complex.I : ℂ)⁻¹) by simp,
      neg_smul, ← smul_neg, neg_sub]
  let A₁ : H →L[ℂ] H := (‖ReY‖ : ℂ) • (1 : H →L[ℂ] H)
  let B₁ : H →L[ℂ] H := (‖ImY‖ : ℂ) • (1 : H →L[ℂ] H)
  have hYeq : Y = (A₁ - (A₁ - ReY)) + Complex.I • (B₁ - (B₁ - ImY)) := by
    rw [sub_sub_cancel, sub_sub_cancel]; ext x
    simp only [ReY, ImY, add_apply, sub_apply, smul_apply, smul_add, smul_sub, smul_smul]
    have hi : Complex.I ≠ 0 := Complex.I_ne_zero
    have h1 : (2 : ℂ)⁻¹ + Complex.I * (2 * Complex.I)⁻¹ = 1 := by field_simp; ring
    have h2 : (2 : ℂ)⁻¹ - Complex.I * (2 * Complex.I)⁻¹ = 0 := by field_simp; ring
    calc Y x = ((2 : ℂ)⁻¹ + Complex.I * (2 * Complex.I)⁻¹) • Y x +
          ((2 : ℂ)⁻¹ - Complex.I * (2 * Complex.I)⁻¹) • Y.adjoint x := by
          rw [h1, h2, one_smul, zero_smul, add_zero]
      _ = _ := by rw [add_smul, sub_smul]; abel
  have hsA1 := (regularPhi_hasSum_wot_of_nonneg hreg hbound
    (nonneg_real_smul_one (norm_nonneg ReY))).1
  have hsA2 := (regularPhi_hasSum_wot_of_nonneg hreg hbound
    (sub_nonneg.mpr (selfAdjoint_le_norm_smul_one hReSA))).1
  have hsB1 := (regularPhi_hasSum_wot_of_nonneg hreg hbound
    (nonneg_real_smul_one (norm_nonneg ImY))).1
  have hsB2 := (regularPhi_hasSum_wot_of_nonneg hreg hbound
    (sub_nonneg.mpr (selfAdjoint_le_norm_smul_one hImSA))).1
  let L := (regularPhi b T A₁ - regularPhi b T (A₁ - ReY)) +
    Complex.I • (regularPhi b T B₁ - regularPhi b T (B₁ - ImY))
  have hLsum : HasSum (fun α : FreeMonoid (Fin n) ↦
      ContinuousLinearMapWOT.ofCLM (if α = 1 then (0 : H →L[ℂ] H)
        else ((-formalInv b α : ℝ) : ℂ) • (wordOp T α * Y * (wordOp T α)†)))
      (ContinuousLinearMapWOT.ofCLM L) := by
    have hc := (hsA1.sub hsA2).add ((hsB1.sub hsB2).const_smul Complex.I)
    simp only [L, ContinuousLinearMapWOT.ofCLM_add, ContinuousLinearMapWOT.ofCLM_sub,
      ContinuousLinearMapWOT.ofCLM_smul]
    refine hc.congr_fun fun α ↦ ?_; split_ifs with h
    · simp
    · simp only [← ContinuousLinearMapWOT.ofCLM_smul, ← ContinuousLinearMapWOT.ofCLM_sub,
        ← ContinuousLinearMapWOT.ofCLM_add]; congr 1
      let W := wordOp T α; let z : ℂ := ((-formalInv b α : ℝ) : ℂ)
      change z • (W * Y * W†) = z • (W * A₁ * W†) - z • (W * (A₁ - ReY) * W†) +
          Complex.I • (z • (W * B₁ * W†) - z • (W * (B₁ - ImY) * W†))
      rw [hYeq]
      simp only [mul_add, add_mul, smul_add, mul_sub, sub_mul, smul_sub, mul_smul_comm,
        smul_mul_assoc, smul_comm z Complex.I]
  rwa [regularPhi_eq_of_tendsto (regularPhi_tendsto_of_hasSum hLsum)]

/-- The inner product $\langle y, \Phi(Y) x\rangle$ equals the unconditionally convergent series
$\sum_{\alpha \ne 1} c_\alpha \langle T_\alpha^* y, Y T_\alpha^* x\rangle$. -/
theorem hasSum_inner_regularPhi (Y : H →L[ℂ] H) (x y : H) :
    HasSum (fun α : FreeMonoid (Fin n) ↦
      if α = 1 then (0 : ℂ)
      else ((-formalInv b α : ℝ) : ℂ) * ⟪(wordOp T α).adjoint y, Y ((wordOp T α).adjoint x)⟫_ℂ)
      ⟪y, regularPhi b T Y x⟫_ℂ := by
  have h := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
    (hasSum_wot_regularPhi hreg hbound Y)) x y
  refine h.congr fun s ↦ ?_; rw [← ofCLM_sum']
  simp only [ContinuousLinearMapWOT.ofCLM_apply, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; split_ifs with h1
  · simp
  · rw [smul_apply, inner_smul_right, mul_apply_eq_comp, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left]

/-- Additivity of `regularPhi b T`. -/
theorem regularPhi_add (Y₁ Y₂ : H →L[ℂ] H) :
    regularPhi b T (Y₁ + Y₂) = regularPhi b T Y₁ + regularPhi b T Y₂ := by
  have h := (hasSum_wot_regularPhi hreg hbound Y₁).add (hasSum_wot_regularPhi hreg hbound Y₂)
  rw [← ContinuousLinearMapWOT.ofCLM_add] at h
  refine regularPhi_eq_of_tendsto (regularPhi_tendsto_of_hasSum <| h.congr_fun fun α ↦ ?_)
  split_ifs with h1
  · simp
  · rw [← ContinuousLinearMapWOT.ofCLM_add, ← smul_add, mul_add, add_mul]

/-- Scalar homogeneity of `regularPhi b T`. -/
theorem regularPhi_smul (z : ℂ) (Y : H →L[ℂ] H) :
    regularPhi b T (z • Y) = z • regularPhi b T Y := by
  have h := (hasSum_wot_regularPhi hreg hbound Y).const_smul z
  rw [← ContinuousLinearMapWOT.ofCLM_smul] at h
  refine regularPhi_eq_of_tendsto (regularPhi_tendsto_of_hasSum <| h.congr_fun fun α ↦ ?_)
  split_ifs with h1
  · simp
  · rw [← ContinuousLinearMapWOT.ofCLM_smul, mul_smul_comm, smul_mul_assoc, smul_comm]

/-- Subtraction property of `regularPhi b T`. -/
theorem regularPhi_sub (Y₁ Y₂ : H →L[ℂ] H) :
    regularPhi b T (Y₁ - Y₂) = regularPhi b T Y₁ - regularPhi b T Y₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Y₂, regularPhi_add hreg hbound, regularPhi_smul hreg hbound,
    neg_one_smul, ← sub_eq_add_neg]

/-- Positivity preservation of `regularPhi b T`. -/
theorem regularPhi_nonneg {Y : H →L[ℂ] H} (hY : 0 ≤ Y) : 0 ≤ regularPhi b T Y :=
  (regularPhi_hasSum_wot_of_nonneg hreg hbound hY).2.2

/-- Monotonicity of `regularPhi b T` with respect to the Loewner order. -/
theorem regularPhi_mono {Y₁ Y₂ : H →L[ℂ] H} (h : Y₁ ≤ Y₂) :
    regularPhi b T Y₁ ≤ regularPhi b T Y₂ :=
  sub_nonneg.mp <| regularPhi_sub hreg hbound Y₂ Y₁ ▸
    regularPhi_nonneg hreg hbound (sub_nonneg.mpr h)

/-- Iterated monotonicity of `(regularPhi b T)^[k]`. -/
theorem regularPhi_iterate_mono {Y₁ Y₂ : H →L[ℂ] H} (h : Y₁ ≤ Y₂) :
    ∀ k : ℕ, (regularPhi b T)^[k] Y₁ ≤ (regularPhi b T)^[k] Y₂
  | 0 => h
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact regularPhi_mono hreg hbound (regularPhi_iterate_mono h k)

/-- Contraction bound `regularPhi b T 1 ≤ 1`. -/
theorem regularPhi_one_le_one : regularPhi b T 1 ≤ 1 := by
  have h := (regularPhi_hasSum_wot_of_nonneg hreg hbound
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)).2.1
  refine h.trans
    (le_of_re_inner_le (isSelfAdjoint_real_smul_one _) (IsSelfAdjoint.one _) fun x ↦ ?_)
  have h1 : (‖(1 : H →L[ℂ] H)‖ : ℝ) ≤ 1 := ContinuousLinearMap.norm_id_le
  simp only [smul_apply, one_apply_eq_self, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, re_inner_self_sq]
  nlinarith [sq_nonneg ‖x‖]

/-- Two-sided operator bound `-(‖Y‖ • Φ^k(1)) ≤ Φ^k(Y) ≤ ‖Y‖ • Φ^k(1)` for self-adjoint `Y`. -/
theorem regularPhi_iterate_le_norm_smul {Y : H →L[ℂ] H} (hY : IsSelfAdjoint Y) (k : ℕ) :
    -((‖Y‖ : ℂ) • (regularPhi b T)^[k] 1) ≤ (regularPhi b T)^[k] Y ∧
      (regularPhi b T)^[k] Y ≤ (‖Y‖ : ℂ) • (regularPhi b T)^[k] 1 := by
  have hsmul : ∀ (z : ℂ) (Z : H →L[ℂ] H) (m : ℕ),
      (regularPhi b T)^[m] (z • Z) = z • (regularPhi b T)^[m] Z := fun z Z m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, regularPhi_smul hreg hbound,
        Function.iterate_succ_apply']
  have hneg : ∀ (Z : H →L[ℂ] H) (m : ℕ), (regularPhi b T)^[m] (-Z) = -(regularPhi b T)^[m] Z :=
    fun Z m ↦ by rw [← neg_one_smul ℂ Z, hsmul, neg_one_smul]
  have hneg_le : -((‖Y‖ : ℂ) • (1 : H →L[ℂ] H)) ≤ Y := by
    have h := selfAdjoint_le_norm_smul_one hY.neg; rw [norm_neg] at h; exact neg_le.mp h
  refine ⟨?_, ?_⟩
  · have h1 := regularPhi_iterate_mono hreg hbound hneg_le k; rwa [hneg, hsmul] at h1
  · have h2 := regularPhi_iterate_mono hreg hbound (selfAdjoint_le_norm_smul_one hY) k
    rwa [hsmul] at h2

/-- Norm bound `‖(regularPhi b T)^[k] 1‖ ≤ 1` and positivity `0 ≤ (regularPhi b T)^[k] 1 ≤ 1`. -/
theorem regularPhi_iterate_one_bounds (k : ℕ) :
    0 ≤ (regularPhi b T)^[k] 1 ∧ (regularPhi b T)^[k] 1 ≤ 1 ∧ ‖(regularPhi b T)^[k] 1‖ ≤ 1 := by
  have h01 : 0 ≤ (regularPhi b T)^[k] 1 ∧ (regularPhi b T)^[k] 1 ≤ 1 := by
    induction k with
    | zero =>
      exact ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one,
        le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨regularPhi_nonneg hreg hbound ih.1,
        (regularPhi_mono hreg hbound ih.2).trans (regularPhi_one_le_one hreg hbound)⟩
  exact ⟨h01.1, h01.2, (CStarAlgebra.norm_le_norm_of_le_of_nonneg h01.2 h01.1).trans
    ContinuousLinearMap.norm_id_le⟩

/-- Under the regular-domain quadratic bound, the defect operator exists and equals
$I - \Phi_{g^{-1}, T}(I) \ge 0$. -/
theorem hasDefectOp_one_sub_regularPhi :
    HasDefectOp b T (1 - regularPhi b T 1) ∧ 0 ≤ 1 - regularPhi b T 1 := by
  refine ⟨(hasDefectOp_iff_inner b T (1 - regularPhi b T 1)).mpr fun x y ↦ ?_,
    sub_nonneg.mpr (regularPhi_one_le_one hreg hbound)⟩
  have hsub := (tendsto_const_nhds (x := ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H))).sub
    (regularPhi_tendsto_of_hasSum (hasSum_wot_regularPhi hreg hbound 1))
  rw [← ContinuousLinearMapWOT.ofCLM_sub] at hsub
  have hten : Tendsto (fun k ↦ ContinuousLinearMapWOT.ofCLM (defectPartialSum (formalInv b) T k))
      atTop (𝓝 (ContinuousLinearMapWOT.ofCLM (1 - regularPhi b T 1))) :=
    hsub.congr fun k ↦ by
      change ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H) -
          ContinuousLinearMapWOT.ofCLM (regularPhiPartialSum b T 1 k) =
        ContinuousLinearMapWOT.ofCLM (defectPartialSum (formalInv b) T k)
      rw [← ContinuousLinearMapWOT.ofCLM_sub, defectPartialSum_eq_one_sub_regularPhiPartialSum]
  exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hten y x

/-- Exact series formula for the diagonal matrix entry of `(regularPhi b T)^[k] Y` on `Y ≥ 0`. -/
theorem hasSum_re_inner_regularPhi_iterate {Y : H →L[ℂ] H} (hY : 0 ≤ Y) :
    ∀ (k : ℕ) (x : H),
      HasSum (fun γ : FreeMonoid (Fin n) ↦
        seriesPow (fun α ↦ if α = 1 then 0 else -formalInv b α) k γ *
          ‖CFC.sqrt Y ((wordOp T γ).adjoint x)‖ ^ 2)
        (⟪x, (regularPhi b T)^[k] Y x⟫_ℂ).re := by
  have hreg' := (isRegular_iff b).mp hreg
  let c : FreeMonoid (Fin n) → ℝ := fun α ↦ if α = 1 then 0 else -formalInv b α
  have hc0 : ∀ α, 0 ≤ c α := fun α ↦ by
    dsimp [c]; split_ifs with h
    · exact le_rfl
    · exact neg_nonneg.mpr (hreg'.2.2.1 α h)
  have hPhi_nonneg : ∀ m, 0 ≤ (regularPhi b T)^[m] Y := fun m ↦ by
    induction m with
    | zero => exact hY
    | succ m ih => rw [Function.iterate_succ_apply']; exact regularPhi_nonneg hreg hbound ih
  intro k; induction k with
  | zero =>
    intro x; rw [Function.iterate_zero_apply]
    have h1 : seriesPow c 0 1 * ‖CFC.sqrt Y ((wordOp T 1).adjoint x)‖ ^ 2 = (⟪x, Y x⟫_ℂ).re := by
      rw [seriesPow_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, wordOp_one,
        ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        norm_sqrt_apply_sq hY]
    rw [← h1]
    exact hasSum_single (1 : FreeMonoid (Fin n)) fun γ hγ ↦ by
      rw [seriesPow_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hγ, zero_mul]
  | succ k ih =>
    intro x
    have hstep := Complex.reCLM.hasSum
      (hasSum_inner_regularPhi hreg hbound ((regularPhi b T)^[k] Y) x x)
    rw [← Function.iterate_succ_apply' (regularPhi b T) k Y] at hstep
    have hstep' : HasSum (fun α : FreeMonoid (Fin n) ↦
        c α * (⟪(wordOp T α).adjoint x, (regularPhi b T)^[k] Y ((wordOp T α).adjoint x)⟫_ℂ).re)
        (⟪x, (regularPhi b T)^[k + 1] Y x⟫_ℂ).re :=
      hstep.congr_fun fun α ↦ by
        dsimp only [Complex.reCLM_apply, c]; split_ifs with h1
        · simp
        · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    let term : FreeMonoid (Fin n) × FreeMonoid (Fin n) → ℝ := fun p ↦
      c p.1 * (seriesPow c k p.2 * ‖CFC.sqrt Y ((wordOp T (p.1 * p.2)).adjoint x)‖ ^ 2)
    have hterm_nn : ∀ p, 0 ≤ term p := fun p ↦
      mul_nonneg (hc0 p.1) (mul_nonneg (seriesPow_nonneg hc0 k p.2) (sq_nonneg _))
    have hinner_eq : ∀ α : FreeMonoid (Fin n),
        HasSum (fun β ↦ term (α, β))
          (c α * (⟪(wordOp T α).adjoint x,
            (regularPhi b T)^[k] Y ((wordOp T α).adjoint x)⟫_ℂ).re) :=
      fun α ↦ ((ih ((wordOp T α).adjoint x)).mul_left (c α)).congr_fun fun β ↦ by
        simp only [term, wordOp_adjoint_mul, mul_apply_eq_comp]; rfl
    have hsum_enn : ∑' p : FreeMonoid (Fin n) × FreeMonoid (Fin n), ENNReal.ofReal (term p) =
        ENNReal.ofReal (⟪x, (regularPhi b T)^[k + 1] Y x⟫_ℂ).re := by
      rw [tsum_prod']
      simp_rw [show ∀ α, (∑' β, ENNReal.ofReal (term (α, β))) = ENNReal.ofReal
          (c α * (⟪(wordOp T α).adjoint x, (regularPhi b T)^[k] Y ((wordOp T α).adjoint x)⟫_ℂ).re)
        from fun α ↦ by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun β ↦ hterm_nn (α, β)) (hinner_eq α).summable,
            (hinner_eq α).tsum_eq]]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun α ↦ mul_nonneg (hc0 α)
          (re_inner_nonneg_of_nonneg (hPhi_nonneg k) _)) hstep'.summable, hstep'.tsum_eq]
    have hre_prod : ∑' γ : FreeMonoid (Fin n),
        ENNReal.ofReal (seriesPow c (k + 1) γ * ‖CFC.sqrt Y ((wordOp T γ).adjoint x)‖ ^ 2) =
        ENNReal.ofReal (⟪x, (regularPhi b T)^[k + 1] Y x⟫_ℂ).re := by
      rw [← hsum_enn, ← (wordSplitEquiv n).tsum_eq, tsum_sigma']
      refine tsum_congr fun γ ↦ ?_
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hterm_nn (wordSplitEquiv n ⟨γ, j⟩)]
      congr 1; rw [seriesPow_succ, seriesMul_def, Finset.sum_mul,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ c (FreeMonoid.ofList (γ.toList.take j)) *
          seriesPow c k (FreeMonoid.ofList (γ.toList.drop j)) *
          ‖CFC.sqrt Y ((wordOp T γ).adjoint x)‖ ^ 2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : FreeMonoid.ofList (γ.toList.take j.1) * FreeMonoid.ofList (γ.toList.drop j.1) =
          γ := FreeMonoid.ext_iff.mpr (by simp)
      dsimp only [wordSplitEquiv, Equiv.coe_fn_mk, term]; rw [hmul, mul_assoc]
    obtain ⟨hsumm, htsum⟩ := summable_of_tsum_ofReal_eq
      (fun γ ↦ mul_nonneg (seriesPow_nonneg hc0 (k + 1) γ) (sq_nonneg _))
      (re_inner_nonneg_of_nonneg (hPhi_nonneg (k + 1)) x) hre_prod
    exact htsum ▸ hsumm.hasSum

/-- Telescoping identity $\sum_{k=0}^m \Phi^k(I - \Phi(I)) = I - \Phi^{m+1}(I)$. -/
theorem sum_regularPhi_iterate_defect (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (regularPhi b T)^[k] (1 - regularPhi b T 1) =
      1 - (regularPhi b T)^[m + 1] 1 := by
  have hsub : ∀ k, (regularPhi b T)^[k] (1 - regularPhi b T 1) =
      (regularPhi b T)^[k] 1 - (regularPhi b T)^[k + 1] 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, regularPhi_sub hreg hbound,
        ← Function.iterate_succ_apply' (regularPhi b T) k 1,
        ← Function.iterate_succ_apply' (regularPhi b T) (k + 1) 1]
  simp_rw [hsub]
  simpa only [Function.iterate_zero_apply] using
    Finset.sum_range_sub' (fun k ↦ (regularPhi b T)^[k] 1) (m + 1)

/-- Automatic domain membership on regular domains: if
$\sum_{\alpha \ne 1} c_\alpha \|T_\alpha^* x\|^2 \le \|x\|^2$ for all finite sets and vectors,
then $T \in \mathcal{D}_{g^{-1}}(\mathcal{H})$. -/
theorem inNoncommDomain_of_regular_sum_le : InNoncommDomain b T := by
  have hreg' := (isRegular_iff b).mp hreg
  obtain ⟨hdef, hΔ0⟩ := hasDefectOp_one_sub_regularPhi hreg hbound
  refine (inNoncommDomain_iff_finset_sum_le hreg'.1.nonneg T).mpr
    ⟨1 - regularPhi b T 1, hdef, hΔ0, fun x s ↦ ?_⟩
  let c : FreeMonoid (Fin n) → ℝ := fun α ↦ if α = 1 then 0 else -formalInv b α
  have hc0 : ∀ α, 0 ≤ c α := fun α ↦ by
    dsimp [c]; split_ifs with h
    · exact le_rfl
    · exact neg_nonneg.mpr (hreg'.2.2.1 α h)
  let M : ℕ := s.sup fun α ↦ α.toList.length
  have hb_eq : ∀ α ∈ s,
      b α * ‖CFC.sqrt (1 - regularPhi b T 1) ((wordOp T α).adjoint x)‖ ^ 2 =
      ∑ k ∈ Finset.range (M + 1),
        seriesPow c k α * ‖CFC.sqrt (1 - regularPhi b T 1) ((wordOp T α).adjoint x)‖ ^ 2 :=
    fun α hα ↦ by
      rw [regular_series_coeff_eq hreg'.1.one α, Finset.sum_mul]
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right
        (Finset.le_sup (f := fun w : FreeMonoid (Fin n) ↦ w.toList.length) hα) 1))
        fun k hk hnot ↦ by
          rw [Finset.mem_range] at hk hnot
          rw [seriesPow_eq_zero_of_lt (show c 1 = 0 from by simp [c]) (by omega), zero_mul]
  rw [Finset.sum_congr rfl hb_eq, Finset.sum_comm]
  have hle_sum : ∑ k ∈ Finset.range (M + 1), ∑ α ∈ s,
        seriesPow c k α * ‖CFC.sqrt (1 - regularPhi b T 1) ((wordOp T α).adjoint x)‖ ^ 2 ≤
      ∑ k ∈ Finset.range (M + 1),
        (⟪x, (regularPhi b T)^[k] (1 - regularPhi b T 1) x⟫_ℂ).re :=
    Finset.sum_le_sum fun k _ ↦ by
      have hs := hasSum_re_inner_regularPhi_iterate hreg hbound hΔ0 k x
      exact hs.tsum_eq ▸ hs.summable.sum_le_tsum s fun α _ ↦
        mul_nonneg (seriesPow_nonneg hc0 k α) (sq_nonneg _)
  refine hle_sum.trans ?_
  rw [← Complex.re_sum, ← inner_sum, ← sum_apply,
    sum_regularPhi_iterate_defect hreg hbound M, sub_apply, one_apply_eq_self,
    inner_sub_right, Complex.sub_re, re_inner_self_sq]
  linarith [re_inner_nonneg_of_nonneg (regularPhi_iterate_one_bounds hreg hbound (M + 1)).1 x]

end WithBound

/-- For a tuple in a regular domain, the series converges in WOT to `regularPhi b T Y`. -/
theorem hasSum_wot_regularPhi_of_mem {b : FreeMonoid (Fin n) → ℝ} (hreg : IsRegular b)
    {T : Fin n → (H →L[ℂ] H)} (hT : InNoncommDomain b T) (Y : H →L[ℂ] H) :
    HasSum (fun α : FreeMonoid (Fin n) ↦
      ContinuousLinearMapWOT.ofCLM (if α = 1 then (0 : H →L[ℂ] H)
        else ((-formalInv b α : ℝ) : ℂ) • (wordOp T α * Y * (wordOp T α)†)))
      (ContinuousLinearMapWOT.ofCLM (regularPhi b T Y)) :=
  hasSum_wot_regularPhi hreg (regular_sum_le_of_inNoncommDomain hreg hT) Y

private theorem berezin_tsum_add_regularPhi_limit {b : FreeMonoid (Fin n) → ℝ} (hreg : IsRegular b)
    {T : Fin n → (H →L[ℂ] H)} (hT : InNoncommDomain b T) (x : H) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun m ↦ (⟪x, (regularPhi b T)^[m] 1 x⟫_ℂ).re) atTop (𝓝 L) ∧
      (∑' α : FreeMonoid (Fin n),
        b α * ‖CFC.sqrt (defectOp b T) ((wordOp T α).adjoint x)‖ ^ 2) + L = ‖x‖ ^ 2 := by
  have hreg' := (isRegular_iff b).mp hreg
  have hbound := regular_sum_le_of_inNoncommDomain hreg hT
  obtain ⟨hdef, hΔ0⟩ := hasDefectOp_one_sub_regularPhi hreg hbound
  rw [defectOp_eq_of_hasDefectOp hdef]
  let c : FreeMonoid (Fin n) → ℝ := fun α ↦ if α = 1 then 0 else -formalInv b α
  have hc0 : ∀ α, 0 ≤ c α := fun α ↦ by
    dsimp [c]; split_ifs with h
    · exact le_rfl
    · exact neg_nonneg.mpr (hreg'.2.2.1 α h)
  let Δ := 1 - regularPhi b T 1
  let a : ℕ → ℝ := fun m ↦ (⟪x, (regularPhi b T)^[m] 1 x⟫_ℂ).re
  have ha_nn : ∀ m, 0 ≤ a m := fun m ↦
    re_inner_nonneg_of_nonneg (regularPhi_iterate_one_bounds hreg hbound m).1 x
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun m ↦ re_inner_le_of_le
    (Function.iterate_succ_apply (regularPhi b T) m 1 ▸
      regularPhi_iterate_mono hreg hbound (regularPhi_one_le_one hreg hbound) m) x
  have ha_bdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨m, rfl⟩; exact ha_nn m⟩
  let L : ℝ := ⨅ m, a m
  have ha_tend : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf ha_anti ha_bdd
  have hPhiΔ_nn : ∀ k, 0 ≤ (regularPhi b T)^[k] Δ := fun k ↦ by
    induction k with
    | zero => exact hΔ0
    | succ k ih => rw [Function.iterate_succ_apply']; exact regularPhi_nonneg hreg hbound ih
  have hsum_k : HasSum (fun k ↦ (⟪x, (regularPhi b T)^[k] Δ x⟫_ℂ).re) (‖x‖ ^ 2 - L) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ re_inner_nonneg_of_nonneg (hPhiΔ_nn k) x)]
    refine ((tendsto_const_nhds (x := ‖x‖ ^ 2)).sub ha_tend).congr'
      (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    change ‖x‖ ^ 2 - (⟪x, (regularPhi b T)^[m' + 1] 1 x⟫_ℂ).re =
      ∑ k ∈ Finset.range (m' + 1), (⟪x, (regularPhi b T)^[k] Δ x⟫_ℂ).re
    rw [← Complex.re_sum, ← inner_sum, ← sum_apply,
      sum_regularPhi_iterate_defect hreg hbound m', sub_apply, one_apply_eq_self,
      inner_sub_right, Complex.sub_re, re_inner_self_sq]
  have henn : ∑' α : FreeMonoid (Fin n),
      ENNReal.ofReal (b α * ‖CFC.sqrt Δ ((wordOp T α).adjoint x)‖ ^ 2) =
      ENNReal.ofReal (‖x‖ ^ 2 - L) := by
    simp_rw [show ∀ α, ENNReal.ofReal (b α * ‖CFC.sqrt Δ ((wordOp T α).adjoint x)‖ ^ 2) =
        ∑' k : ℕ, ENNReal.ofReal (seriesPow c k α * ‖CFC.sqrt Δ ((wordOp T α).adjoint x)‖ ^ 2)
      from fun α ↦ by
        rw [regular_series_coeff_eq hreg'.1.one α, Finset.sum_mul,
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦
            mul_nonneg (seriesPow_nonneg hc0 k α) (sq_nonneg _),
          tsum_eq_sum (s := Finset.range (α.toList.length + 1))]
        intro k hk; rw [Finset.mem_range, not_lt] at hk
        rw [seriesPow_eq_zero_of_lt (show c 1 = 0 from by simp [c]) (by omega), zero_mul,
          ENNReal.ofReal_zero]]
    rw [tsum_comm]
    simp_rw [show ∀ k : ℕ, (∑' α : FreeMonoid (Fin n),
          ENNReal.ofReal (seriesPow c k α * ‖CFC.sqrt Δ ((wordOp T α).adjoint x)‖ ^ 2)) =
        ENNReal.ofReal (⟪x, (regularPhi b T)^[k] Δ x⟫_ℂ).re from fun k ↦ by
      have hs := hasSum_re_inner_regularPhi_iterate hreg hbound hΔ0 k x
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun α ↦ mul_nonneg (seriesPow_nonneg hc0 k α)
        (sq_nonneg _)) hs.summable, hs.tsum_eq]]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ re_inner_nonneg_of_nonneg (hPhiΔ_nn k) x)
      hsum_k.summable, hsum_k.tsum_eq]
  have hsub_nn : 0 ≤ ‖x‖ ^ 2 - L := by
    have hLle := ciInf_le ha_bdd 0
    have ha0 : a 0 = ‖x‖ ^ 2 := by
      change (⟪x, (1 : H →L[ℂ] H) x⟫_ℂ).re = ‖x‖ ^ 2; rw [one_apply_eq_self, re_inner_self_sq]
    linarith
  have htsum := (summable_of_tsum_ofReal_eq
    (fun α ↦ mul_nonneg (hreg'.1.nonneg α) (sq_nonneg _)) hsub_nn henn).2
  exact ⟨L, le_ciInf ha_nn, ha_tend, by linarith⟩

/-- **Purity characterization on regular domains**: for $T \in \mathcal{D}_{g^{-1}}(\mathcal{H})$,
$T$ is pure if and only if $\mathrm{SOT}\text{-}\lim_{k\to\infty} \Phi_{g^{-1}, T}^k(I) = 0$. -/
theorem isPureTuple_iff_tendsto_regularPhi_pow_one {b : FreeMonoid (Fin n) → ℝ} (hreg : IsRegular b)
    {T : Fin n → (H →L[ℂ] H)} (hT : InNoncommDomain b T) :
    IsPureTuple b T ↔
      ∀ x : H, Tendsto (fun k ↦ (regularPhi b T)^[k] 1 x) atTop (𝓝 0) := by
  have hreg' := (isRegular_iff b).mp hreg
  have hbound := regular_sum_le_of_inNoncommDomain hreg hT
  rw [isPureTuple_iff_tsum_norm_sq hT]
  refine ⟨fun hpure x ↦ ?_, fun hsot x ↦ ?_⟩
  · obtain ⟨L, -, hLtend, hsumL⟩ := berezin_tsum_add_regularPhi_limit hreg hT x
    have hL0 : L = 0 := by have := (hpure x).tsum_eq; linarith
    exact tendsto_zero_of_re_inner_le
      (fun k ↦ (regularPhi_iterate_one_bounds hreg hbound k).1)
      (fun k ↦ (regularPhi_iterate_one_bounds hreg hbound k).2.1) (hL0 ▸ hLtend)
  · obtain ⟨L, -, hLtend, hsumL⟩ := berezin_tsum_add_regularPhi_limit hreg hT x
    have h1 := (innerSL ℂ x).continuous.continuousAt.tendsto.comp (hsot x)
    rw [innerSL_apply_apply, inner_zero_right] at h1
    have h2 := Complex.reCLM.continuous.continuousAt.tendsto.comp h1
    rw [Complex.reCLM_apply, Complex.zero_re] at h2
    have hL0 : L = 0 := tendsto_nhds_unique hLtend h2
    exact (show ∑' α, b α * ‖CFC.sqrt (defectOp b T) ((wordOp T α).adjoint x)‖ ^ 2 = ‖x‖ ^ 2 by
      linarith) ▸ (hT.summable_berezin_norm_sq hreg'.1.nonneg x).1.hasSum

/-- Quadratic-form version of `isPureTuple_iff_tendsto_regularPhi_pow_one`. -/
theorem isPureTuple_iff_tendsto_inner_regularPhi_pow_one {b : FreeMonoid (Fin n) → ℝ}
    (hreg : IsRegular b) {T : Fin n → (H →L[ℂ] H)} (hT : InNoncommDomain b T) :
    IsPureTuple b T ↔
      ∀ x : H, Tendsto (fun k ↦ ⟪x, (regularPhi b T)^[k] 1 x⟫_ℂ) atTop (𝓝 0) := by
  have hbound := regular_sum_le_of_inNoncommDomain hreg hT
  rw [isPureTuple_iff_tendsto_regularPhi_pow_one hreg hT]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hc := (innerSL ℂ x).continuous.continuousAt.tendsto.comp (h x)
    rwa [innerSL_apply_apply, inner_zero_right] at hc
  · have hre := Complex.reCLM.continuous.continuousAt.tendsto.comp (h x)
    rw [Complex.reCLM_apply, Complex.zero_re] at hre
    exact tendsto_zero_of_re_inner_le
      (fun k ↦ (regularPhi_iterate_one_bounds hreg hbound k).1)
      (fun k ↦ (regularPhi_iterate_one_bounds hreg hbound k).2.1) hre

end OperatorPhi

end RegularPhi

end Papers.arxiv_2404_09073
