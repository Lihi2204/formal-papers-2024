module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_16381.NormalFormsHelpers
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Concrete 3D and 4D Lorentzian Normal Form Witnesses
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

open Module

section Witnesses

/-- Standard Minkowski bilinear form on `Fin n → ℝ` with signature `(n - 1, 1)` for `1 ≤ n`,
having `-1` on the last coordinate and `+1` on all preceding coordinates. -/
def minkowskiBilin (n : ℕ) : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  Matrix.toLinearMap₂ (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
    (lorentzDiagMetricMatrix n)

/-- Evaluation of the standard Minkowski bilinear form in coordinates. -/
@[simp]
theorem minkowskiBilin_apply (n : ℕ) (x y : Fin n → ℝ) :
    minkowskiBilin n x y =
      ∑ i : Fin n, (if i.val + 1 = n then (-1 : ℝ) else 1) * x i * y i := by
  simp only [minkowskiBilin, Matrix.toLinearMap₂_apply, lorentzDiagMetricMatrix_def,
    Pi.basisFun_repr, Matrix.diagonal_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- The standard Minkowski bilinear form is symmetric. -/
theorem minkowskiBilin_isSymm (n : ℕ) : (minkowskiBilin n).IsSymm :=
  ⟨fun x y => by
    simp only [minkowskiBilin_apply]
    refine Finset.sum_congr rfl fun i _ => by ring⟩

/-- The standard Minkowski bilinear form is nondegenerate. -/
theorem minkowskiBilin_nondegenerate (n : ℕ) : (minkowskiBilin n).Nondegenerate := by
  refine bilin_nondegenerate_of_symm _ (minkowskiBilin_isSymm n) fun x hx => ?_
  ext i; have h := hx (Pi.single i 1)
  simp only [minkowskiBilin_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h ⊢
  split_ifs at h <;> linarith

/-- The standard Minkowski bilinear form on `Fin n → ℝ` has negative index of inertia `1`
whenever `1 ≤ n`. -/
theorem minkowskiBilin_sigNeg {n : ℕ} (hn : 1 ≤ n) :
    _root_.sigNeg (minkowskiBilin n).toQuadraticMap = 1 := by
  let B := Pi.basisFun ℝ (Fin n)
  rw [← LinearMap.BilinForm.sigNeg_toMatrix B (minkowskiBilin n)]
  have hM : (minkowskiBilin n).toMatrix B = lorentzDiagMetricMatrix n := by
    ext i j; dsimp only [B]
    rw [LinearMap.BilinForm.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_apply,
      minkowskiBilin_apply, lorentzDiagMetricMatrix_def, Matrix.diagonal_apply]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_one]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, Ne.symm hij]
  rw [hM, lorentzDiagMetricMatrix_def, Matrix.toQuadraticForm'_diagonal,
    QuadraticForm.sigNeg_weightedSumSquares]
  have hset : {i : Fin n | (if i.val + 1 = n then (-1 : ℝ) else 1) < 0} =
      {⟨n - 1, Nat.sub_lt hn zero_lt_one⟩} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
    split_ifs with hi <;> constructor <;> intro h
    · omega
    · norm_num
    · exfalso; linarith
    · exact False.elim (hi (by omega))
  rw [hset, Set.ncard_singleton]

private lemma minkowski3_witt_frame :
    let s := (Real.sqrt 2)⁻¹
    let uFam : Fin (Module.finrank ℝ (Fin 3 → ℝ) - 2) → (Fin 3 → ℝ) := fun _ => ![1, 0, 0]
    let e : Fin 3 → ℝ := ![0, s, s]
    let eb : Fin 3 → ℝ := ![0, s, -s]
    LinearIndependent ℝ (Sum.elim uFam ![e, eb]) ∧
      Submodule.span ℝ (Set.range (Sum.elim uFam ![e, eb])) = ⊤ ∧
      minkowskiBilin 3 ![1, 0, 0] ![1, 0, 0] = 1 ∧ minkowskiBilin 3 e e = 0 ∧
      minkowskiBilin 3 eb eb = 0 ∧ minkowskiBilin 3 ![1, 0, 0] e = 0 ∧
      minkowskiBilin 3 ![1, 0, 0] eb = 0 ∧ minkowskiBilin 3 e eb = 1 := by
  intro s uFam e eb
  have hfr : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hs2 : s * s = 1 / 2 := by
    dsimp only [s]; rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have h11 : minkowskiBilin 3 ![1, 0, 0] ![1, 0, 0] = 1 := by simp [Fin.sum_univ_three]
  have h22 : minkowskiBilin 3 e e = 0 := by simp [e, Fin.sum_univ_three]
  have h33 : minkowskiBilin 3 eb eb = 0 := by simp [eb, Fin.sum_univ_three]
  have h12 : minkowskiBilin 3 ![1, 0, 0] e = 0 := by simp [e, Fin.sum_univ_three]
  have h13 : minkowskiBilin 3 ![1, 0, 0] eb = 0 := by simp [eb, Fin.sum_univ_three]
  have h23 : minkowskiBilin 3 e eb = 1 := by
    simp [e, eb, Fin.sum_univ_three]; linear_combination 2 * hs2
  have hsymm := minkowskiBilin_isSymm 3
  have h21 : minkowskiBilin 3 e ![1, 0, 0] = 0 := hsymm.eq ![1, 0, 0] e ▸ h12
  have h31 : minkowskiBilin 3 eb ![1, 0, 0] = 0 := hsymm.eq ![1, 0, 0] eb ▸ h13
  have h32 : minkowskiBilin 3 eb e = 1 := hsymm.eq e eb ▸ h23
  have hli : LinearIndependent ℝ (Sum.elim uFam ![e, eb]) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have hsum1 : ∑ i : Fin (Module.finrank ℝ (Fin 3 → ℝ) - 2),
        c (Sum.inl i) • Sum.elim uFam ![e, eb] (Sum.inl i) =
        c (Sum.inl ⟨0, by omega⟩) • (![1, 0, 0] : Fin 3 → ℝ) := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => (hi (Fin.ext (by omega))).elim)
        (fun h => (h (Finset.mem_univ _)).elim)]
      rfl
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, hsum1] at hc
    have h0v : Sum.elim uFam ![e, eb] (Sum.inr 0) = e := rfl
    have h1v : Sum.elim uFam ![e, eb] (Sum.inr 1) = eb := rfl
    rw [h0v, h1v] at hc
    have hA : c (Sum.inl ⟨0, by omega⟩) = 0 := by
      have h := congrArg (fun v => minkowskiBilin 3 v ![1, 0, 0]) hc
      rw [map_zero, LinearMap.zero_apply, map_add, map_add, map_smul, map_smul, map_smul,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, h11, h21, h31] at h
      linarith
    have hC : c (Sum.inr 1) = 0 := by
      have h := congrArg (fun v => minkowskiBilin 3 v e) hc
      rw [map_zero, LinearMap.zero_apply, map_add, map_add, map_smul, map_smul, map_smul,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, h12, h22, h32] at h
      linarith
    have hB : c (Sum.inr 0) = 0 := by
      have h := congrArg (fun v => minkowskiBilin 3 v eb) hc
      rw [map_zero, LinearMap.zero_apply, map_add, map_add, map_smul, map_smul, map_smul,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, h13, h23, h33] at h
      linarith
    intro x; rcases x with i | j
    · rw [show i = ⟨0, by omega⟩ from Fin.ext (by omega)]; exact hA
    · fin_cases j <;> assumption
  have hcard : Module.finrank ℝ (Fin 3 → ℝ) =
      Fintype.card (Fin (Module.finrank ℝ (Fin 3 → ℝ) - 2) ⊕ Fin 2) := by simp
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard.symm
  exact ⟨hli, by simpa [B] using B.span_eq, h11, h22, h33, h12, h13, h23⟩

/-- Concrete 3D witness for `{diag}` on `(Fin 3 → ℝ, minkowskiBilin 3)`. -/
theorem witness_diagNormalForm_3d :
    ∃ f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
      (∀ u v, minkowskiBilin 3 (f u) v = minkowskiBilin 3 u (f v)) ∧
      IsDiagNormalForm (minkowskiBilin 3) f := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ![x 0, 2 * x 1, 3 * x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨f, fun u v => ?_, ?_⟩
  · simp [f, Fin.sum_univ_three]; ring
  · have hfr : 3 = Module.finrank ℝ (Fin 3 → ℝ) := by simp
    let B := (Pi.basisFun ℝ (Fin 3)).reindex (finCongr hfr)
    let α : Fin (Module.finrank ℝ (Fin 3 → ℝ)) → ℝ := fun i => ![1, 2, 3] (finCongr hfr.symm i)
    refine ⟨B, α, fun i => ?_, fun i j => ?_⟩
    · obtain ⟨k, rfl⟩ := (finCongr hfr).surjective i
      fin_cases k <;> ext m <;> fin_cases m <;> simp [B, α, f]
    · obtain ⟨k, rfl⟩ := (finCongr hfr).surjective i; obtain ⟨l, rfl⟩ := (finCongr hfr).surjective j
      fin_cases k <;> fin_cases l <;> simp [B, Fin.sum_univ_three]

/-- Concrete 3D witness for `{n-2, z\bar{z}}` on `(Fin 3 → ℝ, minkowskiBilin 3)`. -/
theorem witness_zzNormalForm_3d :
    ∃ f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
      (∀ u v, minkowskiBilin 3 (f u) v = minkowskiBilin 3 u (f v)) ∧
      IsZZNormalForm (minkowskiBilin 3) f := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ![0, -x 2, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  refine ⟨f, fun u v => ?_, ?_⟩
  · simp [f, Fin.sum_univ_three]; ring
  · have hfr : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    obtain ⟨hli, hsp, h11, h22, h33, h12, h13, h23⟩ := minkowski3_witt_frame
    refine ⟨by simp, fun _ => ![1, 0, 0], _, _, fun _ => 0, 0, 1, one_ne_zero, hli, hsp,
      fun i j => by rw [ite_eq_left_iff.mpr fun h => (h (Fin.ext (by omega))).elim]; exact h11,
      fun _ => ⟨h12, h13⟩, h22, h33, h23, fun _ => by ext k; fin_cases k <;> simp [f],
      by ext k; fin_cases k <;> simp [f], by ext k; fin_cases k <;> simp [f]⟩

/-- Concrete 3D witness for `{n, a2}` on `(Fin 3 → ℝ, minkowskiBilin 3)`. -/
theorem witness_a2NormalForm_3d :
    ∃ f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
      (∀ u v, minkowskiBilin 3 (f u) v = minkowskiBilin 3 u (f v)) ∧
      IsA2NormalForm (minkowskiBilin 3) f := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ![0, (x 1 - x 2) / 2, (x 1 - x 2) / 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨f, fun u v => ?_, ?_⟩
  · simp [f, Fin.sum_univ_three]; ring
  · have hfr : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    obtain ⟨hli, hsp, h11, h22, h33, h12, h13, h23⟩ := minkowski3_witt_frame
    refine ⟨by simp, fun _ => ![1, 0, 0], _, _, fun _ => 0, 0, 1, Or.inl rfl, hli, hsp,
      fun i j => by rw [ite_eq_left_iff.mpr fun h => (h (Fin.ext (by omega))).elim]; exact h11,
      fun _ => ⟨h12, h13⟩, h22, h33, h23, fun _ => by ext k; fin_cases k <;> simp [f],
      by ext k; fin_cases k <;> simp [f], by ext k; fin_cases k <;> simp [f]⟩

/-- Concrete 4D witness for `{n, a3}` on `(Fin 4 → ℝ, minkowskiBilin 4)` with `n - 3 = 1`. -/
theorem witness_a3NormalForm_4d :
    ∃ f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ),
      (∀ u v, minkowskiBilin 4 (f u) v = minkowskiBilin 4 u (f v)) ∧
      IsA3NormalForm (minkowskiBilin 4) f := by
  let s := (Real.sqrt 2)⁻¹
  have hs2 : s * s = 1 / 2 := by
    dsimp only [s]; rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  let f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun x => ![0, (x 2 - x 3) * s, x 1 * s, x 1 * s]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨f, fun u v => ?_, ?_⟩
  · simp [f, Fin.sum_univ_four]; ring
  · have hfr : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
    let u₀ : Fin 4 → ℝ := ![1, 0, 0, 0]; let e : Fin 4 → ℝ := ![0, 0, s, s]
    let f₀ : Fin 4 → ℝ := ![0, 1, 0, 0]; let eb : Fin 4 → ℝ := ![0, 0, s, -s]
    have huu0 : minkowskiBilin 4 u₀ u₀ = 1 := by simp [u₀, Fin.sum_univ_four]
    have hue0 : minkowskiBilin 4 u₀ e = 0 := by simp [u₀, e, Fin.sum_univ_four]
    have huf0 : minkowskiBilin 4 u₀ f₀ = 0 := by simp [u₀, f₀, Fin.sum_univ_four]
    have hueb0 : minkowskiBilin 4 u₀ eb = 0 := by simp [u₀, eb, Fin.sum_univ_four]
    have hee : minkowskiBilin 4 e e = 0 := by simp [e, Fin.sum_univ_four]
    have hebeb : minkowskiBilin 4 eb eb = 0 := by simp [eb, Fin.sum_univ_four]
    have hef0 : minkowskiBilin 4 e f₀ = 0 := by simp [e, f₀, Fin.sum_univ_four]
    have hebf0 : minkowskiBilin 4 eb f₀ = 0 := by simp [eb, f₀, Fin.sum_univ_four]
    have heeb : minkowskiBilin 4 e eb = 1 := by
      simp [e, eb, Fin.sum_univ_four]; linear_combination 2 * hs2
    have hf₀f₀ : minkowskiBilin 4 f₀ f₀ = 1 := by simp [f₀, Fin.sum_univ_four]
    have hsymm := minkowskiBilin_isSymm 4
    have heu0 : minkowskiBilin 4 e u₀ = 0 := hsymm.eq u₀ e ▸ hue0
    have hf0u : minkowskiBilin 4 f₀ u₀ = 0 := hsymm.eq u₀ f₀ ▸ huf0
    have hebu0 : minkowskiBilin 4 eb u₀ = 0 := hsymm.eq u₀ eb ▸ hueb0
    have hf0e : minkowskiBilin 4 f₀ e = 0 := hsymm.eq e f₀ ▸ hef0
    have hf0eb : minkowskiBilin 4 f₀ eb = 0 := hsymm.eq eb f₀ ▸ hebf0
    have hebe : minkowskiBilin 4 eb e = 1 := hsymm.eq e eb ▸ heeb
    let uFam : Fin (Module.finrank ℝ (Fin 4 → ℝ) - 3) → (Fin 4 → ℝ) := fun _ => u₀
    have hli : LinearIndependent ℝ (Sum.elim uFam ![e, f₀, eb]) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
      have hsum1 : ∑ i : Fin (Module.finrank ℝ (Fin 4 → ℝ) - 3),
          c (Sum.inl i) • Sum.elim uFam ![e, f₀, eb] (Sum.inl i) =
          c (Sum.inl ⟨0, by omega⟩) • u₀ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => (hi (Fin.ext (by omega))).elim)
          (fun h => (h (Finset.mem_univ _)).elim)]
        rfl
      rw [Fintype.sum_sum_type, Fin.sum_univ_three, hsum1] at hc
      have h0v : Sum.elim uFam ![e, f₀, eb] (Sum.inr 0) = e := rfl
      have h1v : Sum.elim uFam ![e, f₀, eb] (Sum.inr 1) = f₀ := rfl
      have h2v : Sum.elim uFam ![e, f₀, eb] (Sum.inr 2) = eb := rfl
      rw [h0v, h1v, h2v] at hc
      have h0 : c (Sum.inl ⟨0, by omega⟩) = 0 := by
        have h := congrArg (fun v => minkowskiBilin 4 v u₀) hc
        rw [map_zero, LinearMap.zero_apply, map_add, map_add, map_add, map_smul, map_smul,
          map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, huu0, heu0, hf0u, hebu0] at h
        linarith
      have h2 : c (Sum.inr 1) = 0 := by
        have h := congrArg (fun v => minkowskiBilin 4 v f₀) hc
        rw [map_zero, LinearMap.zero_apply, map_add, map_add, map_add, map_smul, map_smul,
          map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, huf0, hef0, hf₀f₀, hebf0] at h
        linarith
      have h3 : c (Sum.inr 2) = 0 := by
        have h := congrArg (fun v => minkowskiBilin 4 v e) hc
        rw [map_zero, LinearMap.zero_apply, map_add, map_add, map_add, map_smul, map_smul,
          map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hue0, hee, hf0e, hebe] at h
        linarith
      have h1 : c (Sum.inr 0) = 0 := by
        have h := congrArg (fun v => minkowskiBilin 4 v eb) hc
        rw [map_zero, LinearMap.zero_apply, map_add, map_add, map_add, map_smul, map_smul,
          map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hueb0, heeb, hf0eb, hebeb] at h
        linarith
      intro x; rcases x with i | j
      · rw [show i = ⟨0, by omega⟩ from Fin.ext (by omega)]; exact h0
      · fin_cases j <;> assumption
    have hcard : Module.finrank ℝ (Fin 4 → ℝ) =
        Fintype.card (Fin (Module.finrank ℝ (Fin 4 → ℝ) - 3) ⊕ Fin 3) := by simp
    let B := basisOfLinearIndependentOfCardEqFinrank hli hcard.symm
    have hfeb1 : (f eb) 1 = (f₀ + (0 : ℝ) • eb) 1 := by
      have h1 : (f eb) 1 = (s - -s) * s := by simp [f, eb]
      have h2 : (f₀ + (0 : ℝ) • eb) 1 = 1 := by simp [f₀]
      rw [h1, h2]
      calc (s - -s) * s = 2 * (s * s) := by ring
        _ = 1 := by linear_combination 2 * hs2
    refine ⟨by simp, uFam, e, f₀, eb, fun _ => 0, 0, hli, by simpa [B] using B.span_eq,
      fun i j => by rw [ite_eq_left_iff.mpr fun h => (h (Fin.ext (by omega))).elim]; exact huu0,
      fun _ => ⟨hue0, huf0, hueb0⟩, hee, hebeb, hef0, hebf0, heeb, hf₀f₀,
      fun _ => by ext k; fin_cases k <;> simp [f, uFam, u₀],
      by ext k; fin_cases k <;> simp [f, e],
      by ext k; fin_cases k <;> simp [f, e, f₀], ?_⟩
    ext k; fin_cases k
    · simp [f, f₀, eb]
    · exact hfeb1
    · simp [f, f₀, eb]
    · simp [f, f₀, eb]

end Witnesses

end Papers.arxiv_2402_16381
