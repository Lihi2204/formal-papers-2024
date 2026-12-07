module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890v3,
   https://arxiv.org/abs/2411.19890, DOI: https://doi.org/10.1007/s00220-025-05474-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.MatrixChannel

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Classification of Purity-Preserving Quantum Channels (`arXiv:2411.19890v3`, Lemma 3.2)

Formalization of Lemma 3.2 (`Final.tex:345-382`): every
purity-preserving finite-dimensional quantum channel is either an isometric embedding
$X \mapsto V X V^{\mathrm{H}}$ (`Vᴴ * V = 1`) or a pure-state replacer channel
$X \mapsto \mathrm{Tr}(X)\,\varphi$ via minimal linearly independent Kraus operators.

## Source correspondence

- `Final.tex:345-382`:
  `isIsometry_or_replacer_of_preserves_pureState`, `preserves_pureState_iff`.
-/

public section

noncomputable section

open InformationTheory
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2411_19890

/-! ### Purity-Preserving Quantum Channels (Lemma 3.2) -/

section PureStatePreserving

private lemma matrix_eq_of_mulVec_eq {m n : Type*} [Fintype m]
    {A B : Matrix n m ℂ} (h : ∀ x : m → ℂ, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  ext i j
  have hcol := congrFun (h (Pi.single j (1 : ℂ))) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using hcol

private lemma vecMulVec_mulVec {m n : Type*} [Fintype m] (u : n → ℂ) (v x : m → ℂ) :
    Matrix.vecMulVec u (star v) *ᵥ x = (star v ⬝ᵥ x) • u := by
  ext a
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma mul_vecMulVec_conjTranspose {m n : Type*} [Fintype m]
    (A : Matrix n m ℂ) (x : m → ℂ) :
    A * Matrix.vecMulVec x (star x) * Aᴴ = Matrix.vecMulVec (A *ᵥ x) (star (A *ᵥ x)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply]
  calc ∑ c : m, (∑ d : m, A i d * (x d * star (x c))) * star (A j c)
      = ∑ c : m, (∑ d : m, A i d * x d) * (star (A j c) * star (x c)) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hsum : ∑ d : m, A i d * (x d * star (x c)) =
              (∑ d : m, A i d * x d) * star (x c) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun d _ ↦ (mul_assoc _ _ _).symm
          rw [hsum, mul_assoc, mul_comm (star (x c)) (star (A j c))]
    _ = (∑ d : m, A i d * x d) * star (∑ c : m, A j c * x c) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [star_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [star_mul, mul_comm]

private lemma dotProduct_star_self_eq_sum_norm_sq {k : Type*} [Fintype k] (x : k → ℂ) :
    star x ⬝ᵥ x = ((∑ i : k, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

private lemma dotProduct_star_self_eq_zero_iff {k : Type*} [Fintype k] (v : k → ℂ) :
    star v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hre := congrArg Complex.re h
  rw [dotProduct_star_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.zero_re] at hre
  have hi : ‖v i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hre i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

private lemma dotProduct_star_conj {k : Type*} [Fintype k] (u v : k → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp [dotProduct, mul_comm]

private lemma dotProduct_star_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℂ) (u : n → ℂ) (x : m → ℂ) :
    star u ⬝ᵥ (A *ᵥ x) = star (Aᴴ *ᵥ u) ⬝ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul, star_star]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dotProduct_mulVec_vecMulVec_self {m : Type*} [Fintype m]
    (v : m → ℂ) (X : Matrix m m ℂ) :
    (Matrix.vecMulVec v (star v) * X).trace = star v ⬝ᵥ (X *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma exists_unit_vec_smul {k : Type*} [Fintype k] {x : k → ℂ} (hx : x ≠ 0) :
    ∃ (r : ℝ) (u : k → ℂ), 0 < r ∧ star u ⬝ᵥ u = 1 ∧ x = (r : ℂ) • u := by
  have hnorm_sq : 0 < ∑ i : k, ‖x i‖ ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) fun h0 ↦ hx (funext fun i ↦ ?_)
    have hi : ‖x i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h0.symm i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  let r : ℝ := Real.sqrt (∑ i : k, ‖x i‖ ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr hnorm_sq
  let u : k → ℂ := ((r⁻¹ : ℝ) : ℂ) • x
  have hu : star u ⬝ᵥ u = 1 := by
    have hmul : star u ⬝ᵥ u = ((r⁻¹ * r⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
      simp only [u, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hr_sq : r * r = ∑ i : k, ‖x i‖ ^ 2 := Real.mul_self_sqrt hnorm_sq.le
    rw [hmul, dotProduct_star_self_eq_sum_norm_sq, ← hr_sq, ← Complex.ofReal_mul]
    rw [show (r⁻¹ * r⁻¹) * (r * r) = 1 by field_simp [hrpos.ne'], Complex.ofReal_one]
  have hxu : x = (r : ℂ) • u := by
    ext i
    simp only [u, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrpos.ne', Complex.ofReal_one, one_mul]
  exact ⟨r, u, hrpos, hu, hxu⟩

private lemma pure_image_proportional {m n : Type*} {k : ℕ} [Fintype m] [Fintype n]
    {E : Fin k → Matrix n m ℂ}
    (hpure : ∀ ρ : Matrix m m ℂ, ρ.IsPureState → (∑ j, E j * ρ * (E j)ᴴ).IsPureState)
    {x : m → ℂ} {s t : Fin k} (hsx : E s *ᵥ x ≠ 0) :
    ∃ c : ℂ, E t *ᵥ x = c • (E s *ᵥ x) := by
  classical
  have hx0 : x ≠ 0 := fun h ↦ hsx (by simp [h])
  obtain ⟨r, u, -, hu, hxu⟩ := exists_unit_vec_smul hx0
  have hNw_pure := hpure (Matrix.vecMulVec u (star u)) (Matrix.isPureState_vecMulVec hu)
  rw [Matrix.isPureState_iff] at hNw_pure
  obtain ⟨-, w, hw, hNw⟩ := hNw_pure
  have hsum : ∑ j : Fin k, Matrix.vecMulVec (E j *ᵥ u) (star (E j *ᵥ u)) =
      Matrix.vecMulVec w (star w) := by
    simpa [mul_vecMulVec_conjTranspose] using hNw
  have hcol (j : Fin k) : ∃ α : ℂ, E j *ᵥ u = α • w := by
    let y := E j *ᵥ u
    let M := Matrix.vecMulVec y (star y)
    let R := Matrix.vecMulVec w (star w)
    have hMpsd : M.PosSemidef := Matrix.posSemidef_vecMulVec_self_star y
    have hRMpsd : (R - M).PosSemidef := by
      have hdiff : R - M = ∑ i ∈ Finset.univ.erase j,
          Matrix.vecMulVec (E i *ᵥ u) (star (E i *ᵥ u)) := by
        dsimp [R, M]
        rw [← hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        abel
      rw [hdiff]
      exact Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_vecMulVec_self_star _
    let α : ℂ := star w ⬝ᵥ y
    let v : n → ℂ := y - α • w
    have hwv : star w ⬝ᵥ v = 0 := by simp [v, α, dotProduct_sub, dotProduct_smul, hw]
    have hRv : R *ᵥ v = 0 := by rw [vecMulVec_mulVec, hwv, zero_smul]
    have hMv : M *ᵥ v = 0 := hMpsd.mulVec_eq_zero_of_posSemidef_sub hRMpsd hRv
    have hyv : star y ⬝ᵥ v = 0 := by
      have hquad : star v ⬝ᵥ M *ᵥ v = 0 := by rw [hMv, dotProduct_zero]
      have hfac : star v ⬝ᵥ M *ᵥ v = (star v ⬝ᵥ y) * (star y ⬝ᵥ v) := by
        rw [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
      rw [hfac, ← dotProduct_star_conj y v] at hquad
      have hre := congrArg Complex.re hquad
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.zero_re] at hre
      have hsq0 : (star y ⬝ᵥ v).re ^ 2 + (star y ⬝ᵥ v).im ^ 2 = 0 := by linarith
      apply Complex.ext
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (star y ⬝ᵥ v).im])
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (star y ⬝ᵥ v).re])
    have hvv : star v ⬝ᵥ v = 0 := by
      have hvy : star v ⬝ᵥ y = 0 := by rw [← dotProduct_star_conj, hyv, star_zero]
      have hvw : star v ⬝ᵥ w = 0 := by rw [← dotProduct_star_conj, hwv, star_zero]
      calc star v ⬝ᵥ v = star v ⬝ᵥ y - α * (star v ⬝ᵥ w) := by
            simp [v, dotProduct_sub, dotProduct_smul]
        _ = 0 := by rw [hvy, hvw, mul_zero, sub_zero]
    exact ⟨α, sub_eq_zero.mp ((dotProduct_star_self_eq_zero_iff v).mp hvv)⟩
  obtain ⟨αs, hαs⟩ := hcol s
  obtain ⟨αt, hαt⟩ := hcol t
  have hsu : E s *ᵥ u ≠ 0 := fun h0 ↦ hsx (by rw [hxu, Matrix.mulVec_smul, h0, smul_zero])
  have hαs0 : αs ≠ 0 := fun h0 ↦ hsu (by rw [hαs, h0, zero_smul])
  refine ⟨αt * αs⁻¹, ?_⟩
  rw [hxu, Matrix.mulVec_smul, Matrix.mulVec_smul, hαt, hαs, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hαs0]

private lemma finrank_range_kraus_eq_one {m n : Type*} {k : ℕ} [Fintype m] [Fintype n]
    {E : Fin k → Matrix n m ℂ} (hk : 2 ≤ k) (hli : LinearIndependent ℂ E)
    (hpure : ∀ ρ : Matrix m m ℂ, ρ.IsPureState → (∑ j, E j * ρ * (E j)ᴴ).IsPureState)
    (s : Fin k) :
    Module.finrank ℂ (LinearMap.range (E s).mulVecLin) = 1 := by
  classical
  have hEs0 : E s ≠ 0 := hli.ne_zero s
  have hpos : 0 < Module.finrank ℂ (LinearMap.range (E s).mulVecLin) := by
    rw [Module.finrank_pos_iff]
    have hex : ∃ x : m → ℂ, E s *ᵥ x ≠ 0 := by
      by_contra h
      push Not at h
      exact hEs0 (matrix_eq_of_mulVec_eq fun x ↦ by simpa using h x)
    obtain ⟨x, hx⟩ := hex
    exact ⟨⟨0, Submodule.zero_mem _⟩, ⟨E s *ᵥ x, ⟨x, rfl⟩⟩,
      fun h0 ↦ hx (congrArg Subtype.val h0.symm)⟩
  by_contra hne1
  have hgt : 1 < Module.finrank ℂ (LinearMap.range (E s).mulVecLin) :=
    lt_of_le_of_ne hpos (Ne.symm hne1)
  let t : Fin k := if s = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hts : t ≠ s := by
    dsimp [t]
    split_ifs with h
    · intro h1; rw [h] at h1; simp at h1
    · exact Ne.symm h
  let K : Submodule ℂ (m → ℂ) := LinearMap.ker (E s).mulVecLin
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
  have hWrank : Module.finrank ℂ W = Module.finrank ℂ (LinearMap.range (E s).mulVecLin) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hKW
    have h2 := LinearMap.finrank_range_add_finrank_ker (E s).mulVecLin
    dsimp [K] at h1
    omega
  have hWgt : 1 < Module.finrank ℂ W := hWrank ▸ hgt
  let bW := Module.finBasis ℂ W
  let i₀ : Fin (Module.finrank ℂ W) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℂ W) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let φ₁ : m → ℂ := (bW i₀).1
  let φ₂ : m → ℂ := (bW i₁).1
  have hφ₁W : φ₁ ∈ W := (bW i₀).2
  have hφ₂W : φ₂ ∈ W := (bW i₁).2
  have hφ₁0 : φ₁ ≠ 0 := fun h ↦ bW.ne_zero i₀ (Subtype.ext h)
  have hφ₂0 : φ₂ ≠ 0 := fun h ↦ bW.ne_zero i₁ (Subtype.ext h)
  have hEs_inj : ∀ φ ∈ W, φ ≠ 0 → E s *ᵥ φ ≠ 0 := fun φ hφW hφ0 hker ↦ by
    have hmem : φ ∈ K ⊓ W := ⟨hker, hφW⟩
    rw [hKW.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hφ0 hmem
  have hEs_indep (u v : m → ℂ) (huW : u ∈ W) (hvW : v ∈ W)
      (hli_uv : LinearIndependent ℂ ![u, v]) :
      LinearIndependent ℂ ![E s *ᵥ u, E s *ᵥ v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hker : g 0 • u + g 1 • v ∈ K := by
      change (E s).mulVecLin (g 0 • u + g 1 • v) = 0
      simpa [Fin.sum_univ_two, map_add, map_smul] using hg
    have hWmem : g 0 • u + g 1 • v ∈ W := W.add_mem (W.smul_mem _ huW) (W.smul_mem _ hvW)
    have hzero : g 0 • u + g 1 • v = 0 := by
      have hmem : g 0 • u + g 1 • v ∈ K ⊓ W := ⟨hker, hWmem⟩
      rwa [hKW.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Fintype.linearIndependent_iff.mp hli_uv g (by simpa [Fin.sum_univ_two] using hzero)
  have hφ_indep : LinearIndependent ℂ ![φ₁, φ₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsumW : g 0 • bW i₀ + g 1 • bW i₁ = 0 := Subtype.ext (by
      simpa [Fin.sum_univ_two, φ₁, φ₂] using hg)
    exact Fintype.linearIndependent_iff.mp (bW.linearIndependent.comp ![i₀, i₁]
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)) g
      (by simpa [Fin.sum_univ_two] using hsumW) i
  have hEs1 : E s *ᵥ φ₁ ≠ 0 := hEs_inj φ₁ hφ₁W hφ₁0
  obtain ⟨μ₀, hμ₀⟩ := pure_image_proportional hpure hEs1 (t := t)
  have hW_eq (φ : m → ℂ) (hφW : φ ∈ W) : E t *ᵥ φ = μ₀ • (E s *ᵥ φ) := by
    by_cases hdep : ∃ α : ℂ, φ = α • φ₁
    · obtain ⟨α, rfl⟩ := hdep
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hμ₀, smul_comm]
    · have hli_pair : LinearIndependent ℂ ![φ₁, φ] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg' : g 0 • φ₁ + g 1 • φ = 0 := by simpa [Fin.sum_univ_two] using hg
        have hg1 : g 1 = 0 := by
          by_contra h1
          apply hdep
          refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
          have heq1 : ((g 1)⁻¹ * g 0) • φ₁ + φ = 0 := by
            have := congrArg ((g 1)⁻¹ • ·) hg'
            simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at this
            exact this
          have heq2 : φ = -(((g 1)⁻¹ * g 0) • φ₁) := eq_neg_of_add_eq_zero_right heq1
          rw [heq2, ← neg_smul, neg_mul]
        have hg0 : g 0 = 0 := by
          rw [hg1, zero_smul, add_zero] at hg'
          exact (smul_eq_zero.mp hg').resolve_right hφ₁0
        intro i; fin_cases i <;> assumption
      have hEs_pair := hEs_indep φ₁ φ hφ₁W hφW hli_pair
      have hφ0 : φ ≠ 0 := fun h0 ↦ hdep ⟨0, by simp [h0]⟩
      have hEsφ : E s *ᵥ φ ≠ 0 := hEs_inj φ hφW hφ0
      have hEs_sum : E s *ᵥ (φ₁ + φ) ≠ 0 := by
        intro h0
        have hli' := Fintype.linearIndependent_iff.mp hEs_pair ![1, 1]
        have hzero : (1 : ℂ) • (E s *ᵥ φ₁) + (1 : ℂ) • (E s *ᵥ φ) = 0 := by
          simpa [Matrix.mulVec_add] using h0
        have h10 := hli' (by simpa [Fin.sum_univ_two] using hzero) 0
        simp at h10
      obtain ⟨c₂, hc₂⟩ := pure_image_proportional hpure hEsφ (t := t)
      obtain ⟨c₃, hc₃⟩ := pure_image_proportional hpure hEs_sum (t := t)
      have hcomb : (c₃ - μ₀) • (E s *ᵥ φ₁) + (c₃ - c₂) • (E s *ᵥ φ) = 0 := by
        have h1 : E t *ᵥ (φ₁ + φ) = c₃ • (E s *ᵥ (φ₁ + φ)) := hc₃
        rw [Matrix.mulVec_add, Matrix.mulVec_add, hμ₀, hc₂, smul_add] at h1
        have h2 := sub_eq_zero.mpr h1.symm
        calc (c₃ - μ₀) • (E s *ᵥ φ₁) + (c₃ - c₂) • (E s *ᵥ φ)
            = c₃ • (E s *ᵥ φ₁) + c₃ • (E s *ᵥ φ) -
                (μ₀ • (E s *ᵥ φ₁) + c₂ • (E s *ᵥ φ)) := by
                simp only [sub_smul]; abel
          _ = 0 := h2
      have hc' := Fintype.linearIndependent_iff.mp hEs_pair ![c₃ - μ₀, c₃ - c₂]
        (by simpa [Fin.sum_univ_two] using hcomb)
      have hc2_eq : c₂ = μ₀ := (sub_eq_zero.mp (hc' 1)).symm.trans (sub_eq_zero.mp (hc' 0))
      rw [hc₂, hc2_eq]
  have hK_eq (ψ : m → ℂ) (hψK : ψ ∈ K) : E t *ᵥ ψ = 0 := by
    have hψs : E s *ᵥ ψ = 0 := hψK
    have h1 : E s *ᵥ (ψ + φ₁) ≠ 0 := by rw [Matrix.mulVec_add, hψs, zero_add]; exact hEs1
    have hEs2 : E s *ᵥ φ₂ ≠ 0 := hEs_inj φ₂ hφ₂W hφ₂0
    have h2 : E s *ᵥ (ψ + φ₂) ≠ 0 := by rw [Matrix.mulVec_add, hψs, zero_add]; exact hEs2
    obtain ⟨d₁, hd₁⟩ := pure_image_proportional hpure h1 (t := t)
    obtain ⟨d₂, hd₂⟩ := pure_image_proportional hpure h2 (t := t)
    simp only [Matrix.mulVec_add, hψs, zero_add] at hd₁ hd₂
    rw [hW_eq φ₁ hφ₁W] at hd₁
    rw [hW_eq φ₂ hφ₂W] at hd₂
    have heq₁ : E t *ᵥ ψ = (d₁ - μ₀) • (E s *ᵥ φ₁) := by
      rw [sub_smul]; exact eq_sub_of_add_eq hd₁
    have heq₂ : E t *ᵥ ψ = (d₂ - μ₀) • (E s *ᵥ φ₂) := by
      rw [sub_smul]; exact eq_sub_of_add_eq hd₂
    have hdiff : (d₁ - μ₀) • (E s *ᵥ φ₁) + (-(d₂ - μ₀)) • (E s *ᵥ φ₂) = 0 := by
      rw [← heq₁, neg_smul, ← heq₂, add_neg_cancel]
    have hd10 := Fintype.linearIndependent_iff.mp (hEs_indep φ₁ φ₂ hφ₁W hφ₂W hφ_indep)
      ![d₁ - μ₀, -(d₂ - μ₀)] (by simpa [Fin.sum_univ_two] using hdiff) 0
    simp only [Matrix.cons_val_zero] at hd10
    rw [heq₁, hd10, zero_smul]
  have hEt_eq : E t = μ₀ • E s := by
    refine matrix_eq_of_mulVec_eq fun x ↦ ?_
    have hx : x ∈ K ⊔ W := hKW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨ψ, hψK, φ, hφW, rfl⟩ := Submodule.mem_sup.mp hx
    have hψs : E s *ᵥ ψ = 0 := hψK
    rw [Matrix.mulVec_add, hK_eq ψ hψK, zero_add, hW_eq φ hφW, Matrix.smul_mulVec,
      Matrix.mulVec_add, hψs, zero_add]
  have hdep : (1 : ℂ) • E t + (-μ₀) • E s = 0 := by rw [one_smul, hEt_eq, neg_smul, add_neg_cancel]
  have hcoeff := Fintype.linearIndependent_iff.mp hli
    (fun j : Fin k ↦ if j = t then 1 else if j = s then -μ₀ else 0)
  have hsum_zero : ∑ j : Fin k,
      (if j = t then (1 : ℂ) else if j = s then -μ₀ else 0) • E j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase (Finset.univ.erase t) _
        (Finset.mem_erase.mpr ⟨hts.symm, Finset.mem_univ s⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase t).erase s,
        (if j = t then (1 : ℂ) else if j = s then -μ₀ else 0) • E j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
      have hjt : j ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hjt, hjs]
    simp only [↓reduceIte, hts.symm]
    rw [hrest, add_zero]
    exact hdep
  have h10 := hcoeff hsum_zero t
  simp at h10

/-- **Lemma 3.2** (`Final.tex:345-382`):
Every purity-preserving quantum channel is either an isometric embedding or a pure-state replacer
channel. -/
theorem isIsometry_or_replacer_of_preserves_pureState
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n)
    (hN : ∀ ρ : Matrix m m ℂ, ρ.IsPureState → (N ρ).IsPureState) :
    (∃ (V : Matrix n m ℂ) (hV : Vᴴ * V = 1), N = QuantumChannel.ofIsometry V hV) ∨
      (∃ (φ : Matrix n n ℂ) (hφ : φ.IsPureState),
        N = QuantumChannel.replacer φ hφ.isDensityMatrix) := by
  by_cases hm : IsEmpty m
  · have hV : (0 : Matrix n m ℂ)ᴴ * (0 : Matrix n m ℂ) = 1 := Subsingleton.elim _ _
    refine Or.inl ⟨0, hV, QuantumChannel.ext fun X ↦ ?_⟩
    rw [Subsingleton.elim X 0, N.map_zero, QuantumChannel.ofIsometry_apply,
      Matrix.mul_zero, Matrix.zero_mul]
  have : Nonempty m := not_isEmpty_iff.mp hm
  obtain ⟨k, E, hli, htp, hkraus⟩ := N.exists_kraus_linearIndependent
  rcases k with _ | _ | k
  · exfalso
    have h01 := congrFun (congrFun htp (Classical.arbitrary m)) (Classical.arbitrary m)
    simp at h01
  · have hV : (E 0)ᴴ * E 0 = 1 := by simpa using htp
    refine Or.inl ⟨E 0, hV, QuantumChannel.ext fun X ↦ ?_⟩
    simp [hkraus X]
  · have hk2 : 2 ≤ k + 2 := by omega
    have hpure : ∀ ρ : Matrix m m ℂ, ρ.IsPureState → (∑ j, E j * ρ * (E j)ᴴ).IsPureState :=
      fun ρ hρ ↦ by simpa [hkraus ρ] using hN ρ hρ
    have hrank (s : Fin (k + 2)) : Module.finrank ℂ (LinearMap.range (E s).mulVecLin) = 1 :=
      finrank_range_kraus_eq_one hk2 hli hpure s
    have hex_unit (s : Fin (k + 2)) : ∃ u : n → ℂ, star u ⬝ᵥ u = 1 ∧
        LinearMap.range (E s).mulVecLin = Submodule.span ℂ {u} := by
      have hne0 : E s ≠ 0 := hli.ne_zero s
      have hex : ∃ x : m → ℂ, E s *ᵥ x ≠ 0 := by
        by_contra h; push Not at h
        exact hne0 (matrix_eq_of_mulVec_eq fun x ↦ by simpa using h x)
      obtain ⟨x, hx⟩ := hex
      obtain ⟨r, u, hrpos, hu, hxu⟩ := exists_unit_vec_smul hx
      have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
      have hu_mem : u ∈ LinearMap.range (E s).mulVecLin := by
        refine ⟨((r⁻¹ : ℝ) : ℂ) • x, ?_⟩
        change E s *ᵥ (((r⁻¹ : ℝ) : ℂ) • x) = u
        rw [Matrix.mulVec_smul, hxu, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hrpos.ne',
          Complex.ofReal_one, one_smul]
      have hle : Submodule.span ℂ {u} ≤ LinearMap.range (E s).mulVecLin :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr hu_mem
      have hfin : Module.finrank ℂ (Submodule.span ℂ {u}) =
          Module.finrank ℂ (LinearMap.range (E s).mulVecLin) := by
        rw [finrank_span_singleton hu0, hrank s]
      exact ⟨u, hu, (Submodule.eq_of_le_of_finrank_eq hle hfin).symm⟩
    let u : Fin (k + 2) → n → ℂ := fun s ↦ (hex_unit s).choose
    have hu_unit (s : Fin (k + 2)) : star (u s) ⬝ᵥ u s = 1 := (hex_unit s).choose_spec.1
    have hu_span (s : Fin (k + 2)) : LinearMap.range (E s).mulVecLin = Submodule.span ℂ {u s} :=
      (hex_unit s).choose_spec.2
    let v : Fin (k + 2) → m → ℂ := fun s ↦ (E s)ᴴ *ᵥ u s
    have hEs_vec (s : Fin (k + 2)) : E s = Matrix.vecMulVec (u s) (star (v s)) := by
      refine matrix_eq_of_mulVec_eq fun x ↦ ?_
      have hmem : E s *ᵥ x ∈ Submodule.span ℂ {u s} := by rw [← hu_span s]; exact ⟨x, rfl⟩
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem
      have hα_val : α = star (v s) ⬝ᵥ x := by
        have hdot := congrArg (star (u s) ⬝ᵥ ·) hα
        rw [dotProduct_smul, hu_unit s, smul_eq_mul, mul_one] at hdot
        calc α = star (u s) ⬝ᵥ (E s *ᵥ x) := hdot
          _ = star (v s) ⬝ᵥ x := dotProduct_star_mulVec_left (E s) (u s) x
      rw [← hα, hα_val, vecMulVec_mulVec]
    have hv0 (s : Fin (k + 2)) : v s ≠ 0 := fun h0 ↦
      hli.ne_zero s (by rw [hEs_vec s, h0]; ext a b; simp [Matrix.vecMulVec_apply])
    let s₀ : Fin (k + 2) := 0
    let φ : n → ℂ := u s₀
    have hφ_unit : star φ ⬝ᵥ φ = 1 := hu_unit s₀
    have hprop (s : Fin (k + 2)) : ∃ β : ℂ, u s = β • φ := by
      have hex_x : ∃ x : m → ℂ, star (v s₀) ⬝ᵥ x ≠ 0 ∧ star (v s) ⬝ᵥ x ≠ 0 := by
        have hv0_nz : star (v s₀) ⬝ᵥ v s₀ ≠ 0 := mt (dotProduct_star_self_eq_zero_iff _).mp (hv0 s₀)
        have hvs_nz : star (v s) ⬝ᵥ v s ≠ 0 := mt (dotProduct_star_self_eq_zero_iff _).mp (hv0 s)
        by_cases hcross : star (v s) ⬝ᵥ v s₀ = 0
        · refine ⟨v s₀ + v s, ?_, ?_⟩
          · have h0s : star (v s₀) ⬝ᵥ v s = 0 := by
              rw [← dotProduct_star_conj, hcross, star_zero]
            simpa [dotProduct_add, h0s] using hv0_nz
          · simpa [dotProduct_add, hcross] using hvs_nz
        · exact ⟨v s₀, hv0_nz, hcross⟩
      obtain ⟨x, hx0, hxs⟩ := hex_x
      have hc0 : E s₀ *ᵥ x = (star (v s₀) ⬝ᵥ x) • φ := by rw [hEs_vec s₀, vecMulVec_mulVec]
      have hcs : E s *ᵥ x = (star (v s) ⬝ᵥ x) • u s := by rw [hEs_vec s, vecMulVec_mulVec]
      have hE0x : E s₀ *ᵥ x ≠ 0 := by
        rw [hc0]
        exact smul_ne_zero hx0 fun hφ0 ↦ by simp [hφ0] at hφ_unit
      obtain ⟨c, hc⟩ := pure_image_proportional hpure hE0x (t := s)
      rw [hcs, hc0, smul_smul] at hc
      refine ⟨(star (v s) ⬝ᵥ x)⁻¹ * (c * (star (v s₀) ⬝ᵥ x)), ?_⟩
      have hsc := congrArg ((star (v s) ⬝ᵥ x)⁻¹ • ·) hc
      simpa [smul_smul, hxs] using hsc
    let w : Fin (k + 2) → m → ℂ := fun s ↦ star (hprop s).choose • v s
    have hEs_phi (s : Fin (k + 2)) : E s = Matrix.vecMulVec φ (star (w s)) := by
      rw [hEs_vec s, (hprop s).choose_spec]
      ext a b
      simp only [w, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
        star_mul', star_star]
      ring
    have hsum_w : ∑ s : Fin (k + 2), Matrix.vecMulVec (w s) (star (w s)) = 1 := by
      have hterm (s : Fin (k + 2)) : (E s)ᴴ * E s = Matrix.vecMulVec (w s) (star (w s)) := by
        rw [hEs_phi s]
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
          Pi.star_apply]
        calc ∑ a : n, star (φ a * star (w s i)) * (φ a * star (w s j))
            = (∑ a : n, star (φ a) * φ a) * (w s i * star (w s j)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                simp only [star_mul', star_star]; ring
          _ = w s i * star (w s j) := by
                have : ∑ a : n, star (φ a) * φ a = 1 := hφ_unit
                rw [this, one_mul]
      simpa [hterm] using htp
    let Φ : Matrix n n ℂ := Matrix.vecMulVec φ (star φ)
    have hΦ : Φ.IsPureState := Matrix.isPureState_vecMulVec hφ_unit
    refine Or.inr ⟨Φ, hΦ, QuantumChannel.ext fun X ↦ ?_⟩
    rw [QuantumChannel.replacer_apply, hkraus X]
    have hN_term (s : Fin (k + 2)) : E s * X * (E s)ᴴ = (star (w s) ⬝ᵥ (X *ᵥ w s)) • Φ := by
      rw [hEs_phi s]
      ext a b
      simp only [Φ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.star_apply, star_mul',
        star_star]
      calc ∑ c : m, (∑ d : m, φ a * star (w s d) * X d c) * (star (φ b) * w s c)
          = (∑ c : m, ∑ d : m, star (w s d) * (X d c * w s c)) * (φ a * star (φ b)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun d _ ↦ by ring
        _ = (∑ d : m, star (w s d) * ∑ c : m, X d c * w s c) * (φ a * star (φ b)) := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm
    have htr_sum : ∑ s : Fin (k + 2), star (w s) ⬝ᵥ (X *ᵥ w s) = X.trace := by
      calc ∑ s : Fin (k + 2), star (w s) ⬝ᵥ (X *ᵥ w s)
          = ∑ s : Fin (k + 2), (Matrix.vecMulVec (w s) (star (w s)) * X).trace :=
              Finset.sum_congr rfl fun s _ ↦ (dotProduct_mulVec_vecMulVec_self (w s) X).symm
        _ = ((∑ s : Fin (k + 2), Matrix.vecMulVec (w s) (star (w s))) * X).trace := by
              rw [← Matrix.trace_sum, ← Finset.sum_mul]
        _ = X.trace := by rw [hsum_w, one_mul]
    simp_rw [hN_term]
    rw [← Finset.sum_smul, htr_sum]

/-- Characterization of purity-preserving quantum channels (`Lemma 3.2`). -/
theorem preserves_pureState_iff
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N : QuantumChannel m n) :
    (∀ ρ : Matrix m m ℂ, ρ.IsPureState → (N ρ).IsPureState) ↔
      (∃ (V : Matrix n m ℂ) (hV : Vᴴ * V = 1), N = QuantumChannel.ofIsometry V hV) ∨
        (∃ (φ : Matrix n n ℂ) (hφ : φ.IsPureState),
          N = QuantumChannel.replacer φ hφ.isDensityMatrix) := by
  refine ⟨isIsometry_or_replacer_of_preserves_pureState N, ?_⟩
  rintro (⟨V, hV, rfl⟩ | ⟨φ, hφ, rfl⟩) ρ hρ_pure
  · rw [Matrix.isPureState_iff] at hρ_pure
    obtain ⟨-, ψ, hψ, rfl⟩ := hρ_pure
    rw [QuantumChannel.ofIsometry_apply, mul_vecMulVec_conjTranspose]
    refine Matrix.isPureState_vecMulVec ?_
    calc star (V *ᵥ ψ) ⬝ᵥ (V *ᵥ ψ)
        = star ((Vᴴ)ᴴ *ᵥ ψ) ⬝ᵥ (V *ᵥ ψ) := by rw [Matrix.conjTranspose_conjTranspose]
      _ = star ψ ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ ψ)) := (dotProduct_star_mulVec_left Vᴴ ψ (V *ᵥ ψ)).symm
      _ = star ψ ⬝ᵥ ((Vᴴ * V) *ᵥ ψ) := by rw [Matrix.mulVec_mulVec]
      _ = star ψ ⬝ᵥ ψ := by rw [hV, Matrix.one_mulVec]
      _ = 1 := hψ
  · simpa [QuantumChannel.replacer_apply, hρ_pure.isDensityMatrix.trace] using hφ

end PureStatePreserving

end Papers.arxiv_2411_19890

end
