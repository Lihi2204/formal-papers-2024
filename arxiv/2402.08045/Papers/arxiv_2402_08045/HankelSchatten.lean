module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. B. Aleksandrov, V. V. Peller,
   "Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1",
   arXiv:2402.08045, https://arxiv.org/abs/2402.08045. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08045/README.md.
-/

public import Papers.arxiv_2402_08045.BesovAndBumps
public import Papers.arxiv_2402_08045.HankelToeplitz
public import Papers.arxiv_2402_08045.SchattenQuasiNorm

/-!
# Schatten–von Neumann and Schur Multiplier Estimates for Finite Hankel Matrices

This module formalizes Section 4 (`\label{Gankeli}`) of A. B. Aleksandrov and V. V. Peller,
*Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1*
(`arXiv:2402.08045`): size invariance and anti-triangular truncation of finite Hankel matrices,
Hankel Schur multiplier $p$-quasinorm bounds (`\label{multnorm}`), the 16-block DFT lower bound and
Theorem 4.1 (`\label{spetsform}`, `\label{s_dvukh_storon}`), Eq. `(4.3)` (`\label{f*Vk}`), and the
dyadic Besov block Schatten sum bound.

## Main declarations

* `Papers.«arxiv-2402.08045».schattenNorm_hankelMatrix_eq_of_le`,
  `Papers.«arxiv-2402.08045».schurMultiplierPNorm_hankelMatrix_eq_of_le`,
  `Papers.«arxiv-2402.08045».hankelMatrix_filter_lt_eq_hadamard_antiTriangularMask`:
  truncation size invariance and the Schur–Hadamard anti-triangular truncation identity.
* `Papers.«arxiv-2402.08045».schurMultiplierPNorm_hankelMatrix_le`:
  Eq. `(4.4)` (`\label{multnorm}`), $\|\Gamma_\varphi\|_{\mathfrak{M}_p} \le
  (2m)^{1/p - 1} \|\varphi\|_{L^p(\mathbb{T})}$ ($0 < p \le 1$).
* `Papers.«arxiv-2402.08045».circleLpPow_le_sixteen_mul_schattenNorm_hankelMatrix`,
  `Papers.«arxiv-2402.08045».exists_const_hankelMatrix_schattenNorm_bounds`,
  `Papers.«arxiv-2402.08045».exists_const_two_pow_mul_circleLpPow_besovDyadicBlock_le`,
  `Papers.«arxiv-2402.08045».tsum_schattenNorm_hankelMatrix_besovDyadicBlock_le`:
  16-block DFT lower bound, Theorem 4.1 (`\label{spetsform}`, `\label{s_dvukh_storon}`),
  Eq. `(4.3)` (`\label{f*Vk}`), and the dyadic Besov Schatten sum bound.

## Source correspondence

Corresponds to `treugol_proektor_p-1.tex`, Section 4
(`\label{Gankeli}`), Equations `(4.2)` (`\label{s_dvukh_storon}`), `(4.3)` (`\label{f*Vk}`),
`(4.4)` (`\label{multnorm}`), and Theorem 4.1 (`\label{spetsform}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2402_08045

public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator Real Topology ENNReal InnerProductSpace ContDiff

private lemma integrable_of_cont {E : Type*} [NormedAddCommGroup E] {f : UnitAddCircle → E}
    (hf : Continuous f) : Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma star_fourier_apply (k : ℤ) (z : UnitAddCircle) :
    star (fourier k z : ℂ) = fourier (-k) z :=
  (fourier_neg (T := 1) (n := k) (x := z)).symm

private lemma fourier_add_arg (l : ℤ) (x y : UnitAddCircle) :
    (fourier l (x + y) : ℂ) = fourier l x * fourier l y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-! ### 1. Finite Hankel Size Invariance and Schur–Hadamard Truncation -/

section FiniteHankel

private def embedMat {m n : ℕ} (f : Fin m → Fin n) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i a ↦ if i = f a then 1 else 0

private lemma l2_opNorm_embedMat_le_one {m n : ℕ} {f : Fin m → Fin n}
    (hf : Function.Injective f) : ‖embedMat f‖ ≤ 1 := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖(embedMat f).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hval : ∀ i : Fin n, ‖((embedMat f).toEuclideanLin x).ofLp i‖ ^ 2 =
        if h : ∃ a : Fin m, f a = i then ‖x.ofLp h.choose‖ ^ 2 else 0 := fun i ↦ by
      change ‖∑ a : Fin m, (if i = f a then (1 : ℂ) else 0) * x.ofLp a‖ ^ 2 = _
      split_ifs with h
      · rw [Finset.sum_eq_single h.choose]
        · simp [h.choose_spec]
        · intro b _ hb
          have hne : i ≠ f b := fun e ↦ hb (hf (h.choose_spec.trans e)).symm
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · simp [fun a : Fin m ↦ show i ≠ f a from fun e ↦ h ⟨a, e.symm⟩]
    simp_rw [hval]
    calc ∑ i : Fin n, (if h : ∃ a : Fin m, f a = i then ‖x.ofLp h.choose‖ ^ 2 else 0)
        = ∑ i ∈ (Finset.univ : Finset (Fin m)).image f,
            (if h : ∃ a : Fin m, f a = i then ‖x.ofLp h.choose‖ ^ 2 else 0) :=
          (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
            have hnot : ¬ ∃ a : Fin m, f a = i :=
              fun ⟨a, ha⟩ ↦ hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
            simp [hnot]).symm
      _ = ∑ a : Fin m,
            (if h : ∃ b : Fin m, f b = f a then ‖x.ofLp h.choose‖ ^ 2 else 0) :=
          Finset.sum_image fun _ _ _ _ h ↦ hf h
      _ = ∑ a : Fin m, ‖x.ofLp a‖ ^ 2 := Finset.sum_congr rfl fun a _ ↦ by
          have hex : ∃ b : Fin m, f b = f a := ⟨a, rfl⟩
          simp [hex, hf hex.choose_spec]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le

private lemma l2_opNorm_embedMat_conjTranspose_le_one {m n : ℕ} {f : Fin m → Fin n}
    (hf : Function.Injective f) : ‖(embedMat f)ᴴ‖ ≤ 1 := by
  simpa [Matrix.l2_opNorm_conjTranspose] using l2_opNorm_embedMat_le_one hf

private lemma submatrix_eq_embedMat_mul {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (f g : Fin m → Fin n) : A.submatrix f g = (embedMat f)ᴴ * A * embedMat g := by
  ext a b
  have h1 (j : Fin n) : ((embedMat f)ᴴ * A) a j = A (f a) j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (f a) (fun i _ hia ↦ by simp [hia])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  simp_rw [h1, embedMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (g b) (fun j _ hjb ↦ by simp [hjb])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

private lemma schattenNorm_submatrix_le {m n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (A : Matrix (Fin n) (Fin n) ℂ) {f g : Fin m → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Matrix.schattenNorm p (A.submatrix f g) ≤ Matrix.schattenNorm p A := by
  rw [submatrix_eq_embedMat_mul A f g]
  have h1 := (schattenNorm_mul_l2_opNorm_le hp0 ((embedMat f)ᴴ * A) (embedMat g)).trans
    (mul_le_mul_of_nonneg_right (schattenNorm_mul_le_l2_opNorm_mul hp0 (embedMat f)ᴴ A)
      (norm_nonneg _))
  exact h1.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right (l2_opNorm_embedMat_conjTranspose_le_one hf)
      (Matrix.schattenNorm_nonneg p A))
    (l2_opNorm_embedMat_le_one hg) (norm_nonneg _)
    (mul_nonneg zero_le_one (Matrix.schattenNorm_nonneg p A))).trans_eq (by ring))

private lemma schattenNorm_embed_mul_le {m n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (B : Matrix (Fin m) (Fin m) ℂ) {f g : Fin m → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Matrix.schattenNorm p (embedMat f * B * (embedMat g)ᴴ) ≤ Matrix.schattenNorm p B := by
  have h1 := (schattenNorm_mul_l2_opNorm_le hp0 (embedMat f * B) (embedMat g)ᴴ).trans
    (mul_le_mul_of_nonneg_right (schattenNorm_mul_le_l2_opNorm_mul hp0 (embedMat f) B)
      (norm_nonneg _))
  exact h1.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right (l2_opNorm_embedMat_le_one hf)
      (Matrix.schattenNorm_nonneg p B))
    (l2_opNorm_embedMat_conjTranspose_le_one hg) (norm_nonneg _)
    (mul_nonneg zero_le_one (Matrix.schattenNorm_nonneg p B))).trans_eq (by ring))

private lemma embedMat_mul_submatrix_eq_of_zero_outside {m m' : ℕ} (hm : m ≤ m')
    (A : Matrix (Fin m') (Fin m') ℂ)
    (hzero : ∀ j k : Fin m', ¬ ((j : ℕ) < m ∧ (k : ℕ) < m) → A j k = 0) :
    embedMat (Fin.castLE hm) * A.submatrix (Fin.castLE hm) (Fin.castLE hm) *
      (embedMat (Fin.castLE hm))ᴴ = A := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    embedMat, Matrix.of_apply]
  by_cases hjk : (j : ℕ) < m ∧ (k : ℕ) < m
  · let j₀ : Fin m := ⟨j, hjk.1⟩; let k₀ : Fin m := ⟨k, hjk.2⟩
    rw [Finset.sum_eq_single k₀
      (fun b _ hb ↦ by
        have hne : k ≠ Fin.castLE hm b :=
          fun h ↦ hb (Fin.ext (by simpa [k₀, Fin.ext_iff] using h.symm))
        simp [hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single j₀
      (fun a _ ha ↦ by
        have hne : j ≠ Fin.castLE hm a :=
          fun h ↦ ha (Fin.ext (by simpa [j₀, Fin.ext_iff] using h.symm))
        simp [hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [j₀, k₀]
  · rw [hzero j k hjk]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hk : (k : ℕ) < m
    · have hj : ¬ ((j : ℕ) < m) := fun h ↦ hjk ⟨h, hk⟩
      rw [Finset.sum_eq_zero fun a _ ↦ by
        have hne : j ≠ Fin.castLE hm a := fun h ↦ hj (h ▸ a.isLt); simp [hne], zero_mul]
    · have hne : k ≠ Fin.castLE hm b := fun h ↦ hk (h ▸ b.isLt); simp [hne]

private lemma hankelMatrix_zero_outside {m m' : ℕ} {c : ℤ →₀ ℂ}
    (hc : ∀ k ∈ c.support, k < (m : ℤ)) (j k : Fin m')
    (hjk : ¬ ((j : ℕ) < m ∧ (k : ℕ) < m)) : hankelMatrix m' c j k = 0 := by
  rw [hankelMatrix_apply]; by_contra hne
  have hlt := hc _ (Finsupp.mem_support_iff.mpr hne)
  by_cases hj : (j : ℕ) < m
  · have : m ≤ (k : ℕ) := not_lt.mp fun h ↦ hjk ⟨hj, h⟩; omega
  · omega

/-- Truncation size invariance of `Matrix.schattenNorm` for finite Hankel matrices whose
symbol is supported strictly below `m`. -/
theorem schattenNorm_hankelMatrix_eq_of_le {p : ℝ} (hp0 : 0 < p) {m m' : ℕ} (hm : m ≤ m')
    {c : ℤ →₀ ℂ} (hc : ∀ k ∈ c.support, k < (m : ℤ)) :
    Matrix.schattenNorm p (hankelMatrix m' c) = Matrix.schattenNorm p (hankelMatrix m c) := by
  have hsub : (hankelMatrix m' c).submatrix (Fin.castLE hm) (Fin.castLE hm) = hankelMatrix m c := by
    ext j k; simp
  refine le_antisymm ?_ ?_
  · have hrec := embedMat_mul_submatrix_eq_of_zero_outside hm (hankelMatrix m' c)
      (hankelMatrix_zero_outside hc)
    rw [hsub] at hrec; rw [← hrec]
    exact schattenNorm_embed_mul_le hp0 (hankelMatrix m c)
      (Fin.castLE_injective hm) (Fin.castLE_injective hm)
  · rw [← hsub]
    exact schattenNorm_submatrix_le hp0 (hankelMatrix m' c)
      (Fin.castLE_injective hm) (Fin.castLE_injective hm)

/-- Truncation size invariance of `schurMultiplierPNorm` for finite Hankel matrices whose
symbol is supported strictly below `m`. -/
theorem schurMultiplierPNorm_hankelMatrix_eq_of_le {p : ℝ} (hp0 : 0 < p) {m m' : ℕ} (hm : m ≤ m')
    {c : ℤ →₀ ℂ} (hc : ∀ k ∈ c.support, k < (m : ℤ)) :
    schurMultiplierPNorm p (hankelMatrix m' c) = schurMultiplierPNorm p (hankelMatrix m c) := by
  have hsub : (hankelMatrix m' c).submatrix (Fin.castLE hm) (Fin.castLE hm) = hankelMatrix m c := by
    ext j k; simp
  refine le_antisymm ?_ ?_
  · refine (schurMultiplierPNorm_le_iff hp0 (hankelMatrix m' c)).mpr fun X hX ↦ ?_
    let X₀ : Matrix (Fin m) (Fin m) ℂ := X.submatrix (Fin.castLE hm) (Fin.castLE hm)
    have hX₀ : Matrix.schattenNorm p X₀ ≤ 1 :=
      (schattenNorm_submatrix_le hp0 X (Fin.castLE_injective hm) (Fin.castLE_injective hm)).trans hX
    have hid : hankelMatrix m' c ⊙ X =
        embedMat (Fin.castLE hm) * (hankelMatrix m c ⊙ X₀) * (embedMat (Fin.castLE hm))ᴴ := by
      have hrec := embedMat_mul_submatrix_eq_of_zero_outside hm (hankelMatrix m' c ⊙ X)
        fun j k hjk ↦ by rw [Matrix.hadamard_apply, hankelMatrix_zero_outside hc j k hjk, zero_mul]
      have hsubX : (hankelMatrix m' c ⊙ X).submatrix (Fin.castLE hm) (Fin.castLE hm) =
          hankelMatrix m c ⊙ X₀ := by ext a b; simp [X₀]
      rw [hsubX] at hrec
      exact hrec.symm
    rw [hid]
    exact (schattenNorm_embed_mul_le hp0 (hankelMatrix m c ⊙ X₀)
      (Fin.castLE_injective hm) (Fin.castLE_injective hm)).trans
      ((schattenNorm_hadamard_le_schurMultiplierPNorm_mul hp0 (hankelMatrix m c) X₀).trans
        ((mul_le_mul_of_nonneg_left hX₀ (schurMultiplierPNorm_nonneg hp0 _)).trans_eq (mul_one _)))
  · rw [← hsub]
    exact schurMultiplierPNorm_submatrix_le hp0 (hankelMatrix m' c)
      (Fin.castLE_injective hm) (Fin.castLE_injective hm)

/-- Schur–Hadamard truncation identity: filtering frequencies strictly below `n` corresponds
to Schur multiplication of `hankelMatrix m c` by the anti-triangular indicator mask. -/
theorem hankelMatrix_filter_lt_eq_hadamard_antiTriangularMask (m n : ℕ) (c : ℤ →₀ ℂ) :
    hankelMatrix m (c.filter fun k ↦ k < (n : ℤ)) =
      hankelMatrix m c ⊙
        Matrix.of (fun j k : Fin m ↦ if (j : ℕ) + (k : ℕ) < n then (1 : ℂ) else 0) := by
  ext j k
  simp only [hankelMatrix_apply, Finsupp.filter_apply, Matrix.hadamard_apply, Matrix.of_apply]
  have hiff : (((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) < (n : ℤ)) ↔ ((j : ℕ) + (k : ℕ) < n) := by omega
  by_cases h : (j : ℕ) + (k : ℕ) < n <;> simp [h, hiff]

/-- Diagonal case (`m = n`) of the Schur–Hadamard anti-triangular truncation identity:
$\Gamma_{P_k^-} = \Gamma_{P_k} \star \Delta_n$. -/
theorem hankelMatrix_filter_lt_self_eq_hadamard_antiTriangularMask (n : ℕ) (c : ℤ →₀ ℂ) :
    hankelMatrix n (c.filter fun k ↦ k < (n : ℤ)) =
      hankelMatrix n c ⊙ antiTriangularMask n := by
  simpa only [antiTriangularMask_def] using
    hankelMatrix_filter_lt_eq_hadamard_antiTriangularMask n n c

end FiniteHankel

/-! ### 2. Hankel Schur Multiplier Estimate (`\label{multnorm}`) -/

section HankelSchurMultiplier

private lemma discrete_fourier_orthogonality {M : ℕ} (hM : 0 < M) (t : ℤ) :
    (∑ r : Fin M, (fourier t ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) : ℂ)) =
      if (M : ℤ) ∣ t then (M : ℂ) else 0 := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let ζ : ℂ := fourier t ((1 / (M : ℝ) : ℝ) : UnitAddCircle)
  have hζ_eq : ζ = Complex.exp (2 * π * I * (t : ℂ) / (M : ℂ)) := by
    simp only [ζ, fourier_coe_apply]; congr 1; push_cast; ring
  have hterm (r : Fin M) :
      (fourier t ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) : ℂ) = ζ ^ (r : ℕ) := by
    rw [hζ_eq, fourier_coe_apply, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ ζ ^ r) M]
  by_cases hdvd : (M : ℤ) ∣ t
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ_eq, show 2 * π * I * (((M : ℤ) * k : ℤ) : ℂ) / (M : ℂ) =
        (k : ℂ) * (2 * π * I) by push_cast; field_simp [hM_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rw [hζ_eq, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2piI : (2 * π * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have h1' : (2 * π * I : ℂ) * ((t : ℂ) / (M : ℂ)) = (2 * π * I : ℂ) * (k : ℂ) := by
        linear_combination hk
      have htm : (t : ℂ) = (M : ℂ) * (k : ℂ) :=
        ((div_eq_iff hM_ne).mp (mul_left_cancel₀ h2piI h1')).trans (mul_comm _ _)
      exact hdvd ⟨k, by exact_mod_cast htm⟩
    have hζM : ζ ^ M = 1 := by
      rw [hζ_eq, ← Complex.exp_nat_mul,
        show (M : ℂ) * (2 * π * I * (t : ℂ) / (M : ℂ)) = (t : ℂ) * (2 * π * I) by
          field_simp [hM_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I t
    have hgeom := geom_sum_mul ζ M
    rw [hζM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma discrete_fourier_hankel_sum {M : ℕ} (hM : 0 < M) (c : ℤ →₀ ℂ) (z : UnitAddCircle)
    (j k : ℕ) :
    (∑ r : Fin M, (M : ℂ)⁻¹ *
        trigPoly c (z + ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)) *
        (fourier (-(j : ℤ)) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) *
          fourier (-(k : ℤ)) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle))) =
      ∑ l ∈ c.support,
        if (M : ℤ) ∣ l - (j : ℤ) - (k : ℤ) then c l * fourier l z else 0 := by
  let pt : Fin M → UnitAddCircle := fun r ↦ ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)
  change ∑ r : Fin M, (M : ℂ)⁻¹ * trigPoly c (z + pt r) *
    (fourier (-(j : ℤ)) (pt r) * fourier (-(k : ℤ)) (pt r)) = _
  simp only [trigPoly_apply, Finsupp.sum]
  calc ∑ r : Fin M, (M : ℂ)⁻¹ * (∑ l ∈ c.support, c l * fourier l (z + pt r)) *
          (fourier (-(j : ℤ)) (pt r) * fourier (-(k : ℤ)) (pt r))
      = ∑ l ∈ c.support, c l * fourier l z *
          ((M : ℂ)⁻¹ * ∑ r : Fin M, (fourier (l - (j : ℤ) - (k : ℤ)) (pt r) : ℂ)) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        have hf2 : (fourier l (pt r) : ℂ) *
            (fourier (-(j : ℤ)) (pt r) * fourier (-(k : ℤ)) (pt r)) =
            fourier (l - (j : ℤ) - (k : ℤ)) (pt r) := by
          simp only [← fourier_add]; congr 1; abel_nf
        rw [fourier_add_arg]; linear_combination (M : ℂ)⁻¹ * c l * fourier l z * hf2
    _ = ∑ l ∈ c.support, if (M : ℤ) ∣ l - (j : ℤ) - (k : ℤ) then c l * fourier l z else 0 := by
        have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [discrete_fourier_orthogonality hM]
        by_cases hdvd : (M : ℤ) ∣ l - (j : ℤ) - (k : ℤ)
        · simp [hdvd, inv_mul_cancel₀ hM_ne]
        · simp [hdvd]

private lemma schurMultiplierPNorm_rpow_sum_le {ι : Type*} {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, schurMultiplierPNorm p (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [schurMultiplierPNorm_zero hp0, Real.zero_rpow hp0.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (schurMultiplierPNorm_rpow_add_le hp0 hp1 (f a) (∑ i ∈ s, f i)).trans
      (add_le_add_right ih _)

private lemma schurMultiplierPNorm_vecMulVec_unimodular_le_one {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    {u : Fin n → ℂ} (hu : ∀ i, ‖u i‖ = 1) :
    schurMultiplierPNorm p (Matrix.vecMulVec u u) ≤ 1 := by
  let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
  have hJ : schurMultiplierPNorm p J ≤ 1 :=
    (schurMultiplierPNorm_le_iff hp0 J).mpr fun B hB ↦ by
      have hJB : J ⊙ B = B := by ext i j; simp [J]
      rwa [hJB]
  have heq : Matrix.vecMulVec u u = Matrix.diagonal u * J * Matrix.diagonal u := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, J]
  rw [heq, schurMultiplierPNorm_unitary_diag_mul_right p _ u hu,
    schurMultiplierPNorm_unitary_diag_mul_left p u hu J]
  exact hJ

/-- **Equation `(4.4)` (`\label{multnorm}`)**: for $0 < p \le 1$ and an analytic polynomial
$\varphi$ of degree $\le m - 1$ ($m \ge 1$),
$\|\Gamma_\varphi\|_{\mathfrak{M}_p} \le (2m)^{1/p - 1} \|\varphi\|_{L^p(\mathbb{T})}$. -/
theorem schurMultiplierPNorm_hankelMatrix_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {c : ℤ →₀ ℂ}
    (hc : ∀ k ∈ c.support, k ∈ Set.Icc (0 : ℤ) ((m : ℤ) - 1)) :
    schurMultiplierPNorm p (hankelMatrix m c) ≤
      (2 * (m : ℝ)) ^ (1 / p - 1) * circleLpQuasinorm p (trigPoly c) := by
  let M : ℕ := 2 * m
  have hM : 0 < M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hmM : m ≤ M := by omega
  let pt : Fin M → UnitAddCircle := fun r ↦ ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)
  let u : Fin M → Fin M → ℂ := fun r j ↦ fourier (-(j : ℤ)) (pt r)
  have hpt_bound (z : UnitAddCircle) :
      schurMultiplierPNorm p (hankelMatrix m c) ^ p ≤
        (M : ℝ) ^ (-p) * ∑ r : Fin M, ‖trigPoly c (z + pt r)‖ ^ p := by
    let Cz : Matrix (Fin M) (Fin M) ℂ :=
      ∑ r : Fin M, ((M : ℂ)⁻¹ * trigPoly c (z + pt r)) • Matrix.vecMulVec (u r) (u r)
    let dz : Fin m → ℂ := fun j ↦ fourier (j : ℤ) z
    have hdz (j : Fin m) : ‖dz j‖ = 1 := by simp [dz, fourier_apply]
    have hsub : Cz.submatrix (Fin.castLE hmM) (Fin.castLE hmM) =
        Matrix.diagonal dz * hankelMatrix m c * Matrix.diagonal dz := by
      ext j k
      simp only [Cz, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, u, Fin.val_castLE, Matrix.diagonal_mul,
        Matrix.mul_diagonal, hankelMatrix_apply, dz]
      rw [discrete_fourier_hankel_sum hM c z (j : ℕ) (k : ℕ)]
      have hcongr : ∑ l ∈ c.support,
            (if (M : ℤ) ∣ l - (j : ℕ) - (k : ℕ) then c l * fourier l z else 0) =
          ∑ l ∈ c.support,
            if l = ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) then c l * fourier l z else 0 :=
        Finset.sum_congr rfl fun l hl ↦ by
          have hmem := hc l hl
          have hjm : ((j : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast j.isLt
          have hkm : ((k : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast k.isLt
          have hiff : ((M : ℤ) ∣ l - (j : ℕ) - (k : ℕ)) ↔ l = ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) :=
            ⟨fun ⟨q, hq⟩ ↦ by
              have hlo : -(M : ℤ) < l - ((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) := by
                have := hmem.1; omega
              have hhi : l - ((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) < (M : ℤ) := by
                have := hmem.2; omega
              have hq0 : q = 0 := by nlinarith
              rw [hq0, mul_zero] at hq; omega,
             fun h ↦ ⟨0, by omega⟩⟩
          simp [hiff]
      rw [hcongr, Finset.sum_ite_eq']
      by_cases hmem : ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) ∈ c.support
      · simp only [hmem, ↓reduceIte, fourier_add]; ring
      · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
    have hle_Cz : schurMultiplierPNorm p (hankelMatrix m c) ≤ schurMultiplierPNorm p Cz := by
      rw [← schurMultiplierPNorm_unitary_diag_mul_left p dz hdz (hankelMatrix m c),
        ← schurMultiplierPNorm_unitary_diag_mul_right p _ dz hdz, ← hsub]
      exact schurMultiplierPNorm_submatrix_le hp0 Cz
        (Fin.castLE_injective hmM) (Fin.castLE_injective hmM)
    calc schurMultiplierPNorm p (hankelMatrix m c) ^ p
        ≤ schurMultiplierPNorm p Cz ^ p :=
          Real.rpow_le_rpow (schurMultiplierPNorm_nonneg hp0 _) hle_Cz hp0.le
      _ ≤ ∑ r : Fin M, schurMultiplierPNorm p
            (((M : ℂ)⁻¹ * trigPoly c (z + pt r)) • Matrix.vecMulVec (u r) (u r)) ^ p :=
          schurMultiplierPNorm_rpow_sum_le hp0 hp1 Finset.univ _
      _ ≤ ∑ r : Fin M, ((M : ℝ)⁻¹ * ‖trigPoly c (z + pt r)‖) ^ p :=
          Finset.sum_le_sum fun r _ ↦ by
            rw [schurMultiplierPNorm_smul hp0, norm_mul, norm_inv, Complex.norm_natCast]
            exact Real.rpow_le_rpow (mul_nonneg (by positivity) (schurMultiplierPNorm_nonneg hp0 _))
              (mul_le_of_le_one_right (by positivity)
                (schurMultiplierPNorm_vecMulVec_unimodular_le_one hp0 fun j ↦ by
                  simp [u, fourier_apply])) hp0.le
      _ = (M : ℝ) ^ (-p) * ∑ r : Fin M, ‖trigPoly c (z + pt r)‖ ^ p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Real.mul_rpow (inv_nonneg.mpr hM_pos.le) (norm_nonneg _),
            Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
  have hint_t (r : Fin M) : Integrable (fun z : UnitAddCircle ↦ ‖trigPoly c (z + pt r)‖ ^ p)
      AddCircle.haarAddCircle :=
    integrable_of_cont
      ((((continuous_trigPoly c).comp (continuous_id.add continuous_const)).norm).rpow_const
        fun _ ↦ Or.inr hp0.le)
  have hint_le := integral_mono (integrable_const _)
    ((integrable_finsetSum _ fun r _ ↦ hint_t r).const_mul _) hpt_bound
  rw [integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun r _ ↦ hint_t r] at hint_le
  have hshift (r : Fin M) :
      (∫ z : UnitAddCircle, ‖trigPoly c (z + pt r)‖ ^ p ∂AddCircle.haarAddCircle) =
        circleLpPow p (trigPoly c) := by
    rw [circleLpPow_def]
    exact integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
      (fun z : UnitAddCircle ↦ ‖trigPoly c z‖ ^ p) (pt r)
  simp_rw [hshift] at hint_le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at hint_le
  have hM_exp : (M : ℝ) ^ (-p) * (M : ℝ) = (M : ℝ) ^ (1 - p) := by
    calc (M : ℝ) ^ (-p) * (M : ℝ) = (M : ℝ) ^ (-p) * (M : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (M : ℝ) ^ (1 - p) := by rw [← Real.rpow_add hM_pos]; congr 1; ring
  rw [hM_exp] at hint_le
  have hfinal := Real.rpow_le_rpow
    (Real.rpow_nonneg (schurMultiplierPNorm_nonneg hp0 _) p) hint_le (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul (schurMultiplierPNorm_nonneg hp0 _), mul_one_div_cancel hp0.ne',
    Real.rpow_one, Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) (circleLpPow_nonneg p _),
    ← Real.rpow_mul hM_pos.le, show (1 - p) * (1 / p) = 1 / p - 1 by field_simp [hp0.ne'],
    ← circleLpQuasinorm_def] at hfinal
  simpa only [M, Nat.cast_mul, Nat.cast_ofNat] using hfinal

end HankelSchurMultiplier

/-! ### 3. 16-Block DFT Lower Bound, Theorem 4.1, Eq. `(4.3)`, and Besov Sum Bound -/

section DyadicLowerBoundAndBesov

private lemma dftMatrix_mem_unitaryGroup {M : ℕ} (hM : 0 < M) :
    Matrix.of (fun j r : Fin M ↦
      (((M : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        fourier (-(j : ℤ)) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)) ∈
      Matrix.unitaryGroup (Fin M) ℂ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Matrix.mem_unitaryGroup_iff]; ext j k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  have hscale : (((M : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((M : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (M : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hM_pos,
      show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have hterm (r : Fin M) :
      (((M : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          fourier (-(j : ℤ)) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) *
        ((((M : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (starRingEnd ℂ) (fourier (-(k : ℤ)) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle))) =
        (M : ℂ)⁻¹ * fourier (((k : ℕ) : ℤ) - ((j : ℕ) : ℤ))
          ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) := by
    have hconj : (starRingEnd ℂ)
        (fourier (-(k : ℤ)) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)) =
        fourier (k : ℤ) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) := by
      simpa [Complex.star_def] using
        star_fourier_apply (-(k : ℤ)) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)
    rw [hconj]
    have hprod : (fourier (-(j : ℤ)) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) : ℂ) *
        fourier (k : ℤ) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) =
        fourier (((k : ℕ) : ℤ) - ((j : ℕ) : ℤ))
          ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) := by
      rw [← fourier_add]; congr 1; abel_nf
    linear_combination (fourier (-(j : ℤ)) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) : ℂ) *
      fourier (k : ℤ) ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) * hscale +
      (M : ℂ)⁻¹ * hprod
  simp_rw [hterm]
  rw [← Finset.mul_sum, discrete_fourier_orthogonality hM]
  have hdvd_iff : ((M : ℤ) ∣ ((k : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ↔ j = k := by
    have hjlt := j.isLt; have hklt := k.isLt
    exact ⟨fun ⟨q, hq⟩ ↦ by
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq; exact Fin.ext (by omega),
      fun h ↦ h ▸ ⟨0, by ring⟩⟩
  by_cases hjk : j = k
  · simp [hjk, inv_mul_cancel₀ hM_ne]
  · simp [hjk, mt hdvd_iff.mp hjk]

/-- **16-block DFT lower bound**: for $0 < p \le 1$, $n \ge 1$, and any polynomial supported on
$[2^{n-1} + 1, 2^{n+1} - 1]$,
$2^{n+1} \|\varphi\|_{L^p(\mathbb{T})}^p \le 16 \|\Gamma_\varphi\|_{\mathbf{S}_p}^p$. -/
theorem circleLpPow_le_sixteen_mul_schattenNorm_hankelMatrix {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {c : ℤ →₀ ℂ}
    (hc : ∀ k ∈ c.support,
      k ∈ Set.Icc (((2 ^ (n - 1) : ℕ) : ℤ) + 1) (((2 ^ (n + 1) : ℕ) : ℤ) - 1)) :
    (2 : ℝ) ^ (n + 1) * circleLpPow p (trigPoly c) ≤
      16 * Matrix.schattenNorm p (hankelMatrix (2 ^ (n + 1)) c) ^ p := by
  let L : ℕ := 2 ^ (n - 1); let M : ℕ := 2 ^ (n + 1)
  have hL_pos : 0 < L := pow_pos two_pos _
  have hM_eq : M = 4 * L := by
    dsimp only [M, L]; rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; ring
  have hM_pos : 0 < M := by omega
  let pt : Fin M → UnitAddCircle := fun r ↦ ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)
  let U : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.of fun j r ↦ (((M : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * fourier (-(j : ℤ)) (pt r)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin M) ℂ := dftMatrix_mem_unitaryGroup hM_pos
  have hU_symm : Uᵀ = U := by
    ext j r; simp only [Matrix.transpose_apply, U, Matrix.of_apply, pt, fourier_coe_apply]
    congr 2; push_cast; ring
  have hpt_bound (z : UnitAddCircle) :
      ∑ r : Fin M, ‖trigPoly c (z + pt r)‖ ^ p ≤
        16 * Matrix.schattenNorm p (hankelMatrix M c) ^ p := by
    let D : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal fun r ↦ trigPoly c (z + pt r)
    let Hz : Matrix (Fin M) (Fin M) ℂ := U * D * Uᵀ
    have hHz_norm : Matrix.schattenNorm p Hz ^ p = ∑ r : Fin M, ‖trigPoly c (z + pt r)‖ ^ p := by
      dsimp only [Hz]
      rw [hU_symm, Matrix.schattenNorm_mul_unitary p (U * D) ⟨U, hU_mem⟩,
        Matrix.schattenNorm_unitary_mul p ⟨U, hU_mem⟩ D, schattenNorm_rpow_diagonal hp0]
    have hHz_entry (j k : Fin M) :
        Hz j k = if (j : ℕ) + (k : ℕ) < M then
          c ((j : ℕ) + (k : ℕ)) * fourier ((j : ℕ) + (k : ℕ)) z
        else c (((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) - (M : ℤ)) *
          fourier (((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) - (M : ℤ)) z := by
      have hscale : (((M : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((M : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
          (M : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (Nat.cast_pos.mpr hM_pos),
          show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, Complex.ofReal_inv,
          Complex.ofReal_natCast]
      have h1 : Hz j k = ∑ r : Fin M, (M : ℂ)⁻¹ * trigPoly c (z + pt r) *
          (fourier (-(j : ℤ)) (pt r) * fourier (-(k : ℤ)) (pt r)) := by
        dsimp only [Hz]; rw [hU_symm, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.mul_diagonal]
        simp only [U, Matrix.of_apply]
        have hs : (fourier (-(r : ℤ)) (pt k) : ℂ) = fourier (-(k : ℤ)) (pt r) := by
          simp only [pt, fourier_coe_apply]; congr 1; push_cast; ring
        rw [hs]
        linear_combination trigPoly c (z + pt r) * fourier (-(j : ℤ)) (pt r) *
          fourier (-(k : ℤ)) (pt r) * hscale
      rw [h1, discrete_fourier_hankel_sum hM_pos c z (j : ℕ) (k : ℕ)]
      have hjlt := j.isLt; have hklt := k.isLt
      split_ifs with hlt
      · have hcongr : ∑ l ∈ c.support,
              (if (M : ℤ) ∣ l - (j : ℕ) - (k : ℕ) then c l * fourier l z else 0) =
            ∑ l ∈ c.support,
              if l = ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) then c l * fourier l z else 0 :=
          Finset.sum_congr rfl fun l hl ↦ by
            have hmem := hc l hl
            have hiff : ((M : ℤ) ∣ l - (j : ℕ) - (k : ℕ)) ↔
                l = ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) :=
              ⟨fun ⟨q, hq⟩ ↦ by
                have hq0 : q = 0 := by nlinarith [hmem.1, hmem.2]
                rw [hq0, mul_zero] at hq; omega,
               fun h ↦ ⟨0, by omega⟩⟩
            simp [hiff]
        rw [hcongr, Finset.sum_ite_eq']
        by_cases hmem : ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) ∈ c.support
        · simp [hmem]
        · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
      · have hcongr : ∑ l ∈ c.support,
              (if (M : ℤ) ∣ l - (j : ℕ) - (k : ℕ) then c l * fourier l z else 0) =
            ∑ l ∈ c.support,
              if l = ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) - (M : ℤ) then c l * fourier l z else 0 :=
          Finset.sum_congr rfl fun l hl ↦ by
            have hmem := hc l hl
            have hiff : ((M : ℤ) ∣ l - (j : ℕ) - (k : ℕ)) ↔
                l = ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) - (M : ℤ) :=
              ⟨fun ⟨q, hq⟩ ↦ by
                have hq1 : q = -1 := by nlinarith [hmem.1, hmem.2]
                rw [hq1, mul_neg_one] at hq; omega,
               fun h ↦ ⟨-1, by omega⟩⟩
            simp [hiff]
        rw [hcongr, Finset.sum_ite_eq']
        by_cases hmem : ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) - (M : ℤ) ∈ c.support
        · simp [hmem]
        · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
    let B : Fin 4 × Fin 4 → Matrix (Fin M) (Fin M) ℂ := fun ab ↦
      Matrix.of fun j k ↦ if (j : ℕ) / L = (ab.1 : ℕ) ∧ (k : ℕ) / L = (ab.2 : ℕ) then Hz j k else 0
    have hHz_sum : Hz = ∑ ab : Fin 4 × Fin 4, B ab := by
      ext j k
      have hj4 : (j : ℕ) / L < 4 := Nat.div_lt_of_lt_mul (by have := j.isLt; omega)
      have hk4 : (k : ℕ) / L < 4 := Nat.div_lt_of_lt_mul (by have := k.isLt; omega)
      simp only [Matrix.sum_apply, B, Matrix.of_apply]
      rw [Finset.sum_eq_single ((⟨(j : ℕ) / L, hj4⟩, ⟨(k : ℕ) / L, hk4⟩) : Fin 4 × Fin 4)
        (fun ab _ hab ↦ by
          have hne : ¬ ((j : ℕ) / L = (ab.1 : ℕ) ∧ (k : ℕ) / L = (ab.2 : ℕ)) :=
            fun h ↦ hab (Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm))
          simp [hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    let dz : Fin M → ℂ := fun j ↦ fourier (j : ℤ) z
    have hdz_u : Matrix.diagonal dz ∈ Matrix.unitaryGroup (Fin M) ℂ :=
      (diagonal_mem_unitaryGroup_iff dz).mpr fun j ↦ by simp [dz, fourier_apply]
    let Gz : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal dz * hankelMatrix M c * Matrix.diagonal dz
    have hGz_norm : Matrix.schattenNorm p Gz = Matrix.schattenNorm p (hankelMatrix M c) := by
      dsimp only [Gz]
      rw [Matrix.schattenNorm_mul_unitary p _ ⟨Matrix.diagonal dz, hdz_u⟩,
        Matrix.schattenNorm_unitary_mul p ⟨Matrix.diagonal dz, hdz_u⟩]
    let blkEmb : Fin 4 → Fin L → Fin M := fun a i ↦
      ⟨(a : ℕ) * L + (i : ℕ), by have := a.isLt; have := i.isLt; nlinarith [hM_eq]⟩
    have hblkEmb_inj (a : Fin 4) : Function.Injective (blkEmb a) := fun i₁ i₂ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp only [blkEmb] at this; omega)
    have hB_le : ∀ ab : Fin 4 × Fin 4,
        Matrix.schattenNorm p (B ab) ≤ Matrix.schattenNorm p (hankelMatrix M c) := by
      rintro ⟨a, b⟩
      let a' : Fin 4 := if (a : ℕ) + (b : ℕ) ≤ 3 then a
        else if 2 ≤ (a : ℕ) ∧ 2 ≤ (b : ℕ) then ⟨(a : ℕ) - 2, by omega⟩ else 0
      let b' : Fin 4 := if (a : ℕ) + (b : ℕ) ≤ 3 then b
        else if 2 ≤ (a : ℕ) ∧ 2 ≤ (b : ℕ) then ⟨(b : ℕ) - 2, by omega⟩ else 0
      have hB_eq : B (a, b) =
          embedMat (blkEmb a) * Gz.submatrix (blkEmb a') (blkEmb b') * (embedMat (blkEmb b))ᴴ := by
        ext j k
        simp only [B, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
          Matrix.conjTranspose_apply, embedMat]
        by_cases hjk : (j : ℕ) / L = (a : ℕ) ∧ (k : ℕ) / L = (b : ℕ)
        · simp only [hjk.1, hjk.2, and_self, ↓reduceIte]
          let i₀ : Fin L := ⟨(j : ℕ) % L, Nat.mod_lt _ hL_pos⟩
          let l₀ : Fin L := ⟨(k : ℕ) % L, Nat.mod_lt _ hL_pos⟩
          have hj_eq : j = blkEmb a i₀ := Fin.ext <| by
            dsimp only [blkEmb, i₀]; rw [← hjk.1, mul_comm]; exact (Nat.div_add_mod j L).symm
          have hk_eq : k = blkEmb b l₀ := Fin.ext <| by
            dsimp only [blkEmb, l₀]; rw [← hjk.2, mul_comm]; exact (Nat.div_add_mod k L).symm
          rw [Finset.sum_eq_single l₀
            (fun l _ hl ↦ by
              have hne : k ≠ blkEmb b l := fun h ↦ hl (hblkEmb_inj b (hk_eq.symm.trans h)).symm
              simp [hne])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          rw [Finset.sum_eq_single i₀
            (fun i _ hi ↦ by
              have hne : j ≠ blkEmb a i := fun h ↦ hi (hblkEmb_inj a (hj_eq.symm.trans h)).symm
              simp [hne])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp only [hj_eq, hk_eq, ↓reduceIte, one_mul, mul_one, star_one]
          rw [hHz_entry (blkEmb a i₀) (blkEmb b l₀)]
          simp only [Gz, Matrix.diagonal_mul, Matrix.mul_diagonal, hankelMatrix_apply, dz]
          rw [show fourier ((blkEmb a' i₀ : ℕ) : ℤ) z *
              c ((blkEmb a' i₀ : ℕ) + (blkEmb b' l₀ : ℕ)) * fourier ((blkEmb b' l₀ : ℕ) : ℤ) z =
            c ((blkEmb a' i₀ : ℕ) + (blkEmb b' l₀ : ℕ)) *
              fourier ((blkEmb a' i₀ : ℕ) + (blkEmb b' l₀ : ℕ)) z by rw [fourier_add]; ring]
          by_cases hab3 : (a : ℕ) + (b : ℕ) ≤ 3
          · have ha' : a' = a := by simp [a', hab3]
            have hb' : b' = b := by simp [b', hab3]
            rw [ha', hb']
            by_cases hlt : (blkEmb a i₀ : ℕ) + (blkEmb b l₀ : ℕ) < M
            · simp only [hlt, ↓reduceIte]
            · simp only [hlt, ↓reduceIte]
              have hge : M ≤ (blkEmb a i₀ : ℕ) + (blkEmb b l₀ : ℕ) := not_lt.mp hlt
              have hup : (blkEmb a i₀ : ℕ) + (blkEmb b l₀ : ℕ) < M + L := by
                have := i₀.isLt; have := l₀.isLt; dsimp only [blkEmb]; nlinarith [hM_eq]
              have hc1 : c (((blkEmb a i₀ : ℕ) : ℤ) + ((blkEmb b l₀ : ℕ) : ℤ) - (M : ℤ)) = 0 := by
                by_contra hne
                have hmem := hc _ (Finsupp.mem_support_iff.mpr hne)
                have hle : (((blkEmb a i₀ : ℕ) : ℤ) + ((blkEmb b l₀ : ℕ) : ℤ) - (M : ℤ)) ≤ L := by
                  omega
                linarith [hmem.1]
              have hc2 : c ((blkEmb a i₀ : ℕ) + (blkEmb b l₀ : ℕ)) = 0 := by
                by_contra hne
                have hmem := hc _ (Finsupp.mem_support_iff.mpr hne)
                have hge' : (M : ℤ) ≤ ((blkEmb a i₀ : ℕ) : ℤ) + ((blkEmb b l₀ : ℕ) : ℤ) := by
                  exact_mod_cast hge
                linarith [hmem.2]
              rw [hc1, hc2, zero_mul, zero_mul]
          · have hge : M ≤ (blkEmb a i₀ : ℕ) + (blkEmb b l₀ : ℕ) := by
              dsimp only [blkEmb]; nlinarith [hM_eq]
            simp only [not_lt.mpr hge, ↓reduceIte]
            have ha'b' : (a' : ℕ) + (b' : ℕ) + 4 = (a : ℕ) + (b : ℕ) := by
              have := a.isLt; have := b.isLt
              dsimp only [a', b']; simp only [hab3, ↓reduceIte]; split_ifs <;> simp <;> omega
            have hidx : (((blkEmb a i₀ : ℕ) : ℤ) + ((blkEmb b l₀ : ℕ) : ℤ) - (M : ℤ)) =
                ((blkEmb a' i₀ : ℕ) : ℤ) + ((blkEmb b' l₀ : ℕ) : ℤ) := by
              dsimp only [blkEmb]
              have hnat : ((a' : ℕ) * L + i₀) + ((b' : ℕ) * L + l₀) + M =
                  ((a : ℕ) * L + i₀) + ((b : ℕ) * L + l₀) := by rw [hM_eq]; nlinarith [ha'b']
              omega
            rw [hidx]
        · simp only [hjk, ↓reduceIte]
          refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
          by_cases hk : (k : ℕ) / L = (b : ℕ)
          · have hj : (j : ℕ) / L ≠ (a : ℕ) := fun h ↦ hjk ⟨h, hk⟩
            rw [Finset.sum_eq_zero fun i _ ↦ by
              have hne : j ≠ blkEmb a i := fun h ↦ hj <| by
                have hv : (j : ℕ) = (a : ℕ) * L + i := congrArg Fin.val h
                rw [hv, mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt i.isLt, add_zero]
              simp [hne], zero_mul]
          · have hne : k ≠ blkEmb b l := fun h ↦ hk <| by
              have hv : (k : ℕ) = (b : ℕ) * L + l := congrArg Fin.val h
              rw [hv, mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt l.isLt, add_zero]
            simp [hne]
      rw [hB_eq]
      exact (schattenNorm_embed_mul_le hp0 _ (hblkEmb_inj a) (hblkEmb_inj b)).trans
        ((schattenNorm_submatrix_le hp0 Gz (hblkEmb_inj a') (hblkEmb_inj b')).trans_eq hGz_norm)
    rw [← hHz_norm, hHz_sum]
    calc Matrix.schattenNorm p (∑ ab : Fin 4 × Fin 4, B ab) ^ p
        ≤ ∑ ab : Fin 4 × Fin 4, Matrix.schattenNorm p (B ab) ^ p :=
          schattenNorm_rpow_sum_le hp0 hp1 Finset.univ B
      _ ≤ ∑ _ab : Fin 4 × Fin 4, Matrix.schattenNorm p (hankelMatrix M c) ^ p :=
          Finset.sum_le_sum fun ab _ ↦
            Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _) (hB_le ab) hp0.le
      _ = 16 * Matrix.schattenNorm p (hankelMatrix M c) ^ p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num
  have hint_t (r : Fin M) : Integrable (fun z : UnitAddCircle ↦ ‖trigPoly c (z + pt r)‖ ^ p)
      AddCircle.haarAddCircle :=
    integrable_of_cont
      ((((continuous_trigPoly c).comp (continuous_id.add continuous_const)).norm).rpow_const
        fun _ ↦ Or.inr hp0.le)
  have hint := integral_mono (integrable_finsetSum _ fun r _ ↦ hint_t r)
    (integrable_const _) hpt_bound
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun r _ ↦ hint_t r] at hint
  have hshift (r : Fin M) :
      (∫ z : UnitAddCircle, ‖trigPoly c (z + pt r)‖ ^ p ∂AddCircle.haarAddCircle) =
        circleLpPow p (trigPoly c) := by
    rw [circleLpPow_def]
    exact integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
      (fun z : UnitAddCircle ↦ ‖trigPoly c z‖ ^ p) (pt r)
  simp_rw [hshift] at hint
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hint
  simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using hint

/-- **Theorem 4.1** (`\label{spetsform}`, `\label{s_dvukh_storon}`): for $p_0 \in (0, 1)$, there
exists $d > 0$ such that for all $p \in [p_0, 1)$, all $n \ge 1$, and all polynomials
$\varphi(z) = \sum_{j = 2^{n-1} + 1}^{2^{n+1} - 1} \widehat{\varphi}(j) z^j$,
$d \, 2^{(n+1)/p} \|\varphi\|_{L^p(\mathbb{T})} \le \|\Gamma_\varphi\|_{\mathbf{S}_p} \le
2^{(n+1)/p} \|\varphi\|_{L^p(\mathbb{T})}$. -/
theorem exists_const_hankelMatrix_schattenNorm_bounds {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d > 0, ∀ p ∈ Set.Ico p₀ 1, ∀ {n : ℕ}, 1 ≤ n → ∀ {c : ℤ →₀ ℂ},
      (∀ k ∈ c.support,
        k ∈ Set.Icc (((2 ^ (n - 1) : ℕ) : ℤ) + 1) (((2 ^ (n + 1) : ℕ) : ℤ) - 1)) →
      d * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / p) * circleLpQuasinorm p (trigPoly c) ≤
        Matrix.schattenNorm p (hankelMatrix (2 ^ (n + 1)) c) ∧
      Matrix.schattenNorm p (hankelMatrix (2 ^ (n + 1)) c) ≤
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / p) * circleLpQuasinorm p (trigPoly c) := by
  refine ⟨(16 : ℝ) ^ (-(1 / p₀)), Real.rpow_pos_of_pos (by norm_num) _, fun p hp n hn c hc ↦ ?_⟩
  have hp_pos : 0 < p := hp₀.1.trans_le hp.1
  have h2pow : ((2 ^ (n + 1) : ℕ) : ℝ) ^ (1 / p) = (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / p) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_one_div]
  refine ⟨?_, ?_⟩
  · have hlow := circleLpPow_le_sixteen_mul_schattenNorm_hankelMatrix hp_pos hp.2.le hn hc
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (by positivity) (circleLpPow_nonneg p _)) hlow (one_div_nonneg.mpr hp_pos.le)
    rw [Real.mul_rpow (by positivity) (circleLpPow_nonneg p _),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p),
      ← Real.rpow_mul (Matrix.schattenNorm_nonneg p _), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one, ← circleLpQuasinorm_def, ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_mul zero_le_two, mul_one_div] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 16) (-(1 / p)))
    have hrhs : (16 : ℝ) ^ (-(1 / p)) *
        ((16 : ℝ) ^ (1 / p) * Matrix.schattenNorm p (hankelMatrix (2 ^ (n + 1)) c)) =
        Matrix.schattenNorm p (hankelMatrix (2 ^ (n + 1)) c) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 16), neg_add_cancel,
        Real.rpow_zero, one_mul]
    rw [hrhs] at hmul
    have hd_le : (16 : ℝ) ^ (-(1 / p₀)) ≤ (16 : ℝ) ^ (-(1 / p)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (one_div_le_one_div_of_le hp₀.1 hp.1))
    calc (16 : ℝ) ^ (-(1 / p₀)) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / p) *
            circleLpQuasinorm p (trigPoly c)
        = (16 : ℝ) ^ (-(1 / p₀)) *
            ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / p) * circleLpQuasinorm p (trigPoly c)) := by ring
      _ ≤ (16 : ℝ) ^ (-(1 / p)) *
            ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / p) * circleLpQuasinorm p (trigPoly c)) :=
          mul_le_mul_of_nonneg_right hd_le
            (mul_nonneg (Real.rpow_nonneg zero_le_two _) (circleLpQuasinorm_nonneg p _))
      _ ≤ Matrix.schattenNorm p (hankelMatrix (2 ^ (n + 1)) c) := hmul
  · have hc' : ∀ k ∈ c.support, k ∈ Set.Icc (0 : ℤ) (((2 ^ (n + 1) : ℕ) : ℤ) - 1) :=
      fun k hk ↦ ⟨by linarith [(hc k hk).1, Nat.cast_nonneg (α := ℤ) (2 ^ (n - 1))], (hc k hk).2⟩
    simpa only [h2pow] using schattenNorm_hankelMatrix_le hp_pos hc'

/-- **Equation `(4.3)` (`\label{f*Vk}`)**: for a smooth dyadic partition `v` and $p_0 \in (0, 1)$,
there exists $C > 0$ such that for all $p \in [p_0, 1]$, $k \ge 1$, $M \ge 2^{k+1}$, and
polynomials $\varphi$ supported on $[0, M - 1]$,
$2^k \|\varphi * V_k\|_{L^p(\mathbb{T})}^p \le C \|\Gamma_\varphi\|_{\mathbf{S}_p}^p$. -/
theorem exists_const_two_pow_mul_circleLpPow_besovDyadicBlock_le {v : ℝ → ℝ}
    (hv : IsSmoothDyadicPartition v) {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ p ∈ Set.Icc p₀ 1, ∀ {k M : ℕ}, 1 ≤ k → 2 ^ (k + 1) ≤ M →
      ∀ {c : ℤ →₀ ℂ}, (∀ j ∈ c.support, j ∈ Set.Icc (0 : ℤ) ((M : ℤ) - 1)) →
        (2 : ℝ) ^ k * circleLpPow p (besovDyadicBlock v (diskTrigPoly c) k) ≤
          C * Matrix.schattenNorm p (hankelMatrix M c) ^ p := by
  let q : ℝ → ℂ := fun x ↦ (v x : ℂ)
  have hq_supp : HasCompactSupport q := hv.hasCompactSupport.comp_left ofReal_zero
  have hq_smooth : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp hv.contDiff
  obtain ⟨s, hs_pos, hs⟩ :=
    exists_const_rpow_mul_circleLpQuasinorm_trigPolyOfSamples_le hp₀.1 hq_supp hq_smooth
  let A : ℝ := max 1 ((4 : ℝ) ^ (1 / p₀ - 1) * s)
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  refine ⟨8 * A, by positivity, fun p hp k M hk hM c hc ↦ ?_⟩
  have hp_pos : 0 < p := hp₀.1.trans_le hp.1
  let vk : ℤ →₀ ℂ := sampleCoeff q hq_supp (2 ^ k) (pow_pos two_pos k)
  let bk : ℤ →₀ ℂ := besovDyadicBlockCoeff v (diskTrigPoly c) k
  have hc_nn : ∀ j ∈ c.support, 0 ≤ j := fun j hj ↦ (hc j hj).1
  have hvk_supp : ∀ j ∈ vk.support, j ∈ Set.Icc (0 : ℤ) (((2 ^ (k + 1) : ℕ) : ℤ) - 1) := by
    intro j hj; rw [Finsupp.mem_support_iff, sampleCoeff_apply] at hj
    have hj_pos : 0 < j := by
      by_contra hle
      have hv0 : v ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) = 0 := hv.apply_eq_zero_of_le_half
        ((div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (not_lt.mp hle))
          (by positivity)).trans (by norm_num))
      exact hj (by dsimp only [q]; rw [hv0, ofReal_zero])
    have hj_lt : j < ((2 ^ (k + 1) : ℕ) : ℤ) := by
      by_contra hge
      have hdiv : (2 : ℝ) ≤ (j : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have : ((2 * 2 ^ k : ℕ) : ℤ) ≤ j := by
          have := not_lt.mp hge; simpa [pow_succ, mul_comm] using this
        exact_mod_cast this
      exact hj (by dsimp only [q]; rw [hv.apply_eq_zero_of_two_le hdiv, ofReal_zero])
    exact ⟨by omega, by omega⟩
  have hhad : hankelMatrix (2 ^ (k + 1)) bk =
      hankelMatrix (2 ^ (k + 1)) vk ⊙ hankelMatrix (2 ^ (k + 1)) c := by
    ext i j
    simp only [hankelMatrix_apply, Matrix.hadamard_apply, bk, besovDyadicBlockCoeff_apply,
      vk, sampleCoeff_apply, q]
    set r : ℕ := (i : ℕ) + (j : ℕ)
    have hr_eq : ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) = (r : ℤ) := (Nat.cast_add (i : ℕ) (j : ℕ)).symm
    rw [hr_eq, Int.toNat_natCast]
    by_cases hr : 1 ≤ (r : ℤ) ∧ (r : ℤ) ≤ ((2 ^ (k + 1) : ℕ) : ℤ) - 1
    · simp only [hr.1, hr.2, and_self, ↓reduceIte]
      rw [diskTaylorCoeff_diskTrigPoly hc_nn r, mul_comm]
      congr 2; push_cast; rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_div]
    · simp only [hr, ↓reduceIte]
      by_cases hr0 : r = 0
      · have hv0 : v 0 = 0 := hv.apply_eq_zero_of_le_half (by norm_num)
        simp only [hr0, Nat.cast_zero, Int.cast_zero, zero_div, hv0, ofReal_zero, zero_mul]
      · have hge : 2 ^ (k + 1) ≤ r := by omega
        have hdiv : (2 : ℝ) ≤ ((r : ℤ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast (by simpa [pow_succ, mul_comm] using hge : 2 * 2 ^ k ≤ r)
        rw [hv.apply_eq_zero_of_two_le hdiv, ofReal_zero, zero_mul]
  have hmult_le : schurMultiplierPNorm p (hankelMatrix (2 ^ (k + 1)) vk) ≤ A := by
    have hfactor : (2 * ((2 ^ (k + 1) : ℕ) : ℝ)) ^ (1 / p - 1) =
        (4 : ℝ) ^ (1 / p - 1) * ((2 ^ k : ℕ) : ℝ) ^ (1 / p - 1) := by
      rw [show 2 * ((2 ^ (k + 1) : ℕ) : ℝ) = 4 * ((2 ^ k : ℕ) : ℝ) by
        push_cast; rw [pow_succ]; ring, Real.mul_rpow (by norm_num) (by positivity)]
    calc schurMultiplierPNorm p (hankelMatrix (2 ^ (k + 1)) vk)
        ≤ (2 * ((2 ^ (k + 1) : ℕ) : ℝ)) ^ (1 / p - 1) * circleLpQuasinorm p (trigPoly vk) :=
          schurMultiplierPNorm_hankelMatrix_le hp_pos hp.2
            (Nat.one_le_pow (k + 1) 2 two_pos) hvk_supp
      _ = (4 : ℝ) ^ (1 / p - 1) *
            (((2 ^ k : ℕ) : ℝ) ^ (1 / p - 1) * circleLpQuasinorm p (trigPoly vk)) := by
          rw [hfactor, mul_assoc]
      _ ≤ (4 : ℝ) ^ (1 / p₀ - 1) * s :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (sub_le_sub_right (one_div_le_one_div_of_le hp₀.1 hp.1) 1))
            (hs p hp (2 ^ k) (pow_pos two_pos k))
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (circleLpQuasinorm_nonneg p _))
            (Real.rpow_nonneg (by norm_num) _)
      _ ≤ A := le_max_right _ _
  have hsub_le : Matrix.schattenNorm p (hankelMatrix (2 ^ (k + 1)) c) ≤
      Matrix.schattenNorm p (hankelMatrix M c) := by
    have hsub : (hankelMatrix M c).submatrix (Fin.castLE hM) (Fin.castLE hM) =
        hankelMatrix (2 ^ (k + 1)) c := by ext i j; simp
    rw [← hsub]
    exact schattenNorm_submatrix_le hp_pos _ (Fin.castLE_injective hM) (Fin.castLE_injective hM)
  have hbk_norm : Matrix.schattenNorm p (hankelMatrix (2 ^ (k + 1)) bk) ≤
      A * Matrix.schattenNorm p (hankelMatrix M c) := by
    rw [hhad]
    exact (schattenNorm_hadamard_le_schurMultiplierPNorm_mul hp_pos _ _).trans
      (mul_le_mul hmult_le hsub_le (Matrix.schattenNorm_nonneg p _) (by linarith))
  have hlow := circleLpPow_le_sixteen_mul_schattenNorm_hankelMatrix hp_pos hp.2 hk
    fun j hj ↦ Finset.mem_Icc.mp (besovDyadicBlockCoeff_support_subset hv (diskTrigPoly c) hk hj)
  rw [← besovDyadicBlock_eq_trigPoly hv (diskTrigPoly c) k, pow_succ'] at hlow
  have hpow_le : Matrix.schattenNorm p (hankelMatrix (2 ^ (k + 1)) bk) ^ p ≤
      A * Matrix.schattenNorm p (hankelMatrix M c) ^ p :=
    ((Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _) hbk_norm hp_pos.le).trans_eq
      (Real.mul_rpow (by linarith) (Matrix.schattenNorm_nonneg p _))).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA_ge1 hp.2)
        (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p))
  linarith

/-- **Dyadic Besov block Schatten sum bound**: for a smooth dyadic partition `v`, $p > 0$,
and any $f : \mathbb{C} \to \mathbb{C}$,
$\sum_{n=0}^\infty \|\Gamma_{f * V_n}\|_{\mathbf{S}_p}^p \le
2 \sum_{n=0}^\infty 2^n \|f * V_n\|_{L^p(\mathbb{T})}^p$. -/
theorem tsum_schattenNorm_hankelMatrix_besovDyadicBlock_le {v : ℝ → ℝ}
    (hv : IsSmoothDyadicPartition v) {p : ℝ} (hp0 : 0 < p) (f : ℂ → ℂ) :
    ∑' n : ℕ, ENNReal.ofReal
        (Matrix.schattenNorm p (hankelMatrix (2 ^ (n + 1)) (besovDyadicBlockCoeff v f n)) ^ p) ≤
      2 * besovOneDivPPow v p f := by
  rw [besovOneDivPPow_def, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  have hsupp : ∀ k ∈ (besovDyadicBlockCoeff v f n).support,
      k ∈ Set.Icc (0 : ℤ) (((2 ^ (n + 1) : ℕ) : ℤ) - 1) := by
    intro k hk; rw [Finsupp.mem_support_iff, besovDyadicBlockCoeff_def] at hk
    split_ifs at hk with h
    · exact ⟨by omega, h.2⟩
    · exact absurd rfl hk
  have h1 := Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
    (schattenNorm_hankelMatrix_le hp0 hsupp) hp0.le
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (circleLpQuasinorm_nonneg p _),
    ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one,
    circleLpQuasinorm_def, ← Real.rpow_mul (circleLpPow_nonneg p _),
    one_div_mul_cancel hp0.ne', Real.rpow_one, ← besovDyadicBlock_eq_trigPoly hv f n,
    Nat.cast_pow, Nat.cast_ofNat] at h1
  have h2 : Matrix.schattenNorm p
      (hankelMatrix (2 ^ (n + 1)) (besovDyadicBlockCoeff v f n)) ^ p ≤
      2 * ((2 : ℝ) ^ n * circleLpPow p (besovDyadicBlock v f n)) := by
    have hpow : (2 : ℝ) ^ (n + 1) * circleLpPow p (besovDyadicBlock v f n) =
        2 * ((2 : ℝ) ^ n * circleLpPow p (besovDyadicBlock v f n)) := by
      rw [pow_succ', mul_assoc]
    exact h1.trans_eq hpow
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal h2

/-- Finiteness of the dyadic Hankel Schatten $p$-power sum for $f \in (B_p^{1/p})_+$
($p > 0$). -/
theorem tsum_schattenNorm_hankelMatrix_besovDyadicBlock_lt_top {v : ℝ → ℝ}
    (hv : IsSmoothDyadicPartition v) {p : ℝ} {f : ℂ → ℂ}
    (hf : MemBesovOneDivP v p f) :
    ∑' n : ℕ, ENNReal.ofReal
        (Matrix.schattenNorm p (hankelMatrix (2 ^ (n + 1)) (besovDyadicBlockCoeff v f n)) ^ p) <
      ⊤ := by
  have hf' := (memBesovOneDivP_def v p f).mp hf
  exact (tsum_schattenNorm_hankelMatrix_besovDyadicBlock_le hv hf'.2.1 f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf'.2.2)

end DyadicLowerBoundAndBesov

end
end
end Papers.arxiv_2402_08045
