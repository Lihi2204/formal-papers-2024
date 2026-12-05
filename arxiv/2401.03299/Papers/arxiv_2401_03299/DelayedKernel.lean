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

public import Papers.arxiv_2401_03299.DiscreteDPML

/-!
# Discrete Nabla Integral, Truncated DPML Kernel, and Fundamental Equation

This module formalizes the Bohner--Peterson discrete nabla integral, the truncated discrete DPML
matrix kernel, the fundamental Riemann--Liouville fractional matrix difference equation, and the
auxiliary variation-of-constants nabla identities from Section 4 of Aydin and Mahmudov's paper
*Discrete delayed perturbation of Mittag-Leffler function and its application to linear fractional
delayed difference system* (`arXiv:2401.03299v1`).

## Main declarations

* `Papers.«arxiv-2401.03299».nablaInt`: discrete Bohner--Peterson nabla integral on $\mathbb{Z}$,
  with orientation reversal, domain additivity, linearity, and `nablaSumVec` bridge lemmas.
* `Papers.«arxiv-2401.03299».discreteDPMLTrunc`: truncated discrete DPML matrix kernel agreeing
  with `discreteDPML` on $k > -r$ and vanishing on $k \le -r$.
* `Papers.«arxiv-2401.03299».discreteDPML_eq_nablaMatrixML_initial`,
  `Papers.«arxiv-2401.03299».nablaRLDiffVec_discreteDPML`,
  `Papers.«arxiv-2401.03299».nablaRLDiffVec_discreteDPMLTrunc`: initial-interval identification and
  fundamental Riemann--Liouville matrix difference equation under `gelfandRadius M < 1`.
* `Papers.«arxiv-2401.03299».nablaSumVec_pred_one_sub`,
  `Papers.«arxiv-2401.03299».lemmanonhomogeneous_item1_trunc`: auxiliary nabla identities for the
  variation-of-constants formula.

## Source correspondence

* Section 4 of `F_D_Difference_System.tex` (`arXiv:2401.03299v1`):
  - Theorem 14 (`\label{maintheorem1}`): `discreteDPML_eq_nablaMatrixML_initial`,
    `nablaRLDiffVec_discreteDPML`, and `nablaRLDiffVec_discreteDPMLTrunc`.
  - Lemma 17 (`\label{lemmanonhomogeneous}`, item 1 repaired, item 2):
    `lemmanonhomogeneous_item1_trunc` and `nablaSumVec_pred_one_sub`.
-/

public section

namespace Papers.arxiv_2401_03299

section NablaIntegralAndTruncDPML

open scoped Matrix Matrix.Norms.Operator

/-- Discrete Bohner--Peterson nabla integral on `ℤ`:
`∑ s ∈ Finset.Icc (a + 1) b, g s` for `a ≤ b`, and `- ∑ s ∈ Finset.Icc (b + 1) a, g s` for
`b < a`. -/
@[expose]
def nablaInt {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) : E :=
  if a ≤ b then ∑ s ∈ Finset.Icc (a + 1) b, g s else -∑ s ∈ Finset.Icc (b + 1) a, g s

/-- Definitional unfolding of `nablaInt`. -/
theorem nablaInt_def {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) :
    nablaInt a b g =
      if a ≤ b then ∑ s ∈ Finset.Icc (a + 1) b, g s else -∑ s ∈ Finset.Icc (b + 1) a, g s :=
  rfl

/-- Evaluation of `nablaInt a b g` when `a ≤ b`. -/
theorem nablaInt_of_le {E : Type*} [AddCommGroup E] {a b : ℤ} (h : a ≤ b) (g : ℤ → E) :
    nablaInt a b g = ∑ s ∈ Finset.Icc (a + 1) b, g s := by simp [nablaInt_def, h]

/-- Evaluation of `nablaInt a b g` when `b < a`. -/
theorem nablaInt_of_lt {E : Type*} [AddCommGroup E] {a b : ℤ} (h : b < a) (g : ℤ → E) :
    nablaInt a b g = -∑ s ∈ Finset.Icc (b + 1) a, g s := by simp [nablaInt_def, not_le.mpr h]

/-- Zero-length nabla integral `nablaInt a a g = 0`. -/
@[simp]
theorem nablaInt_self {E : Type*} [AddCommGroup E] (a : ℤ) (g : ℤ → E) :
    nablaInt a a g = 0 := by simp [nablaInt_def]

/-- Orientation reversal `nablaInt b a g = -nablaInt a b g`. -/
theorem nablaInt_swap {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) :
    nablaInt b a g = -nablaInt a b g := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [nablaInt_of_lt h, nablaInt_of_le h.le]
  · simp
  · rw [nablaInt_of_le h.le, nablaInt_of_lt h, neg_neg]

private lemma nablaInt_split_of_le {E : Type*} [AddCommGroup E] {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) (g : ℤ → E) :
    nablaInt a c g = nablaInt a b g + nablaInt b c g := by
  rw [nablaInt_of_le (hab.trans hbc), nablaInt_of_le hab, nablaInt_of_le hbc]
  have hdisj : Disjoint (Finset.Icc (a + 1) b) (Finset.Icc (b + 1) c) :=
    Finset.disjoint_left.mpr fun s h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc (a + 1) c = Finset.Icc (a + 1) b ∪ Finset.Icc (b + 1) c := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]

/-- Domain additivity `nablaInt a c g = nablaInt a b g + nablaInt b c g`. -/
theorem nablaInt_split {E : Type*} [AddCommGroup E] (a b c : ℤ) (g : ℤ → E) :
    nablaInt a c g = nablaInt a b g + nablaInt b c g := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact nablaInt_split_of_le hab hbc g
    · rcases le_total a c with hac | hca
      · rw [nablaInt_split_of_le hac hcb g, nablaInt_swap b c g]; abel
      · rw [nablaInt_swap c a g, nablaInt_swap c b g, nablaInt_split_of_le hca hab g]; abel
  · rcases le_total b c with hbc | hcb
    · rcases le_total a c with hac | hca
      · rw [nablaInt_swap b a g, nablaInt_split_of_le hba hac g]; abel
      · rw [nablaInt_swap c a g, nablaInt_swap b a g, nablaInt_split_of_le hbc hca g]; abel
    · rw [nablaInt_swap c a g, nablaInt_swap b a g, nablaInt_swap c b g,
        nablaInt_split_of_le hcb hba g]; abel

/-- One-step increment `nablaInt a (b + 1) g = nablaInt a b g + g (b + 1)`. -/
theorem nablaInt_succ_right {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) :
    nablaInt a (b + 1) g = nablaInt a b g + g (b + 1) := by
  rw [nablaInt_split a b (b + 1) g, nablaInt_of_le (by omega : b ≤ b + 1),
    Finset.Icc_self, Finset.sum_singleton]

/-- Congruence for `nablaInt a b` on `(min a b, max a b]`. -/
theorem nablaInt_congr {E : Type*} [AddCommGroup E] {a b : ℤ} {g₁ g₂ : ℤ → E}
    (h : ∀ s, min a b < s → s ≤ max a b → g₁ s = g₂ s) :
    nablaInt a b g₁ = nablaInt a b g₂ := by
  rw [nablaInt_def, nablaInt_def]
  split_ifs with hab
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    exact h s (by rw [min_eq_left hab]; omega) (by rw [max_eq_right hab]; exact hs.2)
  · congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    have hlt : b < a := not_le.mp hab
    exact h s (by rw [min_eq_right hlt.le]; omega) (by rw [max_eq_left hlt.le]; exact hs.2)

/-- Vanishing of `nablaInt a b g` when `a ≤ b` and `g` vanishes on `(a, b]`. -/
theorem nablaInt_eq_zero_of_le {E : Type*} [AddCommGroup E] {a b : ℤ} (hab : a ≤ b)
    {g : ℤ → E} (hg : ∀ s, a < s → s ≤ b → g s = 0) : nablaInt a b g = 0 := by
  rw [nablaInt_of_le hab]
  exact Finset.sum_eq_zero fun s hs ↦ by
    simp only [Finset.mem_Icc] at hs; exact hg s (by omega) hs.2

/-- Vanishing of `nablaInt a b g` when `b < a` and `g` vanishes on `(b, a]`. -/
theorem nablaInt_eq_zero_of_lt {E : Type*} [AddCommGroup E] {a b : ℤ} (hba : b < a)
    {g : ℤ → E} (hg : ∀ s, b < s → s ≤ a → g s = 0) : nablaInt a b g = 0 := by
  rw [nablaInt_of_lt hba, Finset.sum_eq_zero (fun s hs ↦ by
    simp only [Finset.mem_Icc] at hs; exact hg s (by omega) hs.2), neg_zero]

/-- `nablaInt` of the zero function vanishes. -/
@[simp]
theorem nablaInt_zero {E : Type*} [AddCommGroup E] (a b : ℤ) :
    nablaInt a b (fun _ : ℤ ↦ (0 : E)) = 0 := by rw [nablaInt_def]; split_ifs <;> simp

/-- Additivity of `nablaInt`. -/
theorem nablaInt_add {E : Type*} [AddCommGroup E] (a b : ℤ) (g₁ g₂ : ℤ → E) :
    nablaInt a b (fun s ↦ g₁ s + g₂ s) = nablaInt a b g₁ + nablaInt a b g₂ := by
  rw [nablaInt_def, nablaInt_def, nablaInt_def]
  split_ifs <;> simp [Finset.sum_add_distrib, add_comm]

/-- Subtractivity of `nablaInt`. -/
theorem nablaInt_sub {E : Type*} [AddCommGroup E] (a b : ℤ) (g₁ g₂ : ℤ → E) :
    nablaInt a b (fun s ↦ g₁ s - g₂ s) = nablaInt a b g₁ - nablaInt a b g₂ := by
  rw [nablaInt_def, nablaInt_def, nablaInt_def]; split_ifs <;> simp [Finset.sum_sub_distrib]; abel

/-- Negation commutes with `nablaInt`. -/
theorem nablaInt_neg {E : Type*} [AddCommGroup E] (a b : ℤ) (g : ℤ → E) :
    nablaInt a b (fun s ↦ -g s) = -nablaInt a b g := by
  rw [nablaInt_def, nablaInt_def]; split_ifs <;> simp [Finset.sum_neg_distrib]

/-- Scalar multiplication commutes with `nablaInt`. -/
theorem nablaInt_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : ℤ) (c : ℝ) (g : ℤ → E) :
    nablaInt a b (fun s ↦ c • g s) = c • nablaInt a b g := by
  rw [nablaInt_def, nablaInt_def]; split_ifs <;> simp [Finset.smul_sum]

/-- Any `ℝ`-linear map commutes with `nablaInt`. -/
theorem map_nablaInt {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (a b : ℤ) (g : ℤ → E) :
    L (nablaInt a b g) = nablaInt a b (fun s ↦ L (g s)) := by
  rw [nablaInt_def, nablaInt_def]; split_ifs <;> simp [map_sum]

/-- Left matrix-vector multiplication commutes with `nablaInt`. -/
theorem nablaInt_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : ℤ)
    (g : ℤ → Fin n → ℝ) : nablaInt a b (fun s ↦ M *ᵥ g s) = M *ᵥ nablaInt a b g :=
  (map_nablaInt (Matrix.mulVecLin M) a b g).symm

/-- Left matrix multiplication commutes with `nablaInt`. -/
theorem nablaInt_matrix_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : ℤ)
    (G : ℤ → Matrix (Fin n) (Fin n) ℝ) : nablaInt a b (fun s ↦ M * G s) = M * nablaInt a b G :=
  (map_nablaInt (LinearMap.mulLeft ℝ M) a b G).symm

/-- Right matrix multiplication commutes with `nablaInt`. -/
theorem nablaInt_matrix_mul_right {n : ℕ} (a b : ℤ)
    (G : ℤ → Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    nablaInt a b (fun s ↦ G s * M) = nablaInt a b G * M :=
  (map_nablaInt (LinearMap.mulRight ℝ M) a b G).symm

/-- Evaluating a matrix-valued sequence on a fixed vector `v` commutes with `nablaInt`. -/
theorem nablaInt_mulVec_const {n : ℕ} (a b : ℤ) (G : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : nablaInt a b (fun s ↦ G s *ᵥ v) = nablaInt a b G *ᵥ v :=
  (map_nablaInt (⟨⟨fun A ↦ A *ᵥ v, fun A B ↦ Matrix.add_mulVec A B v⟩,
    fun c A ↦ Matrix.smul_mulVec c A v⟩ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _) a b G).symm

/-- Multiplying a scalar sequence on the right by `v` commutes with `nablaInt`. -/
theorem nablaInt_smul_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : ℤ) (f : ℤ → ℝ) (v : E) : nablaInt a b (fun s ↦ f s • v) = nablaInt a b f • v :=
  (map_nablaInt ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v) a b f).symm

/-- Bridge from `nablaSumVec a α z k` to `nablaInt a k` for `a ≤ k`. -/
theorem nablaSumVec_eq_nablaInt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a k : ℤ} (h : a ≤ k) (α : ℝ) (z : ℤ → E) :
    nablaSumVec a α z k = nablaInt a k (fun s ↦ taylorMonomial (α - 1) k (s - 1) • z s) := by
  rw [nablaSumVec_def, nablaInt_of_le h]; split_ifs with hlt; · rfl
  · obtain rfl : k = a := by omega
    simp

/-- **Truncated discrete DPML matrix function** agreeing with `discreteDPML` on `-(r : ℤ) < k`
and vanishing for all `k ≤ -(r : ℤ)` (including the boundary `k = -(r : ℤ)`). -/
@[expose]
noncomputable def discreteDPMLTrunc {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) (r : ℕ) (k : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  if k ≤ -(r : ℤ) then 0 else discreteDPML M N α β r k

/-- Definitional unfolding of `discreteDPMLTrunc`. -/
theorem discreteDPMLTrunc_def {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) (r : ℕ) (k : ℤ) :
    discreteDPMLTrunc M N α β r k = if k ≤ -(r : ℤ) then 0 else discreteDPML M N α β r k := rfl

/-- Vanishing of `discreteDPMLTrunc` for `k ≤ -r`. -/
theorem discreteDPMLTrunc_of_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) (r : ℕ) {k : ℤ} (hk : k ≤ -(r : ℤ)) :
    discreteDPMLTrunc M N α β r k = 0 := by simp [discreteDPMLTrunc_def, hk]

/-- Boundary vanishing `discreteDPMLTrunc M N α β r (-r) = 0`. -/
theorem discreteDPMLTrunc_at_neg_r {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) (r : ℕ) : discreteDPMLTrunc M N α β r (-(r : ℤ)) = 0 :=
  discreteDPMLTrunc_of_le M N α β r le_rfl

/-- Coincidence of `discreteDPMLTrunc` with `discreteDPML` for `-r < k`. -/
theorem discreteDPMLTrunc_eq_discreteDPML {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) (r : ℕ) {k : ℤ} (hk : -(r : ℤ) < k) :
    discreteDPMLTrunc M N α β r k = discreteDPML M N α β r k := by
  simp [discreteDPMLTrunc_def, not_le.mpr hk]

/-- Initial-interval evaluation of `discreteDPMLTrunc` on `-r < k ≤ 0`. -/
theorem discreteDPMLTrunc_initial {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) (r : ℕ) {k : ℤ} (hgt : -(r : ℤ) < k) (hle : k ≤ 0) :
    discreteDPMLTrunc M N α β r k = nablaMatrixML M α (β - 1) k (-(r : ℤ)) := by
  rw [discreteDPMLTrunc_eq_discreteDPML M N α β r hgt, discreteDPML_initial M N α β r hgt hle]

/-- Evaluation of `discreteDPMLTrunc` on `0 < k`. -/
theorem discreteDPMLTrunc_of_pos {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) (r : ℕ) {k : ℤ} (hk : 0 < k) :
    discreteDPMLTrunc M N α β r k = discreteDPML M N α β r k :=
  discreteDPMLTrunc_eq_discreteDPML M N α β r (by omega)

/-- First-step evaluation of `discreteDPMLTrunc` at `k = 1 - r`. -/
theorem discreteDPMLTrunc_succ_neg_r {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) {r : ℕ} (hr : 0 < r) :
    discreteDPMLTrunc M N α β r (1 - (r : ℤ)) = ∑' i : ℕ, M ^ i := by
  rw [discreteDPMLTrunc_eq_discreteDPML M N α β r (by omega), discreteDPML_succ_neg_r M N hα hβ hr]

/-- Left Neumann inverse relation `(1 - M) * discreteDPMLTrunc M N α β r (1 - r) = 1`. -/
theorem one_sub_mul_discreteDPMLTrunc_succ_neg_r {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 < β) {r : ℕ} (hr : 0 < r) :
    (1 - M) * discreteDPMLTrunc M N α β r (1 - (r : ℤ)) = 1 := by
  rw [discreteDPMLTrunc_eq_discreteDPML M N α β r (by omega),
    one_sub_mul_discreteDPML_succ_neg_r N hM hα hβ hr]

/-- Right Neumann inverse relation `discreteDPMLTrunc M N α β r (1 - r) * (1 - M) = 1`. -/
theorem discreteDPMLTrunc_succ_neg_r_mul_one_sub {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 < β) {r : ℕ} (hr : 0 < r) :
    discreteDPMLTrunc M N α β r (1 - (r : ℤ)) * (1 - M) = 1 := by
  rw [discreteDPMLTrunc_eq_discreteDPML M N α β r (by omega),
    discreteDPML_succ_neg_r_mul_one_sub N hM hα hβ hr]

/-- Uniform finite-truncation representation of `discreteDPMLTrunc` valid for all `k ≤ P * r`
(including `k ≤ -r`). -/
theorem discreteDPMLTrunc_eq_tsum_sum_range {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) (r : ℕ) {k : ℤ} {P : ℕ} (hk_le : k ≤ (P : ℤ) * (r : ℤ)) :
    discreteDPMLTrunc M N α β r k =
      ∑' i : ℕ, ∑ j ∈ Finset.range (P + 1),
        taylorMonomial (i * α + β - 1) k (((j : ℤ) - 1) * (r : ℤ)) •
          perturbMatrix M N (i + 1) (j : ℤ) := by
  rcases le_or_gt k (-(r : ℤ)) with hk0 | hk_gt
  · rw [discreteDPMLTrunc_of_le M N α β r hk0]
    have hzero : ∀ i : ℕ, (∑ j ∈ Finset.range (P + 1),
        taylorMonomial (i * α + β - 1) k (((j : ℤ) - 1) * (r : ℤ)) •
          perturbMatrix M N (i + 1) (j : ℤ)) = 0 := fun i ↦
      Finset.sum_eq_zero fun j _ ↦ by
        have hj : -(r : ℤ) ≤ ((j : ℤ) - 1) * (r : ℤ) := by
          have h0 : (0 : ℤ) ≤ (j : ℤ) * (r : ℤ) := by positivity
          linarith
        rw [taylorMonomial_of_le _ (hk0.trans hj), zero_smul]
    simp_rw [hzero]; rw [tsum_zero]
  · have hr : 0 < r := by
      by_contra hr0; obtain rfl : r = 0 := by omega
      simp at hk_gt hk_le; omega
    rw [discreteDPMLTrunc_eq_discreteDPML M N α β r hk_gt]
    exact discreteDPML_eq_tsum_sum_range M N α β hr hk_gt hk_le

/-- Finite-sum/infinite-series interchange for `discreteDPMLTrunc` valid for all `k ≤ P * r`
whenever `gelfandRadius M < 1`, `0 ≤ α`, and `0 < β`. -/
theorem discreteDPMLTrunc_eq_sum_range_tsum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 < β) (r : ℕ) {k : ℤ} {P : ℕ} (hk_le : k ≤ (P : ℤ) * (r : ℤ)) :
    discreteDPMLTrunc M N α β r k =
      ∑ j ∈ Finset.range (P + 1), ∑' i : ℕ,
        taylorMonomial (i * α + β - 1) k (((j : ℤ) - 1) * (r : ℤ)) •
          perturbMatrix M N (i + 1) (j : ℤ) := by
  rw [discreteDPMLTrunc_eq_tsum_sum_range M N α β r hk_le]
  exact Summable.tsum_finsetSum fun j _ ↦
    summable_perturbMatrix_smul_taylorMonomial N hM hα hβ j k (((j : ℤ) - 1) * (r : ℤ))

/-- Initial-interval reduction of `discreteDPMLTrunc` when `M = 0` on `-r < k ≤ 0`. -/
theorem discreteDPMLTrunc_zero_left_initial {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) (r : ℕ) {k : ℤ} (hgt : -(r : ℤ) < k) (hle : k ≤ 0) :
    discreteDPMLTrunc 0 N α β r k =
      taylorMonomial (β - 1) k (-(r : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [discreteDPMLTrunc_eq_discreteDPML 0 N α β r hgt,
    discreteDPML_zero_left_initial N α β r hgt hle]

/-- Finite-sum reduction of `discreteDPMLTrunc` when `M = 0` and `α = β` on `0 < k`. -/
theorem discreteDPMLTrunc_zero_left {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) {k : ℤ} (hk : 0 < k) :
    discreteDPMLTrunc 0 N α α r k =
      ∑ j ∈ Finset.range (blockIndex r k + 1),
        taylorMonomial (j * α + α - 1) k (((j : ℤ) - 1) * (r : ℤ)) • N ^ j := by
  rw [discreteDPMLTrunc_of_pos 0 N α α r hk, discreteDPML_zero_left N α r hk]

/-- Reduction of `discreteDPMLTrunc` when `N = 0` on `-r < k`. -/
theorem discreteDPMLTrunc_zero_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (α β : ℝ) (r : ℕ) {k : ℤ} (hk : -(r : ℤ) < k) :
    discreteDPMLTrunc M 0 α β r k = nablaMatrixML M α (β - 1) k (-(r : ℤ)) := by
  rw [discreteDPMLTrunc_eq_discreteDPML M 0 α β r hk, discreteDPML_zero_right M α β r hk]

end NablaIntegralAndTruncDPML

section FundamentalEquation

open scoped Matrix Matrix.Norms.Operator

/-- Finite-sum linearity of `nablaRLDiffVec`. -/
theorem nablaRLDiffVec_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset ι) (a : ℤ) (α : ℝ) (f : ι → ℤ → E) (k : ℤ) :
    nablaRLDiffVec a α (fun s ↦ ∑ j ∈ S, f j s) k =
      ∑ j ∈ S, nablaRLDiffVec a α (f j) k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    simp_rw [Finset.sum_insert hj]; rw [nablaRLDiffVec_add, ih]

/-- Basepoint shift for `nablaRLDiffVec` when `f` vanishes up to the larger basepoint `a`. -/
theorem nablaRLDiffVec_eq_of_le_of_vanish {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b k : ℤ} (hba : b ≤ a) (α : ℝ) {f : ℤ → E} (hf : ∀ s, s ≤ a → f s = 0) :
    nablaRLDiffVec b α f k = nablaRLDiffVec a α f k := by
  rcases le_or_gt k b with hkb | hbk
  · rw [nablaRLDiffVec_of_le b α f hkb, nablaRLDiffVec_of_le a α f (hkb.trans hba)]
  · rcases le_or_gt k a with hka | hak
    · rw [nablaRLDiffVec_of_le a α f hka, nablaRLDiffVec_def]
      simp only [hbk, ↓reduceIte]
      exact Finset.sum_eq_zero fun s hs ↦ by
        simp only [Finset.mem_Icc] at hs; rw [hf s (hs.2.trans hka), smul_zero]
    · rw [nablaRLDiffVec_def, nablaRLDiffVec_def]
      simp only [hbk, hak, ↓reduceIte]
      symm
      refine Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hsn ↦ ?_)
      · simp only [Finset.mem_Icc] at hs ⊢; omega
      · simp only [Finset.mem_Icc] at hs hsn; rw [hf s (by omega), smul_zero]

/-- Shift invariance of `nablaRLDiffVec (-r) α` applied to shifted `discreteDPMLTrunc`. -/
theorem nablaRLDiffVec_discreteDPMLTrunc_shift {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) {s k : ℤ} (hs_lo : 2 - (r : ℤ) ≤ s) (hs_hi : s ≤ k) :
    nablaRLDiffVec (-(r : ℤ)) α
        (fun m ↦ discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1))) k =
      nablaRLDiffVec (-(r : ℤ)) α (discreteDPMLTrunc M N α α r) (k - (r : ℤ) - (s - 1)) := by
  have hk_gt : -(r : ℤ) < k := by omega
  have hks_gt : -(r : ℤ) < k - (r : ℤ) - (s - 1) := by omega
  rw [nablaRLDiffVec_def, nablaRLDiffVec_def]
  simp only [hk_gt, hks_gt, ↓reduceIte]
  have hrestrict :
      ∑ m ∈ Finset.Icc (-(r : ℤ) + 1) k,
          taylorMonomial (-α - 1) k (m - 1) •
            discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) =
        ∑ m ∈ Finset.Icc s k,
          taylorMonomial (-α - 1) k (m - 1) •
            discreteDPMLTrunc M N α α r (m - (r : ℤ) - (s - 1)) := by
    symm
    refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hmn ↦ ?_)
    · simp only [Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_Icc] at hm hmn
      rw [discreteDPMLTrunc_of_le M N α α r (by omega), smul_zero]
  rw [hrestrict]
  refine Finset.sum_bij' (fun m _ ↦ m - (r : ℤ) - (s - 1)) (fun u _ ↦ u + (r : ℤ) + (s - 1))
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
    (fun u hu ↦ by simp only [Finset.mem_Icc] at hu ⊢; omega)
    (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun m _ ↦ ?_)
  have hshift := taylorMonomial_shift (-α - 1) (k - (r : ℤ) - (s - 1))
    (m - (r : ℤ) - (s - 1) - 1) ((r : ℤ) + (s - 1))
  rw [show k - (r : ℤ) - (s - 1) + ((r : ℤ) + (s - 1)) = k by ring,
    show m - (r : ℤ) - (s - 1) - 1 + ((r : ℤ) + (s - 1)) = m - 1 by ring] at hshift
  rw [hshift]

/-- Initial-interval identification of `discreteDPML` with `nablaMatrixML` when `α = β`:
on `-r < k ≤ 0`, `discreteDPML M N α α r k = nablaMatrixML M α (α - 1) k (-r)`. -/
theorem discreteDPML_eq_nablaMatrixML_initial {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) {k : ℤ} (hgt : -(r : ℤ) < k) (hle : k ≤ 0) :
    discreteDPML M N α α r k = nablaMatrixML M α (α - 1) k (-(r : ℤ)) :=
  discreteDPML_initial M N α α r hgt hle

/-- **Fundamental matrix equation for the discrete DPML function**: whenever
`gelfandRadius M < 1`, `0 < α < 1`, `0 < r`, and `1 ≤ k`,
`nablaRLDiffVec (-r) α (discreteDPML M N α α r) k =
  M * discreteDPML M N α α r k + N * discreteDPML M N α α r (k - r)`. -/
theorem nablaRLDiffVec_discreteDPML {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) {k : ℤ} (hk : 1 ≤ k) :
    nablaRLDiffVec (-(r : ℤ)) α (discreteDPML M N α α r) k =
      M * discreteDPML M N α α r k + N * discreteDPML M N α α r (k - (r : ℤ)) := by
  let P : ℕ := blockIndex r k
  have hP_pos : 0 < P := blockIndex_pos hr hk
  have hP_le : k ≤ (P : ℤ) * (r : ℤ) := (blockIndex_spec hr hk).2
  let term : ℤ → ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun s i ↦ ∑ j ∈ Finset.range (P + 1),
      taylorMonomial ((i : ℝ) * α + α - 1) s (((j : ℤ) - 1) * (r : ℤ)) •
        perturbMatrix M N (i + 1) (j : ℤ)
  have hsum_term : ∀ s : ℤ, Summable (term s) :=
    fun s ↦ summable_discreteDPML_summand N hM hα0.le hα0 P r s
  have hcomm :
      nablaRLDiffVec (-(r : ℤ)) α (discreteDPML M N α α r) k =
        ∑' i : ℕ, nablaRLDiffVec (-(r : ℤ)) α (fun s ↦ term s i) k := by
    rw [nablaRLDiffVec_congr α fun s hs_gt hs_le ↦
        discreteDPML_eq_tsum_sum_range M N α α hr hs_gt (hs_le.trans hP_le),
      nablaRLDiffVec_def]
    have hlt : -(r : ℤ) < k := by omega
    simp only [hlt, ↓reduceIte]
    have h1 :
        ∑ s ∈ Finset.Icc (-(r : ℤ) + 1) k,
            taylorMonomial (-α - 1) k (s - 1) • ∑' i : ℕ, term s i =
          ∑ s ∈ Finset.Icc (-(r : ℤ) + 1) k,
            ∑' i : ℕ, taylorMonomial (-α - 1) k (s - 1) • term s i :=
      Finset.sum_congr rfl fun s _ ↦
        ((hsum_term s).tsum_const_smul (taylorMonomial (-α - 1) k (s - 1))).symm
    rw [h1, ← Summable.tsum_finsetSum fun s _ ↦
        (hsum_term s).const_smul (taylorMonomial (-α - 1) k (s - 1))]
    refine tsum_congr fun i ↦ ?_
    rw [nablaRLDiffVec_def]; simp only [hlt, ↓reduceIte]
  have hterm_diff : ∀ i : ℕ,
      nablaRLDiffVec (-(r : ℤ)) α (fun s ↦ term s i) k =
        ∑ j ∈ Finset.range (P + 1),
          (nablaRLDiffVec (((j : ℤ) - 1) * (r : ℤ)) α
            (fun s ↦ taylorMonomial (((i + 1 : ℕ) : ℝ) * α - 1) s (((j : ℤ) - 1) * (r : ℤ)))
            k) • perturbMatrix M N (i + 1) (j : ℤ) := by
    intro i
    change nablaRLDiffVec (-(r : ℤ)) α (fun s ↦ ∑ j ∈ Finset.range (P + 1),
      taylorMonomial ((i : ℝ) * α + α - 1) s (((j : ℤ) - 1) * (r : ℤ)) •
        perturbMatrix M N (i + 1) (j : ℤ)) k = _
    rw [nablaRLDiffVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nablaRLDiffVec_smul_const]
    congr 1
    have hba : -(r : ℤ) ≤ ((j : ℤ) - 1) * (r : ℤ) := by
      have h0 : (0 : ℤ) ≤ (j : ℤ) * (r : ℤ) := by positivity
      linarith
    rw [nablaRLDiffVec_eq_of_le_of_vanish hba α (fun s hs ↦ taylorMonomial_of_le _ hs)]
    refine nablaRLDiffVec_congr α fun s _ _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_assoc]
  have hi0 : nablaRLDiffVec (-(r : ℤ)) α (fun s ↦ term s 0) k = 0 := by
    rw [hterm_diff 0]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0
      have hlt : ((((0 : ℕ) : ℤ) - 1) * (r : ℤ)) < k := by omega
      have hord :
          nablaRLDiffVec ((((0 : ℕ) : ℤ) - 1) * (r : ℤ)) α
              (fun s ↦ taylorMonomial (((0 + 1 : ℕ) : ℝ) * α - 1) s
                ((((0 : ℕ) : ℤ) - 1) * (r : ℤ))) k =
            nablaRLDiffVec ((((0 : ℕ) : ℤ) - 1) * (r : ℤ)) α
              (fun s ↦ taylorMonomial (α - 1) s ((((0 : ℕ) : ℤ) - 1) * (r : ℤ))) k :=
        nablaRLDiffVec_congr α fun s _ _ ↦ by simp
      rw [hord, nablaRLDiffVec_taylorMonomial_self hα0 hα1 hlt]
      split_ifs with h
      · omega
      · rw [zero_smul]
    · rw [perturbMatrix_one_of_ne_zero M N (by omega : (j : ℤ) ≠ 0), smul_zero]
  let termPrev : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun m ↦ ∑ l ∈ Finset.range P,
      taylorMonomial ((m : ℝ) * α + α - 1) (k - (r : ℤ)) (((l : ℤ) - 1) * (r : ℤ)) •
        perturbMatrix M N (m + 1) (l : ℤ)
  have hstep : ∀ m : ℕ,
      nablaRLDiffVec (-(r : ℤ)) α (fun s ↦ term s (m + 1)) k =
        M * term k m + N * termPrev m := by
    intro m
    rw [hterm_diff (m + 1)]
    have hcoeff : ∀ j ∈ Finset.range (P + 1),
        nablaRLDiffVec (((j : ℤ) - 1) * (r : ℤ)) α
            (fun s ↦ taylorMonomial (((m + 1 + 1 : ℕ) : ℝ) * α - 1) s
              (((j : ℤ) - 1) * (r : ℤ))) k =
          taylorMonomial ((m : ℝ) * α + α - 1) k (((j : ℤ) - 1) * (r : ℤ)) := by
      intro j _
      rcases le_or_gt k (((j : ℤ) - 1) * (r : ℤ)) with hle | hgt
      · rw [nablaRLDiffVec_of_le _ α _ hle, taylorMonomial_of_le _ hle]
      · have hβne : ((m + 1 + 1 : ℕ) : ℝ) * α ≠ α := by
          have h1 : (1 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 < m + 1 + 1)
          nlinarith
        rw [nablaRLDiffVec_taylorMonomial hα0 hα1 (by positivity) hgt (Or.inl hβne)]
        congr 1; push_cast; ring
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcoeff j hj, perturbMatrix_def_succ_succ]]
    simp_rw [smul_add, Finset.sum_add_distrib, ← mul_smul_comm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_range_succ', Nat.cast_zero,
      perturbMatrix_neg M N (m + 1) (by omega), smul_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcast : ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) := by push_cast; ring
    have harg : (l : ℤ) * (r : ℤ) = (((l : ℤ) - 1) * (r : ℤ)) + (r : ℤ) := by ring
    have hshift := taylorMonomial_shift ((m : ℝ) * α + α - 1)
      (k - (r : ℤ)) (((l : ℤ) - 1) * (r : ℤ)) (r : ℤ)
    rw [sub_add_cancel, ← harg] at hshift
    rw [hcast, hshift]
  have hsum_prev : Summable termPrev := by
    have hPr : P = (P - 1) + 1 := by omega
    refine (summable_discreteDPML_summand N hM hα0.le hα0 (P - 1) r (k - (r : ℤ))).congr fun m ↦ ?_
    dsimp only [termPrev]; rw [← hPr]
  have hsummable_diff :
      Summable (fun i : ℕ ↦ nablaRLDiffVec (-(r : ℤ)) α (fun s ↦ term s i) k) :=
    (summable_nat_add_iff 1).mp
      ((((hsum_term k).mul_left M).add (hsum_prev.mul_left N)).congr fun m ↦ (hstep m).symm)
  rw [hcomm, hsummable_diff.tsum_eq_zero_add, hi0, zero_add,
    show (fun m : ℕ ↦ nablaRLDiffVec (-(r : ℤ)) α (fun s ↦ term s (m + 1)) k) =
      fun m : ℕ ↦ M * term k m + N * termPrev m from funext hstep,
    Summable.tsum_add ((hsum_term k).mul_left M) (hsum_prev.mul_left N),
    (hsum_term k).tsum_mul_left M, hsum_prev.tsum_mul_left N,
    discreteDPML_eq_tsum_sum_range M N α α hr (by omega) hP_le]
  congr 2
  have hPr : P = (P - 1) + 1 := by omega
  have hk_le' : k - (r : ℤ) ≤ ((P - 1 : ℕ) : ℤ) * (r : ℤ) := by
    rw [Int.ofNat_sub hP_pos]; push_cast; linarith
  rw [discreteDPML_eq_tsum_sum_range M N α α hr (by omega : -(r : ℤ) < k - (r : ℤ)) hk_le']
  exact tsum_congr fun m ↦ by dsimp only [termPrev]; rw [← hPr]

/-- Unified fundamental matrix equation for `discreteDPMLTrunc` on `-r < k`. -/
theorem nablaRLDiffVec_discreteDPMLTrunc {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hM : gelfandRadius M < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ} (hr : 0 < r) {k : ℤ} (hk : -(r : ℤ) < k) :
    nablaRLDiffVec (-(r : ℤ)) α (discreteDPMLTrunc M N α α r) k =
      M * discreteDPMLTrunc M N α α r k +
        N * discreteDPMLTrunc M N α α r (k - (r : ℤ)) +
        if k = 1 - (r : ℤ) then (1 : Matrix (Fin n) (Fin n) ℝ) else 0 := by
  rcases le_or_gt k 0 with hk0 | hkpos
  · have hcongr := nablaRLDiffVec_congr (a := -(r : ℤ)) (k := k) α
      (z₁ := discreteDPMLTrunc M N α α r)
      (z₂ := fun s ↦ nablaMatrixML M α (α - 1) s (-(r : ℤ)))
      fun s hs_gt hs_le ↦ discreteDPMLTrunc_initial M N α α r hs_gt (hs_le.trans hk0)
    rw [hcongr, nablaRLDiffVec_nablaMatrixML hM hα0 hα1 hk,
      discreteDPMLTrunc_initial M N α α r hk hk0,
      discreteDPMLTrunc_of_le M N α α r (by omega : k - (r : ℤ) ≤ -(r : ℤ)),
      Matrix.mul_zero, add_zero, show -(r : ℤ) + 1 = 1 - (r : ℤ) by ring]
  · have hcongr := nablaRLDiffVec_congr (a := -(r : ℤ)) (k := k) α
      (z₁ := discreteDPMLTrunc M N α α r) (z₂ := discreteDPML M N α α r)
      fun s hs_gt _ ↦ discreteDPMLTrunc_eq_discreteDPML M N α α r hs_gt
    rw [hcongr, nablaRLDiffVec_discreteDPML N hM hα0 hα1 hr hkpos,
      discreteDPMLTrunc_eq_discreteDPML M N α α r hk,
      discreteDPMLTrunc_eq_discreteDPML M N α α r (by omega : -(r : ℤ) < k - (r : ℤ))]
    simp [show k ≠ 1 - (r : ℤ) by omega]

end FundamentalEquation

section Lemma17Identities

open scoped Matrix

/-- Second auxiliary identity in the variation-of-constants step: for any real vector space `E`,
`α < 1` (in particular `0 < α < 1`), `f : ℤ → E`, and `k : ℤ`,
`nablaSumVec (k - 1) (1 - α) f k = f k`. -/
theorem nablaSumVec_pred_one_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α : ℝ} (hα : α < 1) (f : ℤ → E) (k : ℤ) :
    nablaSumVec (k - 1) (1 - α) f k = f k := by
  have hΓ : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  simpa [sub_add_cancel] using nablaSumVec_succ_self (k - 1) hΓ f

/-- Repaired first auxiliary identity using `discreteDPMLTrunc`: for all `M, N`, `α`, `r`, `k`,
and `f`, the double sum over `s ∈ [1 - r, 0]` and `t` between `0` and `s` vanishes identically. -/
theorem lemmanonhomogeneous_item1_trunc {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (r : ℕ) (k : ℤ) (f : ℤ → Fin n → ℝ) :
    ∑ s ∈ Finset.Icc (1 - (r : ℤ)) 0,
      taylorMonomial (-α) k (s - 1) •
        nablaInt 0 s (fun t ↦
          discreteDPMLTrunc M N α α r (s - (r : ℤ) - (t - 1)) *ᵥ f t) = 0 := by
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  simp only [Finset.mem_Icc] at hs
  rcases eq_or_lt_of_le hs.2 with rfl | hs_neg
  · simp
  · have hinner :
        nablaInt 0 s (fun t ↦
            discreteDPMLTrunc M N α α r (s - (r : ℤ) - (t - 1)) *ᵥ f t) = 0 :=
      nablaInt_eq_zero_of_lt hs_neg fun t ht _ ↦ by
        rw [discreteDPMLTrunc_of_le M N α α r (by omega), Matrix.zero_mulVec]
    rw [hinner, smul_zero]

end Lemma17Identities

end Papers.arxiv_2401_03299
