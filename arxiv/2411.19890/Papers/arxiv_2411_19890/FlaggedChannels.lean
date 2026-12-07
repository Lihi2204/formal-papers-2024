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

public import Papers.arxiv_2411_19890.Defs

/-!
# Flagged Direct-Sum Channels and Stinespring Uniqueness

Supporting channel constructions for Sections 6 and 7 of `arXiv:2411.19890v3`:
- General flagged direct-sum channels `flaggedSumChannel` on `n₁ ⊕ n₂`, Stinespring isometries
  (`swapStinespring`, `flaggedSumIsometry`, `flaggedMixtureIsometry`), and complementary channels.
- Stinespring uniqueness for complementary channels (`exists_channel_comp_complementaryOfIsometry`)
  and dilation-invariance of degradability (`isDegradable_iff_isDegradableFor`).
-/

public section

namespace Papers.arxiv_2411_19890

open scoped ENNReal Matrix Kronecker ComplexOrder
open InformationTheory

/-! ### Flagged Direct-Sum Channels and Stinespring Dilations -/

section FlaggedDirectSum

/-- Isometric embedding `n₁ → n₁ ⊕ n₂` (`Sum.inl`). -/
def sumInlIso (n₁ n₂ : Type*) [DecidableEq n₁] [DecidableEq n₂] : Matrix (n₁ ⊕ n₂) n₁ ℂ :=
  Matrix.of fun a i ↦ if a = Sum.inl i then 1 else 0

/-- Isometric embedding `n₂ → n₁ ⊕ n₂` (`Sum.inr`). -/
def sumInrIso (n₁ n₂ : Type*) [DecidableEq n₁] [DecidableEq n₂] : Matrix (n₁ ⊕ n₂) n₂ ℂ :=
  Matrix.of fun a j ↦ if a = Sum.inr j then 1 else 0

theorem sumInlIso_conjTranspose_mul {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] :
    (sumInlIso n₁ n₂)ᴴ * sumInlIso n₁ n₂ = 1 := by
  ext i j
  simp only [sumInlIso, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_sum_type]
  simp [eq_comm]

theorem sumInrIso_conjTranspose_mul {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] :
    (sumInrIso n₁ n₂)ᴴ * sumInrIso n₁ n₂ = 1 := by
  ext i j
  simp only [sumInrIso, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_sum_type]
  simp [eq_comm]

/-- General flagged direct-sum channel
$\Psi(X) = p \mathcal{N}_1(X) \oplus (1 - p) \mathcal{N}_2(X)$ on `n₁ ⊕ n₂`. -/
noncomputable def flaggedSumChannel {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (N₁ : QuantumChannel m n₁) (N₂ : QuantumChannel m n₂) :
    QuantumChannel m (n₁ ⊕ n₂) :=
  QuantumChannel.convexComb p hp
    ((QuantumChannel.ofIsometry (sumInlIso n₁ n₂) sumInlIso_conjTranspose_mul).comp N₁)
    ((QuantumChannel.ofIsometry (sumInrIso n₁ n₂) sumInrIso_conjTranspose_mul).comp N₂)

theorem flaggedSumChannel_def {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (N₁ : QuantumChannel m n₁) (N₂ : QuantumChannel m n₂) :
    flaggedSumChannel p hp N₁ N₂ =
      QuantumChannel.convexComb p hp
        ((QuantumChannel.ofIsometry (sumInlIso n₁ n₂) sumInlIso_conjTranspose_mul).comp N₁)
        ((QuantumChannel.ofIsometry (sumInrIso n₁ n₂) sumInrIso_conjTranspose_mul).comp N₂) := by
  rfl

@[simp, grind =]
theorem flaggedSumChannel_apply {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (N₁ : QuantumChannel m n₁) (N₂ : QuantumChannel m n₂) (X : Matrix m m ℂ)
    (a b : n₁ ⊕ n₂) :
    flaggedSumChannel p hp N₁ N₂ X a b =
      match a, b with
      | Sum.inl i, Sum.inl j => (p : ℂ) * N₁ X i j
      | Sum.inr i, Sum.inr j => ((1 - p : ℝ) : ℂ) * N₂ X i j
      | _, _ => 0 := by
  rw [flaggedSumChannel_def, QuantumChannel.convexComb_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, QuantumChannel.comp_apply,
    QuantumChannel.ofIsometry_apply, Complex.real_smul]
  have hinl (Y : Matrix n₁ n₁ ℂ) (x y : n₁ ⊕ n₂) :
      (sumInlIso n₁ n₂ * Y * (sumInlIso n₁ n₂)ᴴ) x y =
        match x, y with | Sum.inl i, Sum.inl j => Y i j | _, _ => 0 := by
    cases x <;> cases y <;> simp [sumInlIso, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hinr (Y : Matrix n₂ n₂ ℂ) (x y : n₁ ⊕ n₂) :
      (sumInrIso n₁ n₂ * Y * (sumInrIso n₁ n₂)ᴴ) x y =
        match x, y with | Sum.inr i, Sum.inr j => Y i j | _, _ => 0 := by
    cases x <;> cases y <;> simp [sumInrIso, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hinl, hinr]; cases a <;> cases b <;> simp

/-- Swapping output and environment indices of a Stinespring isometry. -/
def swapStinespring {m n₁ e₁ : Type*} (V : Matrix (n₁ × e₁) m ℂ) : Matrix (e₁ × n₁) m ℂ :=
  Matrix.of fun p j ↦ V (p.2, p.1) j

theorem swapStinespring_conjTranspose_mul {m n₁ e₁ : Type*} [DecidableEq m]
    [Fintype n₁] [Fintype e₁] {V : Matrix (n₁ × e₁) m ℂ} (hV : Vᴴ * V = 1) :
    (swapStinespring V)ᴴ * swapStinespring V = 1 := by
  ext i j
  have h := congrFun (congrFun hV i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h ⊢
  rw [Finset.sum_comm]; simpa [swapStinespring] using h

theorem swapStinespring_isStinespring {m n₁ e₁ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [Fintype e₁] [DecidableEq e₁]
    {V : Matrix (n₁ × e₁) m ℂ} (hV : Vᴴ * V = 1) :
    IsStinespringIsometry (complementaryOfIsometry V hV) (swapStinespring V) := by
  rw [isStinespringIsometry_iff]
  refine ⟨swapStinespring_conjTranspose_mul hV, fun X ↦ ?_⟩
  ext a b
  simp only [complementaryOfIsometry_apply, Matrix.partialTraceLeft_apply,
    Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    swapStinespring, Matrix.of_apply]

theorem complementary_swapStinespring {m n₁ e₁ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype e₁]
    {N : QuantumChannel m n₁} {V : Matrix (n₁ × e₁) m ℂ}
    (hV : Vᴴ * V = 1) (hN : IsStinespringIsometry N V) :
    complementaryOfIsometry (swapStinespring V) (swapStinespring_conjTranspose_mul hV) = N := by
  ext X a b
  rw [complementaryOfIsometry_apply, ((isStinespringIsometry_iff N V).mp hN).2 X]
  simp only [Matrix.partialTraceLeft_apply, Matrix.partialTraceRight_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, swapStinespring, Matrix.of_apply]

/-- Canonical Stinespring isometry of `flaggedSumChannel p hp N₁ N₂`. -/
noncomputable def flaggedSumIsometry {m n₁ n₂ e₁ e₂ : Type*} (p : ℝ)
    (V₁ : Matrix (n₁ × e₁) m ℂ) (V₂ : Matrix (n₂ × e₂) m ℂ) :
    Matrix ((n₁ ⊕ n₂) × (e₁ ⊕ e₂)) m ℂ :=
  Matrix.of fun q j ↦
    match q.1, q.2 with
    | Sum.inl b, Sum.inl f => (Real.sqrt p : ℂ) * V₁ (b, f) j
    | Sum.inr b, Sum.inr f => (Real.sqrt (1 - p) : ℂ) * V₂ (b, f) j
    | _, _ => 0

private lemma sqrt_mul_self_complex {r : ℝ} (hr : 0 ≤ r) :
    (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt hr

theorem flaggedSumIsometry_conjTranspose_mul {m n₁ n₂ e₁ e₂ : Type*} [DecidableEq m]
    [Fintype n₁] [Fintype n₂] [Fintype e₁] [Fintype e₂]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {V₁ : Matrix (n₁ × e₁) m ℂ} {V₂ : Matrix (n₂ × e₂) m ℂ}
    (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1) :
    (flaggedSumIsometry p V₁ V₂)ᴴ * flaggedSumIsometry p V₁ V₂ = 1 := by
  have hp1 := sqrt_mul_self_complex hp.1
  have hp2 := sqrt_mul_self_complex (sub_nonneg.mpr hp.2)
  ext i j
  have h1 := congrFun (congrFun hV₁ i) j
  have h2 := congrFun (congrFun hV₂ i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h1 h2 ⊢
  simp only [Fintype.sum_sum_type, flaggedSumIsometry, Matrix.of_apply]
  have hs1 : ∑ x : n₁,
      (∑ y : e₁, star ((Real.sqrt p : ℂ) * V₁ (x, y) i) * ((Real.sqrt p : ℂ) * V₁ (x, y) j) +
        ∑ _ : e₂, star (0 : ℂ) * 0) = (p : ℂ) * (1 : Matrix m m ℂ) i j := by
    simp only [star_zero, zero_mul, Finset.sum_const_zero, add_zero, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc (Real.sqrt p : ℂ) * (starRingEnd ℂ) (V₁ (x, y) i) * ((Real.sqrt p : ℂ) * V₁ (x, y) j)
        = ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
            ((starRingEnd ℂ) (V₁ (x, y) i) * V₁ (x, y) j) := by ring
      _ = (p : ℂ) * (star (V₁ (x, y) i) * V₁ (x, y) j) := by rw [hp1]; rfl
  have hs2 : ∑ x : n₂,
      (∑ _ : e₁, star (0 : ℂ) * 0 +
        ∑ y : e₂, star ((Real.sqrt (1 - p) : ℂ) * V₂ (x, y) i) *
          ((Real.sqrt (1 - p) : ℂ) * V₂ (x, y) j)) =
      ((1 - p : ℝ) : ℂ) * (1 : Matrix m m ℂ) i j := by
    simp only [star_zero, zero_mul, Finset.sum_const_zero, zero_add, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc (Real.sqrt (1 - p) : ℂ) * (starRingEnd ℂ) (V₂ (x, y) i) *
            ((Real.sqrt (1 - p) : ℂ) * V₂ (x, y) j)
        = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
            ((starRingEnd ℂ) (V₂ (x, y) i) * V₂ (x, y) j) := by ring
      _ = ((1 - p : ℝ) : ℂ) * (star (V₂ (x, y) i) * V₂ (x, y) j) := by rw [hp2]; rfl
  rw [hs1, hs2]; push_cast; ring

private lemma scale_double_sum {m : Type*} [Fintype m] {c s : ℂ} (hcs : s * s = c)
    (a b : m → ℂ) (X : Matrix m m ℂ) :
    c * ∑ k : m, (∑ l : m, a l * X l k) * (starRingEnd ℂ) (b k) =
      ∑ k : m, (∑ l : m, s * a l * X l k) * (s * (starRingEnd ℂ) (b k)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← hcs]; ring

theorem flaggedSumIsometry_isStinespring {m n₁ n₂ e₁ e₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype e₁] [Fintype e₂]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {N₁ : QuantumChannel m n₁} {N₂ : QuantumChannel m n₂}
    {V₁ : Matrix (n₁ × e₁) m ℂ} {V₂ : Matrix (n₂ × e₂) m ℂ}
    (hN₁ : IsStinespringIsometry N₁ V₁) (hN₂ : IsStinespringIsometry N₂ V₂) :
    IsStinespringIsometry (flaggedSumChannel p hp N₁ N₂) (flaggedSumIsometry p V₁ V₂) := by
  have hp1 := sqrt_mul_self_complex hp.1
  have hp2 := sqrt_mul_self_complex (sub_nonneg.mpr hp.2)
  have h1 := (isStinespringIsometry_iff N₁ V₁).mp hN₁
  have h2 := (isStinespringIsometry_iff N₂ V₂).mp hN₂
  rw [isStinespringIsometry_iff]
  refine ⟨flaggedSumIsometry_conjTranspose_mul hp h1.1 h2.1, fun X ↦ ?_⟩
  ext a b
  rw [flaggedSumChannel_apply, Matrix.partialTraceRight_apply]
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      dsimp only
      rw [h1.2 X, Matrix.partialTraceRight_apply, Fintype.sum_sum_type]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedSumIsometry,
        Matrix.of_apply, mul_zero, zero_mul, star_zero, Finset.sum_const_zero, add_zero,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      exact scale_double_sum hp1 (fun l ↦ V₁ (i, f) l) (fun k ↦ V₁ (j, f) k) X
    | inr j =>
      dsimp only; rw [Fintype.sum_sum_type]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedSumIsometry]
  | inr i =>
    cases b with
    | inl j =>
      dsimp only; rw [Fintype.sum_sum_type]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedSumIsometry]
    | inr j =>
      dsimp only
      rw [h2.2 X, Matrix.partialTraceRight_apply, Fintype.sum_sum_type]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedSumIsometry,
        Matrix.of_apply, mul_zero, zero_mul, star_zero, Finset.sum_const_zero, zero_add,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      exact scale_double_sum hp2 (fun l ↦ V₂ (i, f) l) (fun k ↦ V₂ (j, f) k) X

theorem complementary_flaggedSumIsometry {m n₁ n₂ e₁ e₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [Fintype n₂] [Fintype e₁] [DecidableEq e₁] [Fintype e₂] [DecidableEq e₂]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {V₁ : Matrix (n₁ × e₁) m ℂ} {V₂ : Matrix (n₂ × e₂) m ℂ}
    (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1) :
    complementaryOfIsometry (flaggedSumIsometry p V₁ V₂)
        (flaggedSumIsometry_conjTranspose_mul hp hV₁ hV₂) =
      flaggedSumChannel p hp (complementaryOfIsometry V₁ hV₁)
        (complementaryOfIsometry V₂ hV₂) := by
  have hp1 := sqrt_mul_self_complex hp.1
  have hp2 := sqrt_mul_self_complex (sub_nonneg.mpr hp.2)
  ext X a b
  rw [complementaryOfIsometry_apply, flaggedSumChannel_apply, Matrix.partialTraceLeft_apply]
  cases a with
  | inl f =>
    cases b with
    | inl g =>
      dsimp only
      rw [complementaryOfIsometry_apply, Matrix.partialTraceLeft_apply, Fintype.sum_sum_type]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedSumIsometry,
        Matrix.of_apply, mul_zero, zero_mul, star_zero, Finset.sum_const_zero, add_zero,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (scale_double_sum hp1 (fun l ↦ V₁ (i, f) l) (fun k ↦ V₁ (i, g) k) X).symm
    | inr g =>
      dsimp only; rw [Fintype.sum_sum_type]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedSumIsometry]
  | inr f =>
    cases b with
    | inl g =>
      dsimp only; rw [Fintype.sum_sum_type]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedSumIsometry]
    | inr g =>
      dsimp only
      rw [complementaryOfIsometry_apply, Matrix.partialTraceLeft_apply, Fintype.sum_sum_type]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedSumIsometry,
        Matrix.of_apply, mul_zero, zero_mul, star_zero, Finset.sum_const_zero, zero_add,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (scale_double_sum hp2 (fun l ↦ V₂ (i, f) l) (fun k ↦ V₂ (i, g) k) X).symm

/-- Canonical Stinespring isometry of `QuantumChannel.flaggedMixture p hp N₁ N₂`. -/
noncomputable def flaggedMixtureIsometry {m n e : Type*} (p : ℝ)
    (V₁ V₂ : Matrix (n × e) m ℂ) : Matrix ((Fin 2 × n) × (Fin 2 × e)) m ℂ :=
  Matrix.of fun q j ↦
    if q.1.1 = 0 ∧ q.2.1 = 0 then (Real.sqrt p : ℂ) * V₁ (q.1.2, q.2.2) j
    else if q.1.1 = 1 ∧ q.2.1 = 1 then (Real.sqrt (1 - p) : ℂ) * V₂ (q.1.2, q.2.2) j
    else 0

theorem flaggedMixtureIsometry_conjTranspose_mul {m n e : Type*} [DecidableEq m]
    [Fintype n] [Fintype e] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {V₁ V₂ : Matrix (n × e) m ℂ} (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1) :
    (flaggedMixtureIsometry p V₁ V₂)ᴴ * flaggedMixtureIsometry p V₁ V₂ = 1 := by
  have hp1 := sqrt_mul_self_complex hp.1
  have hp2 := sqrt_mul_self_complex (sub_nonneg.mpr hp.2)
  ext i j
  have h1 := congrFun (congrFun hV₁ i) j
  have h2 := congrFun (congrFun hV₂ i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h1 h2 ⊢
  simp only [Fin.sum_univ_two, flaggedMixtureIsometry, Matrix.of_apply, Fin.isValue,
    and_self, and_false, false_and, ↓reduceIte, zero_ne_one, one_ne_zero]
  have hs1 : ∑ x : n,
      (∑ y : e, star ((Real.sqrt p : ℂ) * V₁ (x, y) i) * ((Real.sqrt p : ℂ) * V₁ (x, y) j) +
        ∑ _ : e, star (0 : ℂ) * 0) = (p : ℂ) * (1 : Matrix m m ℂ) i j := by
    simp only [star_zero, zero_mul, Finset.sum_const_zero, add_zero, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc (Real.sqrt p : ℂ) * (starRingEnd ℂ) (V₁ (x, y) i) * ((Real.sqrt p : ℂ) * V₁ (x, y) j)
        = ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
            ((starRingEnd ℂ) (V₁ (x, y) i) * V₁ (x, y) j) := by ring
      _ = (p : ℂ) * (star (V₁ (x, y) i) * V₁ (x, y) j) := by rw [hp1]; rfl
  have hs2 : ∑ x : n,
      (∑ _ : e, star (0 : ℂ) * 0 +
        ∑ y : e, star ((Real.sqrt (1 - p) : ℂ) * V₂ (x, y) i) *
          ((Real.sqrt (1 - p) : ℂ) * V₂ (x, y) j)) =
      ((1 - p : ℝ) : ℂ) * (1 : Matrix m m ℂ) i j := by
    simp only [star_zero, zero_mul, Finset.sum_const_zero, zero_add, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc (Real.sqrt (1 - p) : ℂ) * (starRingEnd ℂ) (V₂ (x, y) i) *
            ((Real.sqrt (1 - p) : ℂ) * V₂ (x, y) j)
        = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
            ((starRingEnd ℂ) (V₂ (x, y) i) * V₂ (x, y) j) := by ring
      _ = ((1 - p : ℝ) : ℂ) * (star (V₂ (x, y) i) * V₂ (x, y) j) := by rw [hp2]; rfl
  rw [hs1, hs2]; push_cast; ring

theorem flaggedMixtureIsometry_isStinespring {m n e : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype e]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {N₁ N₂ : QuantumChannel m n} {V₁ V₂ : Matrix (n × e) m ℂ}
    (hN₁ : IsStinespringIsometry N₁ V₁) (hN₂ : IsStinespringIsometry N₂ V₂) :
    IsStinespringIsometry (QuantumChannel.flaggedMixture p hp N₁ N₂)
      (flaggedMixtureIsometry p V₁ V₂) := by
  have hp1 := sqrt_mul_self_complex hp.1
  have hp2 := sqrt_mul_self_complex (sub_nonneg.mpr hp.2)
  have h1 := (isStinespringIsometry_iff N₁ V₁).mp hN₁
  have h2 := (isStinespringIsometry_iff N₂ V₂).mp hN₂
  rw [isStinespringIsometry_iff]
  refine ⟨flaggedMixtureIsometry_conjTranspose_mul hp h1.1 h2.1, fun X ↦ ?_⟩
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [QuantumChannel.flaggedMixture_apply, Matrix.partialTraceRight_apply]
  fin_cases a <;> fin_cases b
  · change ((p • Matrix.single (0 : Fin 2) 0 (1 : ℂ) ⊗ₖ N₁ X +
        (1 - p) • Matrix.single (1 : Fin 2) 1 (1 : ℂ) ⊗ₖ N₂ X :
        Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (0, i) (0, j)) =
      ∑ q : Fin 2 × e, (flaggedMixtureIsometry p V₁ V₂ * X *
        (flaggedMixtureIsometry p V₁ V₂)ᴴ) ((0, i), q) ((0, j), q)
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
      Complex.real_smul, Fin.isValue, one_ne_zero, and_self, ↓reduceIte, one_mul, zero_mul,
      mul_zero, add_zero]
    rw [h1.2 X, Matrix.partialTraceRight_apply, Finset.mul_sum]
    have h0 : ∑ y : e, (flaggedMixtureIsometry p V₁ V₂ * X *
        (flaggedMixtureIsometry p V₁ V₂)ᴴ) ((0, i), (1, y)) ((0, j), (1, y)) = 0 := by
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedMixtureIsometry]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedMixtureIsometry,
      Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    exact scale_double_sum hp1 (fun l ↦ V₁ (i, f) l) (fun k ↦ V₁ (j, f) k) X
  · simp [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flaggedMixtureIsometry]
  · simp [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flaggedMixtureIsometry]
  · change ((p • Matrix.single (0 : Fin 2) 0 (1 : ℂ) ⊗ₖ N₁ X +
        (1 - p) • Matrix.single (1 : Fin 2) 1 (1 : ℂ) ⊗ₖ N₂ X :
        Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (1, i) (1, j)) =
      ∑ q : Fin 2 × e, (flaggedMixtureIsometry p V₁ V₂ * X *
        (flaggedMixtureIsometry p V₁ V₂)ᴴ) ((1, i), q) ((1, j), q)
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
      Complex.real_smul, Fin.isValue, zero_ne_one, and_self, ↓reduceIte, one_mul, zero_mul,
      mul_zero, zero_add]
    rw [h2.2 X, Matrix.partialTraceRight_apply, Finset.mul_sum]
    have h0 : ∑ y : e, (flaggedMixtureIsometry p V₁ V₂ * X *
        (flaggedMixtureIsometry p V₁ V₂)ᴴ) ((1, i), (0, y)) ((1, j), (0, y)) = 0 := by
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedMixtureIsometry]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedMixtureIsometry,
      Matrix.of_apply, Fin.isValue, one_ne_zero, and_self, ↓reduceIte, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    exact scale_double_sum hp2 (fun l ↦ V₂ (i, f) l) (fun k ↦ V₂ (j, f) k) X

theorem complementary_flaggedMixtureIsometry {m n e : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype e] [DecidableEq e]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {V₁ V₂ : Matrix (n × e) m ℂ} (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1) :
    complementaryOfIsometry (flaggedMixtureIsometry p V₁ V₂)
        (flaggedMixtureIsometry_conjTranspose_mul hp hV₁ hV₂) =
      QuantumChannel.flaggedMixture p hp (complementaryOfIsometry V₁ hV₁)
        (complementaryOfIsometry V₂ hV₂) := by
  have hp1 := sqrt_mul_self_complex hp.1
  have hp2 := sqrt_mul_self_complex (sub_nonneg.mpr hp.2)
  ext X ⟨a, f⟩ ⟨b, g⟩
  rw [complementaryOfIsometry_apply, QuantumChannel.flaggedMixture_apply,
    Matrix.partialTraceLeft_apply]
  fin_cases a <;> fin_cases b
  · change ∑ q : Fin 2 × n, (flaggedMixtureIsometry p V₁ V₂ * X *
        (flaggedMixtureIsometry p V₁ V₂)ᴴ) (q, (0, f)) (q, (0, g)) =
      ((p • Matrix.single (0 : Fin 2) 0 (1 : ℂ) ⊗ₖ complementaryOfIsometry V₁ hV₁ X +
        (1 - p) • Matrix.single (1 : Fin 2) 1 (1 : ℂ) ⊗ₖ complementaryOfIsometry V₂ hV₂ X :
        Matrix (Fin 2 × e) (Fin 2 × e) ℂ) (0, f) (0, g))
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
      Complex.real_smul, Fin.isValue, one_ne_zero, and_self, ↓reduceIte, one_mul, zero_mul,
      mul_zero, add_zero]
    rw [complementaryOfIsometry_apply, Matrix.partialTraceLeft_apply, Finset.mul_sum]
    have h0 : ∑ x : n, (flaggedMixtureIsometry p V₁ V₂ * X *
        (flaggedMixtureIsometry p V₁ V₂)ᴴ) ((1, x), (0, f)) ((1, x), (0, g)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedMixtureIsometry]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedMixtureIsometry,
      Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    exact (scale_double_sum hp1 (fun l ↦ V₁ (i, f) l) (fun k ↦ V₁ (i, g) k) X).symm
  · simp [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flaggedMixtureIsometry]
  · simp [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flaggedMixtureIsometry]
  · change ∑ q : Fin 2 × n, (flaggedMixtureIsometry p V₁ V₂ * X *
        (flaggedMixtureIsometry p V₁ V₂)ᴴ) (q, (1, f)) (q, (1, g)) =
      ((p • Matrix.single (0 : Fin 2) 0 (1 : ℂ) ⊗ₖ complementaryOfIsometry V₁ hV₁ X +
        (1 - p) • Matrix.single (1 : Fin 2) 1 (1 : ℂ) ⊗ₖ complementaryOfIsometry V₂ hV₂ X :
        Matrix (Fin 2 × e) (Fin 2 × e) ℂ) (1, f) (1, g))
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
      Complex.real_smul, Fin.isValue, zero_ne_one, and_self, ↓reduceIte, one_mul, zero_mul,
      mul_zero, zero_add]
    rw [complementaryOfIsometry_apply, Matrix.partialTraceLeft_apply, Finset.mul_sum]
    have h0 : ∑ x : n, (flaggedMixtureIsometry p V₁ V₂ * X *
        (flaggedMixtureIsometry p V₁ V₂)ᴴ) ((0, x), (1, f)) ((0, x), (1, g)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedMixtureIsometry]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flaggedMixtureIsometry,
      Matrix.of_apply, Fin.isValue, one_ne_zero, and_self, ↓reduceIte, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    exact (scale_double_sum hp2 (fun l ↦ V₂ (i, f) l) (fun k ↦ V₂ (i, g) k) X).symm

end FlaggedDirectSum

/-! ### Stinespring Uniqueness for Complementary Channels -/

section StinespringUniqueness

private lemma norm_sq_toEuclideanLin {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] (T : Matrix b a ℂ) (x : EuclideanSpace ℂ a) :
    ((‖T.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) =
      @inner ℂ _ _ x ((Tᴴ * T).toEuclideanLin x) := by
  have h1 : @inner ℂ _ _ (T.toEuclideanLin x) (T.toEuclideanLin x) =
      ((‖T.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [← h1]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [dotProduct_comm (T *ᵥ _), dotProduct_comm ((Tᴴ * T) *ᵥ _), ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec (star x.ofLp) Tᴴ, Matrix.vecMul_conjTranspose, star_star]

private lemma toEuclideanLin_mul_apply {a b c : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (A : Matrix c b ℂ) (B : Matrix b a ℂ) (x : EuclideanSpace ℂ a) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma complementary_entry_sum {m n e : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype e] [DecidableEq e]
    (V : Matrix (n × e) m ℂ) (hV : Vᴴ * V = 1) (T : Matrix e (n × m) ℂ)
    (hT : ∀ f b i, T f (b, i) = V (b, f) i) (Y : Matrix m m ℂ) (a b : e) :
    complementaryOfIsometry V hV Y a b =
      ∑ c : n, ∑ i : m, ∑ j : m, T a (c, i) * Y i j * star (T b (c, j)) := by
  rw [complementaryOfIsometry_apply, Matrix.partialTraceLeft_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, hT]
  rw [Finset.sum_comm]

private lemma partialTraceRight_single_conj {m n e : Type*} [Fintype m] [DecidableEq m]
    [Fintype e] (V : Matrix (n × e) m ℂ) (b b' : n) (i j : m) :
    (V * Matrix.single j i (1 : ℂ) * Vᴴ).partialTraceRight b' b =
      ∑ f : e, V (b', f) j * star (V (b, f) i) := by
  rw [Matrix.partialTraceRight_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by
    have : ∑ l : m, V (b', f) l * (if j = l ∧ i = k then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hk]
    rw [this, zero_mul]) (by simp)]
  rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp)]
  simp

private lemma sum_mul_complementary_mul_star {m n e₁ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype e₁] [DecidableEq e₁]
    (V₁ : Matrix (n × e₁) m ℂ) (hV₁ : V₁ᴴ * V₁ = 1)
    (T₁ : Matrix e₁ (n × m) ℂ) (hT₁ : ∀ f b i, T₁ f (b, i) = V₁ (b, f) i)
    (u v : e₁ → ℂ) (X : Matrix m m ℂ) :
    ∑ x : e₁, (∑ y : e₁, u y * complementaryOfIsometry V₁ hV₁ X y x) * star (v x) =
      ∑ c : n, ∑ i : m, ∑ j : m,
        (∑ y : e₁, u y * T₁ y (c, i)) * X i j * star (∑ x : e₁, v x * T₁ x (c, j)) := by
  have hL : ∑ x : e₁, (∑ y : e₁, u y * complementaryOfIsometry V₁ hV₁ X y x) * star (v x) =
      ∑ c : n, ∑ i : m, ∑ j : m, ∑ x : e₁, ∑ y : e₁,
        u y * T₁ y (c, i) * X i j * (star (v x) * star (T₁ x (c, j))) := by
    have h1 : ∀ x : e₁, (∑ y : e₁, u y * complementaryOfIsometry V₁ hV₁ X y x) * star (v x) =
        ∑ y : e₁, ∑ c : n, ∑ i : m, ∑ j : m,
          u y * T₁ y (c, i) * X i j * (star (v x) * star (T₁ x (c, j))) := fun x ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [complementary_entry_sum V₁ hV₁ T₁ hT₁]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have swap4 : ∀ y : e₁,
        ∑ x : e₁, ∑ c : n, ∑ i : m, ∑ j : m,
          u y * T₁ y (c, i) * X i j * (star (v x) * star (T₁ x (c, j))) =
        ∑ c : n, ∑ i : m, ∑ j : m, ∑ x : e₁,
          u y * T₁ y (c, i) * X i j * (star (v x) * star (T₁ x (c, j))) := fun y ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
    simp_rw [swap4]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hL]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [star_mul']

private lemma exists_hermitian_sqrt_of_posSemidef {e : Type*} [Fintype e]
    {A : Matrix e e ℂ} (hA : A.PosSemidef) :
    ∃ R : Matrix e e ℂ, R.IsHermitian ∧ Rᴴ * R = A := by
  classical
  let hH := hA.isHermitian
  let U : Matrix e e ℂ := hH.eigenvectorUnitary
  let D : Matrix e e ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ))
  have hD : Dᴴ = D := by
    ext i j; simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs with h <;> simp_all
  have hH_R : (U * D * Uᴴ)ᴴ = U * D * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD,
      Matrix.mul_assoc]
  refine ⟨U * D * Uᴴ, hH_R, ?_⟩
  have hD2 : D * D = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; dsimp
    exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  calc (U * D * Uᴴ)ᴴ * (U * D * Uᴴ)
      = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hH_R]
    _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by rw [hD2]
    _ = A := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hH.spectral_theorem.symm

/-- **Stinespring uniqueness**: any two complementary channels of the same quantum channel `N`
(on a nonempty input space) are related by a quantum channel `Φ`. -/
theorem exists_channel_comp_complementaryOfIsometry {m n e₁ e₂ : Type*}
    [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n]
    [Fintype e₁] [DecidableEq e₁] [Fintype e₂] [DecidableEq e₂]
    (N : QuantumChannel m n) {V₁ : Matrix (n × e₁) m ℂ} {V₂ : Matrix (n × e₂) m ℂ}
    (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1)
    (hN₁ : IsStinespringIsometry N V₁) (hN₂ : IsStinespringIsometry N V₂) :
    ∃ Φ : QuantumChannel e₁ e₂,
      Φ.comp (complementaryOfIsometry V₁ hV₁) = complementaryOfIsometry V₂ hV₂ := by
  have he₂ : Nonempty e₂ := by
    by_contra hne; rw [not_nonempty_iff] at hne
    obtain ⟨i₀⟩ := ‹Nonempty m›
    have h1 := congrFun (congrFun hV₂ i₀) i₀
    simp [Matrix.mul_apply] at h1
  let T₁ : Matrix e₁ (n × m) ℂ := Matrix.of fun f p ↦ V₁ (p.1, f) p.2
  let T₂ : Matrix e₂ (n × m) ℂ := Matrix.of fun g p ↦ V₂ (p.1, g) p.2
  have hgram : T₁ᴴ * T₁ = T₂ᴴ * T₂ := by
    ext ⟨b, i⟩ ⟨b', j⟩
    have hEq := congrFun (congrFun (((isStinespringIsometry_iff N V₁).mp hN₁).2
      (Matrix.single j i (1 : ℂ)) |>.symm.trans
      (((isStinespringIsometry_iff N V₂).mp hN₂).2 (Matrix.single j i (1 : ℂ)))) b') b
    rw [partialTraceRight_single_conj V₁ b b' i j,
      partialTraceRight_single_conj V₂ b b' i j] at hEq
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, T₁, T₂, Matrix.of_apply]
    simpa [mul_comm] using hEq
  let L₁ : EuclideanSpace ℂ (n × m) →ₗ[ℂ] EuclideanSpace ℂ e₁ := T₁.toEuclideanLin
  let L₂ : EuclideanSpace ℂ (n × m) →ₗ[ℂ] EuclideanSpace ℂ e₂ := T₂.toEuclideanLin
  have hnorm : ∀ x : EuclideanSpace ℂ (n × m), ‖L₁ x‖ = ‖L₂ x‖ := by
    intro x
    have hEq : ((‖L₁ x‖ ^ 2 : ℝ) : ℂ) = ((‖L₂ x‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [L₁, L₂]; rw [norm_sq_toEuclideanLin T₁ x, norm_sq_toEuclideanLin T₂ x, hgram]
    have hreal : ‖L₁ x‖ ^ 2 = ‖L₂ x‖ ^ 2 := Complex.ofReal_injective hEq
    nlinarith [norm_nonneg (L₁ x), norm_nonneg (L₂ x)]
  have hker : LinearMap.ker L₁ ≤ LinearMap.ker L₂ := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_eq_zero.mp (by rw [← hnorm x, hx, norm_zero])
  let U_range : LinearMap.range L₁ →ₗ[ℂ] EuclideanSpace ℂ e₂ :=
    { toFun := fun y ↦ L₂ (Classical.choose y.2)
      map_add' := fun y₁ y₂ ↦ by
        have hx : L₁ (Classical.choose (y₁ + y₂).2 -
            (Classical.choose y₁.2 + Classical.choose y₂.2)) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (y₁ + y₂).2,
            Classical.choose_spec y₁.2, Classical.choose_spec y₂.2]; simp
        have h2 := hker hx; rwa [LinearMap.mem_ker, map_sub, map_add, sub_eq_zero] at h2
      map_smul' := fun c y ↦ by
        have hx : L₁ (Classical.choose (c • y).2 - c • Classical.choose y.2) = 0 := by
          rw [map_sub, map_smul, Classical.choose_spec (c • y).2,
            Classical.choose_spec y.2]; simp
        have h2 := hker hx; rwa [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at h2 }
  have hU_apply (x : EuclideanSpace ℂ (n × m)) : U_range ⟨L₁ x, ⟨x, rfl⟩⟩ = L₂ x := by
    have hx : L₁ (Classical.choose (⟨x, rfl⟩ : L₁ x ∈ LinearMap.range L₁) - x) = 0 := by
      rw [map_sub, Classical.choose_spec (⟨x, rfl⟩ : L₁ x ∈ LinearMap.range L₁), sub_self]
    have h2 := hker hx; rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at h2
  have hU_norm (y : LinearMap.range L₁) : ‖U_range y‖ = ‖(y : EuclideanSpace ℂ e₁)‖ := by
    rcases y with ⟨_, ⟨x, rfl⟩⟩; rw [hU_apply x, hnorm x]
  let P := (LinearMap.range L₁).orthogonalProjectionOnto
  let W_lin : EuclideanSpace ℂ e₁ →ₗ[ℂ] EuclideanSpace ℂ e₂ := U_range.comp P.toLinearMap
  let W : Matrix e₂ e₁ ℂ := Matrix.toEuclideanLin.symm W_lin
  have hW_lin (y : EuclideanSpace ℂ e₁) : W.toEuclideanLin y = W_lin y := by simp [W]
  have hW_norm_le (y : EuclideanSpace ℂ e₁) : ‖W.toEuclideanLin y‖ ≤ ‖y‖ := by
    rw [hW_lin]; change ‖U_range (P y)‖ ≤ ‖y‖; rw [hU_norm]
    exact Submodule.norm_orthogonalProjectionOnto_apply_le _ y
  have hW_mul_T₁ : W * T₁ = T₂ := by
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
    rw [toEuclideanLin_mul_apply, hW_lin]
    change U_range (P (L₁ x)) = L₂ x
    have hP : P (L₁ x) = (⟨L₁ x, ⟨x, rfl⟩⟩ : LinearMap.range L₁) :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨L₁ x, ⟨x, rfl⟩⟩ : LinearMap.range L₁)
    rw [hP, hU_apply]
  have hW_psd : (1 - Wᴴ * W).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.sub Matrix.isHermitian_one
        (Matrix.posSemidef_conjTranspose_mul_self W).isHermitian, fun y ↦ ?_⟩
    set v : EuclideanSpace ℂ e₁ := WithLp.toLp 2 y
    have hnv : ((‖v‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
      have := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
      simpa [Complex.ofReal_pow] using this
    have hnw : ((‖W.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ (Wᴴ * W) *ᵥ y := by
      have := norm_sq_toEuclideanLin W v
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
      simpa [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using this
    have h1 : star y ⬝ᵥ (1 - Wᴴ * W) *ᵥ y =
        ((‖v‖ ^ 2 - ‖W.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.ofReal_sub, hnv, hnw]
    rw [h1, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by nlinarith [hW_norm_le v, norm_nonneg (W.toEuclideanLin v)], rfl⟩
  obtain ⟨R, _, hR_sq⟩ := exists_hermitian_sqrt_of_posSemidef hW_psd
  have hR_T₁ : R * T₁ = 0 := by
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
    rw [toEuclideanLin_mul_apply, map_zero]
    have h0 : ((‖R.toEuclideanLin (L₁ x)‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [norm_sq_toEuclideanLin R (L₁ x), hR_sq]
      have h3 : (1 - Wᴴ * W).toEuclideanLin (L₁ x) =
          L₁ x - (Wᴴ * W).toEuclideanLin (L₁ x) := by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [h3, inner_sub_right, inner_self_eq_norm_sq_to_K, ← norm_sq_toEuclideanLin W (L₁ x)]
      have h5 : W.toEuclideanLin (L₁ x) = L₂ x := by
        have := congrArg (fun M : Matrix e₂ (n × m) ℂ ↦ M.toEuclideanLin x) hW_mul_T₁
        rwa [toEuclideanLin_mul_apply] at this
      rw [h5, hnorm x]; push_cast; exact sub_self _
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_injective h0))
  obtain ⟨g₀⟩ := he₂
  let K : Option e₁ → Matrix e₂ e₁ ℂ := fun o ↦
    match o with
    | none => W
    | some f => Matrix.of fun g f' ↦ if g = g₀ then R f f' else 0
  have hK : ∑ o : Option e₁, (K o)ᴴ * K o = 1 := by
    rw [Fintype.sum_option]
    have hsum : ∑ f : e₁, (K (some f))ᴴ * K (some f) = Rᴴ * R := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.sum_eq_single g₀ (fun g _ hg ↦ by simp [hg]) (by simp)]
      simp
    rw [hsum, hR_sq]; dsimp [K]; abel
  refine ⟨QuantumChannel.ofKraus K hK, ?_⟩
  ext X g₁ g₂
  rw [QuantumChannel.comp_apply, QuantumChannel.ofKraus_apply, Fintype.sum_option]
  have hsome_zero :
      ∑ f : e₁, K (some f) * complementaryOfIsometry V₁ hV₁ X * (K (some f))ᴴ = 0 := by
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    ext a b
    have hR0 (c : n) (i : m) : ∑ k : e₁, R f k * T₁ k (c, i) = 0 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hR_T₁ f) (c, i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      Matrix.zero_apply]
    by_cases ha : a = g₀ <;> by_cases hb : b = g₀
    · simp only [ha, hb, ↓reduceIte]
      rw [sum_mul_complementary_mul_star V₁ hV₁ T₁ (fun _ _ _ ↦ rfl) (R f) (R f) X]
      exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun j _ ↦ by rw [hR0 c i, zero_mul, zero_mul]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  rw [hsome_zero, add_zero]
  dsimp [K]
  rw [complementary_entry_sum V₂ hV₂ T₂ (fun _ _ _ ↦ rfl)]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hWT (g : e₂) (c : n) (i : m) : ∑ y : e₁, W g y * T₁ y (c, i) = T₂ g (c, i) := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hW_mul_T₁ g) (c, i)
  rw [sum_mul_complementary_mul_star V₁ hV₁ T₁ (fun _ _ _ ↦ rfl) (W g₁) (W g₂) X]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [hWT g₁ c i, hWT g₂ c j]

/-- Degradability is independent of the choice of Stinespring dilation. -/
theorem isDegradable_iff_isDegradableFor {m n e : Type}
    [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n]
    [Fintype e] [DecidableEq e]
    (N : QuantumChannel m n) {V : Matrix (n × e) m ℂ} (hV : Vᴴ * V = 1)
    (hN : IsStinespringIsometry N V) :
    IsDegradable N ↔ IsDegradableFor N (complementaryOfIsometry V hV) := by
  rw [isDegradable_iff]
  constructor
  · rintro ⟨e', _, _, V', hV', hN', hD'⟩
    rw [isDegradableFor_iff] at hD' ⊢
    rcases hD' with ⟨D, hD⟩
    obtain ⟨Φ, hΦ⟩ := exists_channel_comp_complementaryOfIsometry N hV' hV hN' hN
    refine ⟨Φ.comp D, ?_⟩
    ext X i j; simp [QuantumChannel.comp_apply, ← hΦ, ← hD]
  · exact fun h ↦ ⟨e, inferInstance, inferInstance, V, hV, hN, h⟩

end StinespringUniqueness

end Papers.arxiv_2411_19890

end
