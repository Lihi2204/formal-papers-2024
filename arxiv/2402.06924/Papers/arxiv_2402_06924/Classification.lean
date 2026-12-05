module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edison Alberto Fernández-Culma, "Extended
   derivations of algebras", arXiv:2402.06924, https://arxiv.org/abs/2402.06924, DOI:
   https://doi.org/10.1080/00927872.2024.2414393. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06924.Decomposition

/-!
# Classification of Extended Derivations of Anti-Commutative and Commutative Algebras

This module formalizes Cases I–VII (`main.tex:290-321`) and Theorem 2.3 (`\label{teoremaA}`,
`main.tex:266-323`) from Section 2 of Edison Alberto Fernández-Culma, *Extended derivations of
algebras* (`arXiv:2402.06924`):

* **Cases I–VII (`main.tex:290-321`)**: Explicit linear isomorphisms between
  $(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))\widetilde{\Omega}$ for each
  reduced row echelon form $\widetilde{\Omega}$ and the 11 canonical extended derivation spaces.
* **Theorem 2.3 (`main.tex:266-323`)**: Every space
  $\mathrm{Der}_{\Omega}(\mathfrak{A})$ of extended derivations of an anti-commutative (or
  commutative) algebra is linearly isomorphic to one of the 11 canonical spaces listed in
  Theorem 2.3.
-/

public section

namespace Papers.arxiv_2402_06924

variable {K V : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]

section RrefAndTheoremA

omit [NeZero (2 : K)] in
/-- Rescaling the $R$-component of $(\mathrm{NDer}(\mathfrak{A}) \times
\mathrm{QC}(\mathfrak{A}))\Omega$ by a nonzero scalar $c \in K$ (`main.tex:293, 297, 304,
314`): the map $\psi((P, Q), R) = ((P, Q), c R)$ is a linear isomorphism onto
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))\widetilde{\Omega}$
where column 3 of $\widetilde{\Omega}$ is divided by $c$. -/
def nderProdQcScaleREquiv (μ : V →ₗ[K] V →ₗ[K] V) (a₀ a₁ b₀ b₁ : K) {c : K} (hc : c ≠ 0) :
    nderProdQcSubmodule μ !![a₀, a₁, c * b₀; 0, b₁, c * b₁] ≃ₗ[K]
      nderProdQcSubmodule μ !![a₀, a₁, b₀; 0, b₁, b₁] where
  toFun X := ⟨(X.1.1, c • X.1.2), mem_nderProdQcSubmodule_iff.mpr <| by
    rcases mem_nderProdQcSubmodule_iff.mp X.2 with ⟨hN, hQ, h0, h1⟩
    refine ⟨hN, (quasiCentroidSubmodule μ).smul_mem c hQ, ?_, ?_⟩
    · simpa [smul_smul, mul_comm c] using h0
    · simpa [smul_smul, mul_comm c] using h1⟩
  invFun X := ⟨(X.1.1, c⁻¹ • X.1.2), mem_nderProdQcSubmodule_iff.mpr <| by
    rcases mem_nderProdQcSubmodule_iff.mp X.2 with ⟨hN, hQ, h0, h1⟩
    have hc0 : c * b₀ * c⁻¹ = b₀ := by rw [mul_comm c b₀, mul_assoc, mul_inv_cancel₀ hc, mul_one]
    have hc1 : c * b₁ * c⁻¹ = b₁ := by rw [mul_comm c b₁, mul_assoc, mul_inv_cancel₀ hc, mul_one]
    refine ⟨hN, (quasiCentroidSubmodule μ).smul_mem c⁻¹ hQ, ?_, ?_⟩
    · simpa [smul_smul, hc0] using h0
    · simpa [smul_smul, hc1] using h1⟩
  map_add' X Y := by ext <;> simp [smul_add]
  map_smul' r X := by ext <;> simp [smul_comm c r]
  left_inv X := by ext <;> simp [smul_smul, inv_mul_cancel₀ hc]
  right_inv X := by ext <;> simp [smul_smul, mul_inv_cancel₀ hc]

omit [NeZero (2 : K)] in
/-- **Case I Subcase 1 (`main.tex:292`)**: When $a = 0$ and $b = 0$,
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))
\begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix} \simeq \mathrm{QC}(\mathfrak{A}) =
\mathcal{D}(0, 1, -1)(\mathfrak{A})$. -/
def nderProdQcCaseISub1Equiv (μ : V →ₗ[K] V →ₗ[K] V) :
    nderProdQcSubmodule μ (rrefCaseI 0 0) ≃ₗ[K] alphaBetaGammaDerivationSubmodule μ 0 1 (-1) := by
  refine
    { toFun := fun X ↦ ⟨X.1.2, by
        rw [← quasiCentroidSubmodule_eq_alphaBetaGamma]
        exact (mem_nderProdQcSubmodule_iff.mp X.2).2.1⟩
      invFun := fun R ↦ ⟨((0, 0), R.1), mem_nderProdQcSubmodule_iff.mpr <| by
        have hR : R.1 ∈ quasiCentroidSubmodule μ := by
          rw [quasiCentroidSubmodule_eq_alphaBetaGamma]
          exact R.2
        refine ⟨(nearlyDerivationSubmodule μ).zero_mem, hR, ?_, ?_⟩ <;> simp [rrefCaseI_def]⟩
      map_add' := fun X Y ↦ by ext; rfl
      map_smul' := fun c X ↦ by ext; rfl
      left_inv := fun X ↦ by
        rcases X with ⟨⟨⟨P, Q⟩, R⟩, hX⟩
        rcases mem_nderProdQcSubmodule_iff.mp hX with ⟨_, _, h0, h1⟩
        have hP : P = 0 := by simpa [rrefCaseI_def] using h0
        have hQ0 : Q = 0 := by simpa [rrefCaseI_def] using h1
        subst hP; subst hQ0
        rfl
      right_inv := fun R ↦ by ext; rfl }

/-- Observation in Case I Subcase 2 (`main.tex:295`): for any anti-commutative (or commutative)
algebra $(V, \mu)$, $\mathcal{D}(1, 1, -1)(\mathfrak{A}) = \mathrm{QC}(\mathfrak{A}) \cap
\mathcal{D}(1, 0, 0)(\mathfrak{A})$. -/
theorem IsSymmOrSkew.alphaBetaGamma_one_one_neg_one_eq_inf {μ : V →ₗ[K] V →ₗ[K] V}
    (hμ : IsSymmOrSkew μ) :
    alphaBetaGammaDerivationSubmodule μ 1 1 (-1) =
      quasiCentroidSubmodule μ ⊓ alphaBetaGammaDerivationSubmodule μ 1 0 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  ext D
  simp only [Submodule.mem_inf, mem_alphaBetaGammaDerivationSubmodule_iff,
    mem_quasiCentroidSubmodule_iff, one_smul, zero_smul, neg_one_smul, add_zero]
  constructor
  · intro hD
    have hzero : ∀ x y : V, D (μ x y) = 0 := by
      intro x y
      have h1 : D (μ x y) = μ (D x) y - μ x (D y) := by
        simpa [sub_eq_add_neg] using hD x y
      have h2eq : D (μ y x) = μ (D y) x - μ y (D x) := by
        simpa [sub_eq_add_neg] using hD y x
      have h3 : D (μ x y) = -(μ (D x) y - μ x (D y)) := by
        rcases isSymmOrSkew_iff.mp hμ with hanti | hcomm
        · rw [isAnticommutative_iff] at hanti
          rw [hanti x y, map_neg, h2eq, hanti (D y) x, hanti y (D x)]
          abel
        · rw [isCommutative_iff] at hcomm
          rw [hcomm x y, h2eq, hcomm (D y) x, hcomm y (D x)]
          abel
      have hsum : (2 : K) • D (μ x y) = 0 := by
        rw [two_smul]
        nth_rw 1 [h1]
        nth_rw 1 [h3]
        exact add_neg_cancel _
      have hmul := congr_arg ((2⁻¹ : K) • ·) hsum
      simpa [smul_smul, inv_mul_cancel₀ h2] using hmul
    refine ⟨fun x y ↦ ?_, hzero⟩
    have h1 : D (μ x y) = μ (D x) y - μ x (D y) := by
      simpa [sub_eq_add_neg] using hD x y
    rw [hzero x y] at h1
    exact sub_eq_zero.mp h1.symm
  · rintro ⟨hQC, h0⟩ x y
    rw [h0 x y, hQC x y, add_neg_cancel]

/-- **Case I Subcase 2 (`main.tex:293-295`)**: When $a \neq 0$ and $b = 0$,
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))
\begin{pmatrix} 1 & 0 & a \\ 0 & 1 & 0 \end{pmatrix} \simeq
\mathcal{D}(1, 1, -1)(\mathfrak{A})$. -/
def nderProdQcCaseISub2Equiv {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) {a : K}
    (ha : a ≠ 0) :
    nderProdQcSubmodule μ (rrefCaseI a 0) ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ 1 1 (-1) where
  toFun X := ⟨X.1.1.1, by
    rw [hμ.alphaBetaGamma_one_one_neg_one_eq_inf]
    rcases mem_nderProdQcSubmodule_iff.mp X.2 with ⟨hN, hQ, h0, h1⟩
    have hQ0 : X.1.1.2 = 0 := by simpa [rrefCaseI_def] using h1
    have hP : X.1.1.1 = (-a) • X.1.2 := by
      have hadd : X.1.1.1 + a • X.1.2 = 0 := by simpa [rrefCaseI_def] using h0
      rw [eq_neg_of_add_eq_zero_left hadd, neg_smul]
    refine Submodule.mem_inf.mpr ⟨?_, mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ ?_⟩
    · rw [hP]
      exact (quasiCentroidSubmodule μ).smul_mem (-a) hQ
    · have hxy := mem_nearlyDerivationSubmodule_iff.mp hN x y
      rw [hQ0] at hxy
      simpa using hxy⟩
  invFun D := ⟨((D.1, 0), (-a⁻¹) • D.1), mem_nderProdQcSubmodule_iff.mpr <| by
    have hD : D.1 ∈ quasiCentroidSubmodule μ ⊓ alphaBetaGammaDerivationSubmodule μ 1 0 0 :=
      hμ.alphaBetaGamma_one_one_neg_one_eq_inf ▸ D.2
    rcases Submodule.mem_inf.mp hD with ⟨hQC, hD0⟩
    refine ⟨mem_nearlyDerivationSubmodule_iff.mpr ?_,
      (quasiCentroidSubmodule μ).smul_mem (-a⁻¹) hQC, ?_, ?_⟩
    · intro x y
      have hxy : D.1 (μ x y) = 0 := by
        simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp hD0 x y
      simp [hxy]
    · simp [rrefCaseI_def, smul_smul, mul_inv_cancel₀ ha]
    · simp [rrefCaseI_def]⟩
  map_add' X Y := by ext; rfl
  map_smul' c X := by ext; rfl
  left_inv X := by
    rcases X with ⟨⟨⟨P, Q⟩, R⟩, hX⟩
    rcases mem_nderProdQcSubmodule_iff.mp hX with ⟨_, _, h0, h1⟩
    have hQ0 : Q = 0 := by simpa [rrefCaseI_def] using h1
    have hR : (-a⁻¹) • P = R := by
      have hadd : P + a • R = 0 := by simpa [rrefCaseI_def] using h0
      have hP : P = -(a • R) := eq_neg_of_add_eq_zero_left hadd
      rw [hP, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ ha, one_smul]
    subst hQ0
    ext <;> simp [hR]
  right_inv D := by ext; rfl

/-- **Case I Subcase 3 (`main.tex:297`)**: When $b \neq 0$,
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))
\begin{pmatrix} 1 & 0 & a \\ 0 & 1 & b \end{pmatrix} \simeq
\mathcal{D}(a / (2b), 1, 0)(\mathfrak{A})$. -/
def nderProdQcCaseISub3Equiv {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) (a : K) {b : K}
    (hb : b ≠ 0) :
    nderProdQcSubmodule μ (rrefCaseI a b) ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ (a / (2 * b)) 1 0 where
  toFun X := ⟨(2 : K) • X.1.1.2, mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    rcases mem_nderProdQcSubmodule_iff.mp X.2 with ⟨hN, hQ, h0, h1⟩
    have hQeq : X.1.1.2 = (-b) • X.1.2 := by
      have hadd : X.1.1.2 + b • X.1.2 = 0 := by simpa [rrefCaseI_def] using h1
      rw [eq_neg_of_add_eq_zero_left hadd, neg_smul]
    have hPeq : X.1.1.1 = (-a) • X.1.2 := by
      have hadd : X.1.1.1 + a • X.1.2 = 0 := by simpa [rrefCaseI_def] using h0
      rw [eq_neg_of_add_eq_zero_left hadd, neg_smul]
    have hQ_QC : ∀ x y : V, μ (X.1.1.2 x) y = μ x (X.1.1.2 y) := by
      rw [hQeq]
      exact mem_quasiCentroidSubmodule_iff.mp ((quasiCentroidSubmodule μ).smul_mem (-b) hQ)
    have hxy := mem_nearlyDerivationSubmodule_iff.mp hN x y
    rw [← hQ_QC x y, ← two_smul K (μ (X.1.1.2 x) y)] at hxy
    have hc : a / (2 * b) * (2 : K) * -b = -a := by
      field_simp [hb, h2]
    have hP_from_Q : (a / (2 * b)) • ((2 : K) • X.1.1.2) = X.1.1.1 := by
      rw [hQeq, hPeq, smul_smul, smul_smul, hc]
    simp only [one_smul, zero_smul, add_zero]
    calc (a / (2 * b)) • ((2 : K) • X.1.1.2) (μ x y)
        = (((a / (2 * b)) • ((2 : K) • X.1.1.2)) : Module.End K V) (μ x y) := rfl
      _ = X.1.1.1 (μ x y) := by rw [hP_from_Q]
      _ = (2 : K) • μ (X.1.1.2 x) y := hxy
      _ = μ (((2 : K) • X.1.1.2) x) y := by simp⟩
  invFun D := ⟨(((a / (2 * b)) • D.1, (2⁻¹ : K) • D.1), (-(2 * b)⁻¹) • D.1),
    mem_nderProdQcSubmodule_iff.mpr <| by
      have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
      have hQC : D.1 ∈ quasiCentroidSubmodule μ :=
        hμ.alphaBetaGamma_one_zero_le_quasiCentroid (a / (2 * b)) D.2
      refine ⟨mem_nearlyDerivationSubmodule_iff.mpr ?_,
        (quasiCentroidSubmodule μ).smul_mem (-(2 * b)⁻¹) hQC, ?_, ?_⟩
      · intro x y
        have h1 : (a / (2 * b)) • D.1 (μ x y) = μ (D.1 x) y := by
          simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp D.2 x y
        have h2eq : μ (D.1 x) y = μ x (D.1 y) := mem_quasiCentroidSubmodule_iff.mp hQC x y
        dsimp only
        simp only [LinearMap.smul_apply, map_smul]
        rw [h1, ← h2eq, ← add_smul]
        have hhalf : (2⁻¹ : K) + 2⁻¹ = 1 := by field_simp [h2]; ring
        rw [hhalf, one_smul]
      · rw [rrefCaseI_def]
        change (1 : K) • (a / (2 * b)) • D.1 + (0 : K) • (2⁻¹ : K) • D.1 +
          a • (-(2 * b)⁻¹) • D.1 = 0
        rw [one_smul, zero_smul, add_zero, smul_smul, ← add_smul,
          show a / (2 * b) + a * -(2 * b)⁻¹ = 0 by ring, zero_smul]
      · rw [rrefCaseI_def]
        change (0 : K) • (a / (2 * b)) • D.1 + (1 : K) • (2⁻¹ : K) • D.1 +
          b • (-(2 * b)⁻¹) • D.1 = 0
        have h0 : (2⁻¹ : K) + b * -(2 * b)⁻¹ = 0 := by field_simp [hb, h2]; ring
        rw [zero_smul, one_smul, zero_add, smul_smul, ← add_smul, h0, zero_smul]⟩
  map_add' X Y := by ext; simp [smul_add]
  map_smul' c X := by ext; simp [smul_comm (2 : K) c]
  left_inv X := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    rcases X with ⟨⟨⟨P, Q⟩, R⟩, hX⟩
    rcases mem_nderProdQcSubmodule_iff.mp hX with ⟨_, _, h0, h1⟩
    have hQeq : Q = (-b) • R := by
      have hadd : Q + b • R = 0 := by simpa [rrefCaseI_def] using h1
      rw [eq_neg_of_add_eq_zero_left hadd, neg_smul]
    have hPeq : P = (-a) • R := by
      have hadd : P + a • R = 0 := by simpa [rrefCaseI_def] using h0
      rw [eq_neg_of_add_eq_zero_left hadd, neg_smul]
    have hcP : a / (2 * b) * ((2 : K) * -b) = -a := by field_simp [hb, h2]
    have hcR : -(2 * b)⁻¹ * ((2 : K) * -b) = 1 := by field_simp [hb, h2]
    ext x
    · simp only [hPeq, hQeq, LinearMap.smul_apply, smul_smul, hcP]
    · simp only [smul_smul, inv_mul_cancel₀ h2, one_smul]
    · simp only [hQeq, smul_smul, hcR, one_smul]
  right_inv D := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    ext x
    simp [smul_smul, mul_inv_cancel₀ h2]

omit [NeZero (2 : K)] in
/-- **Case II (`main.tex:299`)**:
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))
\begin{pmatrix} 1 & a & 0 \\ 0 & 0 & 1 \end{pmatrix} \simeq
\mathcal{D}(-a, 1, 1)(\mathfrak{A})$. -/
def nderProdQcCaseIIEquiv (μ : V →ₗ[K] V →ₗ[K] V) (a : K) :
    nderProdQcSubmodule μ (rrefCaseII a) ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ (-a) 1 1 where
  toFun X := ⟨X.1.1.2, mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ by
    rcases mem_nderProdQcSubmodule_iff.mp X.2 with ⟨hN, _, h0, _⟩
    have hP : X.1.1.1 = (-a) • X.1.1.2 := by
      have hadd : X.1.1.1 + a • X.1.1.2 = 0 := by simpa [rrefCaseII_def] using h0
      rw [eq_neg_of_add_eq_zero_left hadd, neg_smul]
    have hxy := mem_nearlyDerivationSubmodule_iff.mp hN x y
    rw [hP] at hxy
    simpa using hxy⟩
  invFun D := ⟨(((-a) • D.1, D.1), 0), mem_nderProdQcSubmodule_iff.mpr <| by
    refine ⟨mem_nearlyDerivationSubmodule_iff.mpr ?_,
      (quasiCentroidSubmodule μ).zero_mem, ?_, ?_⟩
    · intro x y
      simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp D.2 x y
    · simp [rrefCaseII_def]
    · simp [rrefCaseII_def]⟩
  map_add' X Y := by ext; rfl
  map_smul' c X := by ext; rfl
  left_inv X := by
    rcases X with ⟨⟨⟨P, Q⟩, R⟩, hX⟩
    rcases mem_nderProdQcSubmodule_iff.mp hX with ⟨_, _, h0, h1⟩
    have hR : R = 0 := by simpa [rrefCaseII_def] using h1
    have hP : (-a) • Q = P := by
      have hadd : P + a • Q = 0 := by simpa [rrefCaseII_def] using h0
      rw [eq_neg_of_add_eq_zero_left hadd, neg_smul]
    subst hR
    ext <;> simp [hP]
  right_inv D := by ext; rfl

omit [NeZero (2 : K)] in
/-- **Case III Subcase 1 (`main.tex:303`)**: When $b = 0$,
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))
\begin{pmatrix} 1 & a & 0 \\ 0 & 0 & 0 \end{pmatrix} \simeq
\mathcal{D}(-a, 1, 1)(\mathfrak{A}) \times \mathcal{D}(0, 1, -1)(\mathfrak{A})$. -/
def nderProdQcCaseIIISub1Equiv (μ : V →ₗ[K] V →ₗ[K] V) (a : K) :
    nderProdQcSubmodule μ (rrefCaseIII a 0) ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ (-a) 1 1 ×
        alphaBetaGammaDerivationSubmodule μ 0 1 (-1) where
  toFun X :=
    (⟨X.1.1.2, mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ by
      rcases mem_nderProdQcSubmodule_iff.mp X.2 with ⟨hN, _, h0, _⟩
      have hP : X.1.1.1 = (-a) • X.1.1.2 := by
        have hadd : X.1.1.1 + a • X.1.1.2 = 0 := by simpa [rrefCaseIII_def] using h0
        rw [eq_neg_of_add_eq_zero_left hadd, neg_smul]
      have hxy := mem_nearlyDerivationSubmodule_iff.mp hN x y
      rw [hP] at hxy
      simpa using hxy⟩,
     ⟨X.1.2, by
      rw [← quasiCentroidSubmodule_eq_alphaBetaGamma]
      exact (mem_nderProdQcSubmodule_iff.mp X.2).2.1⟩)
  invFun DR := ⟨(((-a) • DR.1.1, DR.1.1), DR.2.1), mem_nderProdQcSubmodule_iff.mpr <| by
    have hR : DR.2.1 ∈ quasiCentroidSubmodule μ := by
      rw [quasiCentroidSubmodule_eq_alphaBetaGamma]
      exact DR.2.2
    refine ⟨mem_nearlyDerivationSubmodule_iff.mpr ?_, hR, ?_, ?_⟩
    · intro x y
      simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp DR.1.2 x y
    · simp [rrefCaseIII_def]
    · simp [rrefCaseIII_def]⟩
  map_add' X Y := by ext <;> rfl
  map_smul' c X := by ext <;> rfl
  left_inv X := by
    rcases X with ⟨⟨⟨P, Q⟩, R⟩, hX⟩
    rcases mem_nderProdQcSubmodule_iff.mp hX with ⟨_, _, h0, _⟩
    have hP : (-a) • Q = P := by
      have hadd : P + a • Q = 0 := by simpa [rrefCaseIII_def] using h0
      rw [eq_neg_of_add_eq_zero_left hadd, neg_smul]
    ext <;> simp [hP]
  right_inv DR := by ext <;> rfl

/-- **Case III Subcase 2 (`main.tex:304-308`)**: When $b \neq 0$,
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))
\begin{pmatrix} 1 & a & b \\ 0 & 0 & 0 \end{pmatrix} \simeq
\mathcal{T}((a + 1) / 2)(\mathfrak{A})$. -/
def nderProdQcCaseIIISub2Equiv {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) (a : K) {b : K}
    (hb : b ≠ 0) :
    nderProdQcSubmodule μ (rrefCaseIII a b) ≃ₗ[K]
      tDerivationSubmodule μ ((a + 1) / 2) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hscale : nderProdQcSubmodule μ (rrefCaseIII a b) ≃ₗ[K]
      nderProdQcSubmodule μ (rrefCaseIII a 1) := by
    have heq1 : rrefCaseIII a b = !![1, a, b * 1; 0, 0, b * 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rrefCaseIII_def]
    have heq2 : (!![1, a, (1 : K); 0, (0 : K), 0] : Matrix (Fin 2) (Fin 3) K) =
        rrefCaseIII a 1 := (rrefCaseIII_def a 1).symm
    exact (LinearEquiv.ofEq _ _ (congr_arg (nderProdQcSubmodule μ) heq1)).trans
      ((nderProdQcScaleREquiv μ 1 a 1 0 hb).trans
        (LinearEquiv.ofEq _ _ (congr_arg (nderProdQcSubmodule μ) heq2)))
  have hmho : tildeMho (rrefCaseIII a 1) = omegaTDerivation ((a + 1) / 2) := by
    have hsub1 : (a - 1) / 2 = (a + 1) / 2 - 1 := by field_simp [h2]; ring
    rw [omegaTDerivation_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tildeMho_def, rrefCaseIII_def, hsub1]
  have hsub : extendedDerivationSubmodule μ (tildeMho (rrefCaseIII a 1)) =
      tDerivationSubmodule μ ((a + 1) / 2) := by
    rw [hmho, tDerivationSubmodule_def]
  exact hscale.trans
    ((nderProdQcEquivExtended hμ (rrefCaseIII a 1)).trans (LinearEquiv.ofEq _ _ hsub))

omit [NeZero (2 : K)] in
/-- **Case IV (`main.tex:310`)**:
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))
\begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix} \simeq
\mathcal{D}(1, 0, 0)(\mathfrak{A})$. -/
def nderProdQcCaseIVEquiv (μ : V →ₗ[K] V →ₗ[K] V) :
    nderProdQcSubmodule μ rrefCaseIV ≃ₗ[K] alphaBetaGammaDerivationSubmodule μ 1 0 0 where
  toFun X := ⟨X.1.1.1, mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ by
    rcases mem_nderProdQcSubmodule_iff.mp X.2 with ⟨hN, _, h0, _⟩
    have hQ : X.1.1.2 = 0 := by simpa [rrefCaseIV_def] using h0
    have hxy := mem_nearlyDerivationSubmodule_iff.mp hN x y
    rw [hQ] at hxy
    simpa using hxy⟩
  invFun D := ⟨((D.1, 0), 0), mem_nderProdQcSubmodule_iff.mpr <| by
    refine ⟨mem_nearlyDerivationSubmodule_iff.mpr ?_,
      (quasiCentroidSubmodule μ).zero_mem, ?_, ?_⟩
    · intro x y
      simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp D.2 x y
    · simp [rrefCaseIV_def]
    · simp [rrefCaseIV_def]⟩
  map_add' X Y := by ext; rfl
  map_smul' c X := by ext; rfl
  left_inv X := by
    rcases X with ⟨⟨⟨P, Q⟩, R⟩, hX⟩
    rcases mem_nderProdQcSubmodule_iff.mp hX with ⟨_, _, h0, h1⟩
    have hQ0 : Q = 0 := by simpa [rrefCaseIV_def] using h0
    have hR0 : R = 0 := by simpa [rrefCaseIV_def] using h1
    subst hQ0; subst hR0
    rfl
  right_inv D := by ext; rfl

omit [NeZero (2 : K)] in
/-- **Case V Subcase 1 (`main.tex:313`)**: When $a = 0$,
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))
\begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 0 \end{pmatrix} \simeq
\mathcal{D}(1, 0, 0)(\mathfrak{A}) \times \mathcal{D}(0, 1, -1)(\mathfrak{A})$. -/
def nderProdQcCaseVSub1Equiv (μ : V →ₗ[K] V →ₗ[K] V) :
    nderProdQcSubmodule μ (rrefCaseV 0) ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ 1 0 0 ×
        alphaBetaGammaDerivationSubmodule μ 0 1 (-1) where
  toFun X :=
    (⟨X.1.1.1, mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ by
      rcases mem_nderProdQcSubmodule_iff.mp X.2 with ⟨hN, _, h0, _⟩
      have hQ : X.1.1.2 = 0 := by simpa [rrefCaseV_def] using h0
      have hxy := mem_nearlyDerivationSubmodule_iff.mp hN x y
      rw [hQ] at hxy
      simpa using hxy⟩,
     ⟨X.1.2, by
      rw [← quasiCentroidSubmodule_eq_alphaBetaGamma]
      exact (mem_nderProdQcSubmodule_iff.mp X.2).2.1⟩)
  invFun DR := ⟨((DR.1.1, 0), DR.2.1), mem_nderProdQcSubmodule_iff.mpr <| by
    have hR : DR.2.1 ∈ quasiCentroidSubmodule μ := by
      rw [quasiCentroidSubmodule_eq_alphaBetaGamma]
      exact DR.2.2
    refine ⟨mem_nearlyDerivationSubmodule_iff.mpr ?_, hR, ?_, ?_⟩
    · intro x y
      simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp DR.1.2 x y
    · simp [rrefCaseV_def]
    · simp [rrefCaseV_def]⟩
  map_add' X Y := by ext <;> rfl
  map_smul' c X := by ext <;> rfl
  left_inv X := by
    rcases X with ⟨⟨⟨P, Q⟩, R⟩, hX⟩
    rcases mem_nderProdQcSubmodule_iff.mp hX with ⟨_, _, h0, _⟩
    have hQ0 : Q = 0 := by simpa [rrefCaseV_def] using h0
    subst hQ0
    rfl
  right_inv DR := by ext <;> rfl

/-- **Case V Subcase 2 (`main.tex:314-317`)**: When $a \neq 0$,
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))
\begin{pmatrix} 0 & 1 & a \\ 0 & 0 & 0 \end{pmatrix} \simeq
\mathcal{P}(\mathfrak{A})$. -/
def nderProdQcCaseVSub2Equiv {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) {a : K}
    (ha : a ≠ 0) :
    nderProdQcSubmodule μ (rrefCaseV a) ≃ₗ[K] pDerivationSubmodule μ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hscale : nderProdQcSubmodule μ (rrefCaseV a) ≃ₗ[K]
      nderProdQcSubmodule μ (rrefCaseV 1) := by
    have heq1 : rrefCaseV a = !![0, 1, a * 1; 0, 0, a * 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rrefCaseV_def]
    have heq2 : (!![0, 1, (1 : K); 0, (0 : K), 0] : Matrix (Fin 2) (Fin 3) K) =
        rrefCaseV 1 := (rrefCaseV_def 1).symm
    exact (LinearEquiv.ofEq _ _ (congr_arg (nderProdQcSubmodule μ) heq1)).trans
      ((nderProdQcScaleREquiv μ 0 1 1 0 ha).trans
        (LinearEquiv.ofEq _ _ (congr_arg (nderProdQcSubmodule μ) heq2)))
  have hmho : tildeMho (rrefCaseV (1 : K)) = rrefCaseV 0 := by
    have h11 : ((1 : K) + 1) / 2 = 1 := by field_simp [h2]; ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tildeMho_def, rrefCaseV_def, h11]
  have hext : extendedDerivationSubmodule μ (rrefCaseV 0) ≃ₗ[K] pDerivationSubmodule μ :=
    { toFun := fun T ↦ ⟨(T.1.1, T.1.2.2), mem_pDerivationSubmodule_iff.mpr fun x y ↦ by
        rcases mem_extendedDerivationSubmodule_iff.mp T.2 with ⟨h0, _, hderiv⟩
        have hB : T.1.2.1 = 0 := by simpa [rrefCaseV_def] using h0
        have hyx := hderiv y x
        rw [hB] at hyx
        have hswap := hμ.apply_eq_swap (A := T.1.1) (B := 0) (C := T.1.2.2) (by simpa using hyx)
        simpa using hswap⟩
      invFun := fun AB ↦ ⟨(AB.1.1, 0, AB.1.2), mem_extendedDerivationSubmodule_iff.mpr <| by
        refine ⟨by simp [rrefCaseV_def], by simp [rrefCaseV_def], fun x y ↦ ?_⟩
        have hxy := hμ.apply_eq_swap (A := AB.1.1) (B := AB.1.2) (C := 0) (by
          simpa using mem_pDerivationSubmodule_iff.mp AB.2 y x)
        simpa using hxy⟩
      map_add' := fun S T ↦ by ext <;> rfl
      map_smul' := fun c T ↦ by ext <;> rfl
      left_inv := fun T ↦ by
        rcases T with ⟨⟨A, B, C⟩, hT⟩
        rcases mem_extendedDerivationSubmodule_iff.mp hT with ⟨h0, _, _⟩
        have hB : B = 0 := by simpa [rrefCaseV_def] using h0
        subst hB
        rfl
      right_inv := fun AB ↦ by ext <;> rfl }
  exact hscale.trans
    ((nderProdQcEquivExtended hμ (rrefCaseV 1)).trans
      ((LinearEquiv.ofEq _ _ (congr_arg (extendedDerivationSubmodule μ) hmho)).trans
        hext))

omit [NeZero (2 : K)] in
/-- **Case VI (`main.tex:319`)**:
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))
\begin{pmatrix} 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix} \simeq
\mathrm{NDer}(\mathfrak{A})$. -/
def nderProdQcCaseVIEquiv (μ : V →ₗ[K] V →ₗ[K] V) :
    nderProdQcSubmodule μ rrefCaseVI ≃ₗ[K] nearlyDerivationSubmodule μ where
  toFun X := ⟨X.1.1, (mem_nderProdQcSubmodule_iff.mp X.2).1⟩
  invFun PQ := ⟨(PQ.1, 0), mem_nderProdQcSubmodule_iff.mpr
    ⟨PQ.2, (quasiCentroidSubmodule μ).zero_mem,
      by simp [rrefCaseVI_def], by simp [rrefCaseVI_def]⟩⟩
  map_add' X Y := by ext <;> rfl
  map_smul' c X := by ext <;> rfl
  left_inv X := by
    rcases X with ⟨⟨⟨P, Q⟩, R⟩, hX⟩
    rcases mem_nderProdQcSubmodule_iff.mp hX with ⟨_, _, h0, _⟩
    have hR : R = 0 := by simpa [rrefCaseVI_def] using h0
    subst hR
    rfl
  right_inv PQ := by ext <;> rfl

omit [NeZero (2 : K)] in
/-- **Case VII (`main.tex:320`)**:
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))0_{2\times 3} \simeq
\mathrm{NDer}(\mathfrak{A}) \times \mathcal{D}(0, 1, -1)(\mathfrak{A})$. -/
def nderProdQcCaseVIIEquiv (μ : V →ₗ[K] V →ₗ[K] V) :
    nderProdQcSubmodule μ rrefCaseVII ≃ₗ[K]
      nearlyDerivationSubmodule μ × alphaBetaGammaDerivationSubmodule μ 0 1 (-1) where
  toFun X := (⟨X.1.1, (mem_nderProdQcSubmodule_iff.mp X.2).1⟩, ⟨X.1.2, by
    rw [← quasiCentroidSubmodule_eq_alphaBetaGamma]
    exact (mem_nderProdQcSubmodule_iff.mp X.2).2.1⟩)
  invFun PQR := ⟨(PQR.1.1, PQR.2.1), mem_nderProdQcSubmodule_iff.mpr
    ⟨PQR.1.2, by
      rw [quasiCentroidSubmodule_eq_alphaBetaGamma]
      exact PQR.2.2,
      by simp [rrefCaseVII_def], by simp [rrefCaseVII_def]⟩⟩
  map_add' X Y := by ext <;> rfl
  map_smul' c X := by ext <;> rfl
  left_inv X := by ext <;> rfl
  right_inv PQR := by ext <;> rfl

/-- **Theorem 2.3 (`main.tex:266-284`)**: Let $(V, \mu)$ be an
anti-commutative (or commutative) algebra over a field $K$ of characteristic $\neq 2$, and let
$\Omega \in \mathrm{M}(2 \times 3, K)$. Then $\mathrm{Der}_{\Omega}(V, \mu)$ is linearly
isomorphic to one of the 11 canonical spaces of extended derivations:
1. $\mathcal{D}(1, 0, 0)(\mathfrak{A})$
2. $\mathcal{D}(0, 1, -1)(\mathfrak{A}) = \mathrm{QC}(\mathfrak{A})$
3. $\mathcal{D}(1, 1, -1)(\mathfrak{A})$
4. $\mathcal{D}(t, 1, 0)(\mathfrak{A})$ for some $t \in K$
5. $\mathcal{D}(t, 1, 1)(\mathfrak{A})$ for some $t \in K$
6. $\mathcal{D}(t, 1, 1)(\mathfrak{A}) \times \mathcal{D}(0, 1, -1)(\mathfrak{A})$ for some
   $t \in K$
7. $\mathcal{D}(1, 0, 0)(\mathfrak{A}) \times \mathcal{D}(0, 1, -1)(\mathfrak{A})$
8. $\mathcal{T}(t)(\mathfrak{A})$ for some $t \in K$
9. $\mathcal{P}(\mathfrak{A})$
10. $\mathrm{NDer}(\mathfrak{A})$
11. $\mathrm{NDer}(\mathfrak{A}) \times \mathcal{D}(0, 1, -1)(\mathfrak{A})$. -/
theorem theoremA_classification {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ)
    (Ω : Matrix (Fin 2) (Fin 3) K) :
    Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ 1 0 0) ∨
    Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ 0 1 (-1)) ∨
    Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ 1 1 (-1)) ∨
    (∃ t : K, Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ t 1 0)) ∨
    (∃ t : K, Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ t 1 1)) ∨
    (∃ t : K, Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ t 1 1 ×
        alphaBetaGammaDerivationSubmodule μ 0 1 (-1))) ∨
    Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ 1 0 0 ×
        alphaBetaGammaDerivationSubmodule μ 0 1 (-1)) ∨
    (∃ t : K, Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
      tDerivationSubmodule μ t)) ∨
    Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
      pDerivationSubmodule μ) ∨
    Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
      nearlyDerivationSubmodule μ) ∨
    Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
      nearlyDerivationSubmodule μ × alphaBetaGammaDerivationSubmodule μ 0 1 (-1)) := by
  have e₀ := extendedEquivNderProdQc hμ Ω
  rcases exists_isRowEquivalent_rref (tildeOmega Ω) with
    ⟨a, b, hI⟩ | ⟨a, hII⟩ | ⟨a, b, hIII⟩ | hIV | ⟨a, hV⟩ | hVI | hVII
  · have e₁ := e₀.trans (LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hI))
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        exact Or.inr (Or.inl ⟨e₁.trans (nderProdQcCaseISub1Equiv μ)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨e₁.trans (nderProdQcCaseISub2Equiv hμ ha)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a / (2 * b), ⟨e₁.trans (nderProdQcCaseISub3Equiv hμ a hb)⟩⟩)))
  · have e₁ := e₀.trans (LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hII))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨-a, ⟨e₁.trans (nderProdQcCaseIIEquiv μ a)⟩⟩))))
  · have e₁ := e₀.trans (LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hIII))
    by_cases hb : b = 0
    · subst hb
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨-a, ⟨e₁.trans (nderProdQcCaseIIISub1Equiv μ a)⟩⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(a + 1) / 2, ⟨e₁.trans (nderProdQcCaseIIISub2Equiv hμ a hb)⟩⟩)))))))
  · have e₁ := e₀.trans (LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hIV))
    exact Or.inl ⟨e₁.trans (nderProdQcCaseIVEquiv μ)⟩
  · have e₁ := e₀.trans (LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hV))
    by_cases ha : a = 0
    · subst ha
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨e₁.trans (nderProdQcCaseVSub1Equiv μ)⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨e₁.trans (nderProdQcCaseVSub2Equiv hμ ha)⟩))))))))
  · have e₁ := e₀.trans (LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hVI))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨e₁.trans (nderProdQcCaseVIEquiv μ)⟩)))))))))
  · have e₁ := e₀.trans (LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hVII))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨e₁.trans (nderProdQcCaseVIIEquiv μ)⟩)))))))))

universe u in
/-- **Theorem 2.3 (uniform across algebras, `main.tex:97, 171-181, 266-284`)**:
For any field $K$ with $\mathrm{char}(K) \neq 2$ and any $\Omega \in \mathrm{M}(2 \times 3, K)$,
there is a single canonical extended-derivation family among the 11 families of Theorem 2.3 (and a
fixed scalar $t \in K$ in the parameterized cases) to which $\mathrm{Der}_{\Omega}(V, \mu)$ is
linearly isomorphic uniformly for every anti-commutative or commutative $K$-algebra $(V, \mu)$. -/
theorem theoremA_classification_uniform (Ω : Matrix (Fin 2) (Fin 3) K) :
    (∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V),
      IsSymmOrSkew μ →
        Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
          alphaBetaGammaDerivationSubmodule μ 1 0 0)) ∨
    (∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V),
      IsSymmOrSkew μ →
        Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
          alphaBetaGammaDerivationSubmodule μ 0 1 (-1))) ∨
    (∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V),
      IsSymmOrSkew μ →
        Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
          alphaBetaGammaDerivationSubmodule μ 1 1 (-1))) ∨
    (∃ t : K, ∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V),
      IsSymmOrSkew μ →
        Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
          alphaBetaGammaDerivationSubmodule μ t 1 0)) ∨
    (∃ t : K, ∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V),
      IsSymmOrSkew μ →
        Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
          alphaBetaGammaDerivationSubmodule μ t 1 1)) ∨
    (∃ t : K, ∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V),
      IsSymmOrSkew μ →
        Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
          alphaBetaGammaDerivationSubmodule μ t 1 1 ×
            alphaBetaGammaDerivationSubmodule μ 0 1 (-1))) ∨
    (∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V),
      IsSymmOrSkew μ →
        Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
          alphaBetaGammaDerivationSubmodule μ 1 0 0 ×
            alphaBetaGammaDerivationSubmodule μ 0 1 (-1))) ∨
    (∃ t : K, ∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V),
      IsSymmOrSkew μ →
        Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
          tDerivationSubmodule μ t)) ∨
    (∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V),
      IsSymmOrSkew μ →
        Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
          pDerivationSubmodule μ)) ∨
    (∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V),
      IsSymmOrSkew μ →
        Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
          nearlyDerivationSubmodule μ)) ∨
    (∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V),
      IsSymmOrSkew μ →
        Nonempty (extendedDerivationSubmodule μ Ω ≃ₗ[K]
          nearlyDerivationSubmodule μ × alphaBetaGammaDerivationSubmodule μ 0 1 (-1))) := by
  rcases exists_isRowEquivalent_rref (tildeOmega Ω) with
    ⟨a, b, hI⟩ | ⟨a, hII⟩ | ⟨a, b, hIII⟩ | hIV | ⟨a, hV⟩ | hVI | hVII
  · by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        exact Or.inr (Or.inl fun W _ _ μ hμ ↦
          ⟨(extendedEquivNderProdQc hμ Ω).trans
            ((LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hI)).trans
              (nderProdQcCaseISub1Equiv μ))⟩)
      · exact Or.inr (Or.inr (Or.inl fun W _ _ μ hμ ↦
          ⟨(extendedEquivNderProdQc hμ Ω).trans
            ((LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hI)).trans
              (nderProdQcCaseISub2Equiv hμ ha))⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a / (2 * b), fun W _ _ μ hμ ↦
        ⟨(extendedEquivNderProdQc hμ Ω).trans
          ((LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hI)).trans
            (nderProdQcCaseISub3Equiv hμ a hb))⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨-a, fun W _ _ μ hμ ↦
      ⟨(extendedEquivNderProdQc hμ Ω).trans
        ((LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hII)).trans
          (nderProdQcCaseIIEquiv μ a))⟩⟩))))
  · by_cases hb : b = 0
    · subst hb
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨-a, fun W _ _ μ hμ ↦
        ⟨(extendedEquivNderProdQc hμ Ω).trans
          ((LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hIII)).trans
            (nderProdQcCaseIIISub1Equiv μ a))⟩⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(a + 1) / 2, fun W _ _ μ hμ ↦
          ⟨(extendedEquivNderProdQc hμ Ω).trans
            ((LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hIII)).trans
              (nderProdQcCaseIIISub2Equiv hμ a hb))⟩⟩)))))))
  · exact Or.inl fun W _ _ μ hμ ↦
      ⟨(extendedEquivNderProdQc hμ Ω).trans
        ((LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hIV)).trans
          (nderProdQcCaseIVEquiv μ))⟩
  · by_cases ha : a = 0
    · subst ha
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun W _ _ μ hμ ↦
        ⟨(extendedEquivNderProdQc hμ Ω).trans
          ((LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hV)).trans
            (nderProdQcCaseVSub1Equiv μ))⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        fun W _ _ μ hμ ↦
          ⟨(extendedEquivNderProdQc hμ Ω).trans
            ((LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hV)).trans
              (nderProdQcCaseVSub2Equiv hμ ha))⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      fun W _ _ μ hμ ↦
        ⟨(extendedEquivNderProdQc hμ Ω).trans
          ((LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hVI)).trans
            (nderProdQcCaseVIEquiv μ))⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      fun W _ _ μ hμ ↦
        ⟨(extendedEquivNderProdQc hμ Ω).trans
          ((LinearEquiv.ofEq _ _ (nderProdQcSubmodule_eq_of_isRowEquivalent μ hVII)).trans
            (nderProdQcCaseVIIEquiv μ))⟩)))))))))

end RrefAndTheoremA

end Papers.arxiv_2402_06924

end
