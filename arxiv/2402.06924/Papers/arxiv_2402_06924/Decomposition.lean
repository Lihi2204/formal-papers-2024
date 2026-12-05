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

public import Mathlib.Tactic.FieldSimp
public import Papers.arxiv_2402_06924.Subspaces

/-!
# Decomposition of Extended Derivations and Reduced Row Echelon Forms

This module formalizes Proposition 2.1, Corollary 2.2, and the reduced row echelon form
reduction of $2 \times 3$ matrices
(Cases I–VII) from Section 2 of Edison Alberto Fernández-Culma, *Extended derivations of algebras*
(`arXiv:2402.06924`):

* **Proposition 2.1 (`main.tex:197-228`)**: For any anti-commutative or
  commutative algebra $(V, \mu)$ over a field $K$ of characteristic $\neq 2$,
  $\mathrm{Der}_{0_{2\times 3}}(\mathfrak{A}) \simeq \mathrm{NDer}(\mathfrak{A}) \times
  \mathrm{QC}(\mathfrak{A})$ via
  $\varphi(A, B, C) = ((A, \frac{1}{2}(B+C)), \frac{1}{2}(B-C))$ and
  $\varphi^{-1}((P, Q), R) = (P, Q+R, Q-R)$.
* **Corollary 2.2 (`main.tex:245-262`)**: Restriction of $\varphi$ and
  $\varphi^{-1}$ yields linear isomorphisms
  $\mathrm{Der}_{\Omega}(\mathfrak{A}) \simeq
  (\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))\widetilde{\Omega}$ and
  $(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))\mho \simeq
  \mathrm{Der}_{\widetilde{\mho}}(\mathfrak{A})$.
* **Cases I–VII reduced row echelon forms (`main.tex:287-321`)**: Every $2 \times 3$ matrix over a
  field $K$ is row-equivalent to one of the seven canonical reduced row echelon form families
  (`rrefCaseI`..`rrefCaseVII`).
-/

public section

namespace Papers.arxiv_2402_06924

variable {K V : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]

section DecompositionAndCorollary

/-- Averaging identity (`main.tex:212-215`): for $(A, B, C) \in \mathrm{Der}_{0_{2\times 3}}
(\mathfrak{A})$ on an anti-commutative or commutative algebra $(V, \mu)$,
$(A, \frac{1}{2}(B + C)) \in \mathrm{NDer}(\mathfrak{A})$. -/
theorem IsSymmOrSkew.average_mem_nearlyDerivationSubmodule {μ : V →ₗ[K] V →ₗ[K] V}
    (hμ : IsSymmOrSkew μ) {A B C : Module.End K V}
    (h : ∀ x y : V, A (μ x y) = μ (B x) y + μ x (C y)) :
    (A, (2⁻¹ : K) • (B + C)) ∈ nearlyDerivationSubmodule μ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [mem_nearlyDerivationSubmodule_iff]
  intro x y
  have h1 : A (μ x y) = μ (B x) y + μ x (C y) := h x y
  have h3 : A (μ x y) = μ (C x) y + μ x (B y) := hμ.apply_eq_swap (h y x)
  dsimp only
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    LinearMap.smul_apply, LinearMap.add_apply]
  calc A (μ x y)
      = (2⁻¹ : K) • ((2 : K) • A (μ x y)) := by
        rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = (2⁻¹ : K) • (A (μ x y) + A (μ x y)) := by rw [two_smul]
    _ = (2⁻¹ : K) • ((μ (B x) y + μ x (C y)) + (μ (C x) y + μ x (B y))) := by
        nth_rw 1 [h1]; rw [h3]
    _ = (2⁻¹ : K) • (μ (B x) y + μ (C x) y) + (2⁻¹ : K) • (μ x (B y) + μ x (C y)) := by
        rw [← smul_add]; congr 1; abel

omit [NeZero (2 : K)] in
/-- Difference identity (`main.tex:216-219`): for $(A, B, C) \in \mathrm{Der}_{0_{2\times 3}}
(\mathfrak{A})$ on an anti-commutative or commutative algebra $(V, \mu)$,
$\frac{1}{2}(B - C) \in \mathrm{QC}(\mathfrak{A})$. -/
theorem IsSymmOrSkew.half_sub_mem_quasiCentroidSubmodule {μ : V →ₗ[K] V →ₗ[K] V}
    (hμ : IsSymmOrSkew μ) {A B C : Module.End K V}
    (h : ∀ x y : V, A (μ x y) = μ (B x) y + μ x (C y)) :
    (2⁻¹ : K) • (B - C) ∈ quasiCentroidSubmodule μ := by
  rw [mem_quasiCentroidSubmodule_iff]
  intro x y
  have h1 : A (μ x y) = μ (B x) y + μ x (C y) := h x y
  have h3 : A (μ x y) = μ (C x) y + μ x (B y) := hμ.apply_eq_swap (h y x)
  have hsub : μ (B x) y - μ (C x) y = μ x (B y) - μ x (C y) := by
    have heq : μ (B x) y + μ x (C y) = μ x (B y) + μ (C x) y := by
      rw [← h1, h3, add_comm]
    exact sub_eq_sub_iff_add_eq_add.mpr heq
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub]
  rw [hsub]

omit [NeZero (2 : K)] in
/-- Inverse reconstruction identity (`main.tex:224-227`): for $((P, Q), R) \in
\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A})$,
$(P, Q + R, Q - R) \in \mathrm{Der}_{0_{2\times 3}}(\mathfrak{A})$. -/
theorem reconstruct_mem_extendedDerivationSubmodule_zero {μ : V →ₗ[K] V →ₗ[K] V}
    {P Q R : Module.End K V} (hPQ : (P, Q) ∈ nearlyDerivationSubmodule μ)
    (hR : R ∈ quasiCentroidSubmodule μ) :
    (P, Q + R, Q - R) ∈ extendedDerivationSubmodule μ 0 := by
  rw [mem_extendedDerivationSubmodule_zero_iff]
  intro x y
  have h1 := mem_nearlyDerivationSubmodule_iff.mp hPQ x y
  have h2 := mem_quasiCentroidSubmodule_iff.mp hR x y
  dsimp only at h1 ⊢
  simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub]
  rw [h1, h2]
  abel

/-- **Proposition 2.1 (`main.tex:197-228`)**: For any anti-commutative
(or commutative) algebra $(V, \mu)$, $\mathrm{Der}_{0_{2\times 3}}(\mathfrak{A})$ is
linearly isomorphic to $\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A})$
via $\varphi(A, B, C) = ((A, \frac{1}{2}(B+C)), \frac{1}{2}(B-C))$ and
$\varphi^{-1}((P, Q), R) = (P, Q+R, Q-R)$. -/
def extendedZeroEquivNderProdQc {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) :
    extendedDerivationSubmodule μ 0 ≃ₗ[K]
      nearlyDerivationSubmodule μ × quasiCentroidSubmodule μ where
  toFun T :=
    (⟨(T.1.1, (2⁻¹ : K) • (T.1.2.1 + T.1.2.2)),
      hμ.average_mem_nearlyDerivationSubmodule (mem_extendedDerivationSubmodule_zero_iff.mp T.2)⟩,
     ⟨(2⁻¹ : K) • (T.1.2.1 - T.1.2.2),
      hμ.half_sub_mem_quasiCentroidSubmodule (mem_extendedDerivationSubmodule_zero_iff.mp T.2)⟩)
  invFun X :=
    ⟨(X.1.1.1, X.1.1.2 + X.2.1, X.1.1.2 - X.2.1),
     reconstruct_mem_extendedDerivationSubmodule_zero X.1.2 X.2.2⟩
  map_add' S T := by
    ext x
    · rfl
    · simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
        LinearMap.smul_apply, LinearMap.add_apply]
      rw [← smul_add]
      congr 1
      abel
    · simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
        LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply]
      rw [← smul_add]
      congr 1
      abel
  map_smul' c T := by
    ext x
    · rfl
    · simp [smul_add, smul_comm (2⁻¹ : K) c]
    · simp [smul_sub, smul_comm (2⁻¹ : K) c]
  left_inv T := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    ext x
    · rfl
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
      calc (2⁻¹ : K) • (T.1.2.1 x + T.1.2.2 x) + (2⁻¹ : K) • (T.1.2.1 x - T.1.2.2 x)
          = (2⁻¹ : K) • ((T.1.2.1 x + T.1.2.2 x) + (T.1.2.1 x - T.1.2.2 x)) :=
            (smul_add _ _ _).symm
        _ = (2⁻¹ : K) • ((2 : K) • T.1.2.1 x) := by rw [two_smul]; congr 1; abel
        _ = T.1.2.1 x := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
      calc (2⁻¹ : K) • (T.1.2.1 x + T.1.2.2 x) - (2⁻¹ : K) • (T.1.2.1 x - T.1.2.2 x)
          = (2⁻¹ : K) • ((T.1.2.1 x + T.1.2.2 x) - (T.1.2.1 x - T.1.2.2 x)) :=
            (smul_sub _ _ _).symm
        _ = (2⁻¹ : K) • ((2 : K) • T.1.2.2 x) := by rw [two_smul]; congr 1; abel
        _ = T.1.2.2 x := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
  right_inv X := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    ext x
    · rfl
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
      calc (2⁻¹ : K) • ((X.1.1.2 x + X.2.1 x) + (X.1.1.2 x - X.2.1 x))
          = (2⁻¹ : K) • ((2 : K) • X.1.1.2 x) := by rw [two_smul]; congr 1; abel
        _ = X.1.1.2 x := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
      calc (2⁻¹ : K) • ((X.1.1.2 x + X.2.1 x) - (X.1.1.2 x - X.2.1 x))
          = (2⁻¹ : K) • ((2 : K) • X.2.1 x) := by rw [two_smul]; congr 1; abel
        _ = X.2.1 x := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- **Corollary 2.2 (`main.tex:247-250`)**: The transformed matrix
$$\widetilde{\Omega} = \begin{pmatrix} a_1 & a_2 + a_3 & a_2 - a_3 \\
a_4 & a_5 + a_6 & a_5 - a_6 \end{pmatrix}.$$ -/
def tildeOmega (Ω : Matrix (Fin 2) (Fin 3) K) : Matrix (Fin 2) (Fin 3) K :=
  !![Ω 0 0, Ω 0 1 + Ω 0 2, Ω 0 1 - Ω 0 2;
     Ω 1 0, Ω 1 1 + Ω 1 2, Ω 1 1 - Ω 1 2]

/-- **Corollary 2.2 (`main.tex:251-254`)**: The inverse transformed matrix
$$\widetilde{\mho} = \begin{pmatrix} b_1 & (b_2 + b_3)/2 & (b_2 - b_3)/2 \\
b_4 & (b_5 + b_6)/2 & (b_5 - b_6)/2 \end{pmatrix}.$$ -/
def tildeMho (℧ : Matrix (Fin 2) (Fin 3) K) : Matrix (Fin 2) (Fin 3) K :=
  !![℧ 0 0, (℧ 0 1 + ℧ 0 2) / 2, (℧ 0 1 - ℧ 0 2) / 2;
     ℧ 1 0, (℧ 1 1 + ℧ 1 2) / 2, (℧ 1 1 - ℧ 1 2) / 2]

omit [NeZero (2 : K)] in
theorem tildeMho_def (℧ : Matrix (Fin 2) (Fin 3) K) :
    tildeMho ℧ =
      !![℧ 0 0, (℧ 0 1 + ℧ 0 2) / 2, (℧ 0 1 - ℧ 0 2) / 2;
         ℧ 1 0, (℧ 1 1 + ℧ 1 2) / 2, (℧ 1 1 - ℧ 1 2) / 2] := by rfl

@[simp]
theorem tildeOmega_tildeMho (℧ : Matrix (Fin 2) (Fin 3) K) :
    tildeOmega (tildeMho ℧) = ℧ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hc1 : ∀ a b : K, (a + b) / 2 + (a - b) / 2 = a := fun a b ↦ by
    field_simp [h2]; ring
  have hc2 : ∀ a b : K, (a + b) / 2 - (a - b) / 2 = b := fun a b ↦ by
    field_simp [h2]; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tildeOmega, tildeMho, hc1, hc2]

@[simp]
theorem tildeMho_tildeOmega (Ω : Matrix (Fin 2) (Fin 3) K) :
    tildeMho (tildeOmega Ω) = Ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tildeOmega, tildeMho]

private theorem row_tildeOmega_eq (Ω : Matrix (Fin 2) (Fin 3) K) (A B C : Module.End K V)
    (i : Fin 2) :
    (tildeOmega Ω) i 0 • A + (tildeOmega Ω) i 1 • ((2⁻¹ : K) • (B + C)) +
      (tildeOmega Ω) i 2 • ((2⁻¹ : K) • (B - C)) =
    Ω i 0 • A + Ω i 1 • B + Ω i 2 • C := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hc1 : ∀ a b : K, (a + b) * 2⁻¹ + (a - b) * 2⁻¹ = a := fun a b ↦ by
    field_simp [h2]; ring
  have hc2 : ∀ a b : K, (a + b) * 2⁻¹ - (a - b) * 2⁻¹ = b := fun a b ↦ by
    field_simp [h2]; ring
  ext x
  fin_cases i
  · simp only [tildeOmega, Fin.zero_eta, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply]
    calc Ω 0 0 • A x + (Ω 0 1 + Ω 0 2) • (2⁻¹ : K) • (B x + C x) +
           (Ω 0 1 - Ω 0 2) • (2⁻¹ : K) • (B x - C x)
        = Ω 0 0 • A x + ((Ω 0 1 + Ω 0 2) * 2⁻¹ + (Ω 0 1 - Ω 0 2) * 2⁻¹) • B x +
          ((Ω 0 1 + Ω 0 2) * 2⁻¹ - (Ω 0 1 - Ω 0 2) * 2⁻¹) • C x := by
          simp only [add_smul, sub_smul, mul_smul, smul_add, smul_sub]; abel
      _ = Ω 0 0 • A x + Ω 0 1 • B x + Ω 0 2 • C x := by rw [hc1, hc2]
  · simp only [tildeOmega, Fin.mk_one, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply]
    calc Ω 1 0 • A x + (Ω 1 1 + Ω 1 2) • (2⁻¹ : K) • (B x + C x) +
           (Ω 1 1 - Ω 1 2) • (2⁻¹ : K) • (B x - C x)
        = Ω 1 0 • A x + ((Ω 1 1 + Ω 1 2) * 2⁻¹ + (Ω 1 1 - Ω 1 2) * 2⁻¹) • B x +
          ((Ω 1 1 + Ω 1 2) * 2⁻¹ - (Ω 1 1 - Ω 1 2) * 2⁻¹) • C x := by
          simp only [add_smul, sub_smul, mul_smul, smul_add, smul_sub]; abel
      _ = Ω 1 0 • A x + Ω 1 1 • B x + Ω 1 2 • C x := by rw [hc1, hc2]

private theorem row_tildeMho_eq (℧ : Matrix (Fin 2) (Fin 3) K) (P Q R : Module.End K V)
    (i : Fin 2) :
    (tildeMho ℧) i 0 • P + (tildeMho ℧) i 1 • (Q + R) + (tildeMho ℧) i 2 • (Q - R) =
    ℧ i 0 • P + ℧ i 1 • Q + ℧ i 2 • R := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hc1 : ∀ a b : K, (a + b) / 2 + (a - b) / 2 = a := fun a b ↦ by
    field_simp [h2]; ring
  have hc2 : ∀ a b : K, (a + b) / 2 - (a - b) / 2 = b := fun a b ↦ by
    field_simp [h2]; ring
  ext x
  fin_cases i
  · simp only [tildeMho, Fin.zero_eta, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply]
    calc ℧ 0 0 • P x + ((℧ 0 1 + ℧ 0 2) / 2) • (Q x + R x) +
           ((℧ 0 1 - ℧ 0 2) / 2) • (Q x - R x)
        = ℧ 0 0 • P x + ((℧ 0 1 + ℧ 0 2) / 2 + (℧ 0 1 - ℧ 0 2) / 2) • Q x +
          ((℧ 0 1 + ℧ 0 2) / 2 - (℧ 0 1 - ℧ 0 2) / 2) • R x := by
          simp only [add_smul, sub_smul, smul_add, smul_sub]; abel
      _ = ℧ 0 0 • P x + ℧ 0 1 • Q x + ℧ 0 2 • R x := by rw [hc1, hc2]
  · simp only [tildeMho, Fin.mk_one, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply]
    calc ℧ 1 0 • P x + ((℧ 1 1 + ℧ 1 2) / 2) • (Q x + R x) +
           ((℧ 1 1 - ℧ 1 2) / 2) • (Q x - R x)
        = ℧ 1 0 • P x + ((℧ 1 1 + ℧ 1 2) / 2 + (℧ 1 1 - ℧ 1 2) / 2) • Q x +
          ((℧ 1 1 + ℧ 1 2) / 2 - (℧ 1 1 - ℧ 1 2) / 2) • R x := by
          simp only [add_smul, sub_smul, smul_add, smul_sub]; abel
      _ = ℧ 1 0 • P x + ℧ 1 1 • Q x + ℧ 1 2 • R x := by rw [hc1, hc2]

/-- **Corollary 2.2 (`main.tex:245-250`)**: For any anti-commutative (or
commutative) algebra $(V, \mu)$ and $\Omega \in \mathrm{M}(2 \times 3, K)$,
$\mathrm{Der}_{\Omega}(\mathfrak{A})$ is linearly isomorphic to
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))\widetilde{\Omega}$. -/
def extendedEquivNderProdQc {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ)
    (Ω : Matrix (Fin 2) (Fin 3) K) :
    extendedDerivationSubmodule μ Ω ≃ₗ[K] nderProdQcSubmodule μ (tildeOmega Ω) where
  toFun T := ⟨((T.1.1, (2⁻¹ : K) • (T.1.2.1 + T.1.2.2)), (2⁻¹ : K) • (T.1.2.1 - T.1.2.2)),
    mem_nderProdQcSubmodule_iff.mpr <| by
      rcases mem_extendedDerivationSubmodule_iff.mp T.2 with ⟨h0, h1, hderiv⟩
      refine ⟨hμ.average_mem_nearlyDerivationSubmodule hderiv,
              hμ.half_sub_mem_quasiCentroidSubmodule hderiv, ?_, ?_⟩
      · rw [row_tildeOmega_eq Ω T.1.1 T.1.2.1 T.1.2.2 0, h0]
      · rw [row_tildeOmega_eq Ω T.1.1 T.1.2.1 T.1.2.2 1, h1]⟩
  invFun X := ⟨(X.1.1.1, X.1.1.2 + X.1.2, X.1.1.2 - X.1.2),
    mem_extendedDerivationSubmodule_iff.mpr <| by
      rcases mem_nderProdQcSubmodule_iff.mp X.2 with ⟨hN, hQ, h0, h1⟩
      refine ⟨?_, ?_, mem_extendedDerivationSubmodule_zero_iff.mp
        (reconstruct_mem_extendedDerivationSubmodule_zero hN hQ)⟩
      · have hr := row_tildeMho_eq (tildeOmega Ω) X.1.1.1 X.1.1.2 X.1.2 0
        rw [tildeMho_tildeOmega] at hr
        rw [hr, h0]
      · have hr := row_tildeMho_eq (tildeOmega Ω) X.1.1.1 X.1.1.2 X.1.2 1
        rw [tildeMho_tildeOmega] at hr
        rw [hr, h1]⟩
  map_add' S T := by
    ext x
    · rfl
    · simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
        LinearMap.smul_apply, LinearMap.add_apply]
      rw [← smul_add]; congr 1; abel
    · simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
        LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply]
      rw [← smul_add]; congr 1; abel
  map_smul' c T := by
    ext x
    · rfl
    · simp [smul_add, smul_comm (2⁻¹ : K) c]
    · simp [smul_sub, smul_comm (2⁻¹ : K) c]
  left_inv T := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    ext x
    · rfl
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
      calc (2⁻¹ : K) • (T.1.2.1 x + T.1.2.2 x) + (2⁻¹ : K) • (T.1.2.1 x - T.1.2.2 x)
          = (2⁻¹ : K) • ((T.1.2.1 x + T.1.2.2 x) + (T.1.2.1 x - T.1.2.2 x)) :=
            (smul_add _ _ _).symm
        _ = (2⁻¹ : K) • ((2 : K) • T.1.2.1 x) := by rw [two_smul]; congr 1; abel
        _ = T.1.2.1 x := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
      calc (2⁻¹ : K) • (T.1.2.1 x + T.1.2.2 x) - (2⁻¹ : K) • (T.1.2.1 x - T.1.2.2 x)
          = (2⁻¹ : K) • ((T.1.2.1 x + T.1.2.2 x) - (T.1.2.1 x - T.1.2.2 x)) :=
            (smul_sub _ _ _).symm
        _ = (2⁻¹ : K) • ((2 : K) • T.1.2.2 x) := by rw [two_smul]; congr 1; abel
        _ = T.1.2.2 x := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
  right_inv X := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    ext x
    · rfl
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
      calc (2⁻¹ : K) • ((X.1.1.2 x + X.1.2 x) + (X.1.1.2 x - X.1.2 x))
          = (2⁻¹ : K) • ((2 : K) • X.1.1.2 x) := by rw [two_smul]; congr 1; abel
        _ = X.1.1.2 x := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
      calc (2⁻¹ : K) • ((X.1.1.2 x + X.1.2 x) - (X.1.1.2 x - X.1.2 x))
          = (2⁻¹ : K) • ((2 : K) • X.1.2 x) := by rw [two_smul]; congr 1; abel
        _ = X.1.2 x := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- **Corollary 2.2 (`main.tex:251-255`)**: For any anti-commutative (or
commutative) algebra $(V, \mu)$ and $\mho \in \mathrm{M}(2 \times 3, K)$,
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))\mho$ is linearly
isomorphic to $\mathrm{Der}_{\widetilde{\mho}}(\mathfrak{A})$. -/
def nderProdQcEquivExtended {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ)
    (℧ : Matrix (Fin 2) (Fin 3) K) :
    nderProdQcSubmodule μ ℧ ≃ₗ[K] extendedDerivationSubmodule μ (tildeMho ℧) :=
  (LinearEquiv.ofEq _ _ (congr_arg (nderProdQcSubmodule μ) (tildeOmega_tildeMho ℧))).symm.trans
    (extendedEquivNderProdQc hμ (tildeMho ℧)).symm

end DecompositionAndCorollary

section Rref

/-- **Case I (`main.tex:290`)**: Reduced row echelon form
$\begin{pmatrix} 1 & 0 & a \\ 0 & 1 & b \end{pmatrix}$. -/
def rrefCaseI (a b : K) : Matrix (Fin 2) (Fin 3) K :=
  !![1, 0, a; 0, 1, b]

/-- **Case II (`main.tex:299`)**: Reduced row echelon form
$\begin{pmatrix} 1 & a & 0 \\ 0 & 0 & 1 \end{pmatrix}$. -/
def rrefCaseII (a : K) : Matrix (Fin 2) (Fin 3) K :=
  !![1, a, 0; 0, 0, 1]

/-- **Case III (`main.tex:301`)**: Reduced row echelon form
$\begin{pmatrix} 1 & a & b \\ 0 & 0 & 0 \end{pmatrix}$. -/
def rrefCaseIII (a b : K) : Matrix (Fin 2) (Fin 3) K :=
  !![1, a, b; 0, 0, 0]

/-- **Case IV (`main.tex:310`)**: Reduced row echelon form
$\begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$. -/
def rrefCaseIV : Matrix (Fin 2) (Fin 3) K :=
  !![0, 1, 0; 0, 0, 1]

/-- **Case V (`main.tex:311`)**: Reduced row echelon form
$\begin{pmatrix} 0 & 1 & a \\ 0 & 0 & 0 \end{pmatrix}$. -/
def rrefCaseV (a : K) : Matrix (Fin 2) (Fin 3) K :=
  !![0, 1, a; 0, 0, 0]

/-- **Case VI (`main.tex:319`)**: Reduced row echelon form
$\begin{pmatrix} 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix}$. -/
def rrefCaseVI : Matrix (Fin 2) (Fin 3) K :=
  !![0, 0, 1; 0, 0, 0]

/-- **Case VII (`main.tex:320`)**: Zero matrix $0_{2\times 3}$. -/
def rrefCaseVII : Matrix (Fin 2) (Fin 3) K :=
  0

omit [NeZero (2 : K)] in
theorem rrefCaseI_def (a b : K) :
    rrefCaseI a b = !![1, 0, a; 0, 1, b] := by rfl

omit [NeZero (2 : K)] in
theorem rrefCaseII_def (a : K) :
    rrefCaseII a = !![1, a, 0; 0, 0, 1] := by rfl

omit [NeZero (2 : K)] in
theorem rrefCaseIII_def (a b : K) :
    rrefCaseIII a b = !![1, a, b; 0, 0, 0] := by rfl

omit [NeZero (2 : K)] in
theorem rrefCaseIV_def :
    (rrefCaseIV : Matrix (Fin 2) (Fin 3) K) = !![0, 1, 0; 0, 0, 1] := by rfl

omit [NeZero (2 : K)] in
theorem rrefCaseV_def (a : K) :
    rrefCaseV a = !![0, 1, a; 0, 0, 0] := by rfl

omit [NeZero (2 : K)] in
theorem rrefCaseVI_def :
    (rrefCaseVI : Matrix (Fin 2) (Fin 3) K) = !![0, 0, 1; 0, 0, 0] := by rfl

omit [NeZero (2 : K)] in
theorem rrefCaseVII_def :
    (rrefCaseVII : Matrix (Fin 2) (Fin 3) K) = 0 := by rfl

omit [NeZero (2 : K)] in
private theorem isUnit_twoByTwo {a b c d : K} (h : a * d - b * c ≠ 0) :
    IsUnit (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K) := by
  let P : Matrix (Fin 2) (Fin 2) K := !![a, b; c, d]
  let Q : Matrix (Fin 2) (Fin 2) K :=
    !![d / (a * d - b * c), -b / (a * d - b * c);
       -c / (a * d - b * c), a / (a * d - b * c)]
  have h1 : a * (d / (a * d - b * c)) + b * (-c / (a * d - b * c)) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]; ring
  have h2 : a * (-b / (a * d - b * c)) + b * (a / (a * d - b * c)) = 0 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_zero_iff]; left; ring
  have h3 : c * (d / (a * d - b * c)) + d * (-c / (a * d - b * c)) = 0 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_zero_iff]; left; ring
  have h4 : c * (-b / (a * d - b * c)) + d * (a / (a * d - b * c)) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]; ring
  have h5 : d / (a * d - b * c) * a + -b / (a * d - b * c) * c = 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]; ring
  have h6 : d / (a * d - b * c) * b + -b / (a * d - b * c) * d = 0 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]; left; ring
  have h7 : -c / (a * d - b * c) * a + a / (a * d - b * c) * c = 0 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]; left; ring
  have h8 : -c / (a * d - b * c) * b + a / (a * d - b * c) * d = 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]; ring
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, h5, h6, h7, h8]
  exact ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩

omit [NeZero (2 : K)] in
private theorem isRowEquivalent_swapRows (M : Matrix (Fin 2) (Fin 3) K) :
    IsRowEquivalent M !![M 1 0, M 1 1, M 1 2; M 0 0, M 0 1, M 0 2] := by
  rw [isRowEquivalent_iff]
  refine ⟨!![0, 1; 1, 0], isUnit_twoByTwo (by norm_num), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

omit [NeZero (2 : K)] in
private theorem isRowEquivalent_elim_row0 (M : Matrix (Fin 2) (Fin 3) K) {c : K} (hc : c ≠ 0)
    (d : K) :
    IsRowEquivalent M
      !![c⁻¹ * M 0 0, c⁻¹ * M 0 1, c⁻¹ * M 0 2;
         M 1 0 - d * (c⁻¹ * M 0 0), M 1 1 - d * (c⁻¹ * M 0 1), M 1 2 - d * (c⁻¹ * M 0 2)] := by
  rw [isRowEquivalent_iff]
  have hdet : c⁻¹ * (1 : K) - 0 * (-d * c⁻¹) ≠ 0 := by simp [hc]
  refine ⟨!![c⁻¹, 0; -d * c⁻¹, 1], isUnit_twoByTwo hdet, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [NeZero (2 : K)] in
private theorem isRowEquivalent_elim_row1 (M : Matrix (Fin 2) (Fin 3) K) {c : K} (hc : c ≠ 0)
    (d : K) :
    IsRowEquivalent M
      !![M 0 0 - d * (c⁻¹ * M 1 0), M 0 1 - d * (c⁻¹ * M 1 1), M 0 2 - d * (c⁻¹ * M 1 2);
         c⁻¹ * M 1 0, c⁻¹ * M 1 1, c⁻¹ * M 1 2] := by
  rw [isRowEquivalent_iff]
  have hdet : (1 : K) * c⁻¹ - (-d * c⁻¹) * 0 ≠ 0 := by simp [hc]
  refine ⟨!![1, -d * c⁻¹; 0, c⁻¹], isUnit_twoByTwo hdet, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [NeZero (2 : K)] in
private theorem exists_isRowEquivalent_rref_of_lead0 (M : Matrix (Fin 2) (Fin 3) K)
    (h00 : M 0 0 ≠ 0) :
    (∃ a b : K, IsRowEquivalent M (rrefCaseI a b)) ∨
    (∃ a : K, IsRowEquivalent M (rrefCaseII a)) ∨
    (∃ a b : K, IsRowEquivalent M (rrefCaseIII a b)) := by
  have hstep1 := isRowEquivalent_elim_row0 M h00 (M 1 0)
  set N : Matrix (Fin 2) (Fin 3) K :=
    !![(M 0 0)⁻¹ * M 0 0, (M 0 0)⁻¹ * M 0 1, (M 0 0)⁻¹ * M 0 2;
       M 1 0 - M 1 0 * ((M 0 0)⁻¹ * M 0 0),
       M 1 1 - M 1 0 * ((M 0 0)⁻¹ * M 0 1),
       M 1 2 - M 1 0 * ((M 0 0)⁻¹ * M 0 2)]
  have hN00 : N 0 0 = 1 := inv_mul_cancel₀ h00
  have hN10 : N 1 0 = 0 := by
    change M 1 0 - M 1 0 * ((M 0 0)⁻¹ * M 0 0) = 0
    rw [inv_mul_cancel₀ h00, mul_one, sub_self]
  by_cases hN11 : N 1 1 ≠ 0
  · left
    refine ⟨N 0 2 - N 0 1 * ((N 1 1)⁻¹ * N 1 2), (N 1 1)⁻¹ * N 1 2, hstep1.trans ?_⟩
    have hstep2 := isRowEquivalent_elim_row1 N hN11 (N 0 1)
    have heq : !![N 0 0 - N 0 1 * ((N 1 1)⁻¹ * N 1 0),
                  N 0 1 - N 0 1 * ((N 1 1)⁻¹ * N 1 1),
                  N 0 2 - N 0 1 * ((N 1 1)⁻¹ * N 1 2);
                  (N 1 1)⁻¹ * N 1 0, (N 1 1)⁻¹ * N 1 1, (N 1 1)⁻¹ * N 1 2] =
        rrefCaseI (N 0 2 - N 0 1 * ((N 1 1)⁻¹ * N 1 2)) ((N 1 1)⁻¹ * N 1 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rrefCaseI, hN00, hN10, inv_mul_cancel₀ hN11]
    rw [← heq]
    exact hstep2
  · have hN11 : N 1 1 = 0 := Classical.not_not.mp hN11
    by_cases hN12 : N 1 2 ≠ 0
    · right; left
      refine ⟨N 0 1, hstep1.trans ?_⟩
      have hstep2 := isRowEquivalent_elim_row1 N hN12 (N 0 2)
      have heq : !![N 0 0 - N 0 2 * ((N 1 2)⁻¹ * N 1 0),
                    N 0 1 - N 0 2 * ((N 1 2)⁻¹ * N 1 1),
                    N 0 2 - N 0 2 * ((N 1 2)⁻¹ * N 1 2);
                    (N 1 2)⁻¹ * N 1 0, (N 1 2)⁻¹ * N 1 1, (N 1 2)⁻¹ * N 1 2] =
          rrefCaseII (N 0 1) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rrefCaseII, hN00, hN10, hN11, inv_mul_cancel₀ hN12]
      rw [← heq]
      exact hstep2
    · have hN12 : N 1 2 = 0 := Classical.not_not.mp hN12
      right; right
      refine ⟨N 0 1, N 0 2, hstep1.trans ?_⟩
      have heq : N = rrefCaseIII (N 0 1) (N 0 2) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rrefCaseIII, hN00, hN10, hN11, hN12]
      rw [heq]
      exact isRowEquivalent_refl _

omit [NeZero (2 : K)] in
private theorem exists_isRowEquivalent_rref_of_col0_zero_lead1 (M : Matrix (Fin 2) (Fin 3) K)
    (h00 : M 0 0 = 0) (h10 : M 1 0 = 0) (h01 : M 0 1 ≠ 0) :
    IsRowEquivalent M rrefCaseIV ∨
    (∃ a : K, IsRowEquivalent M (rrefCaseV a)) := by
  have hstep1 := isRowEquivalent_elim_row0 M h01 (M 1 1)
  set N : Matrix (Fin 2) (Fin 3) K :=
    !![(M 0 1)⁻¹ * M 0 0, (M 0 1)⁻¹ * M 0 1, (M 0 1)⁻¹ * M 0 2;
       M 1 0 - M 1 1 * ((M 0 1)⁻¹ * M 0 0),
       M 1 1 - M 1 1 * ((M 0 1)⁻¹ * M 0 1),
       M 1 2 - M 1 1 * ((M 0 1)⁻¹ * M 0 2)]
  have hN00 : N 0 0 = 0 := by simp [N, h00]
  have hN10 : N 1 0 = 0 := by simp [N, h00, h10]
  have hN01 : N 0 1 = 1 := inv_mul_cancel₀ h01
  have hN11 : N 1 1 = 0 := by
    change M 1 1 - M 1 1 * ((M 0 1)⁻¹ * M 0 1) = 0
    rw [inv_mul_cancel₀ h01, mul_one, sub_self]
  by_cases hN12 : N 1 2 ≠ 0
  · left
    refine hstep1.trans ?_
    have hstep2 := isRowEquivalent_elim_row1 N hN12 (N 0 2)
    have heq : !![N 0 0 - N 0 2 * ((N 1 2)⁻¹ * N 1 0),
                  N 0 1 - N 0 2 * ((N 1 2)⁻¹ * N 1 1),
                  N 0 2 - N 0 2 * ((N 1 2)⁻¹ * N 1 2);
                  (N 1 2)⁻¹ * N 1 0, (N 1 2)⁻¹ * N 1 1, (N 1 2)⁻¹ * N 1 2] =
        rrefCaseIV := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rrefCaseIV, hN00, hN10, hN01, hN11, inv_mul_cancel₀ hN12]
    rw [← heq]
    exact hstep2
  · have hN12 : N 1 2 = 0 := Classical.not_not.mp hN12
    right
    refine ⟨N 0 2, hstep1.trans ?_⟩
    have heq : N = rrefCaseV (N 0 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rrefCaseV, hN00, hN10, hN01, hN11, hN12]
    rw [heq]
    exact isRowEquivalent_refl _

omit [NeZero (2 : K)] in
/-- Every matrix $M \in \mathrm{M}(2 \times 3, K)$ is row-equivalent to one of the seven
reduced row echelon form families (Cases I–VII, `main.tex:287-321`). -/
theorem exists_isRowEquivalent_rref (M : Matrix (Fin 2) (Fin 3) K) :
    (∃ a b : K, IsRowEquivalent M (rrefCaseI a b)) ∨
    (∃ a : K, IsRowEquivalent M (rrefCaseII a)) ∨
    (∃ a b : K, IsRowEquivalent M (rrefCaseIII a b)) ∨
    IsRowEquivalent M rrefCaseIV ∨
    (∃ a : K, IsRowEquivalent M (rrefCaseV a)) ∨
    IsRowEquivalent M rrefCaseVI ∨
    IsRowEquivalent M rrefCaseVII := by
  by_cases hM00 : M 0 0 ≠ 0
  · rcases exists_isRowEquivalent_rref_of_lead0 M hM00 with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
  · have hM00 : M 0 0 = 0 := Classical.not_not.mp hM00
    by_cases hM10 : M 1 0 ≠ 0
    · have hswap := isRowEquivalent_swapRows M
      rcases exists_isRowEquivalent_rref_of_lead0
        !![M 1 0, M 1 1, M 1 2; M 0 0, M 0 1, M 0 2] hM10 with
        ⟨a, b, h1⟩ | ⟨a, h2⟩ | ⟨a, b, h3⟩
      · exact Or.inl ⟨a, b, hswap.trans h1⟩
      · exact Or.inr (Or.inl ⟨a, hswap.trans h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a, b, hswap.trans h3⟩))
    · have hM10 : M 1 0 = 0 := Classical.not_not.mp hM10
      by_cases hM01 : M 0 1 ≠ 0
      · rcases exists_isRowEquivalent_rref_of_col0_zero_lead1 M hM00 hM10 hM01 with h4 | h5
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      · have hM01 : M 0 1 = 0 := Classical.not_not.mp hM01
        by_cases hM11 : M 1 1 ≠ 0
        · have hswap := isRowEquivalent_swapRows M
          rcases exists_isRowEquivalent_rref_of_col0_zero_lead1
            !![M 1 0, M 1 1, M 1 2; M 0 0, M 0 1, M 0 2] hM10 hM00 hM11 with
            h4 | ⟨a, h5⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hswap.trans h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hswap.trans h5⟩))))
        · have hM11 : M 1 1 = 0 := Classical.not_not.mp hM11
          by_cases hM02 : M 0 2 ≠ 0
          · right; right; right; right; right; left
            refine (isRowEquivalent_elim_row0 M hM02 (M 1 2)).trans ?_
            have heq : !![(M 0 2)⁻¹ * M 0 0, (M 0 2)⁻¹ * M 0 1, (M 0 2)⁻¹ * M 0 2;
                          M 1 0 - M 1 2 * ((M 0 2)⁻¹ * M 0 0),
                          M 1 1 - M 1 2 * ((M 0 2)⁻¹ * M 0 1),
                          M 1 2 - M 1 2 * ((M 0 2)⁻¹ * M 0 2)] = rrefCaseVI := by
              ext i j
              fin_cases i <;> fin_cases j <;>
                simp [rrefCaseVI, hM00, hM10, hM01, hM11, inv_mul_cancel₀ hM02]
            rw [heq]
            exact isRowEquivalent_refl _
          · have hM02 : M 0 2 = 0 := Classical.not_not.mp hM02
            by_cases hM12 : M 1 2 ≠ 0
            · right; right; right; right; right; left
              have hswap := isRowEquivalent_swapRows M
              set N : Matrix (Fin 2) (Fin 3) K := !![M 1 0, M 1 1, M 1 2; M 0 0, M 0 1, M 0 2]
              have hN02 : N 0 2 ≠ 0 := hM12
              refine hswap.trans ((isRowEquivalent_elim_row0 N hN02 (N 1 2)).trans ?_)
              have heq : !![(N 0 2)⁻¹ * N 0 0, (N 0 2)⁻¹ * N 0 1, (N 0 2)⁻¹ * N 0 2;
                            N 1 0 - N 1 2 * ((N 0 2)⁻¹ * N 0 0),
                            N 1 1 - N 1 2 * ((N 0 2)⁻¹ * N 0 1),
                            N 1 2 - N 1 2 * ((N 0 2)⁻¹ * N 0 2)] = rrefCaseVI := by
                ext i j
                fin_cases i <;> fin_cases j <;>
                  simp [N, rrefCaseVI, hM00, hM10, hM01, hM11, hM02, inv_mul_cancel₀ hM12]
              rw [heq]
              exact isRowEquivalent_refl _
            · have hM12 : M 1 2 = 0 := Classical.not_not.mp hM12
              right; right; right; right; right; right
              have heq : M = rrefCaseVII := by
                ext i j
                fin_cases i <;> fin_cases j <;>
                  simp [rrefCaseVII, hM00, hM10, hM01, hM11, hM02, hM12]
              rw [heq]
              exact isRowEquivalent_refl _

end Rref

end Papers.arxiv_2402_06924
