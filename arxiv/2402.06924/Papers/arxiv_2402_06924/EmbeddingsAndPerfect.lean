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

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2402_06924.Classification
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Module

/-!
# Diagram Embeddings, Theorem 2.4, Perfect-Algebra Isomorphisms, and Generalized Derivations

This module formalizes the second half of Section 2 of Edison Alberto Fernández-Culma, *Extended
derivations of algebras* (`arXiv:2402.06924`):
* **Diagram embeddings**: Canonical inclusions, injective linear maps $\varphi_1, \dots, \varphi_8$,
  and canonical embeddings into $\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A})$.
* **Theorem 2.4**: For $\mathrm{QC} = \mathrm{C}$ and
  $t \neq -\frac{1}{2}$, $\mathcal{T}(t)(\mathfrak{A}) \simeq
  \mathcal{D}(1 - 2t, 1, 1)(\mathfrak{A}) \times \mathrm{C}(\mathfrak{A})$.
* **Remark 2.2**: Counterexample on $(\mathbb{Q}, 0)$, sharp repair for $\mu \neq 0$, and
  $\mathrm{Der}(\mathfrak{A}) \cap \mathrm{C}(\mathfrak{A}) = \{0\}$ for centerless or perfect
  algebras.
* **Propositions 2.5, 2.7, 2.8, 2.9 & Corollary 2.6**: Vanishing results and isomorphisms for
  perfect algebras.
* **Remark 2.3**: Generalized extended derivations for $k$-tuples of triples and $k = 1$ recovery.
-/

public section

namespace Papers.arxiv_2402_06924

section Helpers
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {μ : V →ₗ[K] V →ₗ[K] V}

private theorem IsSymmOrSkew.apply_right_of_mem_centroid (hμ : IsSymmOrSkew μ)
    {M : Module.End K V} (hM : M ∈ centroidSubmodule μ) (x y : V) :
    M (μ x y) = μ x (M y) := by
  rw [centroidSubmodule_def] at hM
  simpa using hμ.apply_right_of_mem_alphaBetaGamma_one_zero hM x y

private theorem IsSymmOrSkew.apply_right_of_mem_pDerivation (hμ : IsSymmOrSkew μ)
    {AB : Module.End K V × Module.End K V} (hAB : AB ∈ pDerivationSubmodule μ) (x y : V) :
    AB.1 (μ x y) = μ x (AB.2 y) := by
  simpa using hμ.apply_eq_swap (A := AB.1) (B := AB.2) (C := 0)
    (by simpa using mem_pDerivationSubmodule_iff.mp hAB y x)

end Helpers

section DiagramEmbeddingsCharFree
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Symmetry $\mathcal{D}(1, -1, 1)(\mathfrak{A}) = \mathcal{D}(1, 1, -1)(\mathfrak{A})$. -/
theorem IsSymmOrSkew.alphaBetaGamma_one_neg_one_one_eq {μ : V →ₗ[K] V →ₗ[K] V}
    (hμ : IsSymmOrSkew μ) :
    alphaBetaGammaDerivationSubmodule μ 1 (-1) 1 =
      alphaBetaGammaDerivationSubmodule μ 1 1 (-1) := by
  ext D
  simp only [mem_alphaBetaGammaDerivationSubmodule_iff, one_smul, neg_one_smul]
  constructor <;> intro h x y
  · simpa [LinearMap.neg_apply, map_neg] using hμ.apply_eq_swap (A := D) (B := -D) (C := D)
      (by simpa [LinearMap.neg_apply, map_neg] using h y x)
  · simpa [LinearMap.neg_apply, map_neg] using hμ.apply_eq_swap (A := D) (B := D) (C := -D)
      (by simpa [LinearMap.neg_apply, map_neg] using h y x)

/-- Inclusion $\mathcal{D}(t, 1, 0)(\mathfrak{A}) \subseteq \mathcal{D}(2t, 1, 1)(\mathfrak{A})$. -/
theorem IsSymmOrSkew.alphaBetaGamma_one_zero_le_two {μ : V →ₗ[K] V →ₗ[K] V}
    (hμ : IsSymmOrSkew μ) (t : K) :
    alphaBetaGammaDerivationSubmodule μ t 1 0 ≤
      alphaBetaGammaDerivationSubmodule μ (2 * t) 1 1 := fun M hM ↦
  mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ by
    have hL : t • M (μ x y) = μ (M x) y := by
      simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp hM x y
    have hR := hμ.apply_right_of_mem_alphaBetaGamma_one_zero hM x y
    rw [one_smul, one_smul, ← hL, ← hR, mul_smul, two_smul]

/-- The linear map $\varphi_1(D) = ((1 - 2s)D, D, D)$ from $\mathcal{D}(1 - 2s, 1, 1)$ to
$\mathcal{T}(s)$. -/
def phi1 (μ : V →ₗ[K] V →ₗ[K] V) (s : K) :
    alphaBetaGammaDerivationSubmodule μ (1 - 2 * s) 1 1 →ₗ[K] tDerivationSubmodule μ s where
  toFun D := ⟨((1 - 2 * s) • D.1, D.1, D.1), mem_tDerivationSubmodule_iff.mpr
    ⟨by module, fun x y ↦ by simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp D.2 x y⟩⟩
  map_add' _ _ := by ext <;> simp [smul_add]
  map_smul' c _ := by ext <;> simp [smul_comm (1 - 2 * s) c]

@[simp] theorem phi1_apply (μ : V →ₗ[K] V →ₗ[K] V) (s : K)
    (D : alphaBetaGammaDerivationSubmodule μ (1 - 2 * s) 1 1) :
    (phi1 μ s D : Module.End K V × Module.End K V × Module.End K V) =
      ((1 - 2 * s) • D.1, D.1, D.1) := by rfl

theorem phi1_injective (μ : V →ₗ[K] V →ₗ[K] V) (s : K) : Function.Injective (phi1 μ s) :=
  fun _ _ h ↦ Subtype.ext (congr_arg (fun T ↦ T.1.2.1) h)

/-- The linear map $\varphi_2(D) = (D, -D, D)$ from $\mathcal{D}(1, -1, 1)$ to
$\mathcal{T}(s)$. -/
def phi2 (μ : V →ₗ[K] V →ₗ[K] V) (s : K) :
    alphaBetaGammaDerivationSubmodule μ 1 (-1) 1 →ₗ[K] tDerivationSubmodule μ s where
  toFun D := ⟨(D.1, -D.1, D.1), mem_tDerivationSubmodule_iff.mpr
    ⟨by module, fun x y ↦ by
      simpa [LinearMap.neg_apply, map_neg] using
        mem_alphaBetaGammaDerivationSubmodule_iff.mp D.2 x y⟩⟩
  map_add' _ _ := by ext x; { rfl }; { simp; abel }; { rfl }
  map_smul' _ _ := by ext <;> simp

@[simp] theorem phi2_apply (μ : V →ₗ[K] V →ₗ[K] V) (s : K)
    (D : alphaBetaGammaDerivationSubmodule μ 1 (-1) 1) :
    (phi2 μ s D : Module.End K V × Module.End K V × Module.End K V) = (D.1, -D.1, D.1) := by rfl

theorem phi2_injective (μ : V →ₗ[K] V →ₗ[K] V) (s : K) : Function.Injective (phi2 μ s) :=
  fun _ _ h ↦ Subtype.ext (congr_arg (fun T ↦ T.1.1) h)

/-- The linear map $\varphi_3(M) = (u M, (1 - u - s) M, (u + s) M)$ from $\mathcal{D}(u, 1, 0)$ to
$\mathcal{T}(s)$. -/
def phi3 {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) (u s : K) :
    alphaBetaGammaDerivationSubmodule μ u 1 0 →ₗ[K] tDerivationSubmodule μ s where
  toFun M := ⟨(u • M.1, (1 - u - s) • M.1, (u + s) • M.1), mem_tDerivationSubmodule_iff.mpr
    ⟨by module, fun x y ↦ by
      have hL : u • M.1 (μ x y) = μ (M.1 x) y := by
        simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp M.2 x y
      have hR := hμ.apply_right_of_mem_alphaBetaGamma_one_zero M.2 x y
      simp only [LinearMap.smul_apply, map_smul, ← hL, ← hR]; module⟩⟩
  map_add' _ _ := by ext <;> simp [smul_add]
  map_smul' c _ := by ext <;> simp [smul_comm _ c]

@[simp] theorem phi3_apply {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) (u s : K)
    (M : alphaBetaGammaDerivationSubmodule μ u 1 0) :
    (phi3 hμ u s M : Module.End K V × Module.End K V × Module.End K V) =
      (u • M.1, (1 - u - s) • M.1, (u + s) • M.1) := by rfl

theorem phi3_injective {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) (u s : K) :
    Function.Injective (phi3 hμ u s) := fun M₁ M₂ h ↦ by
  have hB : (1 - u - s) • M₁.1 = (1 - u - s) • M₂.1 := congr_arg (fun T ↦ T.1.2.1) h
  have hC : (u + s) • M₁.1 = (u + s) • M₂.1 := congr_arg (fun T ↦ T.1.2.2) h
  have hadd : (1 - u - s) • M₁.1 + (u + s) • M₁.1 = (1 - u - s) • M₂.1 + (u + s) • M₂.1 := by
    rw [hB, hC]
  exact Subtype.ext (by simpa only [← add_smul, show (1 - u - s) + (u + s) = 1 by ring,
    one_smul] using hadd)

/-- The linear map $\varphi_4(M) = (u M, M)$ from $\mathcal{D}(u, 1, 0)$ to $\mathcal{P}$. -/
def phi4 (μ : V →ₗ[K] V →ₗ[K] V) (u : K) :
    alphaBetaGammaDerivationSubmodule μ u 1 0 →ₗ[K] pDerivationSubmodule μ where
  toFun M := ⟨(u • M.1, M.1), mem_pDerivationSubmodule_iff.mpr fun x y ↦ by
    simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp M.2 x y⟩
  map_add' _ _ := by ext <;> simp [smul_add]
  map_smul' c _ := by ext <;> simp [smul_comm u c]

@[simp] theorem phi4_apply (μ : V →ₗ[K] V →ₗ[K] V) (u : K)
    (M : alphaBetaGammaDerivationSubmodule μ u 1 0) :
    (phi4 μ u M : Module.End K V × Module.End K V) = (u • M.1, M.1) := by rfl

theorem phi4_injective (μ : V →ₗ[K] V →ₗ[K] V) (u : K) : Function.Injective (phi4 μ u) :=
  fun _ _ h ↦ Subtype.ext (congr_arg (fun T ↦ T.1.2) h)

/-- The linear map $\varphi_7(D, M) = \varphi_1(D) + \varphi_3(M)$ into $\mathcal{T}(s)$. -/
def phi7 {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) (s u : K) :
    alphaBetaGammaDerivationSubmodule μ (1 - 2 * s) 1 1 ×
      alphaBetaGammaDerivationSubmodule μ u 1 0 →ₗ[K] tDerivationSubmodule μ s :=
  (phi1 μ s).comp (LinearMap.fst K _ _) + (phi3 hμ u s).comp (LinearMap.snd K _ _)

@[simp] theorem phi7_apply {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) (s u : K)
    (DM : alphaBetaGammaDerivationSubmodule μ (1 - 2 * s) 1 1 ×
      alphaBetaGammaDerivationSubmodule μ u 1 0) :
    phi7 hμ s u DM = phi1 μ s DM.1 + phi3 hμ u s DM.2 := by rfl

theorem phi7_injective {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) {s u : K}
    (hsu : 1 ≠ 2 * (s + u)) : Function.Injective (phi7 hμ s u) := by
  rw [injective_iff_map_eq_zero]; rintro ⟨D, M⟩ h
  have hB : D.1 + (1 - u - s) • M.1 = 0 := congr_arg (fun T ↦ T.1.2.1) h
  have hC : D.1 + (u + s) • M.1 = 0 := congr_arg (fun T ↦ T.1.2.2) h
  have hdiff : (2 * (s + u) - 1) • M.1 = 0 :=
    calc (2 * (s + u) - 1) • M.1 = (D.1 + (u + s) • M.1) - (D.1 + (1 - u - s) • M.1) := by module
      _ = 0 := by rw [hC, hB, sub_self]
  have hM : M.1 = 0 := (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hsu.symm)
  exact Prod.ext (Subtype.ext (by simpa [hM] using hC)) (Subtype.ext hM)

/-- Unnamed diagram embedding $\mathcal{D}(1, 0, 0) \hookrightarrow \mathcal{P}$,
$A \mapsto (A, 0)$. -/
def d100ToPDerivation (μ : V →ₗ[K] V →ₗ[K] V) :
    alphaBetaGammaDerivationSubmodule μ 1 0 0 →ₗ[K] pDerivationSubmodule μ where
  toFun A := ⟨(A.1, 0), mem_pDerivationSubmodule_iff.mpr fun x y ↦ by
    simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp A.2 x y⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem d100ToPDerivation_apply (μ : V →ₗ[K] V →ₗ[K] V)
    (A : alphaBetaGammaDerivationSubmodule μ 1 0 0) :
    (d100ToPDerivation μ A : Module.End K V × Module.End K V) = (A.1, 0) := by rfl

theorem d100ToPDerivation_injective (μ : V →ₗ[K] V →ₗ[K] V) :
    Function.Injective (d100ToPDerivation μ) :=
  fun _ _ h ↦ Subtype.ext (congr_arg (fun T ↦ T.1.1) h)

/-- Canonical embedding $\mathrm{QC} \times \mathcal{D}(t, 1, 1) \hookrightarrow
\mathrm{NDer} \times \mathrm{QC}$. -/
def qcProdAlphaBetaGammaToNderProdQc (μ : V →ₗ[K] V →ₗ[K] V) (t : K) :
    quasiCentroidSubmodule μ × alphaBetaGammaDerivationSubmodule μ t 1 1 →ₗ[K]
      nearlyDerivationSubmodule μ × quasiCentroidSubmodule μ where
  toFun RD := (⟨(t • RD.2.1, RD.2.1), mem_nearlyDerivationSubmodule_iff.mpr fun x y ↦ by
    simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp RD.2.2 x y⟩, RD.1)
  map_add' _ _ := by ext <;> simp [smul_add]
  map_smul' c _ := by ext <;> simp [smul_comm t c]

theorem qcProdAlphaBetaGammaToNderProdQc_injective (μ : V →ₗ[K] V →ₗ[K] V) (t : K) :
    Function.Injective (qcProdAlphaBetaGammaToNderProdQc μ t) := fun _ _ h ↦
  Prod.ext (congr_arg Prod.snd h) (Subtype.ext (congr_arg (fun X ↦ X.1.1.2) h))

/-- Canonical embedding $\mathrm{QC} \times \mathcal{D}(1, 0, 0) \hookrightarrow
\mathrm{NDer} \times \mathrm{QC}$. -/
def qcProdD100ToNderProdQc (μ : V →ₗ[K] V →ₗ[K] V) :
    quasiCentroidSubmodule μ × alphaBetaGammaDerivationSubmodule μ 1 0 0 →ₗ[K]
      nearlyDerivationSubmodule μ × quasiCentroidSubmodule μ where
  toFun RA := (⟨(RA.2.1, 0), mem_nearlyDerivationSubmodule_iff.mpr fun x y ↦ by
    simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp RA.2.2 x y⟩, RA.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

theorem qcProdD100ToNderProdQc_injective (μ : V →ₗ[K] V →ₗ[K] V) :
    Function.Injective (qcProdD100ToNderProdQc μ) := fun _ _ h ↦
  Prod.ext (congr_arg Prod.snd h) (Subtype.ext (congr_arg (fun X ↦ X.1.1.1) h))

/-- Unnamed diagram embedding $\mathrm{NDer} \hookrightarrow \mathrm{NDer} \times \mathrm{QC}$,
$(P, Q) \mapsto ((P, Q), 0)$. -/
def nderToNderProdQc (μ : V →ₗ[K] V →ₗ[K] V) :
    nearlyDerivationSubmodule μ →ₗ[K]
      nearlyDerivationSubmodule μ × quasiCentroidSubmodule μ :=
  LinearMap.inl K (nearlyDerivationSubmodule μ) (quasiCentroidSubmodule μ)

theorem nderToNderProdQc_injective (μ : V →ₗ[K] V →ₗ[K] V) :
    Function.Injective (nderToNderProdQc μ) :=
  LinearMap.inl_injective

/-- Unnamed diagram embedding $\mathcal{D}(t, 1, 1) \hookrightarrow \mathrm{QC} \times
\mathcal{D}(t, 1, 1)$, $D \mapsto (0, D)$. -/
def alphaBetaGammaToQcProdAlphaBetaGamma (μ : V →ₗ[K] V →ₗ[K] V) (t : K) :
    alphaBetaGammaDerivationSubmodule μ t 1 1 →ₗ[K]
      quasiCentroidSubmodule μ × alphaBetaGammaDerivationSubmodule μ t 1 1 :=
  LinearMap.inr K (quasiCentroidSubmodule μ) (alphaBetaGammaDerivationSubmodule μ t 1 1)

theorem alphaBetaGammaToQcProdAlphaBetaGamma_injective (μ : V →ₗ[K] V →ₗ[K] V) (t : K) :
    Function.Injective (alphaBetaGammaToQcProdAlphaBetaGamma μ t) :=
  LinearMap.inr_injective

/-- Unnamed diagram embedding $\mathrm{QC} \hookrightarrow \mathrm{QC} \times
\mathcal{D}(t, 1, 1)$, $R \mapsto (R, 0)$. -/
def qcToQcProdAlphaBetaGamma (μ : V →ₗ[K] V →ₗ[K] V) (t : K) :
    quasiCentroidSubmodule μ →ₗ[K]
      quasiCentroidSubmodule μ × alphaBetaGammaDerivationSubmodule μ t 1 1 :=
  LinearMap.inl K (quasiCentroidSubmodule μ) (alphaBetaGammaDerivationSubmodule μ t 1 1)

theorem qcToQcProdAlphaBetaGamma_injective (μ : V →ₗ[K] V →ₗ[K] V) (t : K) :
    Function.Injective (qcToQcProdAlphaBetaGamma μ t) :=
  LinearMap.inl_injective

/-- Unnamed diagram embedding $\mathrm{QC} \hookrightarrow \mathrm{QC} \times
\mathcal{D}(1, 0, 0)$, $R \mapsto (R, 0)$. -/
def qcToQcProdD100 (μ : V →ₗ[K] V →ₗ[K] V) :
    quasiCentroidSubmodule μ →ₗ[K]
      quasiCentroidSubmodule μ × alphaBetaGammaDerivationSubmodule μ 1 0 0 :=
  LinearMap.inl K (quasiCentroidSubmodule μ) (alphaBetaGammaDerivationSubmodule μ 1 0 0)

theorem qcToQcProdD100_injective (μ : V →ₗ[K] V →ₗ[K] V) :
    Function.Injective (qcToQcProdD100 μ) :=
  LinearMap.inl_injective

/-- Unnamed diagram embedding $\mathcal{D}(1, 0, 0) \hookrightarrow \mathrm{QC} \times
\mathcal{D}(1, 0, 0)$, $A \mapsto (0, A)$. -/
def d100ToQcProdD100 (μ : V →ₗ[K] V →ₗ[K] V) :
    alphaBetaGammaDerivationSubmodule μ 1 0 0 →ₗ[K]
      quasiCentroidSubmodule μ × alphaBetaGammaDerivationSubmodule μ 1 0 0 :=
  LinearMap.inr K (quasiCentroidSubmodule μ) (alphaBetaGammaDerivationSubmodule μ 1 0 0)

theorem d100ToQcProdD100_injective (μ : V →ₗ[K] V →ₗ[K] V) :
    Function.Injective (d100ToQcProdD100 μ) :=
  LinearMap.inr_injective

end DiagramEmbeddingsCharFree

section DiagramEmbeddingsNeZero2
variable {K V : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]
  {μ : V →ₗ[K] V →ₗ[K] V}

/-- Inclusion $\mathcal{D}(1, -1, 1)(\mathfrak{A}) \subseteq \mathrm{QC}(\mathfrak{A})$. -/
theorem IsSymmOrSkew.alphaBetaGamma_one_neg_one_one_le_quasiCentroid (hμ : IsSymmOrSkew μ) :
    alphaBetaGammaDerivationSubmodule μ 1 (-1) 1 ≤ quasiCentroidSubmodule μ := by
  rw [hμ.alphaBetaGamma_one_neg_one_one_eq, hμ.alphaBetaGamma_one_one_neg_one_eq_inf]
  exact inf_le_left

/-- The linear map $\varphi_5(A, B) = (A, \frac{1}{2} B)$ from $\mathcal{P}$ to
$\mathrm{NDer}$. -/
def phi5 (hμ : IsSymmOrSkew μ) : pDerivationSubmodule μ →ₗ[K] nearlyDerivationSubmodule μ where
  toFun AB := ⟨(AB.1.1, (2⁻¹ : K) • AB.1.2), mem_nearlyDerivationSubmodule_iff.mpr fun x y ↦ by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have hL := mem_pDerivationSubmodule_iff.mp AB.2 x y
    have hR := hμ.apply_right_of_mem_pDerivation AB.2 x y
    simp only [LinearMap.smul_apply, map_smul, ← hL, ← hR, ← add_smul]
    rw [show (2⁻¹ : K) + 2⁻¹ = 1 by field_simp [h2]; ring, one_smul]⟩
  map_add' _ _ := by ext <;> simp [smul_add]
  map_smul' c _ := by ext <;> simp [smul_comm (2⁻¹ : K) c]

@[simp] theorem phi5_apply (hμ : IsSymmOrSkew μ) (AB : pDerivationSubmodule μ) :
    (phi5 hμ AB : Module.End K V × Module.End K V) = (AB.1.1, (2⁻¹ : K) • AB.1.2) := by rfl

theorem phi5_injective (hμ : IsSymmOrSkew μ) : Function.Injective (phi5 hμ) := fun X Y h ↦ by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hB : (2⁻¹ : K) • X.1.2 = (2⁻¹ : K) • Y.1.2 := congr_arg (fun T ↦ T.1.2) h
  exact Subtype.ext (Prod.ext (congr_arg (fun T ↦ T.1.1) h) <| by
    simpa [smul_smul, mul_inv_cancel₀ h2] using congr_arg ((2 : K) • ·) hB)

/-- The linear map $\varphi_6(A, B, C) = (A, \frac{1}{2}(B + C))$ from $\mathcal{T}(s)$ to
$\mathrm{NDer}$. -/
def phi6 (hμ : IsSymmOrSkew μ) (s : K) :
    tDerivationSubmodule μ s →ₗ[K] nearlyDerivationSubmodule μ where
  toFun T := ⟨(T.1.1, (2⁻¹ : K) • (T.1.2.1 + T.1.2.2)),
    hμ.average_mem_nearlyDerivationSubmodule (mem_tDerivationSubmodule_iff.mp T.2).2⟩
  map_add' _ _ := by ext x; { rfl }; { simp; module }
  map_smul' _ _ := by ext x; { rfl }; { simp; module }

@[simp] theorem phi6_apply (hμ : IsSymmOrSkew μ) (s : K) (T : tDerivationSubmodule μ s) :
    (phi6 hμ s T : Module.End K V × Module.End K V) =
      (T.1.1, (2⁻¹ : K) • (T.1.2.1 + T.1.2.2)) := by rfl

theorem phi6_injective (hμ : IsSymmOrSkew μ) (s : K) : Function.Injective (phi6 hμ s) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [injective_iff_map_eq_zero]; intro T hT
  have hA : T.1.1 = 0 := congr_arg (fun X ↦ X.1.1) hT
  have hsum : T.1.2.1 + T.1.2.2 = 0 := by
    have h2BC : (2⁻¹ : K) • (T.1.2.1 + T.1.2.2) = 0 := congr_arg (fun X ↦ X.1.2) hT
    simpa [smul_smul, mul_inv_cancel₀ h2] using congr_arg ((2 : K) • ·) h2BC
  have hC : T.1.2.2 = -T.1.2.1 := eq_neg_of_add_eq_zero_right hsum
  have hrel := (mem_tDerivationSubmodule_iff.mp T.2).1
  rw [hA, hC, zero_add] at hrel
  have hB : T.1.2.1 = 0 :=
    calc T.1.2.1 = s • T.1.2.1 + (s - 1) • (-T.1.2.1) := by module
      _ = 0 := hrel
  rw [hB, neg_zero] at hC
  exact Subtype.ext (Prod.ext hA (Prod.ext hB hC))

/-- Commutativity of the diagram square: $\varphi_6 \circ \varphi_3 = \varphi_5 \circ \varphi_4$. -/
theorem phi6_comp_phi3_eq_phi5_comp_phi4 (hμ : IsSymmOrSkew μ) (u s : K)
    (M : alphaBetaGammaDerivationSubmodule μ u 1 0) :
    phi6 hμ s (phi3 hμ u s M) = phi5 hμ (phi4 μ u M) := by
  ext x
  · rfl
  · simp only [phi6_apply, phi3_apply, phi5_apply, phi4_apply, LinearMap.smul_apply, ← add_smul]
    rw [show (1 - u - s) + (u + s) = 1 by ring, one_smul]

/-- The linear map $\varphi_8(D, M) = (t D + u M, D + \frac{1}{2} M)$ into $\mathrm{NDer}$. -/
def phi8 (hμ : IsSymmOrSkew μ) (t u : K) :
    alphaBetaGammaDerivationSubmodule μ t 1 1 ×
      alphaBetaGammaDerivationSubmodule μ u 1 0 →ₗ[K] nearlyDerivationSubmodule μ where
  toFun DM := ⟨(t • DM.1.1 + u • DM.2.1, DM.1.1 + (2⁻¹ : K) • DM.2.1),
    mem_nearlyDerivationSubmodule_iff.mpr fun x y ↦ by
      have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
      have hD : t • DM.1.1 (μ x y) = μ (DM.1.1 x) y + μ x (DM.1.1 y) := by
        simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp DM.1.2 x y
      have hML : u • DM.2.1 (μ x y) = μ (DM.2.1 x) y := by
        simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp DM.2.2 x y
      have hMR := hμ.apply_right_of_mem_alphaBetaGamma_one_zero DM.2.2 x y
      have hhalf : (2⁻¹ : K) + 2⁻¹ = 1 := by field_simp [h2]; ring
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, ← hML, ← hMR, hD]
      calc μ (DM.1.1 x) y + μ x (DM.1.1 y) + u • DM.2.1 (μ x y)
          = μ (DM.1.1 x) y + μ x (DM.1.1 y) +
            ((2⁻¹ : K) • (u • DM.2.1 (μ x y)) + (2⁻¹ : K) • (u • DM.2.1 (μ x y))) := by
            rw [← add_smul, hhalf, one_smul]
        _ = _ := by abel⟩
  map_add' _ _ := by ext x <;> simp <;> module
  map_smul' _ _ := by ext x <;> simp <;> module

@[simp] theorem phi8_apply (hμ : IsSymmOrSkew μ) (t u : K)
    (DM : alphaBetaGammaDerivationSubmodule μ t 1 1 ×
      alphaBetaGammaDerivationSubmodule μ u 1 0) :
    (phi8 hμ t u DM : Module.End K V × Module.End K V) =
      (t • DM.1.1 + u • DM.2.1, DM.1.1 + (2⁻¹ : K) • DM.2.1) := by rfl

theorem phi8_injective (hμ : IsSymmOrSkew μ) {t u : K} (htu : t ≠ 2 * u) :
    Function.Injective (phi8 hμ t u) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [injective_iff_map_eq_zero]; rintro ⟨D, M⟩ h
  have h1 : t • D.1 + u • M.1 = 0 := congr_arg (fun X ↦ X.1.1) h
  have hD : D.1 = -((2⁻¹ : K) • M.1) := eq_neg_of_add_eq_zero_left (congr_arg (fun X ↦ X.1.2) h)
  have hM0 : (u - t * 2⁻¹) • M.1 = 0 := by
    rw [hD] at h1
    calc (u - t * 2⁻¹) • M.1 = t • (-((2⁻¹ : K) • M.1)) + u • M.1 := by module
      _ = 0 := h1
  have hne : u - t * 2⁻¹ ≠ 0 := fun h0 ↦ htu <| by
    have hmul : (u - t * 2⁻¹) * 2 = 0 := by rw [h0, zero_mul]
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ h2, mul_one, mul_comm u 2] at hmul
    exact (sub_eq_zero.mp hmul).symm
  have hM : M.1 = 0 := (smul_eq_zero.mp hM0).resolve_left hne
  rw [hM, smul_zero, neg_zero] at hD
  exact Prod.ext (Subtype.ext hD) (Subtype.ext hM)

/-- Relation $\varphi_8(D, M) = (\varphi_6 \circ \varphi_1)(D) + (\varphi_5 \circ \varphi_4)(M)$
for $t = 1 - 2s$. -/
theorem phi8_one_sub_two_mul_eq (hμ : IsSymmOrSkew μ) (s u : K)
    (DM : alphaBetaGammaDerivationSubmodule μ (1 - 2 * s) 1 1 ×
      alphaBetaGammaDerivationSubmodule μ u 1 0) :
    phi8 hμ (1 - 2 * s) u DM = phi6 hμ s (phi1 μ s DM.1) + phi5 hμ (phi4 μ u DM.2) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  ext x
  · rfl
  · simp only [phi8_apply, phi6_apply, phi1_apply, phi5_apply, phi4_apply, Submodule.coe_add,
      Prod.snd_add, LinearMap.add_apply, LinearMap.smul_apply]
    congr 1; rw [← two_smul K (DM.1.1 x), smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Canonical embedding $\mathcal{T}(s) \hookrightarrow \mathrm{NDer} \times \mathrm{QC}$. -/
def tDerivationToNderProdQc (hμ : IsSymmOrSkew μ) (s : K) :
    tDerivationSubmodule μ s →ₗ[K] nearlyDerivationSubmodule μ × quasiCentroidSubmodule μ where
  toFun T := (phi6 hμ s T, ⟨(2⁻¹ : K) • (T.1.2.1 - T.1.2.2),
    hμ.half_sub_mem_quasiCentroidSubmodule (mem_tDerivationSubmodule_iff.mp T.2).2⟩)
  map_add' _ _ := by ext x; { rfl }; { simp }; { simp; module }
  map_smul' _ _ := by ext x; { rfl }; { simp }; { simp; module }

theorem tDerivationToNderProdQc_injective (hμ : IsSymmOrSkew μ) (s : K) :
    Function.Injective (tDerivationToNderProdQc hμ s) :=
  fun _ _ h ↦ phi6_injective hμ s (congr_arg Prod.fst h)

/-- Canonical embedding $\mathcal{P} \hookrightarrow \mathrm{NDer} \times \mathrm{QC}$. -/
def pDerivationToNderProdQc (hμ : IsSymmOrSkew μ) :
    pDerivationSubmodule μ →ₗ[K] nearlyDerivationSubmodule μ × quasiCentroidSubmodule μ where
  toFun AB := (phi5 hμ AB, ⟨(2⁻¹ : K) • AB.1.2, mem_quasiCentroidSubmodule_iff.mpr fun x y ↦ by
    have hL := mem_pDerivationSubmodule_iff.mp AB.2 x y
    have hR := hμ.apply_right_of_mem_pDerivation AB.2 x y
    simp [← hL, ← hR]⟩)
  map_add' _ _ := by ext x <;> simp [smul_add]
  map_smul' c _ := by ext x <;> simp [smul_comm (2⁻¹ : K) c]

theorem pDerivationToNderProdQc_injective (hμ : IsSymmOrSkew μ) :
    Function.Injective (pDerivationToNderProdQc hμ) :=
  fun _ _ h ↦ phi5_injective hμ (congr_arg Prod.fst h)

end DiagramEmbeddingsNeZero2

section TheoremABCs
variable {K V : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]
  {μ : V →ₗ[K] V →ₗ[K] V}

/-- **Theorem 2.4**: If $(V, \mu)$ is an anti-commutative or commutative
algebra with $\mathrm{QC}(\mathfrak{A}) = \mathrm{C}(\mathfrak{A})$ and $t \neq -\frac{1}{2}$,
then $\mathcal{T}(t)(\mathfrak{A}) \simeq \mathcal{D}(1 - 2t, 1, 1)(\mathfrak{A}) \times
\mathrm{C}(\mathfrak{A})$ via $\psi(A, B, C) = (\frac{1}{2t + 1}((t + 1) B + t C),
\frac{1}{2t + 1}(C - B))$ with inverse $\varphi_7$ at $u = 1$. -/
def theoremABCs_tDerivationEquiv (hμ : IsSymmOrSkew μ)
    (hQC : quasiCentroidSubmodule μ = centroidSubmodule μ) {t : K} (ht : t ≠ -(2⁻¹ : K)) :
    tDerivationSubmodule μ t ≃ₗ[K]
      alphaBetaGammaDerivationSubmodule μ (1 - 2 * t) 1 1 × centroidSubmodule μ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h2t1 : 2 * t + 1 ≠ 0 := fun h0 ↦ ht <| by
    have : 2 * t = -1 := eq_neg_of_add_eq_zero_left h0; field_simp [h2]; linear_combination this
  have hinv : (2 * t + 1)⁻¹ * (2 * t + 1) = 1 := inv_mul_cancel₀ h2t1
  have hMmem : ∀ T : tDerivationSubmodule μ t,
      (2 * t + 1)⁻¹ • (T.1.2.2 - T.1.2.1) ∈ centroidSubmodule μ := fun T ↦ by
    have hBC : (2⁻¹ : K) • (T.1.2.1 - T.1.2.2) ∈ centroidSubmodule μ :=
      hQC ▸ hμ.half_sub_mem_quasiCentroidSubmodule (mem_tDerivationSubmodule_iff.mp T.2).2
    have hMeq : (2 * t + 1)⁻¹ • (T.1.2.2 - T.1.2.1) =
        (-2 * (2 * t + 1)⁻¹) • ((2⁻¹ : K) • (T.1.2.1 - T.1.2.2)) := by
      rw [smul_smul, show (-2 * (2 * t + 1)⁻¹) * (2⁻¹ : K) = -(2 * t + 1)⁻¹ by
        field_simp [h2, h2t1], neg_smul, ← smul_neg, neg_sub]
    exact hMeq ▸ (centroidSubmodule μ).smul_mem _ hBC
  have hrecon : ∀ T : tDerivationSubmodule μ t,
      let D := (2 * t + 1)⁻¹ • ((t + 1) • T.1.2.1 + t • T.1.2.2)
      let M := (2 * t + 1)⁻¹ • (T.1.2.2 - T.1.2.1)
      T.1.1 = (1 - 2 * t) • D + M ∧ T.1.2.1 = D + (-t) • M ∧ T.1.2.2 = D + (1 + t) • M := by
    intro T D M
    have hrel := (mem_tDerivationSubmodule_iff.mp T.2).1
    have hA : T.1.1 = (-t) • T.1.2.1 + (1 - t) • T.1.2.2 :=
      calc T.1.1 = (-t) • T.1.2.1 + (1 - t) • T.1.2.2 +
            (T.1.1 + t • T.1.2.1 + (t - 1) • T.1.2.2) := by module
        _ = (-t) • T.1.2.1 + (1 - t) • T.1.2.2 := by rw [hrel, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [hA]; dsimp only [D, M]
      calc (-t) • T.1.2.1 + (1 - t) • T.1.2.2
          = (-t * ((2 * t + 1)⁻¹ * (2 * t + 1))) • T.1.2.1 +
            ((1 - t) * ((2 * t + 1)⁻¹ * (2 * t + 1))) • T.1.2.2 := by rw [hinv, mul_one, mul_one]
        _ = _ := by module
    · dsimp only [D, M]
      calc T.1.2.1 = ((2 * t + 1)⁻¹ * (2 * t + 1)) • T.1.2.1 := by rw [hinv, one_smul]
        _ = _ := by module
    · dsimp only [D, M]
      calc T.1.2.2 = ((2 * t + 1)⁻¹ * (2 * t + 1)) • T.1.2.2 := by rw [hinv, one_smul]
        _ = _ := by module
  refine
    { toFun := fun T ↦
        (⟨(2 * t + 1)⁻¹ • ((t + 1) • T.1.2.1 + t • T.1.2.2),
          mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ ?_⟩,
         ⟨(2 * t + 1)⁻¹ • (T.1.2.2 - T.1.2.1), hMmem T⟩)
      invFun := fun DM ↦ phi7 hμ t 1 (DM.1, ⟨DM.2.1, centroidSubmodule_def μ ▸ DM.2.2⟩)
      map_add' := fun _ _ ↦ by ext x <;> simp <;> module
      map_smul' := fun _ _ ↦ by ext x <;> simp <;> module
      left_inv := fun T ↦ by
        rcases hrecon T with ⟨hA, hB, hC⟩
        ext x
        · simp [hA]
        · simp only [phi7_apply, Submodule.coe_add, Prod.snd_add, Prod.fst_add, phi1_apply,
            phi3_apply, LinearMap.add_apply, LinearMap.smul_apply]
          rw [show (1 : K) - 1 - t = -t by ring]; exact (LinearMap.congr_fun hB x).symm
        · simp only [phi7_apply, Submodule.coe_add, Prod.snd_add, phi1_apply, phi3_apply,
            LinearMap.add_apply, LinearMap.smul_apply]; exact (LinearMap.congr_fun hC x).symm
      right_inv := fun DM ↦ by
        ext x
        · simp only [phi7_apply, Submodule.coe_add, Prod.snd_add, Prod.fst_add, phi1_apply,
            phi3_apply, LinearMap.add_apply, LinearMap.smul_apply]
          calc _ = ((2 * t + 1)⁻¹ * (2 * t + 1)) • DM.1.1 x := by module
            _ = DM.1.1 x := by rw [hinv, one_smul]
        · simp only [phi7_apply, Submodule.coe_add, Prod.snd_add, Prod.fst_add, phi1_apply,
            phi3_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
          calc _ = ((2 * t + 1)⁻¹ * (2 * t + 1)) • DM.2.1 x := by module
            _ = DM.2.1 x := by rw [hinv, one_smul] }
  rcases hrecon T with ⟨hA, hB, hC⟩
  set D := (2 * t + 1)⁻¹ • ((t + 1) • T.1.2.1 + t • T.1.2.2)
  set M := (2 * t + 1)⁻¹ • (T.1.2.2 - T.1.2.1)
  have hML : M (μ x y) = μ (M x) y := mem_centroidSubmodule_iff.mp (hMmem T) x y
  have hMR : M (μ x y) = μ x (M y) := hμ.apply_right_of_mem_centroid (hMmem T) x y
  have hstep := (mem_tDerivationSubmodule_iff.mp T.2).2 x y
  rw [hA, hB, hC] at hstep
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, ← hML, ← hMR] at hstep
  have hstep' : (1 - 2 * t) • D (μ x y) + M (μ x y) = (μ (D x) y + μ x (D y)) + M (μ x y) := by
    rw [hstep]; module
  simpa only [one_smul] using add_right_cancel hstep'

@[simp] theorem theoremABCs_tDerivationEquiv_symm_apply (hμ : IsSymmOrSkew μ)
    (hQC : quasiCentroidSubmodule μ = centroidSubmodule μ) {t : K} (ht : t ≠ -(2⁻¹ : K))
    (DM : alphaBetaGammaDerivationSubmodule μ (1 - 2 * t) 1 1 × centroidSubmodule μ) :
    (theoremABCs_tDerivationEquiv hμ hQC ht).symm DM =
      phi7 hμ t 1 (DM.1, ⟨DM.2.1, centroidSubmodule_def μ ▸ DM.2.2⟩) := by rfl

end TheoremABCs

section Remark2_2
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Erratum counterexample to Remark 2.2**: On the 1-dimensional abelian Lie algebra
$(\mathbb{Q}, 0)$, $\mu$ is anti-commutative and $\mathrm{QC}(\mathfrak{A}) =
\mathrm{C}(\mathfrak{A})$, yet $\mathfrak{A}$ is neither centerless nor perfect. -/
theorem remark2_2_counterexample_abelian :
    let μ : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ := 0
    IsAnticommutative μ ∧ quasiCentroidSubmodule μ = centroidSubmodule μ ∧
      ¬ IsCenterless μ ∧ ¬ IsPerfect μ := by
  intro μ
  refine ⟨isAnticommutative_iff.mpr fun _ _ ↦ by simp [μ], by ext R; simp [μ], ?_, ?_⟩
  · rw [isCenterless_iff]; intro hbot
    have h1 : (1 : ℚ) ∈ algebraCenter μ := by simp [μ]
    rw [hbot, Submodule.mem_bot] at h1; exact one_ne_zero h1
  · rw [isPerfect_iff]; intro htop
    have hsub : derivedSubmodule μ = ⊥ := by
      rw [derivedSubmodule_def, Submodule.span_eq_bot]; rintro _ ⟨_, _, rfl⟩; simp [μ]
    rw [hsub] at htop
    have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1; exact one_ne_zero h1

/-- **Sharp repair of Remark 2.2**: Over any field $K$, if $\mu \neq 0$ and
$\mathrm{QC}(\mathfrak{A}) = \mathrm{C}(\mathfrak{A})$, then $(V, \mu)$ is centerless. -/
theorem isCenterless_of_quasiCentroid_eq_centroid_of_ne_zero {μ : V →ₗ[K] V →ₗ[K] V}
    (hμne : μ ≠ 0) (hQC : quasiCentroidSubmodule μ = centroidSubmodule μ) : IsCenterless μ := by
  rw [isCenterless_iff, Submodule.eq_bot_iff]; intro z hz; by_contra hz0
  have hex : ∃ x₀ y₀ : V, μ x₀ y₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hμne (by ext x y; exact hall x y)
  rcases hex with ⟨x₀, y₀, hxy0⟩
  let g : K →ₗ[K] V := LinearMap.toSpanSingleton K V (μ x₀ y₀)
  have hker : LinearMap.ker g = ⊥ := (Submodule.eq_bot_iff _).mpr fun c hc ↦
    (smul_eq_zero.mp hc).resolve_right hxy0
  rcases LinearMap.exists_leftInverse_of_injective g hker with ⟨f, hf⟩
  have hf1 : f (μ x₀ y₀) = 1 := by simpa [g] using LinearMap.congr_fun hf 1
  let R : Module.End K V := f.smulRight z
  have hR_QC : R ∈ quasiCentroidSubmodule μ := mem_quasiCentroidSubmodule_iff.mpr fun x y ↦ by
    simp [R, (mem_algebraCenter_iff.mp hz y).1, (mem_algebraCenter_iff.mp hz x).2]
  have hRxy := mem_centroidSubmodule_iff.mp (hQC ▸ hR_QC) x₀ y₀
  exact hz0 (by simpa [R, hf1, (mem_algebraCenter_iff.mp hz y₀).1] using hRxy)

/-- **Second claim of Remark 2.2**: If $(V, \mu)$ is anti-commutative or commutative and is
centerless or perfect, then $\mathrm{Der}(\mathfrak{A}) \cap \mathrm{C}(\mathfrak{A}) = \{0\}$. -/
theorem derivationSubmodule_inf_centroidSubmodule_eq_bot {μ : V →ₗ[K] V →ₗ[K] V}
    (hμ : IsSymmOrSkew μ) (hcp : IsCenterless μ ∨ IsPerfect μ) :
    derivationSubmodule μ ⊓ centroidSubmodule μ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro D hD
  rcases Submodule.mem_inf.mp hD with ⟨hDer, hC⟩
  have hright_zero : ∀ x y : V, μ x (D y) = 0 := fun x y ↦ by
    have h1 := mem_derivationSubmodule_iff.mp hDer x y
    rw [mem_centroidSubmodule_iff.mp hC x y] at h1
    exact add_left_cancel (a := μ (D x) y) (by simpa using h1.symm)
  rcases hcp with hcent | hperf
  · ext y
    have hDy : D y ∈ algebraCenter μ := hμ.mem_algebraCenter_iff.mpr fun x ↦
      (hμ.apply_eq_zero_comm (D y) x).mpr (hright_zero x y)
    rw [isCenterless_iff] at hcent; rw [hcent, Submodule.mem_bot] at hDy; simpa using hDy
  · exact hperf.linearMap_eq_zero fun x y ↦ by
      rw [hμ.apply_right_of_mem_centroid hC x y, hright_zero x y]

end Remark2_2

section PerfectAlgebras
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {μ : V →ₗ[K] V →ₗ[K] V}

private theorem alphaBetaGamma_decomp_zero (hμ : IsSymmOrSkew μ) (hperf : IsPerfect μ)
    (hQDer : quasiDerivationSubmodule μ = derivationSubmodule μ ⊔ centroidSubmodule μ)
    {t : K} {Q : Module.End K V} (hQ : Q ∈ alphaBetaGammaDerivationSubmodule μ t 1 1) :
    ∃ D ∈ derivationSubmodule μ, ∃ M ∈ centroidSubmodule μ,
      Q = D + M ∧ (t - 1) • D = 0 ∧ (2 - t) • M = 0 := by
  have hQ_mem : Q ∈ quasiDerivationSubmodule μ := mem_quasiDerivationSubmodule_iff.mpr
    ⟨t • Q, mem_nearlyDerivationSubmodule_iff.mpr fun x y ↦ by
      simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp hQ x y⟩
  rw [hQDer, Submodule.mem_sup] at hQ_mem
  rcases hQ_mem with ⟨D, hD, M, hM, rfl⟩
  have hzero : (t - 1) • D - (2 - t) • M = 0 := hperf.linearMap_eq_zero fun x y ↦ by
    have h1 : t • (D + M) (μ x y) = μ ((D + M) x) y + μ x ((D + M) y) := by
      simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp hQ x y
    have hDer := mem_derivationSubmodule_iff.mp hD x y
    have hML := mem_centroidSubmodule_iff.mp hM x y
    have hMR := hμ.apply_right_of_mem_centroid hM x y
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add,
      ← hML, ← hMR] at h1 ⊢
    rw [show μ (D x) y + M (μ x y) + (μ x (D y) + M (μ x y)) =
      D (μ x y) + (2 : K) • M (μ x y) by rw [hDer]; module] at h1
    calc (t - 1) • D (μ x y) - (2 - t) • M (μ x y)
        = t • (D (μ x y) + M (μ x y)) - (D (μ x y) + (2 : K) • M (μ x y)) := by module
      _ = 0 := by rw [h1, sub_self]
  have heq : (t - 1) • D = (2 - t) • M := sub_eq_zero.mp hzero
  have hinf : (t - 1) • D ∈ derivationSubmodule μ ⊓ centroidSubmodule μ :=
    Submodule.mem_inf.mpr ⟨(derivationSubmodule μ).smul_mem _ hD,
      heq ▸ (centroidSubmodule μ).smul_mem _ hM⟩
  rw [derivationSubmodule_inf_centroidSubmodule_eq_bot hμ (Or.inr hperf), Submodule.mem_bot] at hinf
  exact ⟨D, hD, M, hM, rfl, hinf, heq.symm.trans hinf⟩

/-- **Proposition 2.5 (part 1)**: Under $\mathrm{QDer} = \mathrm{Der} \oplus \mathrm{C}$ on a
perfect algebra, $\mathcal{D}(t, 1, 1) = \{0\}$ for $t \neq 1, 2$. -/
theorem prop2_5_alphaBetaGamma_eq_bot (hμ : IsSymmOrSkew μ) (hperf : IsPerfect μ)
    (hQDer : quasiDerivationSubmodule μ = derivationSubmodule μ ⊔ centroidSubmodule μ)
    {t : K} (ht1 : t ≠ 1) (ht2 : t ≠ 2) : alphaBetaGammaDerivationSubmodule μ t 1 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro Q hQ
  rcases alphaBetaGamma_decomp_zero hμ hperf hQDer hQ with ⟨D, _, M, _, rfl, hD0, hM0⟩
  have hD : D = 0 := (smul_eq_zero.mp hD0).resolve_left (sub_ne_zero.mpr ht1)
  have hM : M = 0 := (smul_eq_zero.mp hM0).resolve_left (sub_ne_zero.mpr ht2.symm)
  simp [hD, hM]

/-- **Proposition 2.5 (part 2)**: Under $\mathrm{QDer} = \mathrm{Der} \oplus \mathrm{C}$ on a
perfect algebra, $\mathcal{D}(2, 1, 1) = \mathrm{C}$. -/
theorem prop2_5_alphaBetaGamma_two_eq_centroid (hμ : IsSymmOrSkew μ) (hperf : IsPerfect μ)
    (hQDer : quasiDerivationSubmodule μ = derivationSubmodule μ ⊔ centroidSubmodule μ) :
    alphaBetaGammaDerivationSubmodule μ 2 1 1 = centroidSubmodule μ := by
  apply le_antisymm
  · intro Q hQ
    rcases alphaBetaGamma_decomp_zero hμ hperf hQDer hQ with ⟨D, _, M, hM, rfl, hD0, _⟩
    have hD : D = 0 := by simpa [show (2 : K) - 1 = 1 by ring] using hD0
    simpa [hD] using hM
  · simpa [centroidSubmodule_def] using hμ.alphaBetaGamma_one_zero_le_two 1

/-- **Proposition 2.9**: On a perfect algebra with $\mathrm{QC} = \mathrm{C}$,
$\mathcal{P}(\mathfrak{A}) \simeq \mathrm{C}(\mathfrak{A})$ with inverse $\varphi_4(B) = (B, B)$. -/
def prop2_9_pDerivationEquivCentroid (hμ : IsSymmOrSkew μ) (hperf : IsPerfect μ)
    (hQC : quasiCentroidSubmodule μ = centroidSubmodule μ) :
    pDerivationSubmodule μ ≃ₗ[K] centroidSubmodule μ := by
  have hBmem : ∀ AB : pDerivationSubmodule μ, AB.1.2 ∈ centroidSubmodule μ := fun AB ↦ by
    rw [← hQC, mem_quasiCentroidSubmodule_iff]; intro x y
    rw [← mem_pDerivationSubmodule_iff.mp AB.2 x y, hμ.apply_right_of_mem_pDerivation AB.2 x y]
  exact
    { toFun := fun AB ↦ ⟨AB.1.2, hBmem AB⟩
      invFun := fun B ↦ phi4 μ 1 ⟨B.1, centroidSubmodule_def μ ▸ B.2⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun AB ↦ by
        have hAB : AB.1.1 = AB.1.2 := hperf.linearMap_ext fun x y ↦ by
          rw [mem_pDerivationSubmodule_iff.mp AB.2 x y, mem_centroidSubmodule_iff.mp (hBmem AB) x y]
        ext x <;> simp [hAB]
      right_inv := fun _ ↦ by ext; rfl }

@[simp] theorem prop2_9_pDerivationEquivCentroid_apply (hμ : IsSymmOrSkew μ) (hperf : IsPerfect μ)
    (hQC : quasiCentroidSubmodule μ = centroidSubmodule μ) (AB : pDerivationSubmodule μ) :
    (prop2_9_pDerivationEquivCentroid hμ hperf hQC AB : Module.End K V) = AB.1.2 := by rfl

@[simp] theorem prop2_9_pDerivationEquivCentroid_symm_apply (hμ : IsSymmOrSkew μ)
    (hperf : IsPerfect μ) (hQC : quasiCentroidSubmodule μ = centroidSubmodule μ)
    (B : centroidSubmodule μ) :
    (prop2_9_pDerivationEquivCentroid hμ hperf hQC).symm B =
      phi4 μ 1 ⟨B.1, centroidSubmodule_def μ ▸ B.2⟩ := by rfl

variable [NeZero (2 : K)]

/-- **Corollary 2.6**: Under Proposition 2.5's hypotheses, $\mathcal{D}(u, 1, 0) = \{0\}$ for
$u \neq \frac{1}{2}, 1$. -/
theorem cor2_6_alphaBetaGamma_one_zero_eq_bot (hμ : IsSymmOrSkew μ) (hperf : IsPerfect μ)
    (hQDer : quasiDerivationSubmodule μ = derivationSubmodule μ ⊔ centroidSubmodule μ)
    {u : K} (hu1 : u ≠ (2⁻¹ : K)) (hu2 : u ≠ 1) :
    alphaBetaGammaDerivationSubmodule μ u 1 0 = ⊥ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hne1 : 2 * u ≠ 1 := fun h ↦ hu1 <| by
    have := congr_arg ((2⁻¹ : K) * ·) h
    rwa [← mul_assoc, inv_mul_cancel₀ h2, one_mul, mul_one] at this
  have hne2 : 2 * u ≠ 2 := fun h ↦ hu2 (mul_left_cancel₀ h2 (by simpa using h))
  rw [← le_bot_iff]
  calc alphaBetaGammaDerivationSubmodule μ u 1 0
      ≤ alphaBetaGammaDerivationSubmodule μ (2 * u) 1 1 := hμ.alphaBetaGamma_one_zero_le_two u
    _ = ⊥ := prop2_5_alphaBetaGamma_eq_bot hμ hperf hQDer hne1 hne2

/-- **Proposition 2.7**: On a perfect algebra with $\mathrm{QC} = \mathrm{C}$ and
$\mathrm{QDer} = \mathrm{Der} \oplus \mathrm{C}$, $\mathcal{T}(-\frac{1}{2}) \simeq \mathrm{C}$
with inverse $\varphi_3(M) = (M, \frac{1}{2} M, \frac{1}{2} M)$. -/
noncomputable def prop2_7_tDerivationNegHalfEquivCentroid (hμ : IsSymmOrSkew μ)
    (hperf : IsPerfect μ) (hQC : quasiCentroidSubmodule μ = centroidSubmodule μ)
    (hQDer : quasiDerivationSubmodule μ = derivationSubmodule μ ⊔ centroidSubmodule μ) :
    tDerivationSubmodule μ (-(2⁻¹ : K)) ≃ₗ[K] centroidSubmodule μ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h2i : (2⁻¹ : K) * 2 = 1 := inv_mul_cancel₀ h2
  let f : centroidSubmodule μ →ₗ[K] tDerivationSubmodule μ (-(2⁻¹ : K)) :=
    (phi3 hμ 1 (-(2⁻¹ : K))).comp (LinearEquiv.ofEq _ _ (centroidSubmodule_def μ)).toLinearMap
  have hbij : Function.Bijective f := by
    refine ⟨(phi3_injective hμ 1 (-(2⁻¹ : K))).comp (LinearEquiv.ofEq _ _ _).injective, fun T ↦ ?_⟩
    rcases mem_tDerivationSubmodule_iff.mp T.2 with ⟨hrel, hderiv⟩
    have hQ : (2⁻¹ : K) • (T.1.2.1 + T.1.2.2) ∈ quasiDerivationSubmodule μ :=
      mem_quasiDerivationSubmodule_iff.mpr ⟨T.1.1, hμ.average_mem_nearlyDerivationSubmodule hderiv⟩
    rw [hQDer, Submodule.mem_sup] at hQ; rcases hQ with ⟨D, hD, M, hM, hDM⟩
    set N : Module.End K V := (2⁻¹ : K) • (T.1.2.1 - T.1.2.2)
    have hN : N ∈ centroidSubmodule μ := hQC ▸ hμ.half_sub_mem_quasiCentroidSubmodule hderiv
    have hB : T.1.2.1 = D + M + N :=
      calc T.1.2.1 = ((2⁻¹ : K) * 2) • T.1.2.1 := by rw [h2i, one_smul]
        _ = (2⁻¹ : K) • (T.1.2.1 + T.1.2.2) + N := by dsimp only [N]; module
        _ = D + M + N := by rw [← hDM]
    have hC : T.1.2.2 = D + M - N :=
      calc T.1.2.2 = ((2⁻¹ : K) * 2) • T.1.2.2 := by rw [h2i, one_smul]
        _ = (2⁻¹ : K) • (T.1.2.1 + T.1.2.2) - N := by dsimp only [N]; module
        _ = D + M - N := by rw [← hDM]
    have hA : T.1.1 = (2 : K) • D + (2 : K) • M - N := by
      have hA1 : T.1.1 = (2⁻¹ : K) • T.1.2.1 + ((2⁻¹ : K) + 1) • T.1.2.2 :=
        calc T.1.1 = (2⁻¹ : K) • T.1.2.1 + ((2⁻¹ : K) + 1) • T.1.2.2 +
              (T.1.1 + (-(2⁻¹ : K)) • T.1.2.1 + (-(2⁻¹ : K) - 1) • T.1.2.2) := by module
          _ = _ := by rw [hrel, add_zero]
      have c1 : (2⁻¹ : K) + ((2⁻¹ : K) + 1) = 2 := by field_simp [h2]; ring
      calc T.1.1 = ((2⁻¹ : K) + ((2⁻¹ : K) + 1)) • D +
              ((2⁻¹ : K) + ((2⁻¹ : K) + 1)) • M - N := by rw [hA1, hB, hC]; module
        _ = (2 : K) • D + (2 : K) • M - N := by rw [c1]
    have hDN : D - N = 0 := hperf.linearMap_eq_zero fun x y ↦ by
      have hxy := hderiv x y; rw [hA, hB, hC] at hxy
      have hDer := mem_derivationSubmodule_iff.mp hD x y
      have hML := mem_centroidSubmodule_iff.mp hM x y
      have hMR := hμ.apply_right_of_mem_centroid hM x y
      have hNL := mem_centroidSubmodule_iff.mp hN x y
      have hNR := hμ.apply_right_of_mem_centroid hN x y
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub,
        ← hML, ← hMR, ← hNL, ← hNR] at hxy ⊢
      have hxy' : (2 : K) • D (μ x y) + (2 : K) • M (μ x y) - N (μ x y) =
          D (μ x y) + (2 : K) • M (μ x y) := by rw [hxy, hDer]; module
      calc D (μ x y) - N (μ x y) = ((2 : K) • D (μ x y) + (2 : K) • M (μ x y) - N (μ x y)) -
            (D (μ x y) + (2 : K) • M (μ x y)) := by module
        _ = 0 := by rw [hxy', sub_self]
    have hDeqN : D = N := sub_eq_zero.mp hDN
    have hD0 : D = 0 := by
      have hinf : D ∈ derivationSubmodule μ ⊓ centroidSubmodule μ :=
        Submodule.mem_inf.mpr ⟨hD, hDeqN ▸ hN⟩
      rwa [derivationSubmodule_inf_centroidSubmodule_eq_bot hμ (Or.inr hperf),
        Submodule.mem_bot] at hinf
    have hN0 : N = 0 := hDeqN.symm.trans hD0
    refine ⟨⟨(2 : K) • M, (centroidSubmodule μ).smul_mem 2 hM⟩, ?_⟩
    have hc2 : (1 : K) + -(2⁻¹ : K) = 2⁻¹ := by field_simp [h2]; ring
    ext x
    · simp [f, hA, hD0, hN0]
    · simp [f, hB, hD0, hN0, smul_smul, h2i]
    · simp [f, hC, hD0, hN0, hc2, smul_smul, h2i]
  exact (LinearEquiv.ofBijective f hbij).symm

@[simp] theorem prop2_7_tDerivationNegHalfEquivCentroid_symm_apply (hμ : IsSymmOrSkew μ)
    (hperf : IsPerfect μ) (hQC : quasiCentroidSubmodule μ = centroidSubmodule μ)
    (hQDer : quasiDerivationSubmodule μ = derivationSubmodule μ ⊔ centroidSubmodule μ)
    (M : centroidSubmodule μ) :
    (prop2_7_tDerivationNegHalfEquivCentroid hμ hperf hQC hQDer).symm M =
      phi3 hμ 1 (-(2⁻¹ : K)) ⟨M.1, centroidSubmodule_def μ ▸ M.2⟩ := by rfl

/-- **Proposition 2.8**: On a perfect algebra with $\mathrm{QDer} = \mathrm{Der} \oplus \mathrm{C}$,
$\mathrm{NDer}(\mathfrak{A}) \simeq \mathrm{Der}(\mathfrak{A}) \times \mathrm{C}(\mathfrak{A})$
with inverse $\varphi_8(D, M) = (D + M, D + \frac{1}{2} M)$. -/
noncomputable def prop2_8_nearlyDerivationEquivDerProdCentroid (hμ : IsSymmOrSkew μ)
    (hperf : IsPerfect μ)
    (hQDer : quasiDerivationSubmodule μ = derivationSubmodule μ ⊔ centroidSubmodule μ) :
    nearlyDerivationSubmodule μ ≃ₗ[K] derivationSubmodule μ × centroidSubmodule μ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  let e := (LinearEquiv.ofEq _ _ (derivationSubmodule_def μ)).prodCongr
    (LinearEquiv.ofEq _ _ (centroidSubmodule_def μ))
  let f : derivationSubmodule μ × centroidSubmodule μ →ₗ[K] nearlyDerivationSubmodule μ :=
    (phi8 hμ 1 1).comp e.toLinearMap
  have hbij : Function.Bijective f := by
    have h12 : (1 : K) ≠ 2 * 1 := fun h ↦ one_ne_zero (by linear_combination -h : (1 : K) = 0)
    refine ⟨(phi8_injective hμ h12).comp e.injective, fun PQ ↦ ?_⟩
    have hQ : PQ.1.2 ∈ quasiDerivationSubmodule μ :=
      mem_quasiDerivationSubmodule_iff.mpr ⟨PQ.1.1, PQ.2⟩
    rw [hQDer, Submodule.mem_sup] at hQ; rcases hQ with ⟨D, hD, M', hM', hQeq⟩
    set M : Module.End K V := (2 : K) • M'
    have hM : M ∈ centroidSubmodule μ := (centroidSubmodule μ).smul_mem 2 hM'
    have hQeq' : PQ.1.2 = D + (2⁻¹ : K) • M := by
      rw [← hQeq]; simp [M, smul_smul, inv_mul_cancel₀ h2]
    have hPeq : PQ.1.1 = D + M := hperf.linearMap_ext fun x y ↦ by
      have hxy := mem_nearlyDerivationSubmodule_iff.mp PQ.2 x y; rw [hQeq'] at hxy
      have hDer := mem_derivationSubmodule_iff.mp hD x y
      have hML := mem_centroidSubmodule_iff.mp hM x y
      have hMR := hμ.apply_right_of_mem_centroid hM x y
      have hhalf : (2⁻¹ : K) + 2⁻¹ = 1 := by field_simp [h2]; ring
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        ← hML, ← hMR] at hxy ⊢
      calc PQ.1.1 (μ x y) = μ (D x) y + μ x (D y) +
            ((2⁻¹ : K) • M (μ x y) + (2⁻¹ : K) • M (μ x y)) := by rw [hxy]; abel
        _ = D (μ x y) + M (μ x y) := by rw [← hDer, ← add_smul, hhalf, one_smul]
    exact ⟨(⟨D, hD⟩, ⟨M, hM⟩), by ext x <;> simp [f, e, hPeq, hQeq']⟩
  exact (LinearEquiv.ofBijective f hbij).symm

@[simp] theorem prop2_8_nearlyDerivationEquivDerProdCentroid_symm_apply (hμ : IsSymmOrSkew μ)
    (hperf : IsPerfect μ)
    (hQDer : quasiDerivationSubmodule μ = derivationSubmodule μ ⊔ centroidSubmodule μ)
    (DM : derivationSubmodule μ × centroidSubmodule μ) :
    (prop2_8_nearlyDerivationEquivDerProdCentroid hμ hperf hQDer).symm DM =
      phi8 hμ 1 1 (⟨DM.1.1, derivationSubmodule_def μ ▸ DM.1.2⟩,
        ⟨DM.2.1, centroidSubmodule_def μ ▸ DM.2.2⟩) := by rfl

end PerfectAlgebras

section GeneralizedExtendedDerivations
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Remark 2.3**: For $k \in \mathbb{N}$ and $\Omega \in \mathrm{M}((3k - 1) \times 3k, K)$, a
$k$-tuple of triples is a *generalized $\Omega$-derivation* of $(V, \mu)$ if for every
$i < 3k - 1$, $\sum_{m=0}^{k-1} (\Omega_{i, 3m} A_m + \Omega_{i, 3m + 1} B_m +
\Omega_{i, 3m + 2} C_m) = 0$, and $A_j \mu(x, y) = \mu(B_j x, y) + \mu(x, C_j y)$ for all
$j, x, y$. -/
def IsGeneralizedExtendedDerivation (k : ℕ) (μ : V →ₗ[K] V →ₗ[K] V)
    (Ω : Matrix (Fin (3 * k - 1)) (Fin (3 * k)) K)
    (T : Fin k → Module.End K V × Module.End K V × Module.End K V) : Prop :=
  (∀ i : Fin (3 * k - 1), ∑ m : Fin k, (Ω i ⟨3 * m.1, by omega⟩ • (T m).1 +
    Ω i ⟨3 * m.1 + 1, by omega⟩ • (T m).2.1 + Ω i ⟨3 * m.1 + 2, by omega⟩ • (T m).2.2) = 0) ∧
  (∀ (j : Fin k) (x y : V), (T j).1 (μ x y) = μ ((T j).2.1 x) y + μ x ((T j).2.2 y))

theorem isGeneralizedExtendedDerivation_def (k : ℕ) (μ : V →ₗ[K] V →ₗ[K] V)
    (Ω : Matrix (Fin (3 * k - 1)) (Fin (3 * k)) K)
    (T : Fin k → Module.End K V × Module.End K V × Module.End K V) :
    IsGeneralizedExtendedDerivation k μ Ω T =
      ((∀ i : Fin (3 * k - 1), ∑ m : Fin k, (Ω i ⟨3 * m.1, by omega⟩ • (T m).1 +
        Ω i ⟨3 * m.1 + 1, by omega⟩ • (T m).2.1 + Ω i ⟨3 * m.1 + 2, by omega⟩ • (T m).2.2) = 0) ∧
       (∀ (j : Fin k) (x y : V), (T j).1 (μ x y) = μ ((T j).2.1 x) y + μ x ((T j).2.2 y))) := by rfl

@[simp] theorem isGeneralizedExtendedDerivation_iff {k : ℕ} {μ : V →ₗ[K] V →ₗ[K] V}
    {Ω : Matrix (Fin (3 * k - 1)) (Fin (3 * k)) K}
    {T : Fin k → Module.End K V × Module.End K V × Module.End K V} :
    IsGeneralizedExtendedDerivation k μ Ω T ↔
      (∀ i : Fin (3 * k - 1), ∑ m : Fin k, (Ω i ⟨3 * m.1, by omega⟩ • (T m).1 +
        Ω i ⟨3 * m.1 + 1, by omega⟩ • (T m).2.1 + Ω i ⟨3 * m.1 + 2, by omega⟩ • (T m).2.2) = 0) ∧
      (∀ (j : Fin k) (x y : V), (T j).1 (μ x y) = μ ((T j).2.1 x) y + μ x ((T j).2.2 y)) := Iff.rfl

/-- **Remark 2.3**: The $K$-vector space of generalized $\Omega$-derivations. -/
def generalizedExtendedDerivationSubmodule (k : ℕ) (μ : V →ₗ[K] V →ₗ[K] V)
    (Ω : Matrix (Fin (3 * k - 1)) (Fin (3 * k)) K) :
    Submodule K (Fin k → Module.End K V × Module.End K V × Module.End K V) where
  carrier := {T | IsGeneralizedExtendedDerivation k μ Ω T}
  add_mem' {S T} hS hT := ⟨fun i ↦ by
    have h1 := hS.1 i; have h2 := hT.1 i
    calc _ = (∑ m : Fin k, (Ω i ⟨3 * m.1, by omega⟩ • (S m).1 +
            Ω i ⟨3 * m.1 + 1, by omega⟩ • (S m).2.1 + Ω i ⟨3 * m.1 + 2, by omega⟩ • (S m).2.2)) +
          ∑ m : Fin k, (Ω i ⟨3 * m.1, by omega⟩ • (T m).1 +
            Ω i ⟨3 * m.1 + 1, by omega⟩ • (T m).2.1 + Ω i ⟨3 * m.1 + 2, by omega⟩ • (T m).2.2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; module
      _ = 0 := by rw [h1, h2, add_zero],
    fun j x y ↦ by
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add,
        hS.2 j x y, hT.2 j x y]; abel⟩
  zero_mem' := by simp [IsGeneralizedExtendedDerivation]
  smul_mem' c {T} hT := ⟨fun i ↦ by
    calc _ = c • ∑ m : Fin k, (Ω i ⟨3 * m.1, by omega⟩ • (T m).1 +
            Ω i ⟨3 * m.1 + 1, by omega⟩ • (T m).2.1 + Ω i ⟨3 * m.1 + 2, by omega⟩ • (T m).2.2) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]; module
      _ = 0 := by rw [hT.1 i, smul_zero],
    fun j x y ↦ by
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul,
        hT.2 j x y, smul_add]⟩

theorem generalizedExtendedDerivationSubmodule_def (k : ℕ) (μ : V →ₗ[K] V →ₗ[K] V)
    (Ω : Matrix (Fin (3 * k - 1)) (Fin (3 * k)) K) :
    (generalizedExtendedDerivationSubmodule k μ Ω :
        Set (Fin k → Module.End K V × Module.End K V × Module.End K V)) =
      {T | IsGeneralizedExtendedDerivation k μ Ω T} := by rfl

@[simp] theorem mem_generalizedExtendedDerivationSubmodule_iff {k : ℕ} {μ : V →ₗ[K] V →ₗ[K] V}
    {Ω : Matrix (Fin (3 * k - 1)) (Fin (3 * k)) K}
    {T : Fin k → Module.End K V × Module.End K V × Module.End K V} :
    T ∈ generalizedExtendedDerivationSubmodule k μ Ω ↔
      (∀ i : Fin (3 * k - 1), ∑ m : Fin k, (Ω i ⟨3 * m.1, by omega⟩ • (T m).1 +
        Ω i ⟨3 * m.1 + 1, by omega⟩ • (T m).2.1 + Ω i ⟨3 * m.1 + 2, by omega⟩ • (T m).2.2) = 0) ∧
      (∀ (j : Fin k) (x y : V), (T j).1 (μ x y) = μ ((T j).2.1 x) y + μ x ((T j).2.2 y)) := Iff.rfl

/-- **Remark 2.3 ($k = 1$ recovery)**: Evaluation at $0$ gives a linear isomorphism between
generalized extended derivations for $k = 1$ and $\mathrm{Der}_{\Omega}(\mathfrak{A})$. -/
def generalizedExtendedDerivationEquivOne (μ : V →ₗ[K] V →ₗ[K] V)
    (Ω : Matrix (Fin 2) (Fin 3) K) :
    generalizedExtendedDerivationSubmodule 1 μ Ω ≃ₗ[K] extendedDerivationSubmodule μ Ω where
  toFun T := ⟨T.1 0, mem_extendedDerivationSubmodule_iff.mpr <| by
    rcases mem_generalizedExtendedDerivationSubmodule_iff.mp T.2 with ⟨hrows, hderiv⟩
    exact ⟨by simpa [Fin.sum_univ_one] using hrows 0,
      by simpa [Fin.sum_univ_one] using hrows 1, hderiv 0⟩⟩
  invFun T := ⟨fun _ ↦ T.1, mem_generalizedExtendedDerivationSubmodule_iff.mpr <| by
    rcases mem_extendedDerivationSubmodule_iff.mp T.2 with ⟨h0, h1, hderiv⟩
    refine ⟨fun i ↦ ?_, fun _ x y ↦ hderiv x y⟩
    fin_cases i
    · simpa [Fin.sum_univ_one] using h0
    · simpa [Fin.sum_univ_one] using h1⟩
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  left_inv T := by ext i <;> fin_cases i <;> rfl
  right_inv _ := by ext <;> rfl

@[simp] theorem generalizedExtendedDerivationEquivOne_apply (μ : V →ₗ[K] V →ₗ[K] V)
    (Ω : Matrix (Fin 2) (Fin 3) K) (T : generalizedExtendedDerivationSubmodule 1 μ Ω) :
    (generalizedExtendedDerivationEquivOne μ Ω T :
      Module.End K V × Module.End K V × Module.End K V) = T.1 0 := by rfl

@[simp] theorem generalizedExtendedDerivationEquivOne_symm_apply (μ : V →ₗ[K] V →ₗ[K] V)
    (Ω : Matrix (Fin 2) (Fin 3) K) (T : extendedDerivationSubmodule μ Ω) (i : Fin 1) :
    ((generalizedExtendedDerivationEquivOne μ Ω).symm T :
      Fin 1 → Module.End K V × Module.End K V × Module.End K V) i = T.1 := by rfl

end GeneralizedExtendedDerivations

end Papers.arxiv_2402_06924

end
