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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2402_06924.Subspaces

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Section 3: $\mathrm{GL}(V)$-Action, Degenerations, and Proposition 3.1

This module formalizes Section 3 up to Proposition 3.1 (`main.tex:542-569`) of Edison Alberto
Fernández-Culma, *Extended derivations of algebras* (`arXiv:2402.06924`):

* **$\mathrm{GL}(V)$-action (`main.tex:544-548`)**: `glActMultilinear`, `glActBilin`, `glConjEnd`,
  group-action laws, and orbit characterization of isomorphism
  (`areIsomorphic_iff_exists_glActBilin`).
* **$\chi_\Omega$ and equivariance (`main.tex:551-557`)**: `chiOmega`,
  `ker_chiOmega_eq_extendedDerivationSubmodule`, `chiOmega_glActBilin`, `extendedDerivationGlEquiv`,
  `finrank_extendedDerivationSubmodule_glActBilin`, and
  `finrank_extendedDerivationSubmodule_of_areIsomorphic`.
* **Topology on $L^2(\mathbb{C}^n; \mathbb{C}^n)$ and Definition 3.1 (`main.tex:558-562`)**:
  `BilinSpace`, `structureConstants`, `bilinToContMultilinear`,
  `contMultilinearEquivStructureConstants`, `glOrbit`, and `DegeneratesTo`.
* **Upper semi-continuity of nullity and Proposition 3.1 (`main.tex:564-568`)**:
  `isClosed_setOf_finrank_ker_ge`, `isOpen_setOf_matrix_rank_ge`, `isClosed_setOf_matrix_rank_le`,
  `DegeneratesTo.finrank_extendedDerivation_le`, and corollaries for $\mathcal{T}(t)$,
  $\mathcal{D}(\alpha_1, \alpha_2, \alpha_3)$, $\mathrm{QC}$, $\mathrm{NDer}$, and $\mathrm{Der}$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_06924

section GLAction

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- **Change-of-basis action (`main.tex:544-547`)**: Action of $\mathrm{GL}(V)$ on $L^k(V; V)$
given by $(g \cdot \mu)(v_1, \dots, v_k) = g(\mu(g^{-1} v_1, \dots, g^{-1} v_k))$. -/
def glActMultilinear {k : ℕ} (g : LinearMap.GeneralLinearGroup K V)
    (μ : MultilinearSpace K k V V) : MultilinearSpace K k V V :=
  g.val.compMultilinearMap (μ.compLinearMap fun _ ↦ g.inv)

@[simp]
theorem glActMultilinear_apply {k : ℕ} (g : LinearMap.GeneralLinearGroup K V)
    (μ : MultilinearSpace K k V V) (v : Fin k → V) :
    glActMultilinear g μ v = g.val (μ fun i ↦ g.inv (v i)) := by rfl

theorem glActMultilinear_one {k : ℕ} (μ : MultilinearSpace K k V V) :
    glActMultilinear (1 : LinearMap.GeneralLinearGroup K V) μ = μ := by ext v; simp

theorem glActMultilinear_mul {k : ℕ} (g h : LinearMap.GeneralLinearGroup K V)
    (μ : MultilinearSpace K k V V) :
    glActMultilinear (g * h) μ = glActMultilinear g (glActMultilinear h μ) := by ext v; simp

/-- **Change-of-basis action on bilinear products (`main.tex:546-548`)**:
$(g \cdot \mu)(x, y) = g(\mu(g^{-1} x, g^{-1} y))$. -/
def glActBilin (g : LinearMap.GeneralLinearGroup K V) (μ : V →ₗ[K] V →ₗ[K] V) :
    V →ₗ[K] V →ₗ[K] V :=
  LinearMap.mk₂ K (fun x y ↦ g.val (μ (g.inv x) (g.inv y)))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp]
theorem glActBilin_apply (g : LinearMap.GeneralLinearGroup K V) (μ : V →ₗ[K] V →ₗ[K] V)
    (x y : V) : glActBilin g μ x y = g.val (μ (g.inv x) (g.inv y)) := by rfl

theorem glActBilin_one (μ : V →ₗ[K] V →ₗ[K] V) :
    glActBilin (1 : LinearMap.GeneralLinearGroup K V) μ = μ := by ext x y; simp

theorem glActBilin_mul (g h : LinearMap.GeneralLinearGroup K V) (μ : V →ₗ[K] V →ₗ[K] V) :
    glActBilin (g * h) μ = glActBilin g (glActBilin h μ) := by ext x y; simp

/-- **Orbit characterization of algebra isomorphism (`main.tex:548`)**: Two algebra structures
$(V, \mu)$ and $(V, \lambda)$ are isomorphic iff $\lambda = g \cdot \mu$ for some
$g \in \mathrm{GL}(V)$. -/
theorem areIsomorphic_iff_exists_glActBilin {μ lam : V →ₗ[K] V →ₗ[K] V} :
    AreIsomorphic μ lam ↔ ∃ g : LinearMap.GeneralLinearGroup K V, glActBilin g μ = lam := by
  rw [areIsomorphic_iff]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv T, ?_⟩
    ext x y
    change T (μ (T.symm x) (T.symm y)) = lam x y
    rw [isAlgebraIso_iff.mp hT (T.symm x) (T.symm y), T.apply_symm_apply, T.apply_symm_apply]
  · rintro ⟨g, rfl⟩
    refine ⟨g.toLinearEquiv, isAlgebraIso_iff.mpr fun x y ↦ ?_⟩
    have hinv : ∀ z : V, g.inv (g.val z) = z := fun z ↦ by
      change (g.inv * g.val) z = z; rw [g.inv_val]; rfl
    simp only [glActBilin_apply, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, hinv]

/-- Conjugation action of $\mathrm{GL}(V)$ on $L^1(V; V) = \mathrm{End}_K(V)$ (`main.tex:546, 555`):
$g \cdot A = g \circ A \circ g^{-1}$. -/
def glConjEnd (g : LinearMap.GeneralLinearGroup K V) (A : Module.End K V) : Module.End K V :=
  g.val ∘ₗ A ∘ₗ g.inv

@[simp]
theorem glConjEnd_apply (g : LinearMap.GeneralLinearGroup K V) (A : Module.End K V) (x : V) :
    glConjEnd g A x = g.val (A (g.inv x)) := by rfl

theorem glConjEnd_one (A : Module.End K V) :
    glConjEnd (1 : LinearMap.GeneralLinearGroup K V) A = A := by ext x; simp

theorem glConjEnd_mul (g h : LinearMap.GeneralLinearGroup K V) (A : Module.End K V) :
    glConjEnd (g * h) A = glConjEnd g (glConjEnd h A) := by ext x; simp

end GLAction

section ChiOmega

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- **The defining linear operator $\chi_\Omega(\mu)$ (`main.tex:551-554`)**: Sends $(A, B, C)$ to
$((a_1 A + a_2 B + a_3 C, a_4 A + a_5 B + a_6 C), (x, y) \mapsto A\mu(x, y) - \mu(B x, y) -
\mu(x, C y))$. -/
def chiOmega (Ω : Matrix (Fin 2) (Fin 3) K) (μ : V →ₗ[K] V →ₗ[K] V) :
    (Module.End K V × Module.End K V × Module.End K V) →ₗ[K]
      ((Module.End K V × Module.End K V) × (V →ₗ[K] V →ₗ[K] V)) where
  toFun T :=
    ((Ω 0 0 • T.1 + Ω 0 1 • T.2.1 + Ω 0 2 • T.2.2,
      Ω 1 0 • T.1 + Ω 1 1 • T.2.1 + Ω 1 2 • T.2.2),
      LinearMap.mk₂ K (fun x y ↦ T.1 (μ x y) - μ (T.2.1 x) y - μ x (T.2.2 y))
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
        (fun _ _ _ ↦ by simp only [map_add]; abel)
        (fun _ _ _ ↦ by simp only [map_smul, smul_sub]))
  map_add' _ _ := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [Prod.fst_add, Prod.snd_add, smul_add]; abel
    · simp only [Prod.fst_add, Prod.snd_add, smul_add]; abel
    · ext x y
      simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, LinearMap.mk₂_apply, map_add]
      abel
  map_smul' c _ := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm _ c]
    · simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm _ c]
    · ext x y
      simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply,
        LinearMap.mk₂_apply, map_smul, smul_sub]

@[simp]
theorem chiOmega_apply_fst_fst (Ω : Matrix (Fin 2) (Fin 3) K) (μ : V →ₗ[K] V →ₗ[K] V)
    (T : Module.End K V × Module.End K V × Module.End K V) :
    (chiOmega Ω μ T).1.1 = Ω 0 0 • T.1 + Ω 0 1 • T.2.1 + Ω 0 2 • T.2.2 := by rfl

@[simp]
theorem chiOmega_apply_fst_snd (Ω : Matrix (Fin 2) (Fin 3) K) (μ : V →ₗ[K] V →ₗ[K] V)
    (T : Module.End K V × Module.End K V × Module.End K V) :
    (chiOmega Ω μ T).1.2 = Ω 1 0 • T.1 + Ω 1 1 • T.2.1 + Ω 1 2 • T.2.2 := by rfl

@[simp]
theorem chiOmega_apply_snd (Ω : Matrix (Fin 2) (Fin 3) K) (μ : V →ₗ[K] V →ₗ[K] V)
    (T : Module.End K V × Module.End K V × Module.End K V) (x y : V) :
    (chiOmega Ω μ T).2 x y = T.1 (μ x y) - μ (T.2.1 x) y - μ x (T.2.2 y) := by rfl

private theorem chiOmega_zero_add (μ₁ μ₂ : V →ₗ[K] V →ₗ[K] V) :
    chiOmega (0 : Matrix (Fin 2) (Fin 3) K) (μ₁ + μ₂) = chiOmega 0 μ₁ + chiOmega 0 μ₂ := by
  refine LinearMap.ext fun T ↦ Prod.ext (Prod.ext (by simp) (by simp)) ?_
  ext x y; simp only [LinearMap.add_apply, Prod.snd_add, chiOmega_apply_snd, map_add]; abel

private theorem chiOmega_zero_smul (c : K) (μ : V →ₗ[K] V →ₗ[K] V) :
    chiOmega (0 : Matrix (Fin 2) (Fin 3) K) (c • μ) = c • chiOmega 0 μ := by
  refine LinearMap.ext fun T ↦ Prod.ext (Prod.ext (by simp) (by simp)) ?_
  ext x y; simp only [LinearMap.smul_apply, Prod.smul_snd, chiOmega_apply_snd, map_smul, smul_sub]

private theorem chiOmega_eq_add (Ω : Matrix (Fin 2) (Fin 3) K) (μ : V →ₗ[K] V →ₗ[K] V) :
    chiOmega Ω μ = chiOmega Ω 0 + chiOmega 0 μ :=
  LinearMap.ext fun _ ↦ Prod.ext (Prod.ext (by simp) (by simp)) (by ext x y; simp)

/-- **Kernel identity (`main.tex:556`)**: $\ker \chi_\Omega(\mu) = \mathrm{Der}_\Omega(V, \mu)$. -/
theorem ker_chiOmega_eq_extendedDerivationSubmodule (Ω : Matrix (Fin 2) (Fin 3) K)
    (μ : V →ₗ[K] V →ₗ[K] V) :
    LinearMap.ker (chiOmega Ω μ) = extendedDerivationSubmodule μ Ω := by
  ext T
  simp only [LinearMap.mem_ker, mem_extendedDerivationSubmodule_iff, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero, chiOmega_apply_fst_fst, chiOmega_apply_fst_snd, LinearMap.ext_iff,
    LinearMap.zero_apply, chiOmega_apply_snd]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨h0, h1, fun x y ↦ by have hxy := h2 x y; rw [sub_sub, sub_eq_zero] at hxy; exact hxy⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, h1⟩, fun x y ↦ by rw [h2 x y]; abel⟩

/-- Diagonal $\mathrm{GL}(V)$-action on triples $(A, B, C) \in (L^1(V; V))^3$ (`main.tex:555`). -/
def glActTriple (g : LinearMap.GeneralLinearGroup K V) :
    (Module.End K V × Module.End K V × Module.End K V) →ₗ[K]
      (Module.End K V × Module.End K V × Module.End K V) where
  toFun T := (glConjEnd g T.1, glConjEnd g T.2.1, glConjEnd g T.2.2)
  map_add' _ _ := by ext x <;> simp
  map_smul' _ _ := by ext x <;> simp

@[simp]
theorem glActTriple_apply (g : LinearMap.GeneralLinearGroup K V)
    (T : Module.End K V × Module.End K V × Module.End K V) :
    glActTriple g T = (glConjEnd g T.1, glConjEnd g T.2.1, glConjEnd g T.2.2) := by rfl

theorem glActTriple_one (T : Module.End K V × Module.End K V × Module.End K V) :
    glActTriple (1 : LinearMap.GeneralLinearGroup K V) T = T := by simp [glConjEnd_one]

theorem glActTriple_mul (g h : LinearMap.GeneralLinearGroup K V)
    (T : Module.End K V × Module.End K V × Module.End K V) :
    glActTriple (g * h) T = glActTriple g (glActTriple h T) := by simp [glConjEnd_mul]

/-- Diagonal $\mathrm{GL}(V)$-action on the codomain $(L^1(V; V))^2 \times L^2(V; V)$ of
$\chi_\Omega$ (`main.tex:555`). -/
def glActCodomain (g : LinearMap.GeneralLinearGroup K V) :
    ((Module.End K V × Module.End K V) × (V →ₗ[K] V →ₗ[K] V)) →ₗ[K]
      ((Module.End K V × Module.End K V) × (V →ₗ[K] V →ₗ[K] V)) where
  toFun Y := ((glConjEnd g Y.1.1, glConjEnd g Y.1.2), glActBilin g Y.2)
  map_add' _ _ := Prod.ext (Prod.ext (by ext x; simp) (by ext x; simp)) (by ext x y; simp)
  map_smul' _ _ := Prod.ext (Prod.ext (by ext x; simp) (by ext x; simp)) (by ext x y; simp)

@[simp]
theorem glActCodomain_apply (g : LinearMap.GeneralLinearGroup K V)
    (Y : (Module.End K V × Module.End K V) × (V →ₗ[K] V →ₗ[K] V)) :
    glActCodomain g Y = ((glConjEnd g Y.1.1, glConjEnd g Y.1.2), glActBilin g Y.2) := by rfl

/-- **$\mathrm{GL}(V)$-equivariance of $\chi_\Omega$ (`main.tex:555`)**:
$\chi_\Omega(g \cdot \mu)(T) = g \cdot \chi_\Omega(\mu)(g^{-1} \cdot T)$. -/
theorem chiOmega_glActBilin (Ω : Matrix (Fin 2) (Fin 3) K)
    (g : LinearMap.GeneralLinearGroup K V) (μ : V →ₗ[K] V →ₗ[K] V)
    (T : Module.End K V × Module.End K V × Module.End K V) :
    chiOmega Ω (glActBilin g μ) T = glActCodomain g (chiOmega Ω μ (glActTriple g⁻¹ T)) := by
  have hgg : ∀ z : V, (g : V →ₗ[K] V) ((↑g⁻¹ : V →ₗ[K] V) z) = z := fun z ↦ by
    change (g * g⁻¹ : LinearMap.GeneralLinearGroup K V).val z = z; simp
  refine Prod.ext (Prod.ext (by ext x; simp [hgg]) (by ext x; simp [hgg])) ?_
  ext x y
  simp only [chiOmega_apply_snd, glActBilin_apply, glActCodomain_apply, glActTriple_apply,
    glConjEnd_apply, Units.inv_eq_val_inv, inv_inv, map_sub, hgg]

/-- **Orbit invariance of extended derivations (`main.tex:556`)**: Conjugation restricts to a
linear isomorphism $\mathrm{Der}_\Omega(V, \mu) \simeq \mathrm{Der}_\Omega(V, g \cdot \mu)$. -/
def extendedDerivationGlEquiv (g : LinearMap.GeneralLinearGroup K V) (μ : V →ₗ[K] V →ₗ[K] V)
    (Ω : Matrix (Fin 2) (Fin 3) K) :
    extendedDerivationSubmodule μ Ω ≃ₗ[K] extendedDerivationSubmodule (glActBilin g μ) Ω where
  toFun T := ⟨glActTriple g T.1, by
    rw [← ker_chiOmega_eq_extendedDerivationSubmodule, LinearMap.mem_ker, chiOmega_glActBilin,
      ← glActTriple_mul, inv_mul_cancel, glActTriple_one]
    have hT : chiOmega Ω μ T.1 = 0 := by
      rw [← LinearMap.mem_ker, ker_chiOmega_eq_extendedDerivationSubmodule]; exact T.2
    rw [hT, map_zero]⟩
  invFun T := ⟨glActTriple g⁻¹ T.1, by
    have hT : chiOmega Ω (glActBilin g μ) T.1 = 0 := by
      rw [← LinearMap.mem_ker, ker_chiOmega_eq_extendedDerivationSubmodule]; exact T.2
    rw [← ker_chiOmega_eq_extendedDerivationSubmodule, LinearMap.mem_ker]
    have h0 : chiOmega Ω (glActBilin g⁻¹ (glActBilin g μ)) (glActTriple g⁻¹ T.1) = 0 := by
      rw [chiOmega_glActBilin, inv_inv, ← glActTriple_mul, mul_inv_cancel, glActTriple_one,
        hT, map_zero]
    rwa [← glActBilin_mul, inv_mul_cancel, glActBilin_one] at h0⟩
  map_add' _ _ := by ext x <;> simp
  map_smul' _ _ := by ext x <;> simp
  left_inv T := Subtype.ext <| by
    change glActTriple g⁻¹ (glActTriple g T.1) = T.1
    rw [← glActTriple_mul, inv_mul_cancel, glActTriple_one]
  right_inv T := Subtype.ext <| by
    change glActTriple g (glActTriple g⁻¹ T.1) = T.1
    rw [← glActTriple_mul, mul_inv_cancel, glActTriple_one]

@[simp]
theorem extendedDerivationGlEquiv_apply (g : LinearMap.GeneralLinearGroup K V)
    (μ : V →ₗ[K] V →ₗ[K] V) (Ω : Matrix (Fin 2) (Fin 3) K)
    (T : extendedDerivationSubmodule μ Ω) :
    (extendedDerivationGlEquiv g μ Ω T :
      Module.End K V × Module.End K V × Module.End K V) = glActTriple g T.1 := by rfl

/-- Dimension invariance of $\mathrm{Der}_\Omega$ under the $\mathrm{GL}(V)$-action
(`main.tex:556`). -/
theorem finrank_extendedDerivationSubmodule_glActBilin (g : LinearMap.GeneralLinearGroup K V)
    (μ : V →ₗ[K] V →ₗ[K] V) (Ω : Matrix (Fin 2) (Fin 3) K) :
    Module.finrank K (extendedDerivationSubmodule (glActBilin g μ) Ω) =
      Module.finrank K (extendedDerivationSubmodule μ Ω) :=
  (extendedDerivationGlEquiv g μ Ω).symm.finrank_eq

private theorem conj_mem_extendedDerivation {W : Type*} [AddCommGroup W] [Module K W]
    {μ : V →ₗ[K] V →ₗ[K] V} {lam : W →ₗ[K] W →ₗ[K] W} {T : V ≃ₗ[K] W}
    (hT : IsAlgebraIso μ lam T) {Ω : Matrix (Fin 2) (Fin 3) K}
    {S : Module.End K V × Module.End K V × Module.End K V}
    (hS : S ∈ extendedDerivationSubmodule μ Ω) :
    ((T : V →ₗ[K] W) ∘ₗ S.1 ∘ₗ (T.symm : W →ₗ[K] V),
      (T : V →ₗ[K] W) ∘ₗ S.2.1 ∘ₗ (T.symm : W →ₗ[K] V),
      (T : V →ₗ[K] W) ∘ₗ S.2.2 ∘ₗ (T.symm : W →ₗ[K] V)) ∈ extendedDerivationSubmodule lam Ω := by
  have hT' := isAlgebraIso_iff.mp hT
  have hT'' := isAlgebraIso_iff.mp hT.symm
  rcases mem_extendedDerivationSubmodule_iff.mp hS with ⟨h0, h1, hderiv⟩
  refine mem_extendedDerivationSubmodule_iff.mpr ⟨?_, ?_, fun x y ↦ ?_⟩
  · ext w; simpa [map_add, map_smul] using congr_arg T (LinearMap.congr_fun h0 (T.symm w))
  · ext w; simpa [map_add, map_smul] using congr_arg T (LinearMap.congr_fun h1 (T.symm w))
  · have hxy := congr_arg T (hderiv (T.symm x) (T.symm y))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add] at hxy ⊢
    rw [hT'' x y, hxy, hT' (S.2.1 (T.symm x)) (T.symm y),
      hT' (T.symm x) (S.2.2 (T.symm y)), T.apply_symm_apply, T.apply_symm_apply]

/-- Transfer of extended derivations across any algebra isomorphism
$T : (V, \mu) \simeq (W, \lambda)$ (`main.tex:544, 556`). -/
def extendedDerivationIsoEquiv {W : Type*} [AddCommGroup W] [Module K W]
    {μ : V →ₗ[K] V →ₗ[K] V} {lam : W →ₗ[K] W →ₗ[K] W} {T : V ≃ₗ[K] W}
    (hT : IsAlgebraIso μ lam T) (Ω : Matrix (Fin 2) (Fin 3) K) :
    extendedDerivationSubmodule μ Ω ≃ₗ[K] extendedDerivationSubmodule lam Ω where
  toFun S := ⟨_, conj_mem_extendedDerivation hT S.2⟩
  invFun S := ⟨_, conj_mem_extendedDerivation hT.symm S.2⟩
  map_add' _ _ := by ext v <;> simp
  map_smul' _ _ := by ext v <;> simp
  left_inv _ := by ext v <;> simp
  right_inv _ := by ext w <;> simp

/-- Isomorphic algebras have extended derivation spaces of equal dimension (`main.tex:544, 556`). -/
theorem finrank_extendedDerivationSubmodule_of_areIsomorphic {W : Type*} [AddCommGroup W]
    [Module K W] {μ : V →ₗ[K] V →ₗ[K] V} {lam : W →ₗ[K] W →ₗ[K] W}
    (h : AreIsomorphic μ lam) (Ω : Matrix (Fin 2) (Fin 3) K) :
    Module.finrank K (extendedDerivationSubmodule μ Ω) =
      Module.finrank K (extendedDerivationSubmodule lam Ω) := by
  rcases areIsomorphic_iff.mp h with ⟨T, hT⟩
  exact (extendedDerivationIsoEquiv hT Ω).finrank_eq

end ChiOmega

section DegenerationTopology

/-- The space of bilinear algebra structures on $K^n$. -/
abbrev BilinSpace (K : Type*) [CommRing K] (n : ℕ) :=
  (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)

private theorem bilin_eq_sum_structureConstants {K : Type*} [CommRing K] {n : ℕ}
    (μ : BilinSpace K n) (x y : Fin n → K) (k : Fin n) :
    μ x y k = ∑ i : Fin n, ∑ j : Fin n, x i * y j * μ (Pi.single i 1) (Pi.single j 1) k := by
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : K) := by ext i; simp [Pi.single_apply]
  have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : K) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The canonical linear equivalence sending a bilinear product $\mu$ on $K^n$ to its tensor of
structure constants $(i, j, k) \mapsto \mu(e_i, e_j)_k$. -/
def structureConstants {K : Type*} [CommRing K] {n : ℕ} :
    BilinSpace K n ≃ₗ[K] (Fin n → Fin n → Fin n → K) where
  toFun μ i j k := μ (Pi.single i 1) (Pi.single j 1) k
  invFun c :=
    LinearMap.mk₂ K (fun x y k ↦ ∑ i : Fin n, ∑ j : Fin n, x i * y j * c i j k)
      (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
      (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  map_add' _ _ := by ext i j k; rfl
  map_smul' _ _ := by ext i j k; rfl
  left_inv μ := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ funext fun k ↦
    (bilin_eq_sum_structureConstants μ x y k).symm
  right_inv _ := by ext i j k; simp [Pi.single_apply]

@[simp]
theorem structureConstants_apply {K : Type*} [CommRing K] {n : ℕ} (μ : BilinSpace K n)
    (i j k : Fin n) :
    structureConstants μ i j k = μ (Pi.single i 1) (Pi.single j 1) k := by rfl

/-- View a bilinear product on $\mathbb{C}^n$ as a continuous $2$-multilinear map in
$L^2(\mathbb{C}^n; \mathbb{C}^n)$ with its Hausdorff vector space topology (`main.tex:558-559`). -/
def bilinToContMultilinear {n : ℕ} (μ : BilinSpace ℂ n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ) where
  toFun v := μ (v 0) (v 1)
  map_update_add' _ i _ _ := by fin_cases i <;> simp
  map_update_smul' _ i _ _ := by fin_cases i <;> simp
  cont := by
    have hfun : (fun v : Fin 2 → Fin n → ℂ ↦ μ (v 0) (v 1)) =
        fun v k ↦ ∑ i : Fin n, ∑ j : Fin n,
          v 0 i * v 1 j * μ (Pi.single i 1) (Pi.single j 1) k := by
      ext v k; exact bilin_eq_sum_structureConstants μ (v 0) (v 1) k
    rw [hfun]; fun_prop

@[simp]
theorem bilinToContMultilinear_apply {n : ℕ} (μ : BilinSpace ℂ n) (v : Fin 2 → Fin n → ℂ) :
    bilinToContMultilinear μ v = μ (v 0) (v 1) := by rfl

private theorem update_pair_zero {α : Type*} (x y z : α) :
    Function.update ![x, y] 0 z = ![z, y] := by ext i; fin_cases i <;> rfl

private theorem update_pair_one {α : Type*} (x y z : α) :
    Function.update ![x, y] 1 z = ![x, z] := by ext i; fin_cases i <;> rfl

/-- Recover the bilinear product on $\mathbb{C}^n$ from a continuous $2$-multilinear map. -/
def contMultilinearToBilin {n : ℕ}
    (ν : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)) :
    BilinSpace ℂ n :=
  LinearMap.mk₂ ℂ (fun x y ↦ ν ![x, y])
    (fun x₁ x₂ y ↦ by simpa [update_pair_zero] using ν.map_update_add ![x₁, y] 0 x₁ x₂)
    (fun c x y ↦ by simpa [update_pair_zero] using ν.map_update_smul ![x, y] 0 c x)
    (fun x y₁ y₂ ↦ by simpa [update_pair_one] using ν.map_update_add ![x, y₁] 1 y₁ y₂)
    (fun c x y ↦ by simpa [update_pair_one] using ν.map_update_smul ![x, y] 1 c y)

@[simp]
theorem contMultilinearToBilin_apply {n : ℕ}
    (ν : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ))
    (x y : Fin n → ℂ) : contMultilinearToBilin ν x y = ν ![x, y] := by rfl

@[simp]
theorem contMultilinearToBilin_bilinToContMultilinear {n : ℕ} (μ : BilinSpace ℂ n) :
    contMultilinearToBilin (bilinToContMultilinear μ) = μ := by ext x y k; rfl

@[simp]
theorem bilinToContMultilinear_contMultilinearToBilin {n : ℕ}
    (ν : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)) :
    bilinToContMultilinear (contMultilinearToBilin ν) = ν := by
  ext v k
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  change ν ![v 0, v 1] k = ν v k; rw [hv]

/-- The canonical linear equivalence between bilinear products on $\mathbb{C}^n$ and
`ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)`. -/
def bilinEquivContMultilinear (n : ℕ) :
    BilinSpace ℂ n ≃ₗ[ℂ] ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ) where
  toFun := bilinToContMultilinear
  invFun := contMultilinearToBilin
  map_add' _ _ := by ext v k; rfl
  map_smul' _ _ := by ext v k; rfl
  left_inv := contMultilinearToBilin_bilinToContMultilinear
  right_inv := bilinToContMultilinear_contMultilinearToBilin

@[simp]
theorem bilinEquivContMultilinear_apply {n : ℕ} (μ : BilinSpace ℂ n) :
    bilinEquivContMultilinear n μ = bilinToContMultilinear μ := by rfl

@[simp]
theorem bilinEquivContMultilinear_symm_apply {n : ℕ}
    (ν : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)) :
    (bilinEquivContMultilinear n).symm ν = contMultilinearToBilin ν := by rfl

private theorem finiteDimensional_contMultilinear (n : ℕ) :
    FiniteDimensional ℂ (ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)) :=
  ((structureConstants (K := ℂ) (n := n)).symm.trans
    (bilinEquivContMultilinear n)).finiteDimensional

/-- Continuous linear equivalence (hence homeomorphism) between $L^2(\mathbb{C}^n; \mathbb{C}^n)$
and the coordinate space of structure constants $\mathbb{C}^{n \times n \times n}$. -/
noncomputable def contMultilinearEquivStructureConstants (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ) ≃L[ℂ]
      (Fin n → Fin n → Fin n → ℂ) :=
  have : FiniteDimensional ℂ
      (ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)) :=
    finiteDimensional_contMultilinear n
  ((bilinEquivContMultilinear n).symm.trans
    (structureConstants (K := ℂ) (n := n))).toContinuousLinearEquiv

@[simp]
theorem contMultilinearEquivStructureConstants_apply {n : ℕ}
    (ν : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)) :
    contMultilinearEquivStructureConstants n ν =
      structureConstants (contMultilinearToBilin ν) := by rfl

/-- The $\mathrm{GL}(\mathbb{C}^n)$-orbit of $\mu$ inside $L^2(\mathbb{C}^n; \mathbb{C}^n)$
(`main.tex:560-562`). -/
def glOrbit {n : ℕ} (μ : BilinSpace ℂ n) :
    Set (ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)) :=
  {ν | ∃ g : LinearMap.GeneralLinearGroup ℂ (Fin n → ℂ),
    ν = bilinToContMultilinear (glActBilin g μ)}

theorem glOrbit_def {n : ℕ} (μ : BilinSpace ℂ n) :
    glOrbit μ = {ν | ∃ g : LinearMap.GeneralLinearGroup ℂ (Fin n → ℂ),
      ν = bilinToContMultilinear (glActBilin g μ)} := by rfl

@[simp]
theorem mem_glOrbit_iff {n : ℕ} {μ : BilinSpace ℂ n}
    {ν : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)} :
    ν ∈ glOrbit μ ↔ ∃ g : LinearMap.GeneralLinearGroup ℂ (Fin n → ℂ),
      ν = bilinToContMultilinear (glActBilin g μ) := Iff.rfl

/-- **Definition 3.1 (`main.tex:560-562`)**: $(\mathbb{C}^n, \mu)$ *degenerates* to
$(\mathbb{C}^n, \lambda)$ if $\lambda$ lies in the closure of the
$\mathrm{GL}(\mathbb{C}^n)$-orbit of $\mu$ in $L^2(\mathbb{C}^n; \mathbb{C}^n)$. -/
def DegeneratesTo {n : ℕ} (μ lam : BilinSpace ℂ n) : Prop :=
  bilinToContMultilinear lam ∈ closure (glOrbit μ)

theorem degeneratesTo_def {n : ℕ} (μ lam : BilinSpace ℂ n) :
    DegeneratesTo μ lam = (bilinToContMultilinear lam ∈ closure (glOrbit μ)) := by rfl

@[simp]
theorem degeneratesTo_iff {n : ℕ} {μ lam : BilinSpace ℂ n} :
    DegeneratesTo μ lam ↔ bilinToContMultilinear lam ∈ closure (glOrbit μ) := Iff.rfl

theorem DegeneratesTo.refl {n : ℕ} (μ : BilinSpace ℂ n) : DegeneratesTo μ μ :=
  subset_closure ⟨1, by rw [glActBilin_one]⟩

theorem DegeneratesTo.of_areIsomorphic {n : ℕ} {μ lam : BilinSpace ℂ n}
    (h : AreIsomorphic μ lam) : DegeneratesTo μ lam := by
  rcases areIsomorphic_iff_exists_glActBilin.mp h with ⟨g, rfl⟩
  exact subset_closure ⟨g, rfl⟩

/-- Equivalent characterization of degeneration in structure-constant coordinates. -/
theorem degeneratesTo_iff_structureConstants {n : ℕ} (μ lam : BilinSpace ℂ n) :
    DegeneratesTo μ lam ↔
      structureConstants lam ∈ closure (structureConstants ''
        {ν : BilinSpace ℂ n | ∃ g : LinearMap.GeneralLinearGroup ℂ (Fin n → ℂ),
          glActBilin g μ = ν}) := by
  let e := (contMultilinearEquivStructureConstants n).toHomeomorph
  have himg : e '' glOrbit μ = structureConstants ''
      {ν : BilinSpace ℂ n | ∃ g : LinearMap.GeneralLinearGroup ℂ (Fin n → ℂ),
        glActBilin g μ = ν} := by
    ext c
    simp only [Set.mem_image, mem_glOrbit_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨glActBilin g μ, ⟨g, rfl⟩, by simp [e]⟩
    · rintro ⟨ν, ⟨g, rfl⟩, rfl⟩
      exact ⟨bilinToContMultilinear (glActBilin g μ), ⟨g, rfl⟩, by simp [e]⟩
  have hlam : e (bilinToContMultilinear lam) = structureConstants lam := by simp [e]
  rw [degeneratesTo_iff, ← himg, ← e.image_closure, ← hlam]
  exact e.injective.mem_set_image.symm

end DegenerationTopology

section NullityAndObstruction

/-- **Upper semi-continuity of nullity (`main.tex:564`)**: For continuous linear operators
$f : E \to_{\mathbb{C}} F$ with $E$ finite-dimensional, $\{f \mid d \le \dim \ker f\}$ is closed. -/
theorem isClosed_setOf_finrank_ker_ge {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (d : ℕ) :
    IsClosed {f : E →L[ℂ] F | d ≤ Module.finrank ℂ (LinearMap.ker (f : E →ₗ[ℂ] F))} := by
  by_cases hd : Module.finrank ℂ E < d
  · have hempty :
        {f : E →L[ℂ] F | d ≤ Module.finrank ℂ (LinearMap.ker (f : E →ₗ[ℂ] F))} = ∅ := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (Submodule.finrank_le _) hd
    rw [hempty]; exact isClosed_empty
  · push Not at hd
    set r : ℕ := Module.finrank ℂ E - d + 1
    have hcompl :
        {f : E →L[ℂ] F | d ≤ Module.finrank ℂ (LinearMap.ker (f : E →ₗ[ℂ] F))} =
          ({f : E →L[ℂ] F | (r : Cardinal) ≤ (f : E →ₗ[ℂ] F).rank})ᶜ := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      have hfin : Module.Finite ℂ (LinearMap.range (f : E →ₗ[ℂ] F)) :=
        LinearMap.finiteDimensional_range (f : E →ₗ[ℂ] F)
      have hrank : (f : E →ₗ[ℂ] F).rank =
          (Module.finrank ℂ (LinearMap.range (f : E →ₗ[ℂ] F)) : Cardinal) := by
        rw [LinearMap.rank, Module.finrank_eq_rank]
      have hrn := LinearMap.finrank_range_add_finrank_ker (f : E →ₗ[ℂ] F)
      rw [hrank, Nat.cast_le]; omega
    rw [hcompl]; exact (isOpen_setOfPred_nat_le_rank r).isClosed_compl

/-- Lower semi-continuity of matrix rank over $\mathbb{C}$: $\{A \mid r \le \mathrm{rank}(A)\}$
is open. -/
theorem isOpen_setOf_matrix_rank_ge {m p : ℕ} (r : ℕ) :
    IsOpen {A : Matrix (Fin m) (Fin p) ℂ | r ≤ A.rank} := by
  let L : Matrix (Fin m) (Fin p) ℂ →ₗ[ℂ] ((Fin p → ℂ) →L[ℂ] (Fin m → ℂ)) :=
    (LinearMap.toContinuousLinearMap :
      ((Fin p → ℂ) →ₗ[ℂ] (Fin m → ℂ)) ≃ₗ[ℂ] ((Fin p → ℂ) →L[ℂ] (Fin m → ℂ))).toLinearMap.comp
      Matrix.toLin'.toLinearMap
  have hpre : {A : Matrix (Fin m) (Fin p) ℂ | r ≤ A.rank} =
      L ⁻¹' {f : (Fin p → ℂ) →L[ℂ] (Fin m → ℂ) |
        (r : Cardinal) ≤ (f : (Fin p → ℂ) →ₗ[ℂ] (Fin m → ℂ)).rank} := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hL : (L A : (Fin p → ℂ) →ₗ[ℂ] (Fin m → ℂ)) = Matrix.toLin' A := rfl
    have hfin : Module.Finite ℂ (LinearMap.range (Matrix.toLin' A)) :=
      LinearMap.finiteDimensional_range (Matrix.toLin' A)
    have hrank : (Matrix.toLin' A).rank = (A.rank : Cardinal) := by
      rw [LinearMap.rank, Matrix.rank, ← Module.finrank_eq_rank]; rfl
    rw [hL, hrank, Nat.cast_le]
  rw [hpre]; exact (isOpen_setOfPred_nat_le_rank r).preimage L.continuous_of_finiteDimensional

/-- Upper semi-continuity of matrix rank bounds over $\mathbb{C}$:
$\{A \mid \mathrm{rank}(A) \le k\}$ is closed. -/
theorem isClosed_setOf_matrix_rank_le {m p : ℕ} (k : ℕ) :
    IsClosed {A : Matrix (Fin m) (Fin p) ℂ | A.rank ≤ k} := by
  have hcompl : {A : Matrix (Fin m) (Fin p) ℂ | A.rank ≤ k} =
      ({A : Matrix (Fin m) (Fin p) ℂ | k + 1 ≤ A.rank})ᶜ := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega
  rw [hcompl]; exact (isOpen_setOf_matrix_rank_ge (k + 1)).isClosed_compl

private abbrev ChiDom (n : ℕ) :=
  ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) × ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ×
    ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))

private abbrev ChiCod (n : ℕ) :=
  (((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) × ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) ×
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)

private noncomputable def chiDomEquiv (n : ℕ) :
    ChiDom n ≃ₗ[ℂ]
      (Module.End ℂ (Fin n → ℂ) × Module.End ℂ (Fin n → ℂ) × Module.End ℂ (Fin n → ℂ)) :=
  LinearEquiv.prodCongr LinearMap.toContinuousLinearMap.symm
    (LinearEquiv.prodCongr LinearMap.toContinuousLinearMap.symm
      LinearMap.toContinuousLinearMap.symm)

private noncomputable def chiCodEquiv (n : ℕ) :
    ((Module.End ℂ (Fin n → ℂ) × Module.End ℂ (Fin n → ℂ)) × BilinSpace ℂ n) ≃ₗ[ℂ] ChiCod n :=
  LinearEquiv.prodCongr
    (LinearEquiv.prodCongr LinearMap.toContinuousLinearMap LinearMap.toContinuousLinearMap)
    (bilinEquivContMultilinear n)

private noncomputable def wrapChi (n : ℕ) :
    ((Module.End ℂ (Fin n → ℂ) × Module.End ℂ (Fin n → ℂ) × Module.End ℂ (Fin n → ℂ)) →ₗ[ℂ]
      ((Module.End ℂ (Fin n → ℂ) × Module.End ℂ (Fin n → ℂ)) × BilinSpace ℂ n)) →ₗ[ℂ]
      (ChiDom n →L[ℂ] ChiCod n) where
  toFun L := LinearMap.toContinuousLinearMap
    (((chiCodEquiv n).toLinearMap.comp L).comp (chiDomEquiv n).toLinearMap)
  map_add' L₁ L₂ := ContinuousLinearMap.ext fun T ↦ by
    change (chiCodEquiv n) ((L₁ + L₂) (chiDomEquiv n T)) =
      (chiCodEquiv n) (L₁ (chiDomEquiv n T)) + (chiCodEquiv n) (L₂ (chiDomEquiv n T))
    simp
  map_smul' c L := ContinuousLinearMap.ext fun T ↦ by
    change (chiCodEquiv n) ((c • L) (chiDomEquiv n T)) =
      c • (chiCodEquiv n) (L (chiDomEquiv n T))
    simp

private noncomputable def chiOmegaCont {n : ℕ} (Ω : Matrix (Fin 2) (Fin 3) ℂ)
    (ν : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)) :
    ChiDom n →L[ℂ] ChiCod n :=
  wrapChi n (chiOmega Ω (contMultilinearToBilin ν))

private noncomputable def chiOmegaContLin {n : ℕ} :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ) →ₗ[ℂ]
      (ChiDom n →L[ℂ] ChiCod n) where
  toFun ν := chiOmegaCont 0 ν
  map_add' ν₁ ν₂ := by
    have hadd : contMultilinearToBilin (ν₁ + ν₂) =
        contMultilinearToBilin ν₁ + contMultilinearToBilin ν₂ :=
      (bilinEquivContMultilinear n).symm.map_add ν₁ ν₂
    simp only [chiOmegaCont, hadd, chiOmega_zero_add, map_add]
  map_smul' c ν := by
    have hsmul : contMultilinearToBilin (c • ν) = c • contMultilinearToBilin ν :=
      (bilinEquivContMultilinear n).symm.map_smul c ν
    simp only [chiOmegaCont, hsmul, chiOmega_zero_smul, map_smul, RingHom.id_apply]

private theorem continuous_chiOmegaCont {n : ℕ} (Ω : Matrix (Fin 2) (Fin 3) ℂ) :
    Continuous (chiOmegaCont (n := n) Ω) := by
  have hsplit : chiOmegaCont (n := n) Ω = fun ν ↦ chiOmegaCont Ω 0 + chiOmegaContLin ν := by
    funext ν
    have h0 : contMultilinearToBilin (0 : ContinuousMultilinearMap ℂ
        (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)) = 0 :=
      (bilinEquivContMultilinear n).symm.map_zero
    simp only [chiOmegaCont, chiOmegaContLin, LinearMap.coe_mk, AddHom.coe_mk, h0, ← map_add,
      ← chiOmega_eq_add]
  have : FiniteDimensional ℂ
      (ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)) :=
    finiteDimensional_contMultilinear n
  rw [hsplit]
  exact continuous_const.add chiOmegaContLin.continuous_of_finiteDimensional

private theorem finrank_ker_chiOmegaCont {n : ℕ} (Ω : Matrix (Fin 2) (Fin 3) ℂ)
    (ν : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ)) :
    Module.finrank ℂ (LinearMap.ker (chiOmegaCont Ω ν : ChiDom n →ₗ[ℂ] ChiCod n)) =
      Module.finrank ℂ (extendedDerivationSubmodule (contMultilinearToBilin ν) Ω) := by
  set S : Submodule ℂ (ChiDom n) :=
    Submodule.comap (chiDomEquiv n).toLinearMap
      (extendedDerivationSubmodule (contMultilinearToBilin ν) Ω)
  have hker : LinearMap.ker (chiOmegaCont Ω ν : ChiDom n →ₗ[ℂ] ChiCod n) = S := by
    ext T
    simp only [S, LinearMap.mem_ker, Submodule.mem_comap,
      ← ker_chiOmega_eq_extendedDerivationSubmodule]
    change (chiCodEquiv n) (chiOmega Ω (contMultilinearToBilin ν) (chiDomEquiv n T)) = 0 ↔
      chiOmega Ω (contMultilinearToBilin ν) (chiDomEquiv n T) = 0
    exact (chiCodEquiv n).map_eq_zero_iff
  have hmap : Submodule.map (chiDomEquiv n).toLinearMap S =
      extendedDerivationSubmodule (contMultilinearToBilin ν) Ω :=
    Submodule.map_comap_eq_of_surjective (chiDomEquiv n).surjective _
  rw [hker, ← hmap]
  exact (Submodule.equivMapOfInjective (chiDomEquiv n).toLinearMap
    (chiDomEquiv n).injective S).finrank_eq

/-- For any fixed $\Omega \in \mathrm{M}(2 \times 3, \mathbb{C})$ and $d \in \mathbb{N}$, the set of
complex algebra structures on $\mathbb{C}^n$ with
$\dim \mathrm{Der}_\Omega(\mathbb{C}^n, \nu) \ge d$ is closed in $L^2(\mathbb{C}^n; \mathbb{C}^n)$
(`main.tex:564-568`). -/
theorem isClosed_setOf_finrank_extendedDerivation_ge {n : ℕ} (Ω : Matrix (Fin 2) (Fin 3) ℂ)
    (d : ℕ) :
    IsClosed {ν : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ) |
      d ≤ Module.finrank ℂ (extendedDerivationSubmodule (contMultilinearToBilin ν) Ω)} := by
  have hpre :
      {ν : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Fin n → ℂ) (Fin n → ℂ) |
        d ≤ Module.finrank ℂ (extendedDerivationSubmodule (contMultilinearToBilin ν) Ω)} =
      chiOmegaCont Ω ⁻¹'
        {f : ChiDom n →L[ℂ] ChiCod n |
          d ≤ Module.finrank ℂ (LinearMap.ker (f : ChiDom n →ₗ[ℂ] ChiCod n))} := by
    ext ν; simp only [Set.mem_ofPred_eq, Set.mem_preimage, finrank_ker_chiOmegaCont]
  rw [hpre]; exact (isClosed_setOf_finrank_ker_ge d).preimage (continuous_chiOmegaCont Ω)

/-- **Proposition 3.1 (`main.tex:566-568`)**: If $(\mathbb{C}^n, \mu)$
degenerates to $(\mathbb{C}^n, \lambda)$, then
$\dim \mathrm{Der}_\Omega(\mathbb{C}^n, \mu) \le \dim \mathrm{Der}_\Omega(\mathbb{C}^n, \lambda)$
for every $\Omega \in \mathrm{M}(2 \times 3, \mathbb{C})$. -/
theorem DegeneratesTo.finrank_extendedDerivation_le {n : ℕ} {μ lam : BilinSpace ℂ n}
    (hdeg : DegeneratesTo μ lam) (Ω : Matrix (Fin 2) (Fin 3) ℂ) :
    Module.finrank ℂ (extendedDerivationSubmodule μ Ω) ≤
      Module.finrank ℂ (extendedDerivationSubmodule lam Ω) := by
  set d := Module.finrank ℂ (extendedDerivationSubmodule μ Ω)
  have hsub : glOrbit μ ⊆
      {ν | d ≤ Module.finrank ℂ (extendedDerivationSubmodule (contMultilinearToBilin ν) Ω)} := by
    rintro _ ⟨g, rfl⟩
    change d ≤ Module.finrank ℂ (extendedDerivationSubmodule
      (contMultilinearToBilin (bilinToContMultilinear (glActBilin g μ))) Ω)
    rw [contMultilinearToBilin_bilinToContMultilinear,
      finrank_extendedDerivationSubmodule_glActBilin]
  have hmem : d ≤ Module.finrank ℂ (extendedDerivationSubmodule
      (contMultilinearToBilin (bilinToContMultilinear lam)) Ω) :=
    closure_minimal hsub (isClosed_setOf_finrank_extendedDerivation_ge Ω d) hdeg
  rwa [contMultilinearToBilin_bilinToContMultilinear] at hmem

/-- Corollary of Proposition 3.1 for $\mathcal{T}(t)$ (`main.tex:566-568, 591-594`). -/
theorem DegeneratesTo.finrank_tDerivation_le {n : ℕ} {μ lam : BilinSpace ℂ n}
    (hdeg : DegeneratesTo μ lam) (t : ℂ) :
    Module.finrank ℂ (tDerivationSubmodule μ t) ≤
      Module.finrank ℂ (tDerivationSubmodule lam t) := by
  rw [tDerivationSubmodule_def, tDerivationSubmodule_def]
  exact hdeg.finrank_extendedDerivation_le (omegaTDerivation t)

/-- Corollary of Proposition 3.1 for $(\alpha_1, \alpha_2, \alpha_3)$-derivations whenever
$(\alpha_1, \alpha_2, \alpha_3) \neq (0, 0, 0)$ (`main.tex:150-163, 566-568`). -/
theorem DegeneratesTo.finrank_alphaBetaGamma_le {n : ℕ} {μ lam : BilinSpace ℂ n}
    (hdeg : DegeneratesTo μ lam) {α₁ α₂ α₃ : ℂ} (hα : α₁ ≠ 0 ∨ α₂ ≠ 0 ∨ α₃ ≠ 0) :
    Module.finrank ℂ (alphaBetaGammaDerivationSubmodule μ α₁ α₂ α₃) ≤
      Module.finrank ℂ (alphaBetaGammaDerivationSubmodule lam α₁ α₂ α₃) := by
  rcases hα with h₁ | h₂ | h₃
  · rw [(alphaBetaGammaEquivExtended1 μ h₁).finrank_eq,
      (alphaBetaGammaEquivExtended1 lam h₁).finrank_eq]
    exact hdeg.finrank_extendedDerivation_le (omegaExample1 α₁ α₂ α₃)
  · rw [(alphaBetaGammaEquivExtended2 μ h₂).finrank_eq,
      (alphaBetaGammaEquivExtended2 lam h₂).finrank_eq]
    exact hdeg.finrank_extendedDerivation_le (omegaExample2 α₁ α₂ α₃)
  · rw [(alphaBetaGammaEquivExtended3 μ h₃).finrank_eq,
      (alphaBetaGammaEquivExtended3 lam h₃).finrank_eq]
    exact hdeg.finrank_extendedDerivation_le (omegaExample3 α₁ α₂ α₃)

/-- Corollary of Proposition 3.1 for the quasicentroid $\mathrm{QC}$ (`main.tex:194, 566-568`). -/
theorem DegeneratesTo.finrank_quasiCentroid_le {n : ℕ} {μ lam : BilinSpace ℂ n}
    (hdeg : DegeneratesTo μ lam) :
    Module.finrank ℂ (quasiCentroidSubmodule μ) ≤
      Module.finrank ℂ (quasiCentroidSubmodule lam) := by
  rw [(quasiCentroidEquivExtended μ).finrank_eq, (quasiCentroidEquivExtended lam).finrank_eq]
  exact hdeg.finrank_extendedDerivation_le (omegaQC (K := ℂ))

/-- Corollary of Proposition 3.1 for nearly derivations $\mathrm{NDer}$
(`main.tex:187-188, 566-568`). -/
theorem DegeneratesTo.finrank_nearlyDerivation_le {n : ℕ} {μ lam : BilinSpace ℂ n}
    (hdeg : DegeneratesTo μ lam) :
    Module.finrank ℂ (nearlyDerivationSubmodule μ) ≤
      Module.finrank ℂ (nearlyDerivationSubmodule lam) := by
  rw [(nearlyDerivationEquivExtended μ).finrank_eq, (nearlyDerivationEquivExtended lam).finrank_eq]
  exact hdeg.finrank_extendedDerivation_le (omegaNDer (K := ℂ))

/-- Corollary of Proposition 3.1 for classical derivations $\mathrm{Der}$
(`main.tex:162, 566-568`). -/
theorem DegeneratesTo.finrank_derivation_le {n : ℕ} {μ lam : BilinSpace ℂ n}
    (hdeg : DegeneratesTo μ lam) :
    Module.finrank ℂ (derivationSubmodule μ) ≤ Module.finrank ℂ (derivationSubmodule lam) := by
  rw [derivationSubmodule_def, derivationSubmodule_def]
  exact hdeg.finrank_alphaBetaGamma_le (Or.inl one_ne_zero)

end NullityAndObstruction

end Papers.arxiv_2402_06924

end
