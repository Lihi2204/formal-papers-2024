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

public import Papers.arxiv_2402_06924.Defs

/-!
# Section 2 Subspaces and Example 2.1 Equivalences

This module formalizes the specialized subspaces of extended derivations and the Example 2.1
equivalences from Section 2 of Edison Alberto Fernández-Culma, *Extended derivations of algebras*
(`arXiv:2402.06924`):

* **Nearly derivations and quasiderivations (`main.tex:183-189`)**: $\mathrm{NDer}(V, \mu)$
  (`nearlyDerivationSubmodule`), $\mathrm{QDer}(V, \mu)$ (`quasiDerivationSubmodule`), and
  $\mathrm{NDer}(V, \mu) \simeq \mathrm{Der}_{\Omega}(V, \mu)$ for
  $\Omega = \begin{pmatrix} 0 & 1 & -1 \\ 0 & 0 & 0 \end{pmatrix}$
  (`nearlyDerivationEquivExtended`).
* **Quasicentroid and Jordan product (`main.tex:190-195`)**: $\mathrm{QC}(V, \mu)$
  (`quasiCentroidSubmodule`), equality $\mathrm{QC}(V, \mu) = \mathcal{D}(0, 1, -1)(V, \mu)$,
  isomorphism $\mathrm{QC}(V, \mu) \simeq \mathrm{Der}_{\Omega}(V, \mu)$ for
  $\Omega = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & 0 \end{pmatrix}$
  (`quasiCentroidEquivExtended`), and closure under the Jordan product
  (`quasiCentroid_closed_jordan`).
* **Notation 2.2, $\mathcal{T}(t)$, $\mathcal{P}$, and Centroid (`main.tex:230-241, 279-280,
  400-403`)**: $(\mathrm{NDer}(V, \mu) \times \mathrm{QC}(V, \mu))\Omega$
  (`nderProdQcSubmodule`), $\mathcal{T}(t)(V, \mu)$ (`tDerivationSubmodule`),
  $\mathcal{P}(V, \mu)$ (`pDerivationSubmodule`), and $\mathrm{C}(V, \mu)$ (`centroidSubmodule`).
* **Example 2.1 (`main.tex:150-163`)**: Linear isomorphisms
  $\mathcal{D}(\alpha_1, \alpha_2, \alpha_3)(V, \mu) \simeq \mathrm{Der}_{\Omega_i}(V, \mu)$
  when $\alpha_i \neq 0$ (`alphaBetaGammaEquivExtended1`, `alphaBetaGammaEquivExtended2`,
  `alphaBetaGammaEquivExtended3`, `derivationEquivExtended1`).
-/

public section

namespace Papers.arxiv_2402_06924

variable {K V : Type*}

section Subspaces

variable [CommRing K] [AddCommGroup V] [Module K V]

/-- **Nearly derivations (`main.tex:183-186`)**: A pair $(P, Q) \in L^1(V; V) \times L^1(V; V)$ is a
*nearly derivation* of $(V, \mu)$ if $P\mu(X, Y) = \mu(Q X, Y) + \mu(X, Q Y)$ for all
$X, Y \in V$. -/
def IsNearlyDerivation (μ : V →ₗ[K] V →ₗ[K] V)
    (PQ : Module.End K V × Module.End K V) : Prop :=
  ∀ x y : V, PQ.1 (μ x y) = μ (PQ.2 x) y + μ x (PQ.2 y)

theorem isNearlyDerivation_def (μ : V →ₗ[K] V →ₗ[K] V)
    (PQ : Module.End K V × Module.End K V) :
    IsNearlyDerivation μ PQ = ∀ x y : V, PQ.1 (μ x y) = μ (PQ.2 x) y + μ x (PQ.2 y) := by rfl

@[simp]
theorem isNearlyDerivation_iff {μ : V →ₗ[K] V →ₗ[K] V}
    {PQ : Module.End K V × Module.End K V} :
    IsNearlyDerivation μ PQ ↔ ∀ x y : V, PQ.1 (μ x y) = μ (PQ.2 x) y + μ x (PQ.2 y) := Iff.rfl

/-- The vector space $\mathrm{NDer}(\mathfrak{A})$ of nearly derivations of $(V, \mu)$
(`main.tex:184-186`). -/
def nearlyDerivationSubmodule (μ : V →ₗ[K] V →ₗ[K] V) :
    Submodule K (Module.End K V × Module.End K V) where
  carrier := {PQ | IsNearlyDerivation μ PQ}
  add_mem' {S T} hS hT x y := by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add, hS x y, hT x y]
    abel
  zero_mem' x y := by simp
  smul_mem' c {T} hT x y := by
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, hT x y, smul_add]

theorem nearlyDerivationSubmodule_def (μ : V →ₗ[K] V →ₗ[K] V) :
    (nearlyDerivationSubmodule μ : Set (Module.End K V × Module.End K V)) =
      {PQ | IsNearlyDerivation μ PQ} := by rfl

@[simp]
theorem mem_nearlyDerivationSubmodule_iff {μ : V →ₗ[K] V →ₗ[K] V}
    {PQ : Module.End K V × Module.End K V} :
    PQ ∈ nearlyDerivationSubmodule μ ↔
      ∀ x y : V, PQ.1 (μ x y) = μ (PQ.2 x) y + μ x (PQ.2 y) := Iff.rfl

/-- **Quasiderivations (`main.tex:187, 456`, Leger–Luks §1)**: A linear map $Q \in L^1(V; V)$ is a
*quasiderivation* of $(V, \mu)$ if there exists $P \in L^1(V; V)$ such that $(P, Q) \in
\mathrm{NDer}(V, \mu)$. -/
def IsQuasiDerivation (μ : V →ₗ[K] V →ₗ[K] V) (Q : Module.End K V) : Prop :=
  ∃ P : Module.End K V, IsNearlyDerivation μ (P, Q)

theorem isQuasiDerivation_def (μ : V →ₗ[K] V →ₗ[K] V) (Q : Module.End K V) :
    IsQuasiDerivation μ Q = ∃ P : Module.End K V, IsNearlyDerivation μ (P, Q) := by rfl

@[simp]
theorem isQuasiDerivation_iff {μ : V →ₗ[K] V →ₗ[K] V} {Q : Module.End K V} :
    IsQuasiDerivation μ Q ↔ ∃ P : Module.End K V, IsNearlyDerivation μ (P, Q) := Iff.rfl

/-- The vector space $\mathrm{QDer}(\mathfrak{A})$ of quasiderivations of $(V, \mu)$
(`main.tex:187, 456`), equal to the projection of $\mathrm{NDer}(\mathfrak{A})$ onto its
second component. -/
def quasiDerivationSubmodule (μ : V →ₗ[K] V →ₗ[K] V) : Submodule K (Module.End K V) where
  carrier := {Q | IsQuasiDerivation μ Q}
  add_mem' {Q₁ Q₂} := by
    rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩
    exact ⟨P₁ + P₂, (nearlyDerivationSubmodule μ).add_mem hP₁ hP₂⟩
  zero_mem' := ⟨0, (nearlyDerivationSubmodule μ).zero_mem⟩
  smul_mem' c {Q} := by
    rintro ⟨P, hP⟩
    exact ⟨c • P, (nearlyDerivationSubmodule μ).smul_mem c hP⟩

theorem quasiDerivationSubmodule_def (μ : V →ₗ[K] V →ₗ[K] V) :
    (quasiDerivationSubmodule μ : Set (Module.End K V)) = {Q | IsQuasiDerivation μ Q} := by rfl

@[simp]
theorem mem_quasiDerivationSubmodule_iff {μ : V →ₗ[K] V →ₗ[K] V} {Q : Module.End K V} :
    Q ∈ quasiDerivationSubmodule μ ↔
      ∃ P : Module.End K V, (P, Q) ∈ nearlyDerivationSubmodule μ := Iff.rfl

/-- The matrix $\Omega = \begin{pmatrix} 0 & 1 & -1 \\ 0 & 0 & 0 \end{pmatrix}$ for which
$\mathrm{NDer}(\mathfrak{A}) \simeq \mathrm{Der}_{\Omega}(\mathfrak{A})$
(`main.tex:187-188`). -/
def omegaNDer : Matrix (Fin 2) (Fin 3) K :=
  !![0, 1, -1; 0, 0, 0]

/-- The linear isomorphism $\mathrm{NDer}(\mathfrak{A}) \simeq
\mathrm{Der}_{\Omega}(\mathfrak{A})$ with
$\Omega = \begin{pmatrix} 0 & 1 & -1 \\ 0 & 0 & 0 \end{pmatrix}$ (`main.tex:187-188`), given by
$(P, Q) \mapsto (P, Q, Q)$. -/
def nearlyDerivationEquivExtended (μ : V →ₗ[K] V →ₗ[K] V) :
    nearlyDerivationSubmodule μ ≃ₗ[K] extendedDerivationSubmodule μ (omegaNDer (K := K)) where
  toFun PQ := ⟨(PQ.1.1, PQ.1.2, PQ.1.2), mem_extendedDerivationSubmodule_iff.mpr <| by
    refine ⟨?_, ?_, PQ.2⟩ <;> simp [omegaNDer]⟩
  invFun T := ⟨(T.1.1, T.1.2.1), by
    rcases mem_extendedDerivationSubmodule_iff.mp T.2 with ⟨h0, _, hderiv⟩
    have hBC : T.1.2.1 = T.1.2.2 := by
      have hsub : T.1.2.1 - T.1.2.2 = 0 := by
        simpa [omegaNDer, sub_eq_add_neg] using h0
      exact sub_eq_zero.mp hsub
    intro x y
    dsimp only
    rw [← hBC] at hderiv
    exact hderiv x y⟩
  map_add' S T := by ext <;> rfl
  map_smul' c T := by ext <;> rfl
  left_inv PQ := by ext <;> rfl
  right_inv T := by
    rcases T with ⟨⟨A, B, C⟩, hT⟩
    rcases mem_extendedDerivationSubmodule_iff.mp hT with ⟨h0, _, _⟩
    have hBC : B = C := by
      have hsub : B - C = 0 := by
        simpa [omegaNDer, sub_eq_add_neg] using h0
      exact sub_eq_zero.mp hsub
    subst hBC
    rfl

/-- **Quasicentroid (`main.tex:190-193`, Leger–Luks §1)**: A linear map $R \in L^1(V; V)$ belongs to
the *quasicentroid* $\mathrm{QC}(\mathfrak{A})$ of $(V, \mu)$ if
$\mu(R X, Y) - \mu(X, R Y) = 0$ for all $X, Y \in V$. -/
def IsQuasiCentroid (μ : V →ₗ[K] V →ₗ[K] V) (R : Module.End K V) : Prop :=
  ∀ x y : V, μ (R x) y - μ x (R y) = 0

theorem isQuasiCentroid_def (μ : V →ₗ[K] V →ₗ[K] V) (R : Module.End K V) :
    IsQuasiCentroid μ R = ∀ x y : V, μ (R x) y - μ x (R y) = 0 := by rfl

@[simp]
theorem isQuasiCentroid_iff {μ : V →ₗ[K] V →ₗ[K] V} {R : Module.End K V} :
    IsQuasiCentroid μ R ↔ ∀ x y : V, μ (R x) y = μ x (R y) := by
  simp [IsQuasiCentroid, sub_eq_zero]

/-- The quasicentroid $\mathrm{QC}(\mathfrak{A})$ of $(V, \mu)$ (`main.tex:190-194`). -/
def quasiCentroidSubmodule (μ : V →ₗ[K] V →ₗ[K] V) : Submodule K (Module.End K V) where
  carrier := {R | IsQuasiCentroid μ R}
  add_mem' {R₁ R₂} h₁ h₂ := by
    change IsQuasiCentroid μ (R₁ + R₂)
    change IsQuasiCentroid μ R₁ at h₁
    change IsQuasiCentroid μ R₂ at h₂
    rw [isQuasiCentroid_iff] at h₁ h₂ ⊢
    intro x y
    simp [h₁ x y, h₂ x y]
  zero_mem' x y := by simp
  smul_mem' c {R} hR := by
    change IsQuasiCentroid μ (c • R)
    change IsQuasiCentroid μ R at hR
    rw [isQuasiCentroid_iff] at hR ⊢
    intro x y
    simp [hR x y]

theorem quasiCentroidSubmodule_def (μ : V →ₗ[K] V →ₗ[K] V) :
    (quasiCentroidSubmodule μ : Set (Module.End K V)) = {R | IsQuasiCentroid μ R} := by rfl

@[simp]
theorem mem_quasiCentroidSubmodule_iff {μ : V →ₗ[K] V →ₗ[K] V} {R : Module.End K V} :
    R ∈ quasiCentroidSubmodule μ ↔ ∀ x y : V, μ (R x) y = μ x (R y) :=
  isQuasiCentroid_iff

/-- As noted in `main.tex:194, 271`, $\mathrm{QC}(\mathfrak{A}) =
\mathcal{D}(0, 1, -1)(\mathfrak{A})$. -/
theorem quasiCentroidSubmodule_eq_alphaBetaGamma (μ : V →ₗ[K] V →ₗ[K] V) :
    quasiCentroidSubmodule μ = alphaBetaGammaDerivationSubmodule μ 0 1 (-1) := by
  ext R
  simp only [mem_quasiCentroidSubmodule_iff, mem_alphaBetaGammaDerivationSubmodule_iff,
    zero_smul, one_smul, neg_one_smul, ← sub_eq_add_neg]
  exact ⟨fun h x y ↦ (sub_eq_zero.mpr (h x y)).symm, fun h x y ↦ sub_eq_zero.mp (h x y).symm⟩

/-- The matrix $\Omega = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & 0 \end{pmatrix}$ for which
$\mathrm{QC}(\mathfrak{A}) \simeq \mathrm{Der}_{\Omega}(\mathfrak{A})$
(`main.tex:194`). -/
def omegaQC : Matrix (Fin 2) (Fin 3) K :=
  !![0, 1, 1; 1, 0, 0]

/-- The linear isomorphism $\mathrm{QC}(\mathfrak{A}) \simeq
\mathrm{Der}_{\Omega}(\mathfrak{A})$ with
$\Omega = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & 0 \end{pmatrix}$ (`main.tex:194`), given by
$R \mapsto (0, R, -R)$. -/
def quasiCentroidEquivExtended (μ : V →ₗ[K] V →ₗ[K] V) :
    quasiCentroidSubmodule μ ≃ₗ[K] extendedDerivationSubmodule μ (omegaQC (K := K)) where
  toFun R := ⟨(0, R.1, -R.1), mem_extendedDerivationSubmodule_iff.mpr <| by
    refine ⟨by simp [omegaQC], by simp [omegaQC], fun x y ↦ ?_⟩
    have hR := mem_quasiCentroidSubmodule_iff.mp R.2 x y
    simp [hR]⟩
  invFun T := ⟨T.1.2.1, mem_quasiCentroidSubmodule_iff.mpr fun x y ↦ by
    rcases mem_extendedDerivationSubmodule_iff.mp T.2 with ⟨h0, h1, hderiv⟩
    have hA : T.1.1 = 0 := by simpa [omegaQC] using h1
    have hC : T.1.2.2 = -T.1.2.1 := by
      have hadd : T.1.2.1 + T.1.2.2 = 0 := by simpa [omegaQC] using h0
      exact eq_neg_of_add_eq_zero_right hadd
    have hxy := hderiv x y
    rw [hA, hC, LinearMap.zero_apply, LinearMap.neg_apply, map_neg, ← sub_eq_add_neg] at hxy
    exact sub_eq_zero.mp hxy.symm⟩
  map_add' R₁ R₂ := by
    ext x <;>
      simp only [Submodule.coe_add, Prod.mk_add_mk, LinearMap.zero_apply, LinearMap.add_apply,
        LinearMap.neg_apply] <;>
      abel
  map_smul' c R := by ext <;> simp
  left_inv R := by ext; rfl
  right_inv T := by
    rcases T with ⟨⟨A, B, C⟩, hT⟩
    rcases mem_extendedDerivationSubmodule_iff.mp hT with ⟨h0, h1, _⟩
    have hA : A = 0 := by simpa [omegaQC] using h1
    have hC : C = -B := by
      have hadd : B + C = 0 := by simpa [omegaQC] using h0
      exact eq_neg_of_add_eq_zero_right hadd
    subst hA; subst hC
    rfl

/-- As noted in `main.tex:194-195` (citing Novotný–Hrivnák p. 211), the quasicentroid
$\mathrm{QC}(\mathfrak{A}) = \mathcal{D}(0, 1, -1)(\mathfrak{A})$ is closed under the
symmetrized Jordan product $R_1 \circ R_2 + R_2 \circ R_1$ on $L^1(V; V)$. -/
theorem quasiCentroid_closed_jordan {μ : V →ₗ[K] V →ₗ[K] V} {R₁ R₂ : Module.End K V}
    (h₁ : R₁ ∈ quasiCentroidSubmodule μ) (h₂ : R₂ ∈ quasiCentroidSubmodule μ) :
    R₁ ∘ₗ R₂ + R₂ ∘ₗ R₁ ∈ quasiCentroidSubmodule μ := by
  rw [mem_quasiCentroidSubmodule_iff] at h₁ h₂ ⊢
  intro x y
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [h₁ (R₂ x) y, h₂ x (R₁ y), h₂ (R₁ x) y, h₁ x (R₂ y), add_comm]

/-- **Notation 2.2 (`main.tex:230-241`)**: For $\Omega = \begin{pmatrix} b_1 & b_2 & b_3 \\
b_4 & b_5 & b_6 \end{pmatrix} \in \mathrm{M}(2 \times 3, K)$, the vector space
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))\Omega$ consists of all
$((P, Q), R) \in \mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A})$ such
that $b_1 P + b_2 Q + b_3 R = 0$ and $b_4 P + b_5 Q + b_6 R = 0$. -/
def nderProdQcSubmodule (μ : V →ₗ[K] V →ₗ[K] V) (Ω : Matrix (Fin 2) (Fin 3) K) :
    Submodule K ((Module.End K V × Module.End K V) × Module.End K V) where
  carrier := {X | X.1 ∈ nearlyDerivationSubmodule μ ∧ X.2 ∈ quasiCentroidSubmodule μ ∧
    Ω 0 0 • X.1.1 + Ω 0 1 • X.1.2 + Ω 0 2 • X.2 = 0 ∧
    Ω 1 0 • X.1.1 + Ω 1 1 • X.1.2 + Ω 1 2 • X.2 = 0}
  add_mem' {X Y} hX hY := by
    refine ⟨(nearlyDerivationSubmodule μ).add_mem hX.1 hY.1,
            (quasiCentroidSubmodule μ).add_mem hX.2.1 hY.2.1, ?_, ?_⟩
    · calc Ω 0 0 • (X.1.1 + Y.1.1) + Ω 0 1 • (X.1.2 + Y.1.2) + Ω 0 2 • (X.2 + Y.2)
          = (Ω 0 0 • X.1.1 + Ω 0 1 • X.1.2 + Ω 0 2 • X.2) +
            (Ω 0 0 • Y.1.1 + Ω 0 1 • Y.1.2 + Ω 0 2 • Y.2) := by
            simp only [smul_add]; abel
        _ = 0 := by rw [hX.2.2.1, hY.2.2.1, add_zero]
    · calc Ω 1 0 • (X.1.1 + Y.1.1) + Ω 1 1 • (X.1.2 + Y.1.2) + Ω 1 2 • (X.2 + Y.2)
          = (Ω 1 0 • X.1.1 + Ω 1 1 • X.1.2 + Ω 1 2 • X.2) +
            (Ω 1 0 • Y.1.1 + Ω 1 1 • Y.1.2 + Ω 1 2 • Y.2) := by
            simp only [smul_add]; abel
        _ = 0 := by rw [hX.2.2.2, hY.2.2.2, add_zero]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    refine ⟨(nearlyDerivationSubmodule μ).smul_mem c hX.1,
            (quasiCentroidSubmodule μ).smul_mem c hX.2.1, ?_, ?_⟩
    · calc Ω 0 0 • (c • X.1.1) + Ω 0 1 • (c • X.1.2) + Ω 0 2 • (c • X.2)
          = c • (Ω 0 0 • X.1.1 + Ω 0 1 • X.1.2 + Ω 0 2 • X.2) := by
            rw [smul_add, smul_add, smul_comm c, smul_comm c, smul_comm c]
        _ = 0 := by rw [hX.2.2.1, smul_zero]
    · calc Ω 1 0 • (c • X.1.1) + Ω 1 1 • (c • X.1.2) + Ω 1 2 • (c • X.2)
          = c • (Ω 1 0 • X.1.1 + Ω 1 1 • X.1.2 + Ω 1 2 • X.2) := by
            rw [smul_add, smul_add, smul_comm c, smul_comm c, smul_comm c]
        _ = 0 := by rw [hX.2.2.2, smul_zero]

theorem nderProdQcSubmodule_def (μ : V →ₗ[K] V →ₗ[K] V) (Ω : Matrix (Fin 2) (Fin 3) K) :
    (nderProdQcSubmodule μ Ω : Set ((Module.End K V × Module.End K V) × Module.End K V)) =
      {X | X.1 ∈ nearlyDerivationSubmodule μ ∧ X.2 ∈ quasiCentroidSubmodule μ ∧
        Ω 0 0 • X.1.1 + Ω 0 1 • X.1.2 + Ω 0 2 • X.2 = 0 ∧
        Ω 1 0 • X.1.1 + Ω 1 1 • X.1.2 + Ω 1 2 • X.2 = 0} := by rfl

@[simp]
theorem mem_nderProdQcSubmodule_iff {μ : V →ₗ[K] V →ₗ[K] V} {Ω : Matrix (Fin 2) (Fin 3) K}
    {X : (Module.End K V × Module.End K V) × Module.End K V} :
    X ∈ nderProdQcSubmodule μ Ω ↔
      X.1 ∈ nearlyDerivationSubmodule μ ∧ X.2 ∈ quasiCentroidSubmodule μ ∧
      Ω 0 0 • X.1.1 + Ω 0 1 • X.1.2 + Ω 0 2 • X.2 = 0 ∧
      Ω 1 0 • X.1.1 + Ω 1 1 • X.1.2 + Ω 1 2 • X.2 = 0 := Iff.rfl

/-- If $\Omega_1$ and $\Omega_2$ are row equivalent in $\mathrm{M}(2 \times 3, K)$, then
$(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))\Omega_1 =
(\mathrm{NDer}(\mathfrak{A}) \times \mathrm{QC}(\mathfrak{A}))\Omega_2$
(`main.tex:287`). -/
theorem nderProdQcSubmodule_eq_of_isRowEquivalent (μ : V →ₗ[K] V →ₗ[K] V)
    {Ω₁ Ω₂ : Matrix (Fin 2) (Fin 3) K} (h : IsRowEquivalent Ω₁ Ω₂) :
    nderProdQcSubmodule μ Ω₁ = nderProdQcSubmodule μ Ω₂ := by
  ext X
  simp only [mem_nderProdQcSubmodule_iff]
  constructor
  · rintro ⟨hN, hQ, h0, h1⟩
    rcases isRowEquivalent_iff.mp h with ⟨P, _, rfl⟩
    exact ⟨hN, hQ,
      row_linear_zero_of_mul P Ω₁ X.1.1 X.1.2 X.2 h0 h1 0,
      row_linear_zero_of_mul P Ω₁ X.1.1 X.1.2 X.2 h0 h1 1⟩
  · rintro ⟨hN, hQ, h0, h1⟩
    rcases isRowEquivalent_iff.mp h.symm with ⟨P, _, rfl⟩
    exact ⟨hN, hQ,
      row_linear_zero_of_mul P Ω₂ X.1.1 X.1.2 X.2 h0 h1 0,
      row_linear_zero_of_mul P Ω₂ X.1.1 X.1.2 X.2 h0 h1 1⟩

/-- **Theorem 2.3 (`main.tex:279`)**: The matrix
$\Omega_{\mathcal{T}(t)} = \begin{pmatrix} 1 & t & t - 1 \\ 0 & 0 & 0 \end{pmatrix}$ defining
$\mathcal{T}(t)(\mathfrak{A})$. -/
def omegaTDerivation (t : K) : Matrix (Fin 2) (Fin 3) K :=
  !![1, t, t - 1; 0, 0, 0]

theorem omegaTDerivation_def (t : K) :
    omegaTDerivation t = !![1, t, t - 1; 0, 0, 0] := by rfl

/-- **Theorem 2.3 (`main.tex:279`)**: The space
$$\mathcal{T}(t)(\mathfrak{A}) := \left\{ (A, B, C) \in \mathrm{Der}_{0_{2\times 3}}
(\mathfrak{A}) : A + t B + (t - 1) C = 0 \right\}.$$ -/
def tDerivationSubmodule (μ : V →ₗ[K] V →ₗ[K] V) (t : K) :
    Submodule K (Module.End K V × Module.End K V × Module.End K V) :=
  extendedDerivationSubmodule μ (omegaTDerivation t)

theorem tDerivationSubmodule_def (μ : V →ₗ[K] V →ₗ[K] V) (t : K) :
    tDerivationSubmodule μ t = extendedDerivationSubmodule μ (omegaTDerivation t) := by rfl

@[simp]
theorem mem_tDerivationSubmodule_iff {μ : V →ₗ[K] V →ₗ[K] V} {t : K}
    {T : Module.End K V × Module.End K V × Module.End K V} :
    T ∈ tDerivationSubmodule μ t ↔
      T.1 + t • T.2.1 + (t - 1) • T.2.2 = 0 ∧
      ∀ x y : V, T.1 (μ x y) = μ (T.2.1 x) y + μ x (T.2.2 y) := by
  simp [tDerivationSubmodule, omegaTDerivation]

/-- **Theorem 2.3 (`main.tex:280`)**: A pair $(A, B) \in L^1(V; V) \times L^1(V; V)$ belongs to
$\mathcal{P}(\mathfrak{A})$ if $A\mu(X, Y) = \mu(B X, Y)$ for all $X, Y \in V$. -/
def IsPDerivation (μ : V →ₗ[K] V →ₗ[K] V) (AB : Module.End K V × Module.End K V) : Prop :=
  ∀ x y : V, AB.1 (μ x y) = μ (AB.2 x) y

theorem isPDerivation_def (μ : V →ₗ[K] V →ₗ[K] V) (AB : Module.End K V × Module.End K V) :
    IsPDerivation μ AB = ∀ x y : V, AB.1 (μ x y) = μ (AB.2 x) y := by rfl

@[simp]
theorem isPDerivation_iff {μ : V →ₗ[K] V →ₗ[K] V} {AB : Module.End K V × Module.End K V} :
    IsPDerivation μ AB ↔ ∀ x y : V, AB.1 (μ x y) = μ (AB.2 x) y := Iff.rfl

/-- **Theorem 2.3 (`main.tex:280`)**: The vector space
$$\mathcal{P}(\mathfrak{A}) := \left\{ (A, B) \in L^1(V; V) \times L^1(V; V) :
A\mu(X, Y) = \mu(B X, Y) \text{ for all } X, Y \in V \right\}.$$ -/
def pDerivationSubmodule (μ : V →ₗ[K] V →ₗ[K] V) :
    Submodule K (Module.End K V × Module.End K V) where
  carrier := {AB | IsPDerivation μ AB}
  add_mem' {S T} hS hT x y := by
    simp [hS x y, hT x y]
  zero_mem' x y := by simp
  smul_mem' c {T} hT x y := by
    simp [hT x y]

theorem pDerivationSubmodule_def (μ : V →ₗ[K] V →ₗ[K] V) :
    (pDerivationSubmodule μ : Set (Module.End K V × Module.End K V)) =
      {AB | IsPDerivation μ AB} := by rfl

@[simp]
theorem mem_pDerivationSubmodule_iff {μ : V →ₗ[K] V →ₗ[K] V}
    {AB : Module.End K V × Module.End K V} :
    AB ∈ pDerivationSubmodule μ ↔ ∀ x y : V, AB.1 (μ x y) = μ (AB.2 x) y := Iff.rfl

/-- **Centroid (`main.tex:400-403`)**: The *centroid* $\mathrm{C}(\mathfrak{A})$ of $(V, \mu)$
is the vector space of $(1, 1, 0)$-derivations:
$$\mathrm{C}(\mathfrak{A}) := \{ M \in L^1(V; V) : M\mu(X, Y) = \mu(M X, Y)
\text{ for all } X, Y \in V \}.$$ -/
def centroidSubmodule (μ : V →ₗ[K] V →ₗ[K] V) : Submodule K (Module.End K V) :=
  alphaBetaGammaDerivationSubmodule μ 1 1 0

theorem centroidSubmodule_def (μ : V →ₗ[K] V →ₗ[K] V) :
    centroidSubmodule μ = alphaBetaGammaDerivationSubmodule μ 1 1 0 := by rfl

@[simp]
theorem mem_centroidSubmodule_iff {μ : V →ₗ[K] V →ₗ[K] V} {M : Module.End K V} :
    M ∈ centroidSubmodule μ ↔ ∀ x y : V, M (μ x y) = μ (M x) y := by
  simp [centroidSubmodule]

/-- In any anti-commutative or commutative algebra $(V, \mu)$, every $M \in
\mathcal{D}(u, 1, 0)(\mathfrak{A})$ also satisfies $u M\mu(X, Y) = \mu(X, M Y)$ and belongs to
$\mathrm{QC}(\mathfrak{A})$ (`main.tex:297, 367`). -/
theorem IsSymmOrSkew.apply_right_of_mem_alphaBetaGamma_one_zero {μ : V →ₗ[K] V →ₗ[K] V}
    (hμ : IsSymmOrSkew μ) {u : K} {M : Module.End K V}
    (hM : M ∈ alphaBetaGammaDerivationSubmodule μ u 1 0) (x y : V) :
    u • M (μ x y) = μ x (M y) := by
  rw [← hμ.alphaBetaGammaDerivationSubmodule_zero_one_eq u] at hM
  simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp hM x y

theorem IsSymmOrSkew.alphaBetaGamma_one_zero_le_quasiCentroid {μ : V →ₗ[K] V →ₗ[K] V}
    (hμ : IsSymmOrSkew μ) (u : K) :
    alphaBetaGammaDerivationSubmodule μ u 1 0 ≤ quasiCentroidSubmodule μ := by
  intro M hM
  rw [mem_quasiCentroidSubmodule_iff]
  intro x y
  have h1 : u • M (μ x y) = μ (M x) y := by
    simpa using mem_alphaBetaGammaDerivationSubmodule_iff.mp hM x y
  have h2 : u • M (μ x y) = μ x (M y) := hμ.apply_right_of_mem_alphaBetaGamma_one_zero hM x y
  rw [← h1, ← h2]

theorem IsSymmOrSkew.centroidSubmodule_le_quasiCentroidSubmodule {μ : V →ₗ[K] V →ₗ[K] V}
    (hμ : IsSymmOrSkew μ) :
    centroidSubmodule μ ≤ quasiCentroidSubmodule μ :=
  hμ.alphaBetaGamma_one_zero_le_quasiCentroid 1

/-- **Example 2.1 (`main.tex:154`)**: The matrix
$\Omega_1 = \begin{pmatrix} \alpha_2 & -\alpha_1 & 0 \\ \alpha_3 & 0 & -\alpha_1 \end{pmatrix}$. -/
def omegaExample1 (α₁ α₂ α₃ : K) : Matrix (Fin 2) (Fin 3) K :=
  !![α₂, -α₁, 0; α₃, 0, -α₁]

/-- **Example 2.1 (`main.tex:156`)**: The matrix
$\Omega_2 = \begin{pmatrix} \alpha_2 & -\alpha_1 & 0 \\ 0 & \alpha_3 & -\alpha_2 \end{pmatrix}$. -/
def omegaExample2 (α₁ α₂ α₃ : K) : Matrix (Fin 2) (Fin 3) K :=
  !![α₂, -α₁, 0; 0, α₃, -α₂]

/-- **Example 2.1 (`main.tex:158`)**: The matrix
$\Omega_3 = \begin{pmatrix} \alpha_3 & 0 & -\alpha_1 \\ 0 & \alpha_3 & -\alpha_2 \end{pmatrix}$. -/
def omegaExample3 (α₁ α₂ α₃ : K) : Matrix (Fin 2) (Fin 3) K :=
  !![α₃, 0, -α₁; 0, α₃, -α₂]

end Subspaces

section Example1Equivalences

variable [Field K] [AddCommGroup V] [Module K V]

/-- **Example 2.1 (`main.tex:150-163`)**: When $\alpha_1 \neq 0$,
$\mathcal{D}(\alpha_1, \alpha_2, \alpha_3)(\mathfrak{A})$ is linearly isomorphic to
$\mathrm{Der}_{\Omega_1}(\mathfrak{A})$ via
$D \mapsto (D, (\alpha_2 / \alpha_1) D, (\alpha_3 / \alpha_1) D)$. -/
def alphaBetaGammaEquivExtended1 (μ : V →ₗ[K] V →ₗ[K] V) {α₁ α₂ α₃ : K} (h₁ : α₁ ≠ 0) :
    alphaBetaGammaDerivationSubmodule μ α₁ α₂ α₃ ≃ₗ[K]
      extendedDerivationSubmodule μ (omegaExample1 α₁ α₂ α₃) where
  toFun D := ⟨(D.1, (α₂ / α₁) • D.1, (α₃ / α₁) • D.1),
    mem_extendedDerivationSubmodule_iff.mpr <| by
      refine ⟨?_, ?_, fun x y ↦ ?_⟩
      · change α₂ • D.1 + (-α₁) • ((α₂ / α₁) • D.1) + (0 : K) • ((α₃ / α₁) • D.1) = 0
        rw [zero_smul, add_zero, smul_smul, neg_mul, mul_div_cancel₀ α₂ h₁, neg_smul,
          add_neg_cancel]
      · change α₃ • D.1 + (0 : K) • ((α₂ / α₁) • D.1) + (-α₁) • ((α₃ / α₁) • D.1) = 0
        rw [zero_smul, add_zero, smul_smul, neg_mul, mul_div_cancel₀ α₃ h₁, neg_smul,
          add_neg_cancel]
      · have hD := mem_alphaBetaGammaDerivationSubmodule_iff.mp D.2 x y
        simp only [LinearMap.smul_apply, map_smul, div_eq_inv_mul, mul_smul]
        rw [← smul_add, ← hD, smul_smul, inv_mul_cancel₀ h₁, one_smul]⟩
  invFun T := ⟨T.1.1, mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ by
    rcases mem_extendedDerivationSubmodule_iff.mp T.2 with ⟨hrow0, hrow1, hderiv⟩
    have hB : α₁ • T.1.2.1 = α₂ • T.1.1 := by
      have h0 : α₂ • T.1.1 - α₁ • T.1.2.1 = 0 := by
        simpa [omegaExample1, sub_eq_add_neg] using hrow0
      exact (sub_eq_zero.mp h0).symm
    have hC : α₁ • T.1.2.2 = α₃ • T.1.1 := by
      have h1 : α₃ • T.1.1 - α₁ • T.1.2.2 = 0 := by
        simpa [omegaExample1, sub_eq_add_neg] using hrow1
      exact (sub_eq_zero.mp h1).symm
    have hBx : α₁ • T.1.2.1 x = α₂ • T.1.1 x := LinearMap.congr_fun hB x
    have hCy : α₁ • T.1.2.2 y = α₃ • T.1.1 y := LinearMap.congr_fun hC y
    calc α₁ • T.1.1 (μ x y)
        = α₁ • (μ (T.1.2.1 x) y + μ x (T.1.2.2 y)) := by rw [hderiv x y]
      _ = μ (α₁ • T.1.2.1 x) y + μ x (α₁ • T.1.2.2 y) := by simp [smul_add]
      _ = α₂ • μ (T.1.1 x) y + α₃ • μ x (T.1.1 y) := by rw [hBx, hCy]; simp⟩
  map_add' D₁ D₂ := by ext <;> simp [smul_add]
  map_smul' c D := by ext <;> simp [smul_comm _ c]
  left_inv D := by ext; rfl
  right_inv T := by
    rcases T with ⟨⟨A, B, C⟩, hT⟩
    rcases mem_extendedDerivationSubmodule_iff.mp hT with ⟨hrow0, hrow1, _⟩
    have hB : (α₂ / α₁) • A = B := by
      have h0 : α₂ • A - α₁ • B = 0 := by
        simpa [omegaExample1, sub_eq_add_neg] using hrow0
      rw [div_eq_inv_mul, mul_smul, sub_eq_zero.mp h0, smul_smul, inv_mul_cancel₀ h₁, one_smul]
    have hC : (α₃ / α₁) • A = C := by
      have h1 : α₃ • A - α₁ • C = 0 := by
        simpa [omegaExample1, sub_eq_add_neg] using hrow1
      rw [div_eq_inv_mul, mul_smul, sub_eq_zero.mp h1, smul_smul, inv_mul_cancel₀ h₁, one_smul]
    ext <;> simp [hB, hC]

/-- **Example 2.1 (`main.tex:150-163`)**: When $\alpha_2 \neq 0$,
$\mathcal{D}(\alpha_1, \alpha_2, \alpha_3)(\mathfrak{A})$ is linearly isomorphic to
$\mathrm{Der}_{\Omega_2}(\mathfrak{A})$ via
$D \mapsto ((\alpha_1 / \alpha_2) D, D, (\alpha_3 / \alpha_2) D)$. -/
def alphaBetaGammaEquivExtended2 (μ : V →ₗ[K] V →ₗ[K] V) {α₁ α₂ α₃ : K} (h₂ : α₂ ≠ 0) :
    alphaBetaGammaDerivationSubmodule μ α₁ α₂ α₃ ≃ₗ[K]
      extendedDerivationSubmodule μ (omegaExample2 α₁ α₂ α₃) where
  toFun D := ⟨((α₁ / α₂) • D.1, D.1, (α₃ / α₂) • D.1),
    mem_extendedDerivationSubmodule_iff.mpr <| by
      refine ⟨?_, ?_, fun x y ↦ ?_⟩
      · change α₂ • ((α₁ / α₂) • D.1) + (-α₁) • D.1 + (0 : K) • ((α₃ / α₂) • D.1) = 0
        rw [zero_smul, add_zero, smul_smul, mul_div_cancel₀ α₁ h₂, neg_smul, add_neg_cancel]
      · change (0 : K) • ((α₁ / α₂) • D.1) + α₃ • D.1 + (-α₂) • ((α₃ / α₂) • D.1) = 0
        rw [zero_smul, zero_add, smul_smul, neg_mul, mul_div_cancel₀ α₃ h₂, neg_smul,
          add_neg_cancel]
      · have hD := congr_arg (α₂⁻¹ • ·) (mem_alphaBetaGammaDerivationSubmodule_iff.mp D.2 x y)
        rw [smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ h₂, one_smul] at hD
        simpa [div_eq_inv_mul, mul_smul] using hD⟩
  invFun T := ⟨T.1.2.1, mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ by
    rcases mem_extendedDerivationSubmodule_iff.mp T.2 with ⟨hrow0, hrow1, hderiv⟩
    have hA : α₂ • T.1.1 = α₁ • T.1.2.1 := by
      have h0 : α₂ • T.1.1 - α₁ • T.1.2.1 = 0 := by
        simpa [omegaExample2, sub_eq_add_neg] using hrow0
      exact sub_eq_zero.mp h0
    have hC : α₂ • T.1.2.2 = α₃ • T.1.2.1 := by
      have h1 : α₃ • T.1.2.1 - α₂ • T.1.2.2 = 0 := by
        simpa [omegaExample2, sub_eq_add_neg] using hrow1
      exact (sub_eq_zero.mp h1).symm
    have hAxy : α₂ • T.1.1 (μ x y) = α₁ • T.1.2.1 (μ x y) := LinearMap.congr_fun hA (μ x y)
    have hCy : α₂ • T.1.2.2 y = α₃ • T.1.2.1 y := LinearMap.congr_fun hC y
    calc α₁ • T.1.2.1 (μ x y)
        = α₂ • T.1.1 (μ x y) := hAxy.symm
      _ = α₂ • (μ (T.1.2.1 x) y + μ x (T.1.2.2 y)) := by rw [hderiv x y]
      _ = α₂ • μ (T.1.2.1 x) y + μ x (α₂ • T.1.2.2 y) := by simp [smul_add]
      _ = α₂ • μ (T.1.2.1 x) y + α₃ • μ x (T.1.2.1 y) := by rw [hCy]; simp⟩
  map_add' D₁ D₂ := by ext <;> simp [smul_add]
  map_smul' c D := by ext <;> simp [smul_comm _ c]
  left_inv D := by ext; rfl
  right_inv T := by
    rcases T with ⟨⟨A, B, C⟩, hT⟩
    rcases mem_extendedDerivationSubmodule_iff.mp hT with ⟨hrow0, hrow1, _⟩
    have hA : (α₁ / α₂) • B = A := by
      have h0 : α₂ • A - α₁ • B = 0 := by
        simpa [omegaExample2, sub_eq_add_neg] using hrow0
      rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.mp h0, smul_smul, inv_mul_cancel₀ h₂, one_smul]
    have hC : (α₃ / α₂) • B = C := by
      have h1 : α₃ • B - α₂ • C = 0 := by
        simpa [omegaExample2, sub_eq_add_neg] using hrow1
      rw [div_eq_inv_mul, mul_smul, sub_eq_zero.mp h1, smul_smul, inv_mul_cancel₀ h₂, one_smul]
    ext <;> simp [hA, hC]

/-- **Example 2.1 (`main.tex:150-163`)**: When $\alpha_3 \neq 0$,
$\mathcal{D}(\alpha_1, \alpha_2, \alpha_3)(\mathfrak{A})$ is linearly isomorphic to
$\mathrm{Der}_{\Omega_3}(\mathfrak{A})$ via
$D \mapsto ((\alpha_1 / \alpha_3) D, (\alpha_2 / \alpha_3) D, D)$. -/
def alphaBetaGammaEquivExtended3 (μ : V →ₗ[K] V →ₗ[K] V) {α₁ α₂ α₃ : K} (h₃ : α₃ ≠ 0) :
    alphaBetaGammaDerivationSubmodule μ α₁ α₂ α₃ ≃ₗ[K]
      extendedDerivationSubmodule μ (omegaExample3 α₁ α₂ α₃) where
  toFun D := ⟨((α₁ / α₃) • D.1, (α₂ / α₃) • D.1, D.1),
    mem_extendedDerivationSubmodule_iff.mpr <| by
      refine ⟨?_, ?_, fun x y ↦ ?_⟩
      · change α₃ • ((α₁ / α₃) • D.1) + (0 : K) • ((α₂ / α₃) • D.1) + (-α₁) • D.1 = 0
        rw [zero_smul, add_zero, smul_smul, mul_div_cancel₀ α₁ h₃, neg_smul, add_neg_cancel]
      · change (0 : K) • ((α₁ / α₃) • D.1) + α₃ • ((α₂ / α₃) • D.1) + (-α₂) • D.1 = 0
        rw [zero_smul, zero_add, smul_smul, mul_div_cancel₀ α₂ h₃, neg_smul, add_neg_cancel]
      · have hD := congr_arg (α₃⁻¹ • ·) (mem_alphaBetaGammaDerivationSubmodule_iff.mp D.2 x y)
        rw [smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ h₃, one_smul] at hD
        simpa [div_eq_inv_mul, mul_smul] using hD⟩
  invFun T := ⟨T.1.2.2, mem_alphaBetaGammaDerivationSubmodule_iff.mpr fun x y ↦ by
    rcases mem_extendedDerivationSubmodule_iff.mp T.2 with ⟨hrow0, hrow1, hderiv⟩
    have hA : α₃ • T.1.1 = α₁ • T.1.2.2 := by
      have h0 : α₃ • T.1.1 - α₁ • T.1.2.2 = 0 := by
        simpa [omegaExample3, sub_eq_add_neg] using hrow0
      exact sub_eq_zero.mp h0
    have hB : α₃ • T.1.2.1 = α₂ • T.1.2.2 := by
      have h1 : α₃ • T.1.2.1 - α₂ • T.1.2.2 = 0 := by
        simpa [omegaExample3, sub_eq_add_neg] using hrow1
      exact sub_eq_zero.mp h1
    have hAxy : α₃ • T.1.1 (μ x y) = α₁ • T.1.2.2 (μ x y) := LinearMap.congr_fun hA (μ x y)
    have hBx : α₃ • T.1.2.1 x = α₂ • T.1.2.2 x := LinearMap.congr_fun hB x
    calc α₁ • T.1.2.2 (μ x y)
        = α₃ • T.1.1 (μ x y) := hAxy.symm
      _ = α₃ • (μ (T.1.2.1 x) y + μ x (T.1.2.2 y)) := by rw [hderiv x y]
      _ = μ (α₃ • T.1.2.1 x) y + α₃ • μ x (T.1.2.2 y) := by simp [smul_add]
      _ = α₂ • μ (T.1.2.2 x) y + α₃ • μ x (T.1.2.2 y) := by rw [hBx]; simp⟩
  map_add' D₁ D₂ := by ext <;> simp [smul_add]
  map_smul' c D := by ext <;> simp [smul_comm _ c]
  left_inv D := by ext; rfl
  right_inv T := by
    rcases T with ⟨⟨A, B, C⟩, hT⟩
    rcases mem_extendedDerivationSubmodule_iff.mp hT with ⟨hrow0, hrow1, _⟩
    have hA : (α₁ / α₃) • C = A := by
      have h0 : α₃ • A - α₁ • C = 0 := by
        simpa [omegaExample3, sub_eq_add_neg] using hrow0
      rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.mp h0, smul_smul, inv_mul_cancel₀ h₃, one_smul]
    have hB : (α₂ / α₃) • C = B := by
      have h1 : α₃ • B - α₂ • C = 0 := by
        simpa [omegaExample3, sub_eq_add_neg] using hrow1
      rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.mp h1, smul_smul, inv_mul_cancel₀ h₃, one_smul]
    ext <;> simp [hA, hB]

/-- **Example 2.1 (`main.tex:162-163`)**: In particular, the space of derivations
$\mathrm{Der}(\mathfrak{A})$ is linearly isomorphic to
$\mathrm{Der}_{\Omega_1}(\mathfrak{A})$ with $\alpha_1 = \alpha_2 = \alpha_3 \neq 0$. -/
def derivationEquivExtended1 (μ : V →ₗ[K] V →ₗ[K] V) {α₁ : K} (h₁ : α₁ ≠ 0) :
    derivationSubmodule μ ≃ₗ[K] extendedDerivationSubmodule μ (omegaExample1 α₁ α₁ α₁) := by
  have heq : derivationSubmodule μ = alphaBetaGammaDerivationSubmodule μ α₁ α₁ α₁ := by
    ext D
    simp only [mem_derivationSubmodule_iff, mem_alphaBetaGammaDerivationSubmodule_iff]
    constructor <;> intro h x y
    · rw [h x y, smul_add]
    · have hxy := congr_arg (α₁⁻¹ • ·) (h x y)
      rw [smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ h₁, one_smul] at hxy
      simpa using hxy
  exact (LinearEquiv.ofEq _ _ heq).trans (alphaBetaGammaEquivExtended1 μ h₁)

end Example1Equivalences

end Papers.arxiv_2402_06924

end
