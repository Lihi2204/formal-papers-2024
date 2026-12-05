module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, Jacek Horecki, Konrad Deka, Jan
   Tulowiecki, "Clifford circuits over non-cyclic abelian groups", arXiv:2402.13994,
   https://arxiv.org/abs/2402.13994. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13994.PauliClifford
public import Papers.arxiv_2402_13994.Circuits
public import Papers.arxiv_2402_13994.AbelianStructure

/-!
# Elementary Clifford Circuits and Symplectic Transport

This module defines elementary single-system Clifford circuits over a finite abelian group $G$,
proves how tensor products and group isomorphisms act on the symplectic representation
$\mathrm{Cliff}(G) \to \mathrm{Sp}(G)$, and establishes direct bounded-cost lifting of
elementary gates onto a direct factor $B \hookrightarrow A \times B$ using Theorem
`fourier-decomposition` (3).

## Main definitions

- `Papers.arxiv_2402_13994.ElementaryCliffordGate`: elementary generators $A_\tau$, $S_\xi$,
  $\mathcal{F}_i$.
- `Papers.arxiv_2402_13994.evalElementaryGate`,
  `Papers.arxiv_2402_13994.evalElementaryCircuit`,
  `Papers.arxiv_2402_13994.evalElementarySymplectic`: circuit and symplectic evaluation.
- `Papers.arxiv_2402_13994.charCongr`, `Papers.arxiv_2402_13994.symplecticEquiv`,
  `Papers.arxiv_2402_13994.embedSymplecticRight`: transport and right-factor embedding.
- `Papers.arxiv_2402_13994.LiftableGate`: gates on a direct factor with lift cost at most $6$.

## Main results

- `Papers.arxiv_2402_13994.exists_circuit_pauli`: every Pauli operator is an elementary circuit
  of length $\le 4$ up to phase.
- `Papers.arxiv_2402_13994.tensorOp_mem_cliffordGroup` and
  `Papers.arxiv_2402_13994.cliffordToSymplectic_tensorOp`: tensor products of Clifford operators
  are Clifford and act block-diagonally in $\mathrm{Sp}(A \times B)$.
- `Papers.arxiv_2402_13994.lift_list_to_right`: direct lifting of `LiftableGate` lists from $B$
  to $A \times B$ without recursive blowup.
-/

public section

namespace Papers.arxiv_2402_13994

open Cslib.Quantum

/-! ### Elementary Clifford gates and circuit evaluation -/

/-- Elementary single-system Clifford generators over a finite abelian group $G$:
automorphism gates $A_\tau$, quadratic phase gates $S_\xi$, and Fourier transforms
$\mathcal{F}_i$. -/
public inductive ElementaryCliffordGate (G : Type*) [CommGroup G]
  | aut (τ : G ≃* G)
  | quadPhase (ξ : QuadraticFormG G)
  | fourier (i : Char G ≃* G)

/-- Evaluate an elementary Clifford gate in $\mathrm{U}(\mathbb{C}[G])$. -/
public noncomputable def evalElementaryGate {G : Type*} [CommGroup G] [Fintype G] :
    ElementaryCliffordGate G → UnitaryOp G
  | .aut τ => autGate τ
  | .quadPhase ξ => quadPhaseGate ξ
  | .fourier i => fourierGate i

@[simp]
public theorem evalElementaryGate_aut {G : Type*} [CommGroup G] [Fintype G] (τ : G ≃* G) :
    evalElementaryGate (.aut τ) = autGate τ := by
  rfl

@[simp]
public theorem evalElementaryGate_quadPhase {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) :
    evalElementaryGate (.quadPhase ξ) = quadPhaseGate ξ := by
  rfl

@[simp]
public theorem evalElementaryGate_fourier {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) :
    evalElementaryGate (.fourier i) = fourierGate i := by
  rfl

/-- Every elementary Clifford gate belongs to `cliffordGroup G`. -/
public theorem evalElementaryGate_mem_cliffordGroup {G : Type*} [CommGroup G] [Fintype G]
    (g : ElementaryCliffordGate G) :
    evalElementaryGate g ∈ cliffordGroup G := by
  cases g with
  | aut τ => exact autGate_mem_cliffordGroup τ
  | quadPhase ξ => exact quadPhaseGate_mem_cliffordGroup ξ
  | fourier i => exact fourierGate_mem_cliffordGroup i

/-- Evaluate a list of elementary Clifford gates as their unitary product. -/
public noncomputable def evalElementaryCircuit {G : Type*} [CommGroup G] [Fintype G]
    (L : List (ElementaryCliffordGate G)) : UnitaryOp G :=
  (L.map evalElementaryGate).prod

@[simp]
public theorem evalElementaryCircuit_nil {G : Type*} [CommGroup G] [Fintype G] :
    evalElementaryCircuit ([] : List (ElementaryCliffordGate G)) = 1 := by
  rfl

@[simp]
public theorem evalElementaryCircuit_cons {G : Type*} [CommGroup G] [Fintype G]
    (g : ElementaryCliffordGate G) (L : List (ElementaryCliffordGate G)) :
    evalElementaryCircuit (g :: L) = evalElementaryGate g * evalElementaryCircuit L := by
  rfl

@[simp]
public theorem evalElementaryCircuit_append {G : Type*} [CommGroup G] [Fintype G]
    (L₁ L₂ : List (ElementaryCliffordGate G)) :
    evalElementaryCircuit (L₁ ++ L₂) = evalElementaryCircuit L₁ * evalElementaryCircuit L₂ := by
  simp [evalElementaryCircuit]

/-- Every circuit of elementary Clifford gates belongs to `cliffordGroup G`. -/
public theorem evalElementaryCircuit_mem_cliffordGroup {G : Type*} [CommGroup G] [Fintype G]
    (L : List (ElementaryCliffordGate G)) :
    evalElementaryCircuit L ∈ cliffordGroup G := by
  induction L with
  | nil => exact (cliffordGroup G).one_mem
  | cons g L ih =>
    exact (cliffordGroup G).mul_mem (evalElementaryGate_mem_cliffordGroup g) ih

/-- The symplectic image of an elementary Clifford circuit. -/
public noncomputable def evalElementarySymplectic {G : Type*} [CommGroup G] [Fintype G]
    (L : List (ElementaryCliffordGate G)) : symplecticGroup G :=
  cliffordToSymplectic G ⟨evalElementaryCircuit L, evalElementaryCircuit_mem_cliffordGroup L⟩

@[simp]
public theorem evalElementarySymplectic_nil {G : Type*} [CommGroup G] [Fintype G] :
    evalElementarySymplectic ([] : List (ElementaryCliffordGate G)) = 1 := by
  unfold evalElementarySymplectic
  change cliffordToSymplectic G 1 = 1
  exact map_one _

@[simp]
public theorem evalElementarySymplectic_append {G : Type*} [CommGroup G] [Fintype G]
    (L₁ L₂ : List (ElementaryCliffordGate G)) :
    evalElementarySymplectic (L₁ ++ L₂) =
      evalElementarySymplectic L₁ * evalElementarySymplectic L₂ := by
  unfold evalElementarySymplectic
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  exact evalElementaryCircuit_append L₁ L₂

/-- Symplectic action of a single elementary gate circuit. -/
public theorem evalElementarySymplectic_singleton {G : Type*} [CommGroup G] [Fintype G]
    (u : ElementaryCliffordGate G) :
    evalElementarySymplectic [u] =
      cliffordToSymplectic G ⟨evalElementaryGate u, evalElementaryGate_mem_cliffordGroup u⟩ := by
  unfold evalElementarySymplectic
  exact congrArg (cliffordToSymplectic G) (Subtype.ext (by simp [evalElementaryCircuit]))

/-- Symplectic action of prepending an elementary gate to a circuit. -/
public theorem evalElementarySymplectic_cons {G : Type*} [CommGroup G] [Fintype G]
    (u : ElementaryCliffordGate G) (L : List (ElementaryCliffordGate G)) :
    evalElementarySymplectic (u :: L) =
      evalElementarySymplectic [u] * evalElementarySymplectic L :=
  evalElementarySymplectic_append [u] L

/-- `cliffordToSymplectic` of `evalElementaryCircuit L` equals `evalElementarySymplectic L`. -/
public theorem cliffordToSymplectic_evalElementaryCircuit {G : Type*} [CommGroup G] [Fintype G]
    (L : List (ElementaryCliffordGate G)) :
    cliffordToSymplectic G ⟨evalElementaryCircuit L, evalElementaryCircuit_mem_cliffordGroup L⟩ =
      evalElementarySymplectic L := by
  rfl

/-- Pointwise evaluation of a product in `symplecticGroup G`. -/
public theorem symplectic_mul_apply {G : Type*} [CommGroup G]
    (φ₁ φ₂ : symplecticGroup G) (p : G × Char G) :
    (φ₁ * φ₂).1 p = φ₁.1 (φ₂.1 p) := by
  rfl

private theorem mulEquiv_prodCongr_apply {A B C D : Type*}
    [MulOneClass A] [MulOneClass B] [MulOneClass C] [MulOneClass D]
    (e₁ : A ≃* C) (e₂ : B ≃* D) (p : A × B) :
    MulEquiv.prodCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) :=
  rfl

/-! ### Symplectic action of symmetric Fourier gates, dualized phase gates, and Paulis -/

/-- If $i : \widehat{G} \xrightarrow{\sim} G$ is symmetric, then the symplectic action of
$\mathcal{F}_i$ is $(g, \chi) \mapsto (i(\chi), i^{-1}(g)^{-1})$. -/
public theorem cliffordToSymplectic_fourierGate_of_isSymmetric {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) (hi : IsSymmetricDualIso i) (g : G) (χ : Char G) :
    (cliffordToSymplectic G ⟨fourierGate i, fourierGate_mem_cliffordGroup i⟩).1 (g, χ) =
      (i χ, (i.symm g)⁻¹) := by
  rw [cliffordToSymplectic_fourierGate]
  apply Prod.ext
  · rfl
  · apply MonoidHom.ext
    intro x
    simp only [MonoidHom.inv_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      doubleDualEquiv_symm_apply]
    have h1 := (isSymmetricDualIso_iff i).mp hi (i.symm g) (i.symm x)
    simp only [MulEquiv.apply_symm_apply] at h1
    rw [h1]

/-- For symmetric $i$, the inverted dual isomorphism $\overline{i}(\chi) = i(\chi^{-1})$ is also
symmetric. -/
private theorem isSymmetricDualIso_inv_trans {G : Type*} [CommGroup G]
    (i : Char G ≃* G) (hi : IsSymmetricDualIso i) :
    IsSymmetricDualIso ((MulEquiv.inv (Char G)).trans i) := by
  rw [isSymmetricDualIso_iff]
  intro χ η
  simp only [MulEquiv.trans_apply, MulEquiv.inv_apply, map_inv]
  rw [(isSymmetricDualIso_iff i).mp hi χ η]

/-- Symplectic action of the dualized quadratic phase gate
$\mathcal{F}_i S_\xi \mathcal{F}_{\overline{i}}$ for symmetric $i$:
$(g, \chi) \mapsto (i(b_\xi(i(\chi), -))^{-1} g, \chi)$. -/
public theorem evalElementarySymplectic_dualizedQuad {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) (hi : IsSymmetricDualIso i) (ξ : QuadraticFormG G) (g : G) (χ : Char G) :
    (evalElementarySymplectic
      [.fourier i, .quadPhase ξ, .fourier ((MulEquiv.inv (Char G)).trans i)]).1 (g, χ) =
      ((i (ξ.bichar.toChar (i χ)))⁻¹ * g, χ) := by
  have hi_inv : IsSymmetricDualIso ((MulEquiv.inv (Char G)).trans i) :=
    isSymmetricDualIso_inv_trans i hi
  have hsplit : evalElementarySymplectic
      [.fourier i, .quadPhase ξ, .fourier ((MulEquiv.inv (Char G)).trans i)] =
      cliffordToSymplectic G ⟨fourierGate i, fourierGate_mem_cliffordGroup i⟩ *
      cliffordToSymplectic G ⟨quadPhaseGate ξ, quadPhaseGate_mem_cliffordGroup ξ⟩ *
      cliffordToSymplectic G ⟨fourierGate ((MulEquiv.inv (Char G)).trans i),
        fourierGate_mem_cliffordGroup _⟩ := by
    unfold evalElementarySymplectic
    rw [← map_mul, ← map_mul]
    exact congrArg (cliffordToSymplectic G)
      (Subtype.ext (by simp [evalElementaryCircuit, evalElementaryGate, mul_assoc]))
  rw [hsplit]
  change (cliffordToSymplectic G ⟨fourierGate i, fourierGate_mem_cliffordGroup i⟩).1
    ((cliffordToSymplectic G ⟨quadPhaseGate ξ, quadPhaseGate_mem_cliffordGroup ξ⟩).1
      ((cliffordToSymplectic G ⟨fourierGate ((MulEquiv.inv (Char G)).trans i),
        fourierGate_mem_cliffordGroup _⟩).1 (g, χ))) = _
  rw [cliffordToSymplectic_fourierGate_of_isSymmetric _ hi_inv, cliffordToSymplectic_quadPhaseGate,
    cliffordToSymplectic_fourierGate_of_isSymmetric i hi]
  have hsymm_inv : ((MulEquiv.inv (Char G)).trans i).symm g = (i.symm g)⁻¹ := rfl
  have happly_inv : ((MulEquiv.inv (Char G)).trans i) χ = (i χ)⁻¹ := by
    simp [map_inv]
  rw [hsymm_inv, happly_inv, inv_inv]
  apply Prod.ext
  · have hb_inv : ξ.bichar.toChar (i χ)⁻¹ = (ξ.bichar.toChar (i χ))⁻¹ := by
      apply MonoidHom.ext; intro y
      simp only [SymBichar.toChar_apply, MonoidHom.inv_apply]
      rw [← SymBichar.toHom_apply, map_inv, MonoidHom.inv_apply, SymBichar.toHom_apply]
    rw [hb_inv, map_mul, map_inv, MulEquiv.apply_symm_apply]
  · simp

/-- Every Pauli operator $P \in \mathrm{Pauli}(G)$ is equal (up to global phase) to an elementary
Clifford circuit of length at most $4$. -/
public theorem exists_circuit_pauli {G : Type*} [CommGroup G] [Fintype G]
    (P : UnitaryOp G) (hP : P ∈ pauliGroup G) :
    ∃ (ω : Circle) (L : List (ElementaryCliffordGate G)),
      L.length ≤ 4 ∧ P = phaseOp ω * evalElementaryCircuit L := by
  obtain ⟨ω, g, χ, rfl⟩ := mem_pauliGroup_iff.mp hP
  obtain ⟨i, hi⟩ := exists_isSymmetricDualIso G
  let L : List (ElementaryCliffordGate G) :=
    [.fourier i, .quadPhase (charToQuad G (i.symm g)),
      .fourier ((MulEquiv.inv (Char G)).trans i), .quadPhase (charToQuad G χ)]
  refine ⟨ω, L, by simp [L], ?_⟩
  have hZ : ∀ η : Char G, quadPhaseGate (charToQuad G η) = pauliZ η := fun η ↦ by
    apply unitaryOp_ext_ofLp; intro ψ h; simp
  have hX : fourierGate i * quadPhaseGate (charToQuad G (i.symm g)) *
      fourierGate ((MulEquiv.inv (Char G)).trans i) = pauliX g := by
    rw [hZ, ← fourierGate_inv_eq_of_isSymmetric i hi, fourierGate_conj_pauliZ,
      MulEquiv.apply_symm_apply]
  have hL : evalElementaryCircuit L = pauliX g * pauliZ χ := by
    simp only [L, evalElementaryCircuit, evalElementaryGate, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc (fourierGate i), ← mul_assoc (fourierGate i * _), hX, hZ]
  rw [hL, mul_assoc]

/-! ### Tensor products of Clifford operators and symplectic transport/embedding -/

/-- Pauli $X$ on a product group factors as a tensor product. -/
public theorem pauliX_prod {A B : Type*} [CommGroup A] [CommGroup B] [Fintype A] [Fintype B]
    (a : A) (b : B) : pauliX (a, b) = tensorOp (pauliX a) (pauliX b) := by
  classical
  apply unitaryOp_ext_ket
  rintro ⟨x, y⟩
  simp [pauliX_ket, tensorOp_ket, prodState_ket]

/-- Pauli $Z$ on a product group factors as a tensor product. -/
public theorem pauliZ_prod {A B : Type*} [CommGroup A] [CommGroup B] [Fintype A] [Fintype B]
    (χA : Char A) (χB : Char B) :
    pauliZ ((charProdEquiv A B).symm (χA, χB)) = tensorOp (pauliZ χA) (pauliZ χB) := by
  classical
  apply unitaryOp_ext_ket
  rintro ⟨x, y⟩
  have hsr : ∀ (c : ℂ) (u : EuclideanSpace ℂ A) (v : EuclideanSpace ℂ B),
      prodState u (c • v) = c • prodState u v := fun c u v ↦ by
    ext ⟨p, q⟩; simp [prodState_apply]; ring
  rw [pauliZ_ket, tensorOp_ket, pauliZ_ket, pauliZ_ket, prodState_smul_left, hsr, prodState_ket,
    smul_smul, charProdEquiv_symm_apply, Units.val_mul]

/-- Global phases pull out of tensor products. -/
public theorem tensorOp_phaseOp_mul {A B : Type*} [Fintype A] [Fintype B]
    (ω₁ ω₂ : Circle) (U₁ : UnitaryOp A) (U₂ : UnitaryOp B) :
    tensorOp (phaseOp ω₁ * U₁) (phaseOp ω₂ * U₂) = phaseOp (ω₁ * ω₂) * tensorOp U₁ U₂ := by
  classical
  apply unitaryOp_ext_ket
  rintro ⟨a, b⟩
  have hsr : ∀ (c : ℂ) (u : EuclideanSpace ℂ A) (v : EuclideanSpace ℂ B),
      prodState u (c • v) = c • prodState u v := fun c u v ↦ by
    ext ⟨p, q⟩; simp [prodState_apply]; ring
  simp only [unitaryOp_mul_apply, tensorOp_ket, phaseOp_apply, prodState_smul_left, hsr,
    smul_smul, Circle.coe_mul, mul_comm (ω₂ : ℂ)]

/-- The tensor product of two Clifford operators is a Clifford operator. -/
public theorem tensorOp_mem_cliffordGroup {A B : Type*} [CommGroup A] [CommGroup B]
    [Fintype A] [Fintype B] {U₁ : UnitaryOp A} {U₂ : UnitaryOp B}
    (h₁ : U₁ ∈ cliffordGroup A) (h₂ : U₂ ∈ cliffordGroup B) :
    tensorOp U₁ U₂ ∈ cliffordGroup (A × B) := by
  rw [mem_cliffordGroup_iff]
  intro P hP
  obtain ⟨ω, ⟨a, b⟩, χ, rfl⟩ := mem_pauliGroup_iff.mp hP
  let χA : Char A := (charProdEquiv A B χ).1
  let χB : Char B := (charProdEquiv A B χ).2
  have hχ : χ = (charProdEquiv A B).symm (χA, χB) := (MulEquiv.symm_apply_apply _ χ).symm
  rw [hχ, pauliX_prod, pauliZ_prod]
  have hconj1 : U₁ * (pauliX a * pauliZ χA) * U₁⁻¹ ∈ pauliGroup A :=
    (mem_cliffordGroup_iff.mp h₁) _
      ((pauliGroup A).mul_mem (pauliX_mem_pauliGroup a) (pauliZ_mem_pauliGroup χA))
  have hconj2 : U₂ * (pauliX b * pauliZ χB) * U₂⁻¹ ∈ pauliGroup B :=
    (mem_cliffordGroup_iff.mp h₂) _
      ((pauliGroup B).mul_mem (pauliX_mem_pauliGroup b) (pauliZ_mem_pauliGroup χB))
  obtain ⟨ω₁, a', χA', h1eq⟩ := mem_pauliGroup_iff.mp hconj1
  obtain ⟨ω₂, b', χB', h2eq⟩ := mem_pauliGroup_iff.mp hconj2
  have hcalc : tensorOp U₁ U₂ *
      (phaseOp ω * tensorOp (pauliX a) (pauliX b) * tensorOp (pauliZ χA) (pauliZ χB)) *
      (tensorOp U₁ U₂)⁻¹ =
      phaseOp (ω * ω₁ * ω₂) * pauliX (a', b') *
        pauliZ ((charProdEquiv A B).symm (χA', χB')) := by
    have hpull : tensorOp U₁ U₂ *
        (phaseOp ω * tensorOp (pauliX a) (pauliX b) * tensorOp (pauliZ χA) (pauliZ χB)) *
        (tensorOp U₁ U₂)⁻¹ =
        phaseOp ω * tensorOp (U₁ * (pauliX a * pauliZ χA) * U₁⁻¹)
          (U₂ * (pauliX b * pauliZ χB) * U₂⁻¹) := by
      calc tensorOp U₁ U₂ *
            (phaseOp ω * tensorOp (pauliX a) (pauliX b) * tensorOp (pauliZ χA) (pauliZ χB)) *
            (tensorOp U₁ U₂)⁻¹
          = (tensorOp U₁ U₂ * phaseOp ω) *
              (tensorOp (pauliX a) (pauliX b) * tensorOp (pauliZ χA) (pauliZ χB)) *
              (tensorOp U₁ U₂)⁻¹ := by simp only [mul_assoc]
        _ = (phaseOp ω * tensorOp U₁ U₂) *
              tensorOp (pauliX a * pauliZ χA) (pauliX b * pauliZ χB) *
              tensorOp U₁⁻¹ U₂⁻¹ := by
            rw [← phaseOp_comm ω (tensorOp U₁ U₂), tensorOp_mul, tensorOp_inv]
        _ = phaseOp ω * tensorOp (U₁ * (pauliX a * pauliZ χA) * U₁⁻¹)
              (U₂ * (pauliX b * pauliZ χB) * U₂⁻¹) := by
            rw [mul_assoc (phaseOp ω), mul_assoc (phaseOp ω), tensorOp_mul, tensorOp_mul]
    rw [hpull, h1eq, h2eq, mul_assoc (phaseOp ω₁), mul_assoc (phaseOp ω₂), tensorOp_phaseOp_mul,
      ← mul_assoc, phaseOp_mul, mul_assoc ω, pauliX_prod, pauliZ_prod, ← tensorOp_mul, mul_assoc]
  rw [hcalc]
  exact mem_pauliGroup_iff.mpr ⟨ω * ω₁ * ω₂, (a', b'), (charProdEquiv A B).symm (χA', χB'), rfl⟩

/-- Symplectic action of `tensorOp U₁ U₂` is the direct product of the symplectic actions of
`U₁` and `U₂`. -/
public theorem cliffordToSymplectic_tensorOp {A B : Type*} [CommGroup A] [CommGroup B]
    [Fintype A] [Fintype B] (U₁ : cliffordGroup A) (U₂ : cliffordGroup B)
    (a : A) (b : B) (χA : Char A) (χB : Char B) :
    (cliffordToSymplectic (A × B) ⟨tensorOp U₁.1 U₂.1, tensorOp_mem_cliffordGroup U₁.2 U₂.2⟩).1
        ((a, b), (charProdEquiv A B).symm (χA, χB)) =
      ((((cliffordToSymplectic A U₁).1 (a, χA)).1, ((cliffordToSymplectic B U₂).1 (b, χB)).1),
        (charProdEquiv A B).symm
          (((cliffordToSymplectic A U₁).1 (a, χA)).2,
            ((cliffordToSymplectic B U₂).1 (b, χB)).2)) := by
  obtain ⟨ω₁, h₁⟩ := cliffordToSymplectic_spec U₁ (a, χA)
  obtain ⟨ω₂, h₂⟩ := cliffordToSymplectic_spec U₂ (b, χB)
  apply cliffordToSymplectic_apply_eq _ (ω := ω₁ * ω₂)
  rw [pauliX_prod, pauliZ_prod, pauliX_prod, pauliZ_prod, tensorOp_inv, tensorOp_mul,
    tensorOp_mul, tensorOp_mul, ← mul_assoc U₁.1, ← mul_assoc U₂.1]
  have h1' : U₁.1 * pauliX a * pauliZ χA * U₁.1⁻¹ =
      phaseOp ω₁ * (pauliX ((cliffordToSymplectic A U₁).1 (a, χA)).1 *
        pauliZ ((cliffordToSymplectic A U₁).1 (a, χA)).2) := by
    simpa [mul_assoc] using h₁
  have h2' : U₂.1 * pauliX b * pauliZ χB * U₂.1⁻¹ =
      phaseOp ω₂ * (pauliX ((cliffordToSymplectic B U₂).1 (b, χB)).1 *
        pauliZ ((cliffordToSymplectic B U₂).1 (b, χB)).2) := by
    simpa [mul_assoc] using h₂
  rw [h1', h2', tensorOp_phaseOp_mul, ← tensorOp_mul, mul_assoc]

/-- Dual character equivalence induced by a group isomorphism $e : G \simeq H$. -/
public def charCongr {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H) :
    Char G ≃* Char H where
  toFun χ := χ.comp e.symm.toMonoidHom
  invFun η := η.comp e.toMonoidHom
  left_inv χ := by apply MonoidHom.ext; intro g; simp
  right_inv η := by apply MonoidHom.ext; intro h; simp
  map_mul' _ _ := by apply MonoidHom.ext; intro h; simp

@[simp]
public theorem charCongr_apply {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (χ : Char G) (h : H) : charCongr e χ h = χ (e.symm h) := by
  rfl

@[simp]
public theorem charCongr_symm_apply {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (η : Char H) (g : G) : (charCongr e).symm η g = η (e g) := by
  rfl

/-- Symplectic group isomorphism $\mathrm{Sp}(G) \simeq \mathrm{Sp}(H)$ induced by
$e : G \simeq H$. -/
public def symplecticEquiv {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H) :
    symplecticGroup G ≃* symplecticGroup H := by
  let E : G × Char G ≃* H × Char H := MulEquiv.prodCongr e (charCongr e)
  have hpres : ∀ p q : G × Char G, symplecticForm H (E p) (E q) = symplecticForm G p q := by
    rintro ⟨g₁, χ₁⟩ ⟨g₂, χ₂⟩
    simp [E, mulEquiv_prodCongr_apply]
  have hpres_inv : ∀ p q : H × Char H,
      symplecticForm G (E.symm p) (E.symm q) = symplecticForm H p q := by
    intro p q
    have := hpres (E.symm p) (E.symm q)
    simpa using this.symm
  exact
    { toFun := fun φ ↦ ⟨E.symm.trans (φ.1.trans E), by
        rw [mem_symplecticGroup_iff]
        intro p q
        simp only [MulEquiv.trans_apply, hpres,
          (mem_symplecticGroup_iff.mp φ.2) (E.symm p) (E.symm q), hpres_inv]⟩
      invFun := fun ψ ↦ ⟨E.trans (ψ.1.trans E.symm), by
        rw [mem_symplecticGroup_iff]
        intro p q
        simp only [MulEquiv.trans_apply, hpres_inv,
          (mem_symplecticGroup_iff.mp ψ.2) (E p) (E q), hpres]⟩
      left_inv := fun φ ↦ by
        apply Subtype.ext; apply MulEquiv.ext; intro p; simp
      right_inv := fun ψ ↦ by
        apply Subtype.ext; apply MulEquiv.ext; intro p; simp
      map_mul' := fun φ₁ φ₂ ↦ by
        apply Subtype.ext; apply MulEquiv.ext; intro p; simp }

@[simp]
public theorem symplecticEquiv_apply {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (φ : symplecticGroup G) (h : H) (η : Char H) :
    (symplecticEquiv e φ).1 (h, η) =
      (e (φ.1 (e.symm h, (charCongr e).symm η)).1,
        charCongr e (φ.1 (e.symm h, (charCongr e).symm η)).2) := by
  rfl

@[simp]
public theorem symplecticEquiv_symm_apply {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (ψ : symplecticGroup H) (g : G) (χ : Char G) :
    ((symplecticEquiv e).symm ψ).1 (g, χ) =
      (e.symm (ψ.1 (e g, charCongr e χ)).1,
        (charCongr e).symm (ψ.1 (e g, charCongr e χ)).2) := by
  rfl

/-- Pullback of a quadratic form along a group homomorphism. -/
public def pullbackQuad {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (ξ : QuadraticFormG H) : QuadraticFormG G where
  toFun g := ξ (f g)
  bichar_mul_left' g₁ g₂ h := by
    have h1 := ξ.bichar.map_mul_left (f g₁) (f g₂) (f h)
    simpa only [QuadraticFormG.bichar_apply, map_mul] using h1

@[simp]
public theorem pullbackQuad_apply {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (ξ : QuadraticFormG H) (g : G) : pullbackQuad f ξ g = ξ (f g) := by
  rfl

/-- Pullback of a single elementary Clifford gate along $e : G \simeq H$. -/
public def transportElementaryGate {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) : ElementaryCliffordGate H → ElementaryCliffordGate G
  | .aut τ => .aut (e.trans (τ.trans e.symm))
  | .quadPhase ξ => .quadPhase (pullbackQuad e.toMonoidHom ξ)
  | .fourier i => .fourier ((charCongr e).trans (i.trans e.symm))

/-- Transporting an elementary gate along $e : G \simeq H$ conjugates its symplectic action by
`symplecticEquiv e`. -/
public theorem evalElementarySymplectic_transport {G H : Type*} [CommGroup G] [CommGroup H]
    [Fintype G] [Fintype H] (e : G ≃* H) (L : List (ElementaryCliffordGate H)) :
    evalElementarySymplectic (L.map (transportElementaryGate e)) =
      (symplecticEquiv e).symm (evalElementarySymplectic L) := by
  induction L with
  | nil => simp
  | cons gate rest ih =>
    have hcons : (gate :: rest).map (transportElementaryGate e) =
        [transportElementaryGate e gate] ++ rest.map (transportElementaryGate e) := rfl
    have hcons' : gate :: rest = [gate] ++ rest := rfl
    rw [hcons, evalElementarySymplectic_append, ih, hcons', evalElementarySymplectic_append,
      map_mul]
    congr 1
    apply Subtype.ext
    apply MulEquiv.ext
    rintro ⟨g, χ⟩
    rw [evalElementarySymplectic_singleton, evalElementarySymplectic_singleton,
      symplecticEquiv_symm_apply]
    cases gate with
    | aut τ =>
      simp only [transportElementaryGate, evalElementaryGate, cliffordToSymplectic_autGate]
      apply Prod.ext
      · simp
      · apply MonoidHom.ext; intro x; simp
    | quadPhase ξ =>
      simp only [transportElementaryGate, evalElementaryGate, cliffordToSymplectic_quadPhaseGate]
      apply Prod.ext
      · simp
      · apply MonoidHom.ext; intro x
        simp only [MonoidHom.mul_apply, SymBichar.toChar_apply, QuadraticFormG.bichar_apply,
          pullbackQuad_apply, MulEquiv.coe_toMonoidHom, map_mul, charCongr_symm_apply,
          MulEquiv.symm_apply_apply]
    | fourier i =>
      simp only [transportElementaryGate, evalElementaryGate, cliffordToSymplectic_fourierGate]
      apply Prod.ext
      · simp
      · apply MonoidHom.ext; intro x
        simp only [MonoidHom.inv_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          doubleDualEquiv_symm_apply, charCongr_symm_apply]
        have hsymm : ((charCongr e).trans (i.trans e.symm)).symm x =
            (charCongr e).symm (i.symm (e x)) := rfl
        rw [hsymm, charCongr_symm_apply]

/-- Right-factor symplectic embedding $\mathrm{Sp}(B) \hookrightarrow \mathrm{Sp}(A \times B)$
acting as the identity on $A \times \widehat{A}$. -/
public def embedSymplecticRight (A B : Type*) [CommGroup A] [CommGroup B] :
    symplecticGroup B →* symplecticGroup (A × B) := by
  let E : (A × B) × Char (A × B) ≃* (A × Char A) × (B × Char B) :=
    { toFun := fun p ↦ ((p.1.1, (charProdEquiv A B p.2).1), (p.1.2, (charProdEquiv A B p.2).2))
      invFun := fun q ↦ ((q.1.1, q.2.1), (charProdEquiv A B).symm (q.1.2, q.2.2))
      left_inv := fun ⟨⟨a, b⟩, χ⟩ ↦ by dsimp only; simp
      right_inv := fun ⟨⟨a, χA⟩, ⟨b, χB⟩⟩ ↦ by dsimp only; simp
      map_mul' := fun p₁ p₂ ↦ by
        simp [map_mul] }
  have hsymp : ∀ p q : (A × B) × Char (A × B),
      symplecticForm (A × B) p q =
        symplecticForm A (E p).1 (E q).1 * symplecticForm B (E p).2 (E q).2 := by
    rintro ⟨⟨a₁, b₁⟩, χ₁⟩ ⟨⟨a₂, b₂⟩, χ₂⟩
    have hsplit : ∀ (χ : Char (A × B)) (a : A) (b : B),
        χ (a, b) = (charProdEquiv A B χ).1 a * (charProdEquiv A B χ).2 b := fun χ a b ↦ by
      rw [charProdEquiv_apply_fst, charProdEquiv_apply_snd, ← map_mul]
      simp
    simp only [symplecticForm_apply, E, MulEquiv.coe_mk, Equiv.coe_fn_mk, hsplit, mul_inv]
    ac_rfl
  exact
    { toFun := fun φ ↦
        ⟨E.trans ((MulEquiv.prodCongr (MulEquiv.refl (A × Char A)) φ.1).trans E.symm), by
          rw [mem_symplecticGroup_iff]
          intro p q
          rw [hsymp, hsymp p q]
          simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, mulEquiv_prodCongr_apply,
            MulEquiv.refl_apply]
          rw [(mem_symplecticGroup_iff.mp φ.2) (E p).2 (E q).2]⟩
      map_one' := by
        apply Subtype.ext; apply MulEquiv.ext; intro p
        simp [mulEquiv_prodCongr_apply]
      map_mul' := fun φ₁ φ₂ ↦ by
        apply Subtype.ext; apply MulEquiv.ext; intro p
        simp [mulEquiv_prodCongr_apply] }

/-- Evaluation formula for `embedSymplecticRight A B φ` on split inputs. -/
public theorem embedSymplecticRight_apply {A B : Type*} [CommGroup A] [CommGroup B]
    (φ : symplecticGroup B) (a : A) (b : B) (χA : Char A) (χB : Char B) :
    (embedSymplecticRight A B φ).1 ((a, b), (charProdEquiv A B).symm (χA, χB)) =
      ((a, (φ.1 (b, χB)).1), (charProdEquiv A B).symm (χA, (φ.1 (b, χB)).2)) := by
  simp [embedSymplecticRight, mulEquiv_prodCongr_apply]

/-- `embedSymplecticRight` coincides with `cliffordToSymplectic` of `tensorOp 1 U`. -/
public theorem cliffordToSymplectic_tensorOp_one_left {A B : Type*} [CommGroup A] [CommGroup B]
    [Fintype A] [Fintype B] (U : cliffordGroup B) :
    cliffordToSymplectic (A × B)
        ⟨tensorOp (1 : UnitaryOp A) U.1,
          tensorOp_mem_cliffordGroup (cliffordGroup A).one_mem U.2⟩ =
      embedSymplecticRight A B (cliffordToSymplectic B U) := by
  apply Subtype.ext
  apply MulEquiv.ext
  rintro ⟨⟨a, b⟩, χ⟩
  let χA := (charProdEquiv A B χ).1
  let χB := (charProdEquiv A B χ).2
  have hχ : χ = (charProdEquiv A B).symm (χA, χB) := (MulEquiv.symm_apply_apply _ χ).symm
  rw [hχ, embedSymplecticRight_apply]
  have h1 := cliffordToSymplectic_tensorOp (1 : cliffordGroup A) U a b χA χB
  have hone : cliffordToSymplectic A 1 = 1 := map_one _
  simpa [hone] using h1

/-! ### Liftable gates on a direct factor (bounded global cost $\le 6$ per gate) -/

/-- Gates on $B$ that lift directly to $A \times B$ in bounded global gate count:
$1$ gate for $A_\tau$ and $S_\xi$, and $6$ gates for $\mathcal{F}_{i_\xi}$ and
$\mathcal{F}_{i_\xi}^{-1}$ via Theorem `fourier-decomposition` (3). -/
public inductive LiftableGate (B : Type*) [CommGroup B]
  | aut (τ : B ≃* B)
  | quadPhase (ξ : QuadraticFormG B)
  | fourierQuad (ξ : QuadraticFormG B) (hξ : ξ.IsNonDegenerate)
  | fourierQuadInv (ξ : QuadraticFormG B) (hξ : ξ.IsNonDegenerate)

/-- Convert a `LiftableGate B` to an `ElementaryCliffordGate B`. -/
public noncomputable def liftableToElem {B : Type*} [CommGroup B] :
    LiftableGate B → ElementaryCliffordGate B
  | .aut τ => .aut τ
  | .quadPhase ξ => .quadPhase ξ
  | .fourierQuad ξ hξ => .fourier (dualIsoOfQuad ξ hξ)
  | .fourierQuadInv ξ hξ => .fourier ((MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ))

/-- Symbolic inverse of a `LiftableGate B`. -/
public def invLiftableGate {B : Type*} [CommGroup B] : LiftableGate B → LiftableGate B
  | .aut τ => .aut τ.symm
  | .quadPhase ξ => .quadPhase ξ⁻¹
  | .fourierQuad ξ hξ => .fourierQuadInv ξ hξ
  | .fourierQuadInv ξ hξ => .fourierQuad ξ hξ

/-- Global gate-count cost of lifting a single `LiftableGate B` to $A \times B$. -/
public def liftableCost {B : Type*} [CommGroup B] : LiftableGate B → ℕ
  | .aut _ => 1
  | .quadPhase _ => 1
  | .fourierQuad _ _ => 6
  | .fourierQuadInv _ _ => 6

@[simp]
public theorem liftableToElem_aut {B : Type*} [CommGroup B] (τ : B ≃* B) :
    liftableToElem (.aut τ) = .aut τ := by
  rfl

@[simp]
public theorem liftableToElem_quadPhase {B : Type*} [CommGroup B]
    (ξ : QuadraticFormG B) :
    liftableToElem (.quadPhase ξ) = .quadPhase ξ := by
  rfl

@[simp]
public theorem liftableToElem_fourierQuad {B : Type*} [CommGroup B]
    (ξ : QuadraticFormG B) (hξ : ξ.IsNonDegenerate) :
    liftableToElem (.fourierQuad ξ hξ) = .fourier (dualIsoOfQuad ξ hξ) := by
  rfl

@[simp]
public theorem liftableToElem_fourierQuadInv {B : Type*} [CommGroup B]
    (ξ : QuadraticFormG B) (hξ : ξ.IsNonDegenerate) :
    liftableToElem (.fourierQuadInv ξ hξ) =
      .fourier ((MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ)) := by
  rfl

@[simp]
public theorem liftableCost_aut {B : Type*} [CommGroup B] (τ : B ≃* B) :
    liftableCost (.aut τ) = 1 := by
  rfl

@[simp]
public theorem liftableCost_quadPhase {B : Type*} [CommGroup B] (ξ : QuadraticFormG B) :
    liftableCost (.quadPhase ξ) = 1 := by
  rfl

@[simp]
public theorem liftableCost_fourierQuad {B : Type*} [CommGroup B]
    (ξ : QuadraticFormG B) (hξ : ξ.IsNonDegenerate) :
    liftableCost (.fourierQuad ξ hξ) = 6 := by
  rfl

@[simp]
public theorem liftableCost_fourierQuadInv {B : Type*} [CommGroup B]
    (ξ : QuadraticFormG B) (hξ : ξ.IsNonDegenerate) :
    liftableCost (.fourierQuadInv ξ hξ) = 6 := by
  rfl

/-- `invLiftableGate` preserves `liftableCost`. -/
public theorem liftableCost_inv {B : Type*} [CommGroup B] (g : LiftableGate B) :
    liftableCost (invLiftableGate g) = liftableCost g := by
  cases g <;> rfl

/-- `invLiftableGate` realizes the symplectic inverse of a single `LiftableGate`. -/
public theorem evalElementarySymplectic_invLiftable {B : Type*} [CommGroup B] [Fintype B]
    (g : LiftableGate B) :
    evalElementarySymplectic [liftableToElem (invLiftableGate g)] =
      (evalElementarySymplectic [liftableToElem g])⁻¹ := by
  rw [evalElementarySymplectic_singleton, evalElementarySymplectic_singleton, ← map_inv]
  congr 1
  apply Subtype.ext
  cases g with
  | aut τ => simp [invLiftableGate, liftableToElem, evalElementaryGate]
  | quadPhase ξ => simp [invLiftableGate, liftableToElem, evalElementaryGate]
  | fourierQuad ξ hξ =>
    simp only [invLiftableGate, liftableToElem, evalElementaryGate, Subgroup.coe_inv]
    exact (fourierGate_inv_eq_of_isSymmetric _ (isSymmetricDualIso_dualIsoOfQuad ξ hξ)).symm
  | fourierQuadInv ξ hξ =>
    simp only [invLiftableGate, liftableToElem, evalElementaryGate, Subgroup.coe_inv]
    have h1 := fourierGate_inv_eq_of_isSymmetric _ (isSymmetricDualIso_dualIsoOfQuad ξ hξ)
    rw [← h1, inv_inv]

/-- The inverse of a non-degenerate quadratic form is non-degenerate. -/
private theorem isNonDegenerate_inv {B : Type*} [CommGroup B]
    (ξ : QuadraticFormG B) (hξ : ξ.IsNonDegenerate) :
    ξ⁻¹.IsNonDegenerate := by
  rw [QuadraticFormG.isNonDegenerate_iff] at hξ ⊢
  have hcomp : ξ⁻¹.bichar.toHom = (MulEquiv.inv (Char B)).toMonoidHom.comp ξ.bichar.toHom := by
    apply MonoidHom.ext; intro g; apply MonoidHom.ext; intro h
    simp only [SymBichar.toHom_apply, QuadraticFormG.bichar_apply, QuadraticFormG.inv_apply,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.inv_apply, MonoidHom.inv_apply,
      mul_inv, inv_inv]
  rw [hcomp]
  exact (MulEquiv.inv (Char B)).bijective.comp hξ

private theorem dualIsoOfQuad_inv_eq {B : Type*} [CommGroup B]
    (ξ : QuadraticFormG B) (hξ : ξ.IsNonDegenerate) :
    dualIsoOfQuad ξ⁻¹ (isNonDegenerate_inv ξ hξ) =
      (MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ) := by
  apply MulEquiv.ext
  intro χ
  have hspec1 := dualIsoOfQuad_spec ξ⁻¹ (isNonDegenerate_inv ξ hξ)
  have hspec2 := dualIsoOfQuad_spec ξ hξ
  have heq_hom : ξ.bichar.toHom (dualIsoOfQuad ξ⁻¹ (isNonDegenerate_inv ξ hξ) χ) =
      ξ.bichar.toHom (dualIsoOfQuad ξ hξ χ⁻¹) := by
    apply MonoidHom.ext
    intro g
    have ha := hspec1 g χ
    have hb := hspec2 g χ⁻¹
    simp only [QuadraticFormG.inv_apply] at ha
    have ha' : (ξ g * ξ (dualIsoOfQuad ξ⁻¹ (isNonDegenerate_inv ξ hξ) χ) *
        (ξ (g * dualIsoOfQuad ξ⁻¹ (isNonDegenerate_inv ξ hξ) χ))⁻¹)⁻¹ = χ g := by
      simpa [mul_inv, inv_inv, mul_assoc, mul_left_comm, mul_comm] using ha
    have ha'' : ξ g * ξ (dualIsoOfQuad ξ⁻¹ (isNonDegenerate_inv ξ hξ) χ) *
        (ξ (g * dualIsoOfQuad ξ⁻¹ (isNonDegenerate_inv ξ hξ) χ))⁻¹ = (χ g)⁻¹ :=
      inv_eq_iff_eq_inv.mp ha'
    have hba : ξ.bichar g (dualIsoOfQuad ξ⁻¹ (isNonDegenerate_inv ξ hξ) χ) = χ g := by
      rw [QuadraticFormG.bichar_apply]
      have := congrArg Inv.inv ha''
      simpa [mul_inv, inv_inv, mul_assoc, mul_left_comm, mul_comm] using this
    have hbb : ξ.bichar g (dualIsoOfQuad ξ hξ χ⁻¹) = χ g := by
      rw [QuadraticFormG.bichar_apply]
      have := congrArg Inv.inv hb
      simpa [mul_inv, inv_inv, mul_assoc, mul_left_comm, mul_comm] using this
    rw [SymBichar.toHom_apply, SymBichar.toHom_apply, ξ.bichar.symm, ξ.bichar.symm _ g, hba, hbb]
  exact ((QuadraticFormG.isNonDegenerate_iff ξ).mp hξ).1 heq_hom

/-- Helper lifting `fourierGate ((MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ))` from $B$ to
$A \times B$ in exactly $6$ elementary gates via `fourier_split_subgroup_of_isSymmetric`. -/
private theorem lift_fourierQuadInv_to_right {A B : Type*} [CommGroup A] [CommGroup B]
    [Fintype A] [Fintype B] (ξ : QuadraticFormG B) (hξ : ξ.IsNonDegenerate) :
    ∃ L : List (ElementaryCliffordGate (A × B)),
      L.length ≤ 6 ∧
      evalElementarySymplectic L =
        embedSymplecticRight A B
          (evalElementarySymplectic
            [.fourier ((MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ))]) := by
  obtain ⟨iA, hiA⟩ := exists_isSymmetricDualIso A
  let LBA : List (ElementaryCliffordGate (B × A)) :=
    [ .quadPhase (pullbackQuad (MonoidHom.fst B A) ξ),
      .aut (MulEquiv.prodCongr (MulEquiv.refl B) (MulEquiv.inv A)),
      .fourier (prodDualIso (dualIsoOfQuad ξ hξ) iA),
      .quadPhase (pullbackQuad (MonoidHom.fst B A) ξ),
      .fourier (prodDualIso (dualIsoOfQuad ξ hξ) iA),
      .quadPhase (pullbackQuad (MonoidHom.fst B A) ξ) ]
  have hqFst : quadPhaseGate (pullbackQuad (MonoidHom.fst B A) ξ) =
      tensorOp (quadPhaseGate ξ) (1 : UnitaryOp A) := by
    classical
    apply unitaryOp_ext_ket; rintro ⟨b, a⟩
    simp [quadPhaseGate_ket, tensorOp_ket, prodState_smul_left, prodState_ket]
  have haSnd : autGate (MulEquiv.prodCongr (MulEquiv.refl B) (MulEquiv.inv A)) =
      tensorOp (1 : UnitaryOp B) (autGate (MulEquiv.inv A)) := by
    classical
    apply unitaryOp_ext_ket; rintro ⟨b, a⟩
    simp [autGate_ket, tensorOp_ket, prodState_ket, mulEquiv_prodCongr_apply]
  have hLBA_eval : evalElementaryCircuit LBA =
      phaseOp (gaussSumCircle ξ hξ) *
        tensorOp (fourierGate ((MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ))) 1 := by
    rw [← fourier_split_subgroup_of_isSymmetric ξ hξ iA hiA]
    simp only [LBA, evalElementaryCircuit, evalElementaryGate, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, hqFst, haSnd]
    simp only [← mul_assoc]
    rw [tensorOp_mul, mul_one, one_mul]
  let eComm : A × B ≃* B × A := MulEquiv.prodComm (M := A) (N := B)
  refine ⟨LBA.map (transportElementaryGate eComm), by simp [LBA], ?_⟩
  rw [evalElementarySymplectic_transport, evalElementarySymplectic_singleton]
  have hLBA_symp : evalElementarySymplectic LBA =
      cliffordToSymplectic (B × A)
        ⟨tensorOp (fourierGate ((MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ))) 1,
          tensorOp_mem_cliffordGroup (fourierGate_mem_cliffordGroup _)
            (cliffordGroup A).one_mem⟩ := by
    unfold evalElementarySymplectic
    have hphase_ker : cliffordToSymplectic (B × A)
        ⟨phaseOp (gaussSumCircle ξ hξ),
          pauliGroup_le_cliffordGroup (B × A) (phaseOp_mem_pauliGroup _)⟩ = 1 := by
      have hmem : (⟨phaseOp (gaussSumCircle ξ hξ),
          pauliGroup_le_cliffordGroup (B × A) (phaseOp_mem_pauliGroup _)⟩ :
          cliffordGroup (B × A)) ∈ (pauliIncl (B × A)).range :=
        ⟨⟨phaseOp (gaussSumCircle ξ hξ), phaseOp_mem_pauliGroup _⟩, Subtype.ext (pauliIncl_apply _)⟩
      rw [← (short_exact_pauli_clifford_symplectic (B × A)).2] at hmem
      exact hmem
    have hsplit : (⟨evalElementaryCircuit LBA,
        evalElementaryCircuit_mem_cliffordGroup LBA⟩ : cliffordGroup (B × A)) =
        ⟨phaseOp (gaussSumCircle ξ hξ),
          pauliGroup_le_cliffordGroup (B × A) (phaseOp_mem_pauliGroup _)⟩ *
        ⟨tensorOp (fourierGate ((MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ))) 1,
          tensorOp_mem_cliffordGroup (fourierGate_mem_cliffordGroup _)
            (cliffordGroup A).one_mem⟩ := Subtype.ext hLBA_eval
    rw [hsplit, map_mul, hphase_ker, one_mul]
  rw [hLBA_symp]
  apply Subtype.ext
  apply MulEquiv.ext
  rintro ⟨⟨a, b⟩, χ⟩
  let χA := (charProdEquiv A B χ).1
  let χB := (charProdEquiv A B χ).2
  have hχ : χ = (charProdEquiv A B).symm (χA, χB) := (MulEquiv.symm_apply_apply _ χ).symm
  rw [hχ, symplecticEquiv_symm_apply, embedSymplecticRight_apply]
  have hcomm_char : charCongr eComm ((charProdEquiv A B).symm (χA, χB)) =
      (charProdEquiv B A).symm (χB, χA) := by
    apply MonoidHom.ext; rintro ⟨b', a'⟩
    simp [eComm, mul_comm]
  have hcomm_char_symm : ∀ (ψB : Char B) (ψA : Char A),
      (charCongr eComm).symm ((charProdEquiv B A).symm (ψB, ψA)) =
        (charProdEquiv A B).symm (ψA, ψB) := fun ψB ψA ↦ by
    apply MonoidHom.ext; rintro ⟨a', b'⟩
    simp [eComm, mul_comm]
  have he : eComm (a, b) = (b, a) := rfl
  rw [he, hcomm_char]
  have ht : (cliffordToSymplectic (B × A)
      ⟨tensorOp (fourierGate ((MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ))) 1,
        tensorOp_mem_cliffordGroup (fourierGate_mem_cliffordGroup _)
          (cliffordGroup A).one_mem⟩).1 ((b, a), (charProdEquiv B A).symm (χB, χA)) =
      ((((cliffordToSymplectic B ⟨fourierGate ((MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ)),
          fourierGate_mem_cliffordGroup _⟩).1 (b, χB)).1,
        ((cliffordToSymplectic A 1).1 (a, χA)).1),
      (charProdEquiv B A).symm
        (((cliffordToSymplectic B ⟨fourierGate ((MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ)),
            fourierGate_mem_cliffordGroup _⟩).1 (b, χB)).2,
          ((cliffordToSymplectic A 1).1 (a, χA)).2)) :=
    cliffordToSymplectic_tensorOp
      ⟨fourierGate ((MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ hξ)),
        fourierGate_mem_cliffordGroup _⟩
      (1 : cliffordGroup A) b a χB χA
  rw [ht]
  have hone : (cliffordToSymplectic A 1).1 (a, χA) = (a, χA) := by
    rw [map_one]; rfl
  simp only [hone, hcomm_char_symm]
  rfl

/-- Lifting a single `LiftableGate B` directly to `A × B` in at most `liftableCost g` elementary
gates. -/
public theorem lift_single_to_right {A B : Type*} [CommGroup A] [CommGroup B]
    [Fintype A] [Fintype B] (g : LiftableGate B) :
    ∃ L : List (ElementaryCliffordGate (A × B)),
      L.length ≤ liftableCost g ∧
      evalElementarySymplectic L =
        embedSymplecticRight A B (evalElementarySymplectic [liftableToElem g]) := by
  cases g with
  | aut τ =>
    refine ⟨[.aut (MulEquiv.prodCongr (MulEquiv.refl A) τ)], by simp [liftableCost], ?_⟩
    rw [evalElementarySymplectic_singleton, evalElementarySymplectic_singleton]
    have hEq : autGate (MulEquiv.prodCongr (MulEquiv.refl A) τ) =
        tensorOp (1 : UnitaryOp A) (autGate τ) := by
      classical
      apply unitaryOp_ext_ket; rintro ⟨a, b⟩
      simp [autGate_ket, tensorOp_ket, prodState_ket, mulEquiv_prodCongr_apply]
    have hsym := cliffordToSymplectic_tensorOp_one_left (A := A)
      ⟨autGate τ, autGate_mem_cliffordGroup τ⟩
    simpa [liftableToElem, evalElementaryGate, hEq] using hsym
  | quadPhase ξ =>
    refine ⟨[.quadPhase (pullbackQuad (MonoidHom.snd A B) ξ)], by simp [liftableCost], ?_⟩
    rw [evalElementarySymplectic_singleton, evalElementarySymplectic_singleton]
    have hEq : quadPhaseGate (pullbackQuad (MonoidHom.snd A B) ξ) =
        tensorOp (1 : UnitaryOp A) (quadPhaseGate ξ) := by
      classical
      apply unitaryOp_ext_ket; rintro ⟨a, b⟩
      have hsr : ∀ (c : ℂ) (u : EuclideanSpace ℂ A) (v : EuclideanSpace ℂ B),
          prodState u (c • v) = c • prodState u v := fun c u v ↦ by
        ext ⟨p, q⟩; simp [prodState_apply]; ring
      simp [quadPhaseGate_ket, tensorOp_ket, hsr, prodState_ket]
    have hsym := cliffordToSymplectic_tensorOp_one_left (A := A)
      ⟨quadPhaseGate ξ, quadPhaseGate_mem_cliffordGroup ξ⟩
    simpa [liftableToElem, evalElementaryGate, hEq] using hsym
  | fourierQuadInv ξ hξ =>
    exact lift_fourierQuadInv_to_right ξ hξ
  | fourierQuad ξ hξ =>
    have hξ' := isNonDegenerate_inv ξ hξ
    obtain ⟨L, hlen, heq⟩ := lift_fourierQuadInv_to_right (A := A) ξ⁻¹ hξ'
    have hinv_inv : (MulEquiv.inv (Char B)).trans (dualIsoOfQuad ξ⁻¹ hξ') =
        dualIsoOfQuad ξ hξ := by
      rw [dualIsoOfQuad_inv_eq ξ hξ]
      apply MulEquiv.ext; intro χ; simp
    rw [hinv_inv] at heq
    exact ⟨L, hlen, heq⟩

/-- Lifting a list of `LiftableGate B` directly to `A × B` with total length at most the sum of
the lift costs. -/
public theorem lift_list_to_right {A B : Type*} [CommGroup A] [CommGroup B]
    [Fintype A] [Fintype B] (L : List (LiftableGate B)) :
    ∃ L' : List (ElementaryCliffordGate (A × B)),
      L'.length ≤ (L.map liftableCost).sum ∧
      evalElementarySymplectic L' =
        embedSymplecticRight A B (evalElementarySymplectic (L.map liftableToElem)) := by
  induction L with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons g rest ih =>
    obtain ⟨Lg, hLg_len, hLg_eq⟩ := lift_single_to_right (A := A) g
    obtain ⟨Lrest, hLrest_len, hLrest_eq⟩ := ih
    refine ⟨Lg ++ Lrest, by simp; omega, ?_⟩
    rw [evalElementarySymplectic_append, hLg_eq, hLrest_eq, ← map_mul]
    congr 1
    have hsplit : (g :: rest).map liftableToElem = [liftableToElem g] ++ rest.map liftableToElem :=
      rfl
    rw [hsplit, evalElementarySymplectic_append]

end Papers.arxiv_2402_13994
