module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v1),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12286.AngleTimeOperator

/-!
# Ultra-Weak Time Operators from Angle Operators (Theorem 4.7)

Formalization of **Theorem 4.7 (`\label{47}`)** from Section 4.1 of Fumio Hiroshima and
Noriaki Teranishi, *Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v1`).

## Main declarations

- `opS01`, `angleUWT0`, `angleUWT1`, `angleUWT`: the direct-sum operator `S_0 ⊕ S_1` on
  `D(S_0) ⊔ D(S_1) ⊂ ℓ²(ℕ)` and its symmetric sesquilinear forms `𝒯_0`, `𝒯_1`, and
  `𝒯 = 𝒯_0 ⊕ 𝒯_1` (with the sesquilinear slot typo in `arXiv:2404.12286v1` line 902 repaired).
- `ultraWeakTimeOperator_angleUWT`: `𝒯` is an ultra-weak time operator of `N` on `ℓ²(ℕ)`.
- `opH0Restr`, `opH1Restr`, `opH01`, `angleUWTL2_0`, `angleUWTL2_1`, `angleUWTL2`: the
  direct-sum angle operator `h_0|_{ℳ_0} ⊕ h_1|_{ℳ_1}` on `ℳ_0 ⊔ ℳ_1 ⊂ L²(ℝ)` and the
  corresponding ultra-weak time operator `𝒯_A = 𝒯_{A0} ⊕ 𝒯_{A1}`.
- `angleUWTL2_eq_angleUWT_wienerItoU`: unitary equivalence `𝒯_A[φ, ψ] = 𝒯[U φ, U ψ]`.
- `ultraWeakTimeOperator_angleUWTL2`: **Theorem 4.7 (`\label{47}`)** — `𝒯_A` is an ultra-weak
  time operator of the 1D harmonic oscillator `numberOpL2` on `L²(ℝ)`.

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v1`):
Section 4.1 (lines 898–963).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

section UltraWeakTimeOperators

/-- The closures of `D(S_0)` and `D(S_1)` are disjoint (they lie in `ℓ²_even` and `ℓ²_odd`). -/
theorem disjoint_opS0_opS1_closure :
    Disjoint opS0.domain.topologicalClosure opS1.domain.topologicalClosure := by
  have hE : opS0.domain.topologicalClosure ≤ ell2Even :=
    opS0.domain.topologicalClosure_minimal opS0_domain_le_ell2Even isClosed_ell2Even
  have hO : opS1.domain.topologicalClosure ≤ ell2Odd :=
    opS1.domain.topologicalClosure_minimal opS1_domain_le_ell2Odd isClosed_ell2Odd
  rw [Submodule.disjoint_def]
  intro x hx0 hx1
  ext n
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]; exact hO hx1 k
  · exact hE hx0 k

/-- Direct sum `S_0 ⊕ S_1` on `D(S_0) ⊔ D(S_1) ⊂ ℓ²(ℕ)`. -/
@[expose]
def opS01 : ell2 →ₗ.[ℂ] ell2 :=
  opDirectSum opS0 opS1 disjoint_opS0_opS1_closure

/-- Symmetrized sesquilinear form `(φ, ψ) ↦ (1/2) (⟪A φ, ψ⟫ + ⟪φ, A ψ⟫)` associated to a linear
operator `A` on its domain `A.domain`. -/
@[expose]
def symmSesqForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) : A.domain →ₗ⋆[ℂ] A.domain →ₗ[ℂ] ℂ where
  toFun φ :=
    { toFun := fun ψ ↦ (2 : ℂ)⁻¹ * (⟪A φ, (ψ : H)⟫_ℂ + ⟪(φ : H), A ψ⟫_ℂ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [Submodule.coe_add, A.map_add, inner_add_right]
        ring
      map_smul' := fun c ψ ↦ by
        simp only [Submodule.coe_smul, A.map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' φ₁ φ₂ := by
    ext ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
      A.map_add, inner_add_left]
    ring
  map_smul' c φ := by
    ext ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Submodule.coe_smul,
      A.map_smul, inner_smul_left, starRingEnd_apply, smul_eq_mul]
    ring

/-- Sesquilinear form `𝒯_0[φ, ψ] = (1/2) (⟪S_0 φ, ψ⟫ + ⟪φ, S_0 ψ⟫)` on `D(S_0) × D(S_0)`. -/
@[expose]
def angleUWT0 : opS0.domain →ₗ⋆[ℂ] opS0.domain →ₗ[ℂ] ℂ :=
  symmSesqForm opS0

/-- Sesquilinear form `𝒯_1[φ, ψ] = (1/2) (⟪S_1 φ, ψ⟫ + ⟪φ, S_1 ψ⟫)` on `D(S_1) × D(S_1)`
(with the sesquilinear typo `(ψ, S_1 φ)` in `arXiv:2404.12286v1` line 902 repaired to
`(φ, S_1 ψ)`). -/
@[expose]
def angleUWT1 : opS1.domain →ₗ⋆[ℂ] opS1.domain →ₗ[ℂ] ℂ :=
  symmSesqForm opS1

/-- Direct-sum ultra-weak time operator `𝒯 = 𝒯_0 ⊕ 𝒯_1` on `D(S_0) ⊔ D(S_1)`. -/
@[expose]
def angleUWT : opS01.domain →ₗ⋆[ℂ] opS01.domain →ₗ[ℂ] ℂ :=
  symmSesqForm opS01

private lemma opS0_maps_to_ell2Even (φ : opS0.domain) : opS0 φ ∈ ell2Even := by
  obtain ⟨hdom, L, hL⟩ := φ.2
  have hval : opS0 φ = (Complex.I / 2) • L :=
    congrArg ((Complex.I / 2) • ·) hL.limUnder_eq
  rw [hval]
  refine ell2Even.smul_mem _ ?_
  have hterms : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp opB0).pow (k + 1)) ⟨φ.1, hdom k⟩ ∈ ell2Even := by
    have hpowE : ∀ (m : ℕ) (ψ : ell2) (hψ : ψ ∈ ((oneSubOp opB0).pow m).domain),
        ψ ∈ ell2Even → (oneSubOp opB0).pow m ⟨ψ, hψ⟩ ∈ ell2Even := by
      intro m
      induction m with
      | zero => intro ψ _ hE; exact hE
      | succ m ih =>
        intro ψ hψ hE
        rw [LinearPMap.pow_succ_apply]
        have h1sub : ψ ∈ (oneSubOp opB0).domain :=
          LinearPMap.domainPow_succ_le_domain _ m hψ
        have h1 : ψ ∈ opB0.domain := by rwa [oneSubOp_domain] at h1sub
        refine ih _ (LinearPMap.apply_mem_domainPow hψ) ?_
        change ψ - opB0 ⟨ψ, h1⟩ ∈ ell2Even
        refine ell2Even.sub_mem hE fun k ↦ ?_
        rw [opB0_apply h1, shiftB0CLM_apply, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
          hE (k + 1), mul_zero]
    intro K
    refine ell2Even.sum_mem fun k _ ↦ ell2Even.smul_mem _ ?_
    exact hpowE (k + 1) φ.1 (hdom k) (opS0_domain_le_ell2Even φ.2)
  exact isClosed_ell2Even.mem_of_tendsto hL (Eventually.of_forall hterms)

private lemma opS1_maps_to_ell2Odd (φ : opS1.domain) : opS1 φ ∈ ell2Odd := by
  obtain ⟨hdom, L, hL⟩ := φ.2
  have hval : opS1 φ = (Complex.I / 2) • L :=
    congrArg ((Complex.I / 2) • ·) hL.limUnder_eq
  rw [hval]
  refine ell2Odd.smul_mem _ ?_
  have hterms : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp opB1).pow (k + 1)) ⟨φ.1, hdom k⟩ ∈ ell2Odd := by
    have hpowO : ∀ (m : ℕ) (ψ : ell2) (hψ : ψ ∈ ((oneSubOp opB1).pow m).domain),
        ψ ∈ ell2Odd → (oneSubOp opB1).pow m ⟨ψ, hψ⟩ ∈ ell2Odd := by
      intro m
      induction m with
      | zero => intro ψ _ hO; exact hO
      | succ m ih =>
        intro ψ hψ hO
        rw [LinearPMap.pow_succ_apply]
        have h1sub : ψ ∈ (oneSubOp opB1).domain :=
          LinearPMap.domainPow_succ_le_domain _ m hψ
        have h1 : ψ ∈ opB1.domain := by rwa [oneSubOp_domain] at h1sub
        refine ih _ (LinearPMap.apply_mem_domainPow hψ) ?_
        change ψ - opB1 ⟨ψ, h1⟩ ∈ ell2Odd
        refine ell2Odd.sub_mem hO fun k ↦ ?_
        rw [opB1_apply h1, shiftB1CLM_apply, show 2 * k + 2 = 2 * (k + 1) by omega,
          hO (k + 1), mul_zero]
    intro K
    refine ell2Odd.sum_mem fun k _ ↦ ell2Odd.smul_mem _ ?_
    exact hpowO (k + 1) φ.1 (hdom k) (opS1_domain_le_ell2Odd φ.2)
  exact isClosed_ell2Odd.mem_of_tendsto hL (Eventually.of_forall hterms)

/-- Direct-sum decomposition `𝒯[φ₀ + φ₁, ψ₀ + ψ₁] = 𝒯_0[φ₀, ψ₀] + 𝒯_1[φ₁, ψ₁]`. -/
theorem angleUWT_add (φ₀ ψ₀ : opS0.domain) (φ₁ ψ₁ : opS1.domain) :
    angleUWT ⟨(φ₀ : ell2) + φ₁, Submodule.add_mem_sup φ₀.2 φ₁.2⟩
      ⟨(ψ₀ : ell2) + ψ₁, Submodule.add_mem_sup ψ₀.2 ψ₁.2⟩ =
      angleUWT0 φ₀ ψ₀ + angleUWT1 φ₁ ψ₁ := by
  have haddφ : opS01 ⟨(φ₀ : ell2) + φ₁, Submodule.add_mem_sup φ₀.2 φ₁.2⟩ =
      opS0 φ₀ + opS1 φ₁ := opDirectSum_apply_add opS0 opS1 disjoint_opS0_opS1_closure φ₀ φ₁
  have haddψ : opS01 ⟨(ψ₀ : ell2) + ψ₁, Submodule.add_mem_sup ψ₀.2 ψ₁.2⟩ =
      opS0 ψ₀ + opS1 ψ₁ := opDirectSum_apply_add opS0 opS1 disjoint_opS0_opS1_closure ψ₀ ψ₁
  change (2 : ℂ)⁻¹ * (⟪opS01 ⟨(φ₀ : ell2) + φ₁, _⟩, (ψ₀ : ell2) + ψ₁⟫_ℂ +
      ⟪(φ₀ : ell2) + φ₁, opS01 ⟨(ψ₀ : ell2) + ψ₁, _⟩⟫_ℂ) = _
  rw [haddφ, haddψ, inner_add_left, inner_add_right,
    inner_add_right, inner_add_left, inner_add_right, inner_add_right]
  have h1 : ⟪opS0 φ₀, (ψ₁ : ell2)⟫_ℂ = 0 :=
    ell2Even_orthogonal_ell2Odd (opS0_maps_to_ell2Even φ₀) (opS1_domain_le_ell2Odd ψ₁.2)
  have h2 : ⟪opS1 φ₁, (ψ₀ : ell2)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, ell2Even_orthogonal_ell2Odd (opS0_domain_le_ell2Even ψ₀.2)
      (opS1_maps_to_ell2Odd φ₁), map_zero]
  have h3 : ⟪(φ₀ : ell2), opS1 ψ₁⟫_ℂ = 0 :=
    ell2Even_orthogonal_ell2Odd (opS0_domain_le_ell2Even φ₀.2) (opS1_maps_to_ell2Odd ψ₁)
  have h4 : ⟪(φ₁ : ell2), opS0 ψ₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, ell2Even_orthogonal_ell2Odd (opS0_maps_to_ell2Even ψ₀)
      (opS1_domain_le_ell2Odd φ₁.2), map_zero]
  rw [h1, h2, h3, h4]
  change (2 : ℂ)⁻¹ * ((⟪opS0 φ₀, (ψ₀ : ell2)⟫_ℂ + 0 + (0 + ⟪opS1 φ₁, (ψ₁ : ell2)⟫_ℂ)) +
      (⟪(φ₀ : ell2), opS0 ψ₀⟫_ℂ + 0 + (0 + ⟪(φ₁ : ell2), opS1 ψ₁⟫_ℂ))) =
    (2 : ℂ)⁻¹ * (⟪opS0 φ₀, (ψ₀ : ell2)⟫_ℂ + ⟪(φ₀ : ell2), opS0 ψ₀⟫_ℂ) +
    (2 : ℂ)⁻¹ * (⟪opS1 φ₁, (ψ₁ : ell2)⟫_ℂ + ⟪(φ₁ : ell2), opS1 ψ₁⟫_ℂ)
  ring

private lemma opComm_numberOp_opS01_on_sup {w : ell2} (hw : w ∈ subspaceN0 ⊔ subspaceN1) :
    ∃ (hN : w ∈ numberOp.domain) (hS : w ∈ opS01.domain)
      (hSN : opS01 ⟨w, hS⟩ ∈ numberOp.domain) (hNS : numberOp ⟨w, hN⟩ ∈ opS01.domain),
      numberOp ⟨opS01 ⟨w, hS⟩, hSN⟩ - opS01 ⟨numberOp ⟨w, hN⟩, hNS⟩ = (-Complex.I) • w := by
  obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨hc0, hc0_eq⟩ := opComm_numberOp_opS0_on_N0 hw₀
  obtain ⟨hc1, hc1_eq⟩ := opComm_numberOp_opS1_on_N1 hw₁
  obtain ⟨⟨hw₀S, hS₀N⟩, ⟨hw₀N, hN₀S⟩⟩ := mem_opComm_domain_iff.mp hc0
  obtain ⟨⟨hw₁S, hS₁N⟩, ⟨hw₁N, hN₁S⟩⟩ := mem_opComm_domain_iff.mp hc1
  have hwN : w₀ + w₁ ∈ numberOp.domain := numberOp.domain.add_mem hw₀N hw₁N
  have hwS : w₀ + w₁ ∈ opS01.domain := Submodule.add_mem_sup hw₀S hw₁S
  have hS01_w : opS01 ⟨w₀ + w₁, hwS⟩ = opS0 ⟨w₀, hw₀S⟩ + opS1 ⟨w₁, hw₁S⟩ :=
    opDirectSum_apply_add opS0 opS1 disjoint_opS0_opS1_closure ⟨w₀, hw₀S⟩ ⟨w₁, hw₁S⟩
  have hS_dom : opS01 ⟨w₀ + w₁, hwS⟩ ∈ numberOp.domain := by
    rw [hS01_w]; exact numberOp.domain.add_mem hS₀N hS₁N
  have hNw_eq : numberOp ⟨w₀ + w₁, hwN⟩ = numberOp ⟨w₀, hw₀N⟩ + numberOp ⟨w₁, hw₁N⟩ := by
    have hsub : (⟨w₀ + w₁, hwN⟩ : numberOp.domain) = ⟨w₀, hw₀N⟩ + ⟨w₁, hw₁N⟩ := rfl
    rw [hsub, numberOp.map_add]
  have hNw_dom : numberOp ⟨w₀ + w₁, hwN⟩ ∈ opS01.domain := by
    rw [hNw_eq]; exact Submodule.add_mem_sup hN₀S hN₁S
  refine ⟨hwN, hwS, hS_dom, hNw_dom, ?_⟩
  have hsub1 : (⟨opS01 ⟨w₀ + w₁, hwS⟩, hS_dom⟩ : numberOp.domain) =
      ⟨opS0 ⟨w₀, hw₀S⟩, hS₀N⟩ + ⟨opS1 ⟨w₁, hw₁S⟩, hS₁N⟩ := Subtype.ext hS01_w
  have hS01_Nw : opS01 ⟨numberOp ⟨w₀ + w₁, hwN⟩, hNw_dom⟩ =
      opS0 ⟨numberOp ⟨w₀, hw₀N⟩, hN₀S⟩ + opS1 ⟨numberOp ⟨w₁, hw₁N⟩, hN₁S⟩ := by
    have hsub : (⟨numberOp ⟨w₀ + w₁, hwN⟩, hNw_dom⟩ : opS01.domain) =
        ⟨numberOp ⟨w₀, hw₀N⟩ + numberOp ⟨w₁, hw₁N⟩, Submodule.add_mem_sup hN₀S hN₁S⟩ :=
      Subtype.ext hNw_eq
    rw [hsub]
    exact opDirectSum_apply_add opS0 opS1 disjoint_opS0_opS1_closure
      ⟨numberOp ⟨w₀, hw₀N⟩, hN₀S⟩ ⟨numberOp ⟨w₁, hw₁N⟩, hN₁S⟩
  rw [hsub1, numberOp.map_add, hS01_Nw]
  have h0 : numberOp ⟨opS0 ⟨w₀, hw₀S⟩, hS₀N⟩ - opS0 ⟨numberOp ⟨w₀, hw₀N⟩, hN₀S⟩ =
      (-Complex.I) • w₀ := hc0_eq
  have h1 : numberOp ⟨opS1 ⟨w₁, hw₁S⟩, hS₁N⟩ - opS1 ⟨numberOp ⟨w₁, hw₁N⟩, hN₁S⟩ =
      (-Complex.I) • w₁ := hc1_eq
  have hcomb := congrArg₂ (· + ·) h0 h1
  rw [← smul_add] at hcomb
  rw [← hcomb]
  abel

private lemma angleUWT_ccr_on_sup {φ ψ : ell2}
    (hφ : φ ∈ subspaceN0 ⊔ subspaceN1) (hψ : ψ ∈ subspaceN0 ⊔ subspaceN1)
    (hφN : φ ∈ numberOp.domain) (hψN : ψ ∈ numberOp.domain)
    (hφS : φ ∈ opS01.domain) (hψS : ψ ∈ opS01.domain)
    (hNφS : numberOp ⟨φ, hφN⟩ ∈ opS01.domain) (hNψS : numberOp ⟨ψ, hψN⟩ ∈ opS01.domain) :
    angleUWT ⟨numberOp ⟨φ, hφN⟩, hNφS⟩ ⟨ψ, hψS⟩ -
        starRingEnd ℂ (angleUWT ⟨numberOp ⟨ψ, hψN⟩, hNψS⟩ ⟨φ, hφS⟩) =
      (-Complex.I) * ⟪φ, ψ⟫_ℂ := by
  obtain ⟨_, _, hSφ, _, hcφ⟩ := opComm_numberOp_opS01_on_sup hφ
  obtain ⟨_, _, hSψ, _, hcψ⟩ := opComm_numberOp_opS01_on_sup hψ
  have hsymm := isSelfAdjoint_numberOp.isFormalAdjoint
  have hinner1 : ⟪numberOp ⟨φ, hφN⟩, opS01 ⟨ψ, hψS⟩⟫_ℂ =
      ⟪φ, numberOp ⟨opS01 ⟨ψ, hψS⟩, hSψ⟩⟫_ℂ :=
    hsymm ⟨φ, hφN⟩ ⟨opS01 ⟨ψ, hψS⟩, hSψ⟩
  have hinner2 : ⟪opS01 ⟨φ, hφS⟩, numberOp ⟨ψ, hψN⟩⟫_ℂ =
      ⟪numberOp ⟨opS01 ⟨φ, hφS⟩, hSφ⟩, ψ⟫_ℂ :=
    (hsymm ⟨opS01 ⟨φ, hφS⟩, hSφ⟩ ⟨ψ, hψN⟩).symm
  change (2 : ℂ)⁻¹ * (⟪opS01 ⟨numberOp ⟨φ, hφN⟩, hNφS⟩, ψ⟫_ℂ +
        ⟪numberOp ⟨φ, hφN⟩, opS01 ⟨ψ, hψS⟩⟫_ℂ) -
      starRingEnd ℂ ((2 : ℂ)⁻¹ * (⟪opS01 ⟨numberOp ⟨ψ, hψN⟩, hNψS⟩, φ⟫_ℂ +
        ⟪numberOp ⟨ψ, hψN⟩, opS01 ⟨φ, hφS⟩⟫_ℂ)) =
    (-Complex.I) * ⟪φ, ψ⟫_ℂ
  rw [map_mul, map_inv₀, map_ofNat, map_add, inner_conj_symm, inner_conj_symm,
    hinner1, hinner2]
  have hcomb1 : ⟪opS01 ⟨numberOp ⟨φ, hφN⟩, hNφS⟩, ψ⟫_ℂ -
      ⟪numberOp ⟨opS01 ⟨φ, hφS⟩, hSφ⟩, ψ⟫_ℂ = (-Complex.I) * ⟪φ, ψ⟫_ℂ := by
    rw [← inner_sub_left, ← neg_sub, hcφ, neg_smul, neg_neg, inner_smul_left, Complex.conj_I]
  have hcomb2 : ⟪φ, numberOp ⟨opS01 ⟨ψ, hψS⟩, hSψ⟩⟫_ℂ -
      ⟪φ, opS01 ⟨numberOp ⟨ψ, hψN⟩, hNψS⟩⟫_ℂ = (-Complex.I) * ⟪φ, ψ⟫_ℂ := by
    rw [← inner_sub_right, hcψ, inner_smul_right]
  calc (2 : ℂ)⁻¹ * (⟪opS01 ⟨numberOp ⟨φ, hφN⟩, hNφS⟩, ψ⟫_ℂ +
            ⟪φ, numberOp ⟨opS01 ⟨ψ, hψS⟩, hSψ⟩⟫_ℂ) -
          (2 : ℂ)⁻¹ * (⟪φ, opS01 ⟨numberOp ⟨ψ, hψN⟩, hNψS⟩⟫_ℂ +
            ⟪numberOp ⟨opS01 ⟨φ, hφS⟩, hSφ⟩, ψ⟫_ℂ)
      = (2 : ℂ)⁻¹ * ((⟪opS01 ⟨numberOp ⟨φ, hφN⟩, hNφS⟩, ψ⟫_ℂ -
            ⟪numberOp ⟨opS01 ⟨φ, hφS⟩, hSφ⟩, ψ⟫_ℂ) +
          (⟪φ, numberOp ⟨opS01 ⟨ψ, hψS⟩, hSψ⟩⟫_ℂ -
            ⟪φ, opS01 ⟨numberOp ⟨ψ, hψN⟩, hNψS⟩⟫_ℂ)) := by ring
    _ = (2 : ℂ)⁻¹ * ((-Complex.I) * ⟪φ, ψ⟫_ℂ + (-Complex.I) * ⟪φ, ψ⟫_ℂ) := by
          rw [hcomb1, hcomb2]
    _ = (-Complex.I) * ⟪φ, ψ⟫_ℂ := by ring

/-- `𝒯 = 𝒯_0 ⊕ 𝒯_1` is an ultra-weak time operator of `N` on `ℓ²(ℕ)` with symmetric domain
`D(S_0) ⊔ D(S_1)` and ultra-weak CCR-domain `𝒩_0 ⊔ 𝒩_1`. -/
theorem ultraWeakTimeOperator_angleUWT :
    UltraWeakTimeOperator numberOp opS01.domain opS01.domain angleUWT := by
  have hE_le : subspaceN0 ⊔ subspaceN1 ≤ opS01.domain :=
    sup_le_sup subspaceN0_le_opS0_domain subspaceN1_le_opS1_domain
  have hE_ne : subspaceN0 ⊔ subspaceN1 ≠ ⊥ := by
    intro hbot
    exact subspaceN0_ne_bot (le_bot_iff.mp (le_sup_left.trans hbot.le))
  have hD_ne : opS01.domain ≠ ⊥ := fun hbot ↦ hE_ne (le_bot_iff.mp (hE_le.trans hbot.le))
  obtain ⟨hN0_le, hN0_maps⟩ := numberOp_maps_subspaceN0
  obtain ⟨hN1_le, hN1_maps⟩ := numberOp_maps_subspaceN1
  have hEH : subspaceN0 ⊔ subspaceN1 ≤ numberOp.domain := sup_le hN0_le hN1_le
  have hHE : ∀ φ : (subspaceN0 ⊔ subspaceN1 : Submodule ℂ ell2),
      numberOp ⟨φ.1, hEH φ.2⟩ ∈ opS01.domain := by
    rintro ⟨φ, hφ⟩
    obtain ⟨φ₀, hφ₀, φ₁, hφ₁, rfl⟩ := Submodule.mem_sup.mp hφ
    have hsub : (⟨φ₀ + φ₁, hEH hφ⟩ : numberOp.domain) =
        ⟨φ₀, hN0_le hφ₀⟩ + ⟨φ₁, hN1_le hφ₁⟩ := rfl
    rw [hsub, numberOp.map_add]
    exact hE_le (Submodule.add_mem_sup (hN0_maps φ₀ hφ₀) (hN1_maps φ₁ hφ₁))
  refine ⟨isSelfAdjoint_numberOp, hD_ne, hD_ne, opS01.domain, subspaceN0 ⊔ subspaceN1,
    hD_ne, hE_ne, le_rfl, le_rfl, hEH, hE_le, ?_, hHE, ?_⟩
  · intro φ ψ
    change starRingEnd ℂ ((2 : ℂ)⁻¹ * (⟪opS01 φ, (ψ : ell2)⟫_ℂ + ⟪(φ : ell2), opS01 ψ⟫_ℂ)) =
      (2 : ℂ)⁻¹ * (⟪opS01 ψ, (φ : ell2)⟫_ℂ + ⟪(ψ : ell2), opS01 φ⟫_ℂ)
    rw [map_mul, map_inv₀, map_ofNat, map_add, inner_conj_symm, inner_conj_symm, add_comm]
  · intro φ ψ
    exact angleUWT_ccr_on_sup φ.2 ψ.2 (hEH φ.2) (hEH ψ.2) (hE_le φ.2) (hE_le ψ.2)
      (hHE φ) (hHE ψ)

/-- The closures of `ℳ_0` and `ℳ_1` are disjoint in `L²(ℝ)`. -/
theorem disjoint_M0_M1_closure :
    Disjoint subspaceM0.topologicalClosure subspaceM1.topologicalClosure := by
  have hE_closed : IsClosed (l2Even : Set L2R) := by
    have heq : (l2Even : Set L2R) = wienerItoU ⁻¹' (ell2Even : Set ell2) := by
      ext f; exact mem_l2Even_iff_wienerItoU f
    rw [heq]; exact isClosed_ell2Even.preimage wienerItoU.continuous
  have hO_closed : IsClosed (l2Odd : Set L2R) := by
    have heq : (l2Odd : Set L2R) = wienerItoU ⁻¹' (ell2Odd : Set ell2) := by
      ext f; exact mem_l2Odd_iff_wienerItoU f
    rw [heq]; exact isClosed_ell2Odd.preimage wienerItoU.continuous
  have hM0_le : subspaceM0 ≤ l2Even := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, α, h0, _, rfl⟩; exact gaussPolyLp_even_mem_l2Even n h0
  have hM1_le : subspaceM1 ≤ l2Odd := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, α, h0, _, rfl⟩; exact gaussPolyLp_odd_mem_l2Odd n h0
  have h0c := subspaceM0.topologicalClosure_minimal hM0_le hE_closed
  have h1c := subspaceM1.topologicalClosure_minimal hM1_le hO_closed
  rw [Submodule.disjoint_def]
  intro f hf0 hf1
  apply wienerItoU.injective
  rw [map_zero]
  ext n
  have hE := (mem_l2Even_iff_wienerItoU f).mp (h0c hf0)
  have hO := (mem_l2Odd_iff_wienerItoU f).mp (h1c hf1)
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]; exact hO k
  · exact hE k

/-- Restricted even angle operator `h_0 = -arctan(q⁻¹ p)` on `ℳ_0`. -/
@[expose]
def opH0Restr : L2R →ₗ.[ℂ] L2R :=
  opH0.domRestrict subspaceM0

/-- Restricted odd angle operator `h_1 = -arctan(p q⁻¹)` on `ℳ_1`. -/
@[expose]
def opH1Restr : L2R →ₗ.[ℂ] L2R :=
  opH1.domRestrict subspaceM1

/-- The domain of `opH0Restr` equals `ℳ_0`. -/
theorem opH0Restr_domain : opH0Restr.domain = subspaceM0 := by
  change subspaceM0 ⊓ opH0.domain = subspaceM0
  exact inf_eq_left.mpr subspaceM0_le_opArctan_qInvP_domain

/-- The domain of `opH1Restr` equals `ℳ_1`. -/
theorem opH1Restr_domain : opH1Restr.domain = subspaceM1 := by
  change subspaceM1 ⊓ opH1.domain = subspaceM1
  exact inf_eq_left.mpr subspaceM1_le_opArctan_pQInv_domain

/-- Direct-sum angle operator `h_0|_{ℳ_0} ⊕ h_1|_{ℳ_1}` on `ℳ_0 ⊔ ℳ_1 ⊂ L²(ℝ)`. -/
@[expose]
def opH01 : L2R →ₗ.[ℂ] L2R :=
  opDirectSum opH0Restr opH1Restr (by
    rw [opH0Restr_domain, opH1Restr_domain]; exact disjoint_M0_M1_closure)

/-- Sesquilinear form `𝒯_{A0}[φ, ψ] = (1/2) (⟪h_0 φ, ψ⟫ + ⟪φ, h_0 ψ⟫)` on `ℳ_0 × ℳ_0`. -/
@[expose]
def angleUWTL2_0 : opH0Restr.domain →ₗ⋆[ℂ] opH0Restr.domain →ₗ[ℂ] ℂ :=
  symmSesqForm opH0Restr

/-- Sesquilinear form `𝒯_{A1}[φ, ψ] = (1/2) (⟪h_1 φ, ψ⟫ + ⟪φ, h_1 ψ⟫)` on `ℳ_1 × ℳ_1`. -/
@[expose]
def angleUWTL2_1 : opH1Restr.domain →ₗ⋆[ℂ] opH1Restr.domain →ₗ[ℂ] ℂ :=
  symmSesqForm opH1Restr

/-- Direct-sum ultra-weak time operator `𝒯_A = 𝒯_{A0} ⊕ 𝒯_{A1}` on `ℳ_0 ⊔ ℳ_1 ⊂ L²(ℝ)`. -/
@[expose]
def angleUWTL2 : opH01.domain →ₗ⋆[ℂ] opH01.domain →ₗ[ℂ] ℂ :=
  symmSesqForm opH01

/-- The domain of `opH01` equals `ℳ_0 ⊔ ℳ_1`. -/
theorem opH01_domain_eq : opH01.domain = subspaceM0 ⊔ subspaceM1 := by
  rw [opH01, opDirectSum_domain, opH0Restr_domain, opH1Restr_domain]

/-- The Wiener–Itô transform maps `D(opH01)` into `D(opS01)`. -/
theorem wienerItoU_mem_opS01_of_mem_opH01 {f : L2R} (hf : f ∈ opH01.domain) :
    wienerItoU f ∈ opS01.domain := by
  rw [opH01_domain_eq] at hf
  obtain ⟨f₀, hf₀, f₁, hf₁, rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact Submodule.add_mem_sup
    (subspaceN0_le_opS0_domain (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hf₀))
    (subspaceN1_le_opS1_domain (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hf₁))

private lemma wienerItoU_opH01_apply (f : opH01.domain) :
    wienerItoU (opH01 f) = opS01 ⟨wienerItoU f.1, wienerItoU_mem_opS01_of_mem_opH01 f.2⟩ := by
  have hf : f.1 ∈ subspaceM0 ⊔ subspaceM1 := opH01_domain_eq ▸ f.2
  obtain ⟨f₀, hf₀, f₁, hf₁, hfeq⟩ := Submodule.mem_sup.mp hf
  have h0dom : f₀ ∈ opH0Restr.domain := by rwa [opH0Restr_domain]
  have h1dom : f₁ ∈ opH1Restr.domain := by rwa [opH1Restr_domain]
  have hsubL : f = ⟨f₀ + f₁, Submodule.add_mem_sup h0dom h1dom⟩ := Subtype.ext hfeq.symm
  have hN0 : wienerItoU f₀ ∈ subspaceN0 :=
    map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hf₀
  have hN1 : wienerItoU f₁ ∈ subspaceN1 :=
    map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hf₁
  obtain ⟨hH0, hS0, heq0⟩ := wienerItoU_opH0_eq_opS0 hN0
  obtain ⟨hH1, hS1, heq1⟩ := wienerItoU_opH1_eq_opS1 hN1
  have hsubR : (⟨wienerItoU f.1, wienerItoU_mem_opS01_of_mem_opH01 f.2⟩ : opS01.domain) =
      ⟨wienerItoU f₀ + wienerItoU f₁, Submodule.add_mem_sup hS0 hS1⟩ :=
    Subtype.ext (show wienerItoU f.1 = wienerItoU f₀ + wienerItoU f₁ by rw [← hfeq, map_add])
  have hL_val : opH01 ⟨f₀ + f₁, Submodule.add_mem_sup h0dom h1dom⟩ =
      opH0Restr ⟨f₀, h0dom⟩ + opH1Restr ⟨f₁, h1dom⟩ :=
    opDirectSum_apply_add opH0Restr opH1Restr (by
      rw [opH0Restr_domain, opH1Restr_domain]; exact disjoint_M0_M1_closure)
      ⟨f₀, h0dom⟩ ⟨f₁, h1dom⟩
  have hR_val : opS01 ⟨wienerItoU f₀ + wienerItoU f₁, Submodule.add_mem_sup hS0 hS1⟩ =
      opS0 ⟨wienerItoU f₀, hS0⟩ + opS1 ⟨wienerItoU f₁, hS1⟩ :=
    opDirectSum_apply_add opS0 opS1 disjoint_opS0_opS1_closure
      ⟨wienerItoU f₀, hS0⟩ ⟨wienerItoU f₁, hS1⟩
  have h0 : wienerItoU (opH0Restr ⟨f₀, h0dom⟩) = opS0 ⟨wienerItoU f₀, hS0⟩ := by
    have hs : (⟨wienerItoU.symm (wienerItoU f₀), hH0⟩ : opH0.domain) = ⟨f₀, h0dom.2⟩ :=
      Subtype.ext (wienerItoU.symm_apply_apply f₀)
    rw [hs] at heq0; exact heq0
  have h1 : wienerItoU (opH1Restr ⟨f₁, h1dom⟩) = opS1 ⟨wienerItoU f₁, hS1⟩ := by
    have hs : (⟨wienerItoU.symm (wienerItoU f₁), hH1⟩ : opH1.domain) = ⟨f₁, h1dom.2⟩ :=
      Subtype.ext (wienerItoU.symm_apply_apply f₁)
    rw [hs] at heq1; exact heq1
  rw [hsubR, hsubL, hL_val, hR_val, map_add, h0, h1]

/-- **Theorem 4.7 (`\label{47}`, eq. `K`)**: `𝒯_A[φ, ψ] = 𝒯[U φ, U ψ]` for all
`φ, ψ ∈ ℳ_0 ⊔ ℳ_1`. -/
theorem angleUWTL2_eq_angleUWT_wienerItoU (φ ψ : opH01.domain) :
    angleUWTL2 φ ψ =
      angleUWT ⟨wienerItoU φ.1, wienerItoU_mem_opS01_of_mem_opH01 φ.2⟩
        ⟨wienerItoU ψ.1, wienerItoU_mem_opS01_of_mem_opH01 ψ.2⟩ := by
  change (2 : ℂ)⁻¹ * (⟪opH01 φ, (ψ : L2R)⟫_ℂ + ⟪(φ : L2R), opH01 ψ⟫_ℂ) =
    (2 : ℂ)⁻¹ * (⟪opS01 ⟨wienerItoU φ.1, _⟩, wienerItoU ψ.1⟫_ℂ +
      ⟪wienerItoU φ.1, opS01 ⟨wienerItoU ψ.1, _⟩⟫_ℂ)
  rw [← wienerItoU.inner_map_map (opH01 φ) ψ.1, ← wienerItoU.inner_map_map φ.1 (opH01 ψ),
    wienerItoU_opH01_apply φ, wienerItoU_opH01_apply ψ]

/-- **Theorem 4.7 (`\label{47}`)**: `𝒯_A = 𝒯_{A0} ⊕ 𝒯_{A1}` is an ultra-weak time operator of
the 1D harmonic oscillator `numberOpL2` on `L²(ℝ)`. -/
theorem ultraWeakTimeOperator_angleUWTL2 :
    UltraWeakTimeOperator numberOpL2 opH01.domain opH01.domain angleUWTL2 := by
  have hmap_dom : opH01.domain.map wienerItoU.toLinearMap = subspaceN0 ⊔ subspaceN1 := by
    rw [opH01_domain_eq, Submodule.map_sup, map_subspaceM0_eq_subspaceN0,
      map_subspaceM1_eq_subspaceN1]
  have hD_ne : opH01.domain ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.map_bot] at hmap_dom
    exact subspaceN0_ne_bot (le_bot_iff.mp (le_sup_left.trans hmap_dom.symm.le))
  obtain ⟨hN0_le, hN0_maps⟩ := numberOp_maps_subspaceN0
  obtain ⟨hN1_le, hN1_maps⟩ := numberOp_maps_subspaceN1
  have hEH : opH01.domain ≤ numberOpL2.domain := fun f hf ↦ by
    rw [numberOpL2_def, LinearPMap.mem_unitaryConj_domain_iff]
    have hmem : wienerItoU f ∈ subspaceN0 ⊔ subspaceN1 := by
      rw [← hmap_dom]; exact Submodule.mem_map_of_mem hf
    exact sup_le hN0_le hN1_le hmem
  have hUN : ∀ (f : opH01.domain),
      wienerItoU (numberOpL2 ⟨f.1, hEH f.2⟩) =
        numberOp ⟨wienerItoU f.1, sup_le hN0_le hN1_le (by
          rw [← hmap_dom]; exact Submodule.mem_map_of_mem f.2)⟩ := fun f ↦ by
    have h := congrArg wienerItoU (LinearPMap.unitaryConj_apply wienerItoU.symm numberOp
      ⟨f.1, hEH f.2⟩)
    rw [wienerItoU.apply_symm_apply] at h
    exact h
  have hHE : ∀ f : opH01.domain, numberOpL2 ⟨f.1, hEH f.2⟩ ∈ opH01.domain := by
    intro f
    have hmem : wienerItoU f.1 ∈ subspaceN0 ⊔ subspaceN1 := by
      rw [← hmap_dom]; exact Submodule.mem_map_of_mem f.2
    obtain ⟨u₀, hu₀, u₁, hu₁, hueq⟩ := Submodule.mem_sup.mp hmem
    have hmemN : wienerItoU (numberOpL2 ⟨f.1, hEH f.2⟩) ∈ subspaceN0 ⊔ subspaceN1 := by
      rw [hUN f]
      have hsub : (⟨wienerItoU f.1, sup_le hN0_le hN1_le hmem⟩ : numberOp.domain) =
          ⟨u₀, hN0_le hu₀⟩ + ⟨u₁, hN1_le hu₁⟩ := Subtype.ext hueq.symm
      rw [hsub, numberOp.map_add]
      exact Submodule.add_mem_sup (hN0_maps u₀ hu₀) (hN1_maps u₁ hu₁)
    rw [← hmap_dom] at hmemN
    rcases hmemN with ⟨g, hg, hgeq⟩
    rwa [← wienerItoU.injective hgeq]
  refine ⟨isSelfAdjoint_numberOpL2, hD_ne, hD_ne, opH01.domain, opH01.domain,
    hD_ne, hD_ne, le_rfl, le_rfl, hEH, le_rfl, ?_, hHE, ?_⟩
  · intro φ ψ
    change starRingEnd ℂ ((2 : ℂ)⁻¹ * (⟪opH01 φ, (ψ : L2R)⟫_ℂ + ⟪(φ : L2R), opH01 ψ⟫_ℂ)) =
      (2 : ℂ)⁻¹ * (⟪opH01 ψ, (φ : L2R)⟫_ℂ + ⟪(ψ : L2R), opH01 φ⟫_ℂ)
    rw [map_mul, map_inv₀, map_ofNat, map_add, inner_conj_symm, inner_conj_symm, add_comm]
  · intro φ ψ
    have hUφ : wienerItoU φ.1 ∈ subspaceN0 ⊔ subspaceN1 := by
      rw [← hmap_dom]; exact Submodule.mem_map_of_mem φ.2
    have hUψ : wienerItoU ψ.1 ∈ subspaceN0 ⊔ subspaceN1 := by
      rw [← hmap_dom]; exact Submodule.mem_map_of_mem ψ.2
    rw [angleUWTL2_eq_angleUWT_wienerItoU, angleUWTL2_eq_angleUWT_wienerItoU]
    have hNφS : numberOp ⟨wienerItoU φ.1, sup_le hN0_le hN1_le hUφ⟩ ∈ opS01.domain := by
      rw [← hUN φ]; exact wienerItoU_mem_opS01_of_mem_opH01 (hHE φ)
    have hNψS : numberOp ⟨wienerItoU ψ.1, sup_le hN0_le hN1_le hUψ⟩ ∈ opS01.domain := by
      rw [← hUN ψ]; exact wienerItoU_mem_opS01_of_mem_opH01 (hHE ψ)
    have hsubφ : (⟨wienerItoU (numberOpL2 ⟨φ.1, hEH φ.2⟩),
        wienerItoU_mem_opS01_of_mem_opH01 (hHE φ)⟩ : opS01.domain) =
        ⟨numberOp ⟨wienerItoU φ.1, sup_le hN0_le hN1_le hUφ⟩, hNφS⟩ := Subtype.ext (hUN φ)
    have hsubψ : (⟨wienerItoU (numberOpL2 ⟨ψ.1, hEH ψ.2⟩),
        wienerItoU_mem_opS01_of_mem_opH01 (hHE ψ)⟩ : opS01.domain) =
        ⟨numberOp ⟨wienerItoU ψ.1, sup_le hN0_le hN1_le hUψ⟩, hNψS⟩ := Subtype.ext (hUN ψ)
    rw [hsubφ, hsubψ, ← wienerItoU.inner_map_map φ.1 ψ.1]
    exact angleUWT_ccr_on_sup hUφ hUψ (sup_le hN0_le hN1_le hUφ) (sup_le hN0_le hN1_le hUψ)
      (wienerItoU_mem_opS01_of_mem_opH01 φ.2) (wienerItoU_mem_opS01_of_mem_opH01 ψ.2)
      hNφS hNψS

end UltraWeakTimeOperators

end Papers.arxiv_2404_12286

end
