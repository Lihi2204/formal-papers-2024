module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumalya Joardar, Atibur Rahaman, "Twisted
   edge Laplacians on finite graphs from a K\"{a}hler structure", arXiv:2407.11400,
   https://arxiv.org/abs/2407.11400v1, DOI: https://doi.org/10.1016/j.geomphys.2025.105719.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11400.GraphHermitianModule
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Twisted Dolbeault Hilbert Space and Adjoint Connections on Finite Graphs

This module formalizes the Hilbert-space geometry, orthonormal basis, and explicit adjoints from
Section 3 of Joardar and Rahaman
(*Twisted Edge Laplacians on finite graphs from a Kähler structure*, `arXiv:2407.11400v1`) under
standard Lean axioms:

- `edgeInner`, `form01EdgeInner`: explicit evaluation of the canonical twisted inner product
  $\langle \cdot, \cdot \rangle_{\mathcal{E}} = \tau \circ g_{\mathcal{E}}$ on degree-$0$ edge
  sections and $(0, 1)$-valued edge sections, together with orthogonality between degree $0$ and
  bidegree $(0, 1)$.
- `EdgeHilbert`, `TwistedDolbeaultHilbert`: the Hilbert space
  $\mathcal{H} = L^2(\mathcal{E}) \oplus L^2(\Omega^{0,1}(\mathcal{A}) \otimes_{\mathcal{A}}
  \mathcal{E})$ equipped with isometric identifications from `EdgeModule` and `Polygon01Form ⊗
  EdgeModule`.
- `twistedHilbertONB`, `twistedHilbert_orthonormal`: the orthonormal basis
  $\{\sqrt{n}\chi_e\}_{e \in E} \cup \{\sqrt{n}\xi_{\lambda+1 \to \lambda} \otimes \chi_e\}_{e
  \in E}$.
- `edgeOpToHilbert`, `edgeOpAdjoint`, `baseDelBarAdjoint`, `potentialAdjoint`, `delBarEAdjoint`:
  explicit Hilbert-space adjoints $\nabla_0^\dagger$, $\zeta^\dagger$,
  and $\bar{\partial}_{\mathcal{E}}^\dagger$.
-/

public section

namespace Papers.arxiv_2407_11400

open MulOpposite QuantumKahler TauCeti
open scoped BigOperators InnerProductSpace

noncomputable section

/-! ### 1. Twisted Inner Product Formulas and Hilbert Space Model -/

/-- Canonical embedding of `EdgeModule (ZMod n) E` into degree `0` of
`PolygonForm n ⊗_{C(V)} EdgeModule (ZMod n) E`. -/
def edgeToFull (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    EdgeModule (ZMod n) E →ₗ[ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (PolygonForm n) (EdgeModule (ZMod n) E) where
  toFun ξ := BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) ((polygonCalculus n).ι 1) ξ
  map_add' _ _ := BalancedTensorProduct.tmul_add _ _ _ _ _
  map_smul' _ _ := BalancedTensorProduct.tmul_smul _ _ _ _ _

@[simp] theorem edgeToFull_apply (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ξ : EdgeModule (ZMod n) E) :
    edgeToFull n E ξ = BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) ((polygonCalculus n).ι 1) ξ := by
  change BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) ((polygonCalculus n).ι 1) ξ = _
  rfl

/-- Canonical embedding of `Polygon01Form n ⊗_{C(V)} EdgeModule (ZMod n) E` into
`PolygonForm n ⊗_{C(V)} EdgeModule (ZMod n) E`. -/
def form01EdgeToFull (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E) →ₗ[ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (PolygonForm n) (EdgeModule (ZMod n) E) :=
  BalancedTensorProduct.map
    (((polygonAlmostComplex n).formBidegree 0 1).subtype : Polygon01Form n →ₗ[ℂ] PolygonForm n)
    (LinearMap.id : EdgeModule (ZMod n) E →ₗ[ℂ] EdgeModule (ZMod n) E)
    (fun a ω ↦ by
      change (((polygonAlmostComplex n).formBidegree 0 1).subtype (op a • ω)) = _
      rw [Submodule.coe_subtype, QuantumKahler.AlmostComplexStructure.coe_bidegree_smul_right])
    (fun _ _ ↦ rfl)

@[simp] theorem form01EdgeToFull_tmul (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ω : Polygon01Form n) (ξ : EdgeModule (ZMod n) E) :
    form01EdgeToFull n E (BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) ω ξ) =
      BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (ω : PolygonForm n) ξ := by
  rw [form01EdgeToFull, BalancedTensorProduct.map_tmul]
  rfl

/-- Algebraic `ℂ`-valued inner product `⟨ξ, η⟩_E = τ(g_E(η, ξ))` on `EdgeModule (ZMod n) E`. -/
def edgeInner (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ξ η : EdgeModule (ZMod n) E) : ℂ :=
  twistedInner (polygonKahler n).dimOneHodgeStar (edgeHermitianStructure (ZMod n) E)
    (polygonFaithfulState n) (edgeToFull n E ξ) (edgeToFull n E η)

/-- Algebraic `ℂ`-valued inner product `⟨x, y⟩_E = τ(g_E(y, x))` on
`Polygon01Form n ⊗_{C(V)} EdgeModule (ZMod n) E`. -/
def form01EdgeInner (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (x y : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    ℂ :=
  twistedInner (polygonKahler n).dimOneHodgeStar (edgeHermitianStructure (ZMod n) E)
    (polygonFaithfulState n) (form01EdgeToFull n E x) (form01EdgeToFull n E y)

private lemma op_smul_iota_one (n : ℕ) (a : ZMod n → ℂ) :
    op a • ((polygonCalculus n).ι 1) = (polygonCalculus n).ι a := by
  rw [(polygonCalculus n).smul_right_eq_mul, map_one, one_mul]

/-- Explicit edgewise sum formula for `edgeInner`:
`⟨ξ, η⟩_E = n⁻¹ ∑_{e ∈ E} conj(ξ e) η e`. -/
theorem edgeInner_eq (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ξ η : EdgeModule (ZMod n) E) :
    edgeInner n E ξ η = (n : ℂ)⁻¹ * ∑ e : ↥E, star (ξ e) * η e := by
  rw [edgeInner, twistedInner_def, edgeToFull_apply, edgeToFull_apply, twistedMetric_tmul,
    op_smul_iota_one]
  have hmetric : (polygonKahler n).dimOneHodgeStar.kahlerMetric
      ((polygonCalculus n).ι ((edgeHermitianStructure (ZMod n) E).pairing η ξ))
      ((polygonCalculus n).ι 1) =
      (edgeHermitianStructure (ZMod n) E).pairing η ξ := by
    ext μ
    rw [polygon_kahlerMetric_apply]
    change (PolygonForm.iota n ((edgeHermitianStructure (ZMod n) E).pairing η ξ)).deg0 μ *
          star (PolygonForm.iota n 1).deg0 μ +
        (PolygonForm.iota n ((edgeHermitianStructure (ZMod n) E).pairing η ξ)).deg10 μ *
          star (PolygonForm.iota n 1).deg10 μ +
        (PolygonForm.iota n ((edgeHermitianStructure (ZMod n) E).pairing η ξ)).deg01 (μ - 1) *
          star (PolygonForm.iota n 1).deg01 (μ - 1) +
        (PolygonForm.iota n ((edgeHermitianStructure (ZMod n) E).pairing η ξ)).deg11 μ *
          star (PolygonForm.iota n 1).deg11 μ =
      (edgeHermitianStructure (ZMod n) E).pairing η ξ μ
    simp
  rw [hmetric, polygonFaithfulState_apply]
  congr 1
  calc ∑ μ : ZMod n, (edgeHermitianStructure (ZMod n) E).pairing η ξ μ
    _ = ∑ μ : ZMod n, ∑ e : ↥E, if μ = e.1.1 then η e * star (ξ e) else 0 := by
        refine Finset.sum_congr rfl fun μ _ ↦ edgeHermitianStructure_pairing (ZMod n) E η ξ μ
    _ = ∑ e : ↥E, ∑ μ : ZMod n, (if μ = e.1.1 then η e * star (ξ e) else 0) := Finset.sum_comm
    _ = ∑ e : ↥E, star (ξ e) * η e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp [mul_comm]

/-- On `EdgeModule (ZMod n) E`, basis elements satisfy `⟨χ_e, χ_f⟩_E = δ_{e, f} / n`. -/
@[simp] theorem edgeInner_edgeChi (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (e f : ↥E) :
    edgeInner n E (edgeChi E e) (edgeChi E f) = if e = f then (n : ℂ)⁻¹ else 0 := by
  rw [edgeInner_eq]
  have hterm : ∀ g : ↥E, star (edgeChi E e g) * edgeChi E f g =
      if g = e ∧ g = f then (1 : ℂ) else 0 := fun g ↦ by
    by_cases hge : g = e
    · subst hge
      by_cases hgf : g = f
      · subst hgf; simp
      · simp [hgf]
    · simp [hge]
  simp_rw [hterm]
  by_cases hef : e = f
  · subst hef
    simp
  · have hzero : ∀ g : ↥E, (if g = e ∧ g = f then (1 : ℂ) else 0) = 0 := fun g ↦ by
      split_ifs with h
      · exact (hef (h.1.symm.trans h.2)).elim
      · rfl
    simp [hef, hzero]

/-- Twisted inner product of `ξ_{μ+1 → μ} ⊗ χ_e` and `ξ_{λ+1 → λ} ⊗ χ_f` on `Ω^{0,1} ⊗ E`. -/
theorem form01EdgeInner_tmul_xiBwd01_edgeChi (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n)) (e f : ↥E) :
    form01EdgeInner n E
      (BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e))
      (BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n f.1.1) (edgeChi E f)) =
      if e = f then (n : ℂ)⁻¹ else 0 := by
  rw [form01EdgeInner, twistedInner_def, form01EdgeToFull_tmul, form01EdgeToFull_tmul,
    twistedMetric_tmul, edgeHermitianStructure_pairing_edgeChi]
  by_cases hef : e = f
  · subst hef
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hop : op (Pi.single e.1.1 (1 : ℂ) : ZMod n → ℂ) • (xiBwd01 n e.1.1 : PolygonForm n) =
        xiBwd e.1.1 := by
      rw [coe_xiBwd01]
      ext μ
      · simp [xiBwd_deg0]
      · simp [xiBwd_deg10]
      · simp only [PolygonForm.smul_right_def, PolygonForm.mul_deg01, PolygonForm.iota_deg0,
          PolygonForm.iota_deg01, Pi.zero_apply, mul_zero, zero_add]
        by_cases hμ : μ = e.1.1
        · subst hμ; simp
        · simp [xiBwd_deg01, hμ]
      · simp [xiBwd_deg11]
    rw [hop, coe_xiBwd01]
    have hm : (polygonKahler n).dimOneHodgeStar.kahlerMetric (xiBwd e.1.1) (xiBwd e.1.1) =
        vertexDelta n (e.1.1 + 1) := by
      ext μ
      rw [polygon_kahlerMetric_apply, vertexDelta_apply]
      have h0 : (xiBwd e.1.1 : PolygonForm n).deg0 = 0 := rfl
      have h10 : (xiBwd e.1.1 : PolygonForm n).deg10 = 0 := rfl
      have h11 : (xiBwd e.1.1 : PolygonForm n).deg11 = 0 := rfl
      have h01 : (xiBwd e.1.1 : PolygonForm n).deg01 (μ - 1) =
          if μ - 1 = e.1.1 then 1 else 0 := by
        change (Pi.single e.1.1 (1 : ℂ) : ZMod n → ℂ) (μ - 1) = _
        simp [Pi.single_apply]
      simp only [h0, h10, h11, Pi.zero_apply, zero_mul, add_zero, zero_add, h01]
      by_cases hμ : μ = e.1.1 + 1
      · simp [hμ]
      · have hsub : μ - 1 ≠ e.1.1 := fun hs ↦ hμ (sub_eq_iff_eq_add.mp hs)
        simp [hμ, hsub]
    rw [hm, polygonFaithfulState_vertexDelta, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  · have hfe : f ≠ e := Ne.symm hef
    rw [ite_eq_right_iff.mpr (fun h ↦ (hfe h).elim)]
    simp [ite_eq_right_iff.mpr (fun h ↦ (hef h).elim)]

private lemma form01EdgeInner_sum_left {n : ℕ} [NeZero n] {E : Finset (ZMod n × ZMod n)}
    {ι : Type*} (s : Finset ι)
    (g : ι → BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (z : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    form01EdgeInner n E (∑ i ∈ s, g i) z = ∑ i ∈ s, form01EdgeInner n E (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form01EdgeInner, twistedInner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp only [form01EdgeInner, map_add, twistedInner_add_left] at ih ⊢
    rw [ih]

private lemma form01EdgeInner_sum_right {n : ℕ} [NeZero n] {E : Finset (ZMod n × ZMod n)}
    {ι : Type*} (s : Finset ι)
    (w : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (g : ι → BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    form01EdgeInner n E w (∑ i ∈ s, g i) = ∑ i ∈ s, form01EdgeInner n E w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form01EdgeInner, twistedInner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp only [form01EdgeInner, map_add, twistedInner_add_right] at ih ⊢
    rw [ih]

/-- Explicit edgewise sum formula for `form01EdgeInner` via `form01EdgeEquiv`:
`⟨x, y⟩_E = n⁻¹ ∑_{e ∈ E} conj((form01EdgeEquiv n E x) e) * (form01EdgeEquiv n E y) e`. -/
theorem form01EdgeInner_eq (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (x y : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    form01EdgeInner n E x y =
      (n : ℂ)⁻¹ * ∑ e : ↥E, star (form01EdgeEquiv n E x e) * form01EdgeEquiv n E y e := by
  have hx : x = ∑ e : ↥E, (form01EdgeEquiv n E x e) •
      BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e) := by
    conv_lhs => rw [← (form01EdgeEquiv n E).symm_apply_apply x, form01EdgeEquiv_symm_apply]
  have hy : y = ∑ f : ↥E, (form01EdgeEquiv n E y f) •
      BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n f.1.1) (edgeChi E f) := by
    conv_lhs => rw [← (form01EdgeEquiv n E).symm_apply_apply y, form01EdgeEquiv_symm_apply]
  conv_lhs => rw [hx, hy]
  rw [form01EdgeInner_sum_left]
  have hsum : ∀ e : ↥E, form01EdgeInner n E
      (form01EdgeEquiv n E x e •
        BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e))
      (∑ f : ↥E, form01EdgeEquiv n E y f •
        BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n f.1.1) (edgeChi E f)) =
      (n : ℂ)⁻¹ * (star (form01EdgeEquiv n E x e) * form01EdgeEquiv n E y e) := fun e ↦ by
    rw [form01EdgeInner_sum_right]
    have hterm : ∀ f : ↥E, form01EdgeInner n E
        (form01EdgeEquiv n E x e •
          BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e))
        (form01EdgeEquiv n E y f •
          BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n f.1.1) (edgeChi E f)) =
        if f = e then
          (n : ℂ)⁻¹ * (star (form01EdgeEquiv n E x e) * form01EdgeEquiv n E y e)
        else 0 := fun f ↦ by
      simp only [form01EdgeInner, map_smul, twistedInner_smul_left, twistedInner_smul_right]
      rw [← form01EdgeInner, form01EdgeInner_tmul_xiBwd01_edgeChi]
      by_cases hfe : f = e
      · subst hfe; simp; ring
      · have hef : e ≠ f := Ne.symm hfe
        simp [hfe, hef]
    simp_rw [hterm]
    simp
  simp_rw [hsum, ← Finset.mul_sum]

/-- Degree-`0` and bidegree-`(0, 1)` edge sections are orthogonal under `twistedInner`. -/
theorem twistedInner_edgeToFull_form01EdgeToFull (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n)) (ξ : EdgeModule (ZMod n) E)
    (y : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    twistedInner (polygonKahler n).dimOneHodgeStar (edgeHermitianStructure (ZMod n) E)
      (polygonFaithfulState n) (edgeToFull n E ξ) (form01EdgeToFull n E y) = 0 := by
  induction y using BalancedTensorProduct.induction_on with
  | ht ω η =>
    rw [form01EdgeToFull_tmul, edgeToFull_apply]
    simp only [twistedInner_def, twistedMetric_tmul]
    have h01 : (ω : PolygonForm n) ∈ (polygonCalculus n).grading 1 :=
      ⟨((mem_polygon_formBidegree_01_iff n).mp ω.2).1,
        ((mem_polygon_formBidegree_01_iff n).mp ω.2).2.2⟩
    have h01' : op ((edgeHermitianStructure (ZMod n) E).pairing η ξ) • (ω : PolygonForm n) ∈
        (polygonCalculus n).grading 1 :=
      (polygonCalculus n).smul_right_mem _ h01
    have h0 : (polygonCalculus n).ι 1 ∈ (polygonCalculus n).grading 0 :=
      (polygonCalculus n).ι_mem_zero 1
    rw [(polygonKahler n).dimOneHodgeStar.kahlerMetric_of_mem_ne (by decide : 1 ≠ 0) h01' h0,
      map_zero]
  | ha u v hu hv =>
    rw [map_add, twistedInner_add_right, hu, hv, add_zero]

/-- Bidegree-`(0, 1)` and degree-`0` edge sections are orthogonal under `twistedInner`. -/
theorem twistedInner_form01EdgeToFull_edgeToFull (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (x : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (η : EdgeModule (ZMod n) E) :
    twistedInner (polygonKahler n).dimOneHodgeStar (edgeHermitianStructure (ZMod n) E)
      (polygonFaithfulState n) (form01EdgeToFull n E x) (edgeToFull n E η) = 0 := by
  have h := dimOneHodgeStar_twistedInner_conj_symm (polygonKahler n)
    (edgeHermitianStructure (ZMod n) E) (polygonFaithfulState n)
    (edgeToFull n E η) (form01EdgeToFull n E x)
  rw [twistedInner_edgeToFull_form01EdgeToFull, star_zero] at h
  exact h.symm

/-- Canonical `ℂ`-Hilbert space carrier `L²(E)` for a finite directed graph `(ZMod n, E)`. -/
abbrev EdgeHilbert (n : ℕ) (E : Finset (ZMod n × ZMod n)) : Type :=
  EuclideanSpace ℂ ↥E

/-- Canonical Dolbeault Hilbert space `H = L²(E) ⊕ L²(Ω^{0,1}(C(V)) ⊗_{C(V)} E)`. -/
abbrev TwistedDolbeaultHilbert (n : ℕ) (E : Finset (ZMod n × ZMod n)) : Type :=
  WithLp 2 (EdgeHilbert n E × EdgeHilbert n E)

/-- Canonical `ℂ`-linear isomorphism `EdgeModule (ZMod n) E ≃ₗ[ℂ] EdgeHilbert n E` sending
`ξ ↦ (√n)⁻¹ • ξ`, preserving `edgeInner` isometrically onto the `L²` inner product. -/
def edgeHilbertEquiv (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    EdgeModule (ZMod n) E ≃ₗ[ℂ] EdgeHilbert n E where
  toFun ξ := ((Real.sqrt n : ℂ)⁻¹) • WithLp.toLp 2 (⇑ξ)
  invFun x := ⟨(Real.sqrt n : ℂ) • WithLp.ofLp x⟩
  left_inv ξ := EdgeModule.ext_apply fun e ↦ by
    have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
    change (Real.sqrt n : ℂ) * ((Real.sqrt n : ℂ)⁻¹ * ξ e) = ξ e
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  right_inv x := by
    have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
    ext e
    change (Real.sqrt n : ℂ)⁻¹ * ((Real.sqrt n : ℂ) * x e) = x e
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
  map_add' ξ η := by
    ext e
    change (Real.sqrt n : ℂ)⁻¹ * (ξ e + η e) =
      (Real.sqrt n : ℂ)⁻¹ * ξ e + (Real.sqrt n : ℂ)⁻¹ * η e
    rw [mul_add]
  map_smul' c ξ := by
    ext e
    rw [RingHom.id_apply]
    change (Real.sqrt n : ℂ)⁻¹ * (c * ξ e) = c * ((Real.sqrt n : ℂ)⁻¹ * ξ e)
    ring

@[simp] theorem edgeHilbertEquiv_apply (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ξ : EdgeModule (ZMod n) E) (e : ↥E) :
    edgeHilbertEquiv n E ξ e = (Real.sqrt n : ℂ)⁻¹ * ξ e := by
  change (((Real.sqrt n : ℂ)⁻¹) • WithLp.toLp 2 (⇑ξ)) e = _
  rfl

@[simp] theorem edgeHilbertEquiv_symm_apply (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (x : EdgeHilbert n E) (e : ↥E) :
    (edgeHilbertEquiv n E).symm x e = (Real.sqrt n : ℂ) * x e := by
  change ((Real.sqrt n : ℂ) • WithLp.ofLp x) e = _
  rfl

/-- Isometry of `edgeHilbertEquiv`: `⟪edgeHilbertEquiv ξ, edgeHilbertEquiv η⟫_ℂ = edgeInner ξ η`. -/
theorem inner_edgeHilbertEquiv (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ξ η : EdgeModule (ZMod n) E) :
    ⟪edgeHilbertEquiv n E ξ, edgeHilbertEquiv n E η⟫_ℂ = edgeInner n E ξ η := by
  rw [edgeInner_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, edgeHilbertEquiv_apply, star_mul', RCLike.star_def,
    map_inv₀, Complex.conj_ofReal]
  have hsqrt : ((Real.sqrt n : ℂ)⁻¹) * ((Real.sqrt n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  calc ∑ e : ↥E, (Real.sqrt n : ℂ)⁻¹ * η e * ((Real.sqrt n : ℂ)⁻¹ * (starRingEnd ℂ) (ξ e))
    _ = ∑ e : ↥E, (((Real.sqrt n : ℂ)⁻¹) * ((Real.sqrt n : ℂ)⁻¹)) *
          ((starRingEnd ℂ) (ξ e) * η e) := by
        refine Finset.sum_congr rfl fun e _ ↦ by ring
    _ = (n : ℂ)⁻¹ * ∑ e : ↥E, star (ξ e) * η e := by
        rw [← Finset.mul_sum, hsqrt]
        rfl

/-- Canonical `ℂ`-linear isomorphism `Polygon01Form n ⊗_{C(V)} EdgeModule (ZMod n) E ≃ₗ[ℂ]
EdgeHilbert n E` preserving `form01EdgeInner` isometrically. -/
def form01EdgeHilbertEquiv (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E) ≃ₗ[ℂ]
      EdgeHilbert n E :=
  (form01EdgeEquiv n E).trans (edgeHilbertEquiv n E)

@[simp] theorem form01EdgeHilbertEquiv_apply (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (x : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e : ↥E) :
    form01EdgeHilbertEquiv n E x e = (Real.sqrt n : ℂ)⁻¹ * form01EdgeEquiv n E x e := by
  change (edgeHilbertEquiv n E (form01EdgeEquiv n E x)) e = _
  rw [edgeHilbertEquiv_apply]

@[simp] theorem form01EdgeHilbertEquiv_symm_apply (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n)) (y : EdgeHilbert n E) :
    (form01EdgeHilbertEquiv n E).symm y =
      (form01EdgeEquiv n E).symm ((edgeHilbertEquiv n E).symm y) := by
  change ((form01EdgeEquiv n E).trans (edgeHilbertEquiv n E)).symm y = _
  rfl

/-- Isometry of `form01EdgeHilbertEquiv`:
`⟪form01EdgeHilbertEquiv x, form01EdgeHilbertEquiv y⟫_ℂ = form01EdgeInner x y`. -/
theorem inner_form01EdgeHilbertEquiv (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (x y : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    ⟪form01EdgeHilbertEquiv n E x, form01EdgeHilbertEquiv n E y⟫_ℂ = form01EdgeInner n E x y := by
  rw [form01EdgeHilbertEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    inner_edgeHilbertEquiv, edgeInner_eq, form01EdgeInner_eq]

/-- Total Hilbert-space identification
`(EdgeModule (ZMod n) E × (Polygon01Form n ⊗_{C(V)} EdgeModule (ZMod n) E)) ≃ₗ[ℂ]
TwistedDolbeaultHilbert n E`. -/
def twistedDolbeaultEquiv (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    (EdgeModule (ZMod n) E ×
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) ≃ₗ[ℂ]
      TwistedDolbeaultHilbert n E :=
  ((edgeHilbertEquiv n E).prodCongr (form01EdgeHilbertEquiv n E)).trans
    (WithLp.linearEquiv 2 ℂ (EdgeHilbert n E × EdgeHilbert n E)).symm

theorem twistedDolbeaultEquiv_fst (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (p : EdgeModule (ZMod n) E ×
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    (twistedDolbeaultEquiv n E p).ofLp.1 = edgeHilbertEquiv n E p.1 := by
  change (WithLp.toLp 2 (edgeHilbertEquiv n E p.1, form01EdgeHilbertEquiv n E p.2)).ofLp.1 = _
  rfl

theorem twistedDolbeaultEquiv_snd (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (p : EdgeModule (ZMod n) E ×
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    (twistedDolbeaultEquiv n E p).ofLp.2 = form01EdgeHilbertEquiv n E p.2 := by
  change (WithLp.toLp 2 (edgeHilbertEquiv n E p.1, form01EdgeHilbertEquiv n E p.2)).ofLp.2 = _
  rfl

/-- Isometry of `twistedDolbeaultEquiv` against the full `twistedInner` on
`PolygonForm n ⊗_{C(V)} EdgeModule (ZMod n) E`. -/
theorem inner_twistedDolbeaultEquiv (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (p q : EdgeModule (ZMod n) E ×
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    ⟪twistedDolbeaultEquiv n E p, twistedDolbeaultEquiv n E q⟫_ℂ =
      twistedInner (polygonKahler n).dimOneHodgeStar (edgeHermitianStructure (ZMod n) E)
        (polygonFaithfulState n)
        (edgeToFull n E p.1 + form01EdgeToFull n E p.2)
        (edgeToFull n E q.1 + form01EdgeToFull n E q.2) := by
  rw [WithLp.prod_inner_apply, twistedDolbeaultEquiv_fst, twistedDolbeaultEquiv_fst,
    twistedDolbeaultEquiv_snd, twistedDolbeaultEquiv_snd, inner_edgeHilbertEquiv,
    inner_form01EdgeHilbertEquiv]
  simp only [edgeInner, form01EdgeInner, twistedInner_add_left, twistedInner_add_right,
    twistedInner_edgeToFull_form01EdgeToFull, twistedInner_form01EdgeToFull_edgeToFull,
    add_zero, zero_add]

/-! ### 2. Orthonormal Basis of `H = L²(E) ⊕ L²(Ω^{0,1} ⊗ E)` -/

theorem edgeHilbertEquiv_sqrt_edgeChi (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (e : ↥E) :
    edgeHilbertEquiv n E ((Real.sqrt n : ℂ) • edgeChi E e) =
      EuclideanSpace.single e (1 : ℂ) := by
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  ext f
  simp only [edgeHilbertEquiv_apply, EdgeModule.smul_complex_apply, edgeChi_apply,
    PiLp.single_apply]
  by_cases hfe : f = e
  · subst hfe; simp [inv_mul_cancel₀ hsqrt]
  · simp [hfe]

theorem form01EdgeHilbertEquiv_sqrt_tmul (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n)) (e : ↥E) :
    form01EdgeHilbertEquiv n E
      ((Real.sqrt n : ℂ) •
        BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e)) =
      EuclideanSpace.single e (1 : ℂ) := by
  rw [form01EdgeHilbertEquiv, LinearEquiv.trans_apply, LinearEquiv.map_smul,
    form01EdgeEquiv_tmul_xiBwd01_edgeChi, edgeHilbertEquiv_sqrt_edgeChi]

/-- `\label{onb}`, `\label{onb1}`: Orthonormal basis
`{√n χ_e}_{e ∈ E} ∪ {√n ξ_{λ+1 → λ} ⊗ χ_{λ → ν}}_{(λ, ν) ∈ E}` of
`TwistedDolbeaultHilbert n E`. -/
def twistedHilbertONB (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    OrthonormalBasis (↥E ⊕ ↥E) ℂ (TwistedDolbeaultHilbert n E) :=
  (EuclideanSpace.basisFun ↥E ℂ).prod (EuclideanSpace.basisFun ↥E ℂ)

/-- Identification of the `Sum.inl` and `Sum.inr` elements of `twistedHilbertONB n E` with the
paper's explicit basis vectors `√n χ_e` and `√n ξ_{λ+1 → λ} ⊗ χ_{λ → ν}`. -/
theorem twistedHilbertONB_eq_paper_vectors (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    (∀ e : ↥E, twistedHilbertONB n E (Sum.inl e) =
        twistedDolbeaultEquiv n E ((Real.sqrt n : ℂ) • edgeChi E e, 0)) ∧
      (∀ e : ↥E, twistedHilbertONB n E (Sum.inr e) =
        twistedDolbeaultEquiv n E
          (0, (Real.sqrt n : ℂ) •
            BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e))) := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ ?_
    · rw [twistedDolbeaultEquiv_fst, edgeHilbertEquiv_sqrt_edgeChi]
      simp [twistedHilbertONB, OrthonormalBasis.prod_apply, EuclideanSpace.basisFun_apply]
    · rw [twistedDolbeaultEquiv_snd, map_zero]
      simp [twistedHilbertONB, OrthonormalBasis.prod_apply]
  · apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ ?_
    · rw [twistedDolbeaultEquiv_fst, map_zero]
      simp [twistedHilbertONB, OrthonormalBasis.prod_apply]
    · rw [twistedDolbeaultEquiv_snd, form01EdgeHilbertEquiv_sqrt_tmul]
      simp [twistedHilbertONB, OrthonormalBasis.prod_apply, EuclideanSpace.basisFun_apply]

/-- `\label{onb}`, `\label{onb1}`: Direct orthonormality statement for the paper's explicit
normalized basis `{√n χ_e}_{e ∈ E} ∪ {√n ξ_{λ+1 → λ} ⊗ χ_{λ → ν}}_{(λ, ν) ∈ E}`. -/
theorem twistedHilbert_orthonormal (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    Orthonormal ℂ (Sum.elim
      (fun e : ↥E ↦ twistedDolbeaultEquiv n E ((Real.sqrt n : ℂ) • edgeChi E e, 0))
      (fun e : ↥E ↦ twistedDolbeaultEquiv n E
        (0, (Real.sqrt n : ℂ) •
          BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e)))) := by
  have heq : Sum.elim
      (fun e : ↥E ↦ twistedDolbeaultEquiv n E ((Real.sqrt n : ℂ) • edgeChi E e, 0))
      (fun e : ↥E ↦ twistedDolbeaultEquiv n E
        (0, (Real.sqrt n : ℂ) •
          BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e))) =
      ⇑(twistedHilbertONB n E) := by
    funext x
    rcases x with e | e
    · exact ((twistedHilbertONB_eq_paper_vectors n E).1 e).symm
    · exact ((twistedHilbertONB_eq_paper_vectors n E).2 e).symm
  rw [heq]
  exact (twistedHilbertONB n E).orthonormal

/-! ### 3. Adjoints `∇_0†`, `ζ†`, `∂̄_E†` -/

/-- Any `ℂ`-linear map `T : EdgeModule (ZMod n) E →ₗ[ℂ] (Polygon01Form n ⊗ E)` transferred to
`EdgeHilbert n E →L[ℂ] EdgeHilbert n E`. -/
def edgeOpToHilbert (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (T : EdgeModule (ZMod n) E →ₗ[ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    EdgeHilbert n E →L[ℂ] EdgeHilbert n E :=
  (((form01EdgeHilbertEquiv n E).toLinearMap.comp T).comp
    (edgeHilbertEquiv n E).symm.toLinearMap).toContinuousLinearMap

@[simp] theorem edgeOpToHilbert_apply (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (T : EdgeModule (ZMod n) E →ₗ[ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : EdgeHilbert n E) :
    edgeOpToHilbert n E T x = form01EdgeHilbertEquiv n E (T ((edgeHilbertEquiv n E).symm x)) := by
  change ((((form01EdgeHilbertEquiv n E).toLinearMap.comp T).comp
    (edgeHilbertEquiv n E).symm.toLinearMap).toContinuousLinearMap) x = _
  rfl

/-- Algebraic Hilbert-space adjoint `T† : (Polygon01Form n ⊗ E) →ₗ[ℂ] EdgeModule (ZMod n) E`
relative to `form01EdgeInner` and `edgeInner`. -/
def edgeOpAdjoint (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (T : EdgeModule (ZMod n) E →ₗ[ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E) →ₗ[ℂ]
      EdgeModule (ZMod n) E :=
  ((edgeHilbertEquiv n E).symm.toLinearMap.comp
    (LinearMap.adjoint (edgeOpToHilbert n E T : EdgeHilbert n E →ₗ[ℂ] EdgeHilbert n E))).comp
    (form01EdgeHilbertEquiv n E).toLinearMap

@[simp] theorem edgeHilbertEquiv_edgeOpAdjoint (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (T : EdgeModule (ZMod n) E →ₗ[ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (y : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    edgeHilbertEquiv n E (edgeOpAdjoint n E T y) =
      (ContinuousLinearMap.adjoint (edgeOpToHilbert n E T)) (form01EdgeHilbertEquiv n E y) := by
  change edgeHilbertEquiv n E ((edgeHilbertEquiv n E).symm
    (LinearMap.adjoint (edgeOpToHilbert n E T : EdgeHilbert n E →ₗ[ℂ] EdgeHilbert n E)
      (form01EdgeHilbertEquiv n E y))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Exact adjoint characterization `⟨T ξ, y⟩_E = ⟨ξ, T† y⟩_E` under `twistedInner`. -/
theorem form01EdgeInner_apply_eq_edgeInner_adjoint (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (T : EdgeModule (ZMod n) E →ₗ[ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (ξ : EdgeModule (ZMod n) E)
    (y : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    form01EdgeInner n E (T ξ) y = edgeInner n E ξ (edgeOpAdjoint n E T y) := by
  rw [← inner_form01EdgeHilbertEquiv, ← inner_edgeHilbertEquiv, edgeHilbertEquiv_edgeOpAdjoint]
  have hl : form01EdgeHilbertEquiv n E (T ξ) =
      (edgeOpToHilbert n E T) (edgeHilbertEquiv n E ξ) := by
    rw [edgeOpToHilbert_apply, LinearEquiv.symm_apply_apply]
  rw [hl]
  exact (ContinuousLinearMap.adjoint_inner_right
    (edgeOpToHilbert n E T) (edgeHilbertEquiv n E ξ) (form01EdgeHilbertEquiv n E y)).symm

/-- Non-degeneracy of `edgeInner`: if `⟨ξ, η₁⟩_E = ⟨ξ, η₂⟩_E` for all `ξ`, then `η₁ = η₂`. -/
theorem eq_of_edgeInner_eq (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    {η₁ η₂ : EdgeModule (ZMod n) E}
    (h : ∀ ξ : EdgeModule (ZMod n) E, edgeInner n E ξ η₁ = edgeInner n E ξ η₂) :
    η₁ = η₂ := by
  apply (edgeHilbertEquiv n E).injective
  apply ext_inner_left ℂ
  intro u
  have h1 := h ((edgeHilbertEquiv n E).symm u)
  rwa [← inner_edgeHilbertEquiv, ← inner_edgeHilbertEquiv, LinearEquiv.apply_symm_apply] at h1

/-- Adjoint `∇_0†` of the base `(0, 1)`-connection `∇_0`. -/
def baseDelBarAdjoint (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E) →ₗ[ℂ]
      EdgeModule (ZMod n) E :=
  edgeOpAdjoint n E (baseDelBarConnection n E).toLinearMap

theorem baseDelBarAdjoint_def (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    baseDelBarAdjoint n E = edgeOpAdjoint n E (baseDelBarConnection n E).toLinearMap := by
  change edgeOpAdjoint n E (baseDelBarConnection n E).toLinearMap = _
  rfl

/-- Adjoint `ζ†` of a left `C(V)`-linear potential `ζ`. -/
def potentialAdjoint (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E) →ₗ[ℂ]
      EdgeModule (ZMod n) E :=
  edgeOpAdjoint n E (ζ.restrictScalars ℂ)

theorem potentialAdjoint_def (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    potentialAdjoint n E ζ = edgeOpAdjoint n E (ζ.restrictScalars ℂ) := by
  change edgeOpAdjoint n E (ζ.restrictScalars ℂ) = _
  rfl

/-- Adjoint `∂̄_E†` of the `(0, 1)`-connection `∂̄_E = ∇_0 + ζ`. -/
def delBarEAdjoint (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E) →ₗ[ℂ]
      EdgeModule (ZMod n) E :=
  edgeOpAdjoint n E (edgeDelBarConnection n E ζ).toLinearMap

theorem delBarEAdjoint_def (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    delBarEAdjoint n E ζ = edgeOpAdjoint n E (edgeDelBarConnection n E ζ).toLinearMap := by
  change edgeOpAdjoint n E (edgeDelBarConnection n E ζ).toLinearMap = _
  rfl

/-- Additivity of `edgeOpAdjoint`. -/
theorem edgeOpAdjoint_add (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (T₁ T₂ : EdgeModule (ZMod n) E →ₗ[ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    edgeOpAdjoint n E (T₁ + T₂) = edgeOpAdjoint n E T₁ + edgeOpAdjoint n E T₂ := by
  refine LinearMap.ext fun y ↦ eq_of_edgeInner_eq n E fun ξ ↦ ?_
  rw [← form01EdgeInner_apply_eq_edgeInner_adjoint, LinearMap.add_apply, LinearMap.add_apply]
  have hrhs : edgeInner n E ξ (edgeOpAdjoint n E T₁ y + edgeOpAdjoint n E T₂ y) =
      edgeInner n E ξ (edgeOpAdjoint n E T₁ y) +
        edgeInner n E ξ (edgeOpAdjoint n E T₂ y) := by
    simp only [edgeInner, map_add, twistedInner_add_right]
  rw [hrhs, ← form01EdgeInner_apply_eq_edgeInner_adjoint,
    ← form01EdgeInner_apply_eq_edgeInner_adjoint]
  simp only [form01EdgeInner, map_add, twistedInner_add_left]

/-- Decomposition `∂̄_E† = ∇_0† + ζ†`. -/
theorem delBarEAdjoint_eq_add (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    delBarEAdjoint n E ζ = baseDelBarAdjoint n E + potentialAdjoint n E ζ := by
  rw [delBarEAdjoint_def, baseDelBarAdjoint_def, potentialAdjoint_def, ← edgeOpAdjoint_add]
  congr 1
  ext ξ
  simp

/-- `\label{nablanotdagger}`: On the basis, `∇_0†(ξ_{μ+1 → μ} ⊗ χ_{μ → ν}) = χ_{μ → ν}`. -/
@[simp] theorem baseDelBarAdjoint_tmul_xiBwd01_edgeChi (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n)) (e : ↥E) :
    baseDelBarAdjoint n E
      (BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e)) =
      edgeChi E e := by
  refine eq_of_edgeInner_eq n E fun ξ ↦ ?_
  rw [baseDelBarAdjoint_def, ← form01EdgeInner_apply_eq_edgeInner_adjoint]
  conv_lhs => rw [edgeModule_eq_sum_edgeChi ξ]
  have hlin : (baseDelBarConnection n E).toLinearMap (∑ f : ↥E, ξ f • edgeChi E f) =
      ∑ f : ↥E, ξ f • (baseDelBarConnection n E).toLinearMap (edgeChi E f) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun f _ ↦ map_smul _ _ _
  rw [hlin, form01EdgeInner_sum_left, edgeInner_eq]
  have hterm : ∀ f : ↥E, form01EdgeInner n E
      (ξ f • (baseDelBarConnection n E).toLinearMap (edgeChi E f))
      (BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e)) =
      if f = e then (n : ℂ)⁻¹ * star (ξ e) else 0 := fun f ↦ by
    change form01EdgeInner n E (ξ f • baseDelBarConnection n E (edgeChi E f)) _ = _
    rw [baseDelBarConnection_edgeChi]
    simp only [form01EdgeInner, map_smul, twistedInner_smul_left]
    rw [← form01EdgeInner, form01EdgeInner_tmul_xiBwd01_edgeChi]
    by_cases hfe : f = e
    · subst hfe; simp [mul_comm]
    · simp [hfe]
  simp_rw [hterm]
  have hsum : (∑ f : ↥E, (if f = e then (n : ℂ)⁻¹ * star (ξ e) else 0)) =
      (n : ℂ)⁻¹ * star (ξ e) := by simp
  rw [hsum]
  have hsum2 : (∑ f : ↥E, star (ξ f) * edgeChi E e f) = star (ξ e) := by
    have ht : ∀ f : ↥E, star (ξ f) * edgeChi E e f = if f = e then star (ξ e) else 0 :=
      fun f ↦ by
        by_cases hfe : f = e
        · subst hfe; simp
        · simp [hfe]
    simp_rw [ht]
    simp
  rw [hsum2]

/-- Adjoint formula
`ζ†(ξ_{μ+1 → μ} ⊗ χ_{μ → ν}) = ∑_{μ+1 → ν' ∈ E} conj(c^{μ+1}_{ν', ν}) χ_{μ+1 → ν'}`. -/
@[simp] theorem potentialAdjoint_tmul_xiBwd01_edgeChi (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e : ↥E) :
    potentialAdjoint n E ζ
      (BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e)) =
      ∑ e' : ↥E,
        if e'.1.1 = e.1.1 + 1 then
          star (potentialCoeffMatrix n E ζ (e.1.1 + 1) e'.1.2 e.1.2) • edgeChi E e'
        else 0 := by
  refine eq_of_edgeInner_eq n E fun ξ ↦ ?_
  rw [potentialAdjoint_def, ← form01EdgeInner_apply_eq_edgeInner_adjoint, form01EdgeInner_eq]
  have hsum_y : ∀ f : ↥E,
      star (form01EdgeEquiv n E ((ζ.restrictScalars ℂ) ξ) f) *
        form01EdgeEquiv n E
          (BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e)) f =
      if f = e then star (form01EdgeEquiv n E (ζ ξ) e) else 0 := fun f ↦ by
    rw [form01EdgeEquiv_tmul_xiBwd01_edgeChi, edgeChi_apply]
    by_cases hfe : f = e
    · subst hfe; simp
    · simp [hfe]
  simp_rw [hsum_y]
  have hcollapse : (∑ f : ↥E, if f = e then star (form01EdgeEquiv n E (ζ ξ) e) else 0) =
      star (form01EdgeEquiv n E (ζ ξ) e) := by simp
  rw [hcollapse]
  have hζξ : form01EdgeEquiv n E (ζ ξ) e =
      ∑ e' : ↥E,
        if e'.1.1 = e.1.1 + 1 then
          ξ e' * potentialCoeffMatrix n E ζ (e.1.1 + 1) e'.1.2 e.1.2
        else 0 := by
    conv_lhs => rw [edgeModule_eq_sum_edgeChi ξ]
    have hlin : ζ (∑ e' : ↥E, ξ e' • edgeChi E e') =
        ∑ e' : ↥E, ξ e' • ζ (edgeChi E e') := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [← algebraMap_smul (ZMod n → ℂ) (ξ e') (edgeChi E e'), ζ.map_smul, algebraMap_smul]
    rw [hlin, map_sum, EdgeModule.sum_apply]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [map_smul, EdgeModule.smul_complex_apply, ← potentialCoeff_def]
    by_cases he' : e'.1.1 = e.1.1 + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he'))]
      have hmat : potentialCoeffMatrix n E ζ (e.1.1 + 1) e'.1.2 e.1.2 =
          potentialCoeff n E ζ e' e := by
        have he'_mem : (e.1.1 + 1, e'.1.2) ∈ E := he' ▸ e'.2
        have he_mem : (e.1.1 + 1 - 1, e.1.2) ∈ E := by
          rw [add_sub_cancel_right]
          exact e.2
        rw [potentialCoeffMatrix_def, dite_eq_left he'_mem, dite_eq_left he_mem]
        have he'_eq : (⟨(e.1.1 + 1, e'.1.2), he'_mem⟩ : ↥E) = e' :=
          Subtype.ext (Prod.ext he'.symm rfl)
        have he_eq : (⟨(e.1.1 + 1 - 1, e.1.2), he_mem⟩ : ↥E) = e :=
          Subtype.ext (Prod.ext (add_sub_cancel_right e.1.1 1) rfl)
        rw [he'_eq, he_eq]
      rw [hmat]
    · have hne : e.1.1 ≠ e'.1.1 - 1 := fun heq ↦ he' (eq_add_of_sub_eq heq.symm)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he' h)),
        potentialCoeff_eq_zero_of_ne n E ζ e' e hne, mul_zero]
  rw [hζξ, star_sum, edgeInner_eq]
  congr 1
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  by_cases he' : e'.1.1 = e.1.1 + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')), star_mul', mul_comm (star (ξ e'))]
    rw [EdgeModule.sum_apply]
    have hterm : ∀ f : ↥E,
        (if f.1.1 = e.1.1 + 1 then
          star (potentialCoeffMatrix n E ζ (e.1.1 + 1) f.1.2 e.1.2) • edgeChi E f
        else 0) e' =
        if f = e' then star (potentialCoeffMatrix n E ζ (e.1.1 + 1) e'.1.2 e.1.2) else 0 := by
      intro f
      by_cases hfe : f = e'
      · subst hfe
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he'))]
        simp
      · split_ifs with hf
        · simp [EdgeModule.smul_complex_apply, Ne.symm hfe]
        · simp
    simp_rw [hterm]
    simp [mul_comm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he' h)), star_zero]
    rw [EdgeModule.sum_apply]
    have hzero : ∀ f : ↥E,
        (if f.1.1 = e.1.1 + 1 then
          star (potentialCoeffMatrix n E ζ (e.1.1 + 1) f.1.2 e.1.2) • edgeChi E f
        else 0) e' = 0 := fun f ↦ by
      split_ifs with hf
      · have hne : e' ≠ f := fun h ↦ he' (h ▸ hf)
        simp [EdgeModule.smul_complex_apply, hne]
      · simp
    rw [Finset.sum_eq_zero (fun f _ ↦ hzero f), mul_zero]

/-- Combined adjoint action `∂̄_E†(ξ_{μ+1 → μ} ⊗ χ_{μ → ν})`. -/
theorem delBarEAdjoint_tmul_xiBwd01_edgeChi (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e : ↥E) :
    delBarEAdjoint n E ζ
      (BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e)) =
      edgeChi E e + ∑ e' : ↥E,
        if e'.1.1 = e.1.1 + 1 then
          star (potentialCoeffMatrix n E ζ (e.1.1 + 1) e'.1.2 e.1.2) • edgeChi E e'
        else 0 := by
  rw [delBarEAdjoint_eq_add, LinearMap.add_apply, baseDelBarAdjoint_tmul_xiBwd01_edgeChi,
    potentialAdjoint_tmul_xiBwd01_edgeChi]

end

end Papers.arxiv_2407_11400
