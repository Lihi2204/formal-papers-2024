module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Results on a Mixed Finite Element Approach for a Model Convection-Diffusion
   Problem", arXiv:2402.03314 (v1), https://arxiv.org/abs/2402.03314. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.PetrovGalerkin
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Abstract Saddle-Point Least Squares and Petrov–Galerkin Error Estimates

Formalization of Sections 2 and 3 of Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`).

## Main declarations

* `Papers.«arxiv-2402.03314».abstractVariational_existsUnique` and
  `Papers.«arxiv-2402.03314».abstractVariational_norm_sub_le`: continuous well-posedness and
  `1/m`-Lipschitz dependence of the mixed variational problem under inf–sup stability and the
  compatibility condition.
* `Papers.«arxiv-2402.03314».saddlePoint_iff_variational` and
  `Papers.«arxiv-2402.03314».existsUnique_saddlePoint_of_coercive`: equivalence between
  the mixed formulation and its symmetric saddle-point reformulation, including transfer to any
  coercive continuous bilinear form `a` inducing an equivalent norm on `V`.
* `Papers.«arxiv-2402.03314».spls_error_estimate` and
  `Papers.«arxiv-2402.03314».spls_error_estimate_of_bilin`: sharp two-sided SPLS error estimate
  `(1 / M) * |w_h| ≤ ‖u - u_h‖ ≤ (M / m_h) * inf_{q_h ∈ M_h} ‖u - q_h‖`.
* `Papers.«arxiv-2402.03314».petrovGalerkin_error_estimate` and
  `Papers.«arxiv-2402.03314».petrovGalerkin_error_estimate_of_bilin`: repaired Petrov–Galerkin
  quasi-optimality with distinct continuous and discrete Hilbert inner-product norms `‖·‖_*` and
  `‖·‖_{*,h}` via Kato–Szyld (`‖I - T_h‖ = ‖T_h‖`).

## Source correspondence (`arXiv:2402.03314v1`, `AA-ResultsOnFE4CR.tex`)

* Operator `\B` and closed kernel `V_0` (L480–488): `mixedOperator`, `inner_mixedOperator_eq`,
  `ker_mixedOperator_eq`, `isClosed_ker_mixedOperator`, `mixedOperator_surjective`.
* Proposition (`\label{prop:well4mixed}`, L495–496): `abstractVariational_existsUnique`,
  `abstractVariational_norm_sub_le`.
* Saddle-point equivalence (`\label{abstract:variational2}`, L498–506):
  `saddlePoint_iff_variational`, `existsUnique_saddlePoint_of_coercive`.
* Discrete PG and SPLS well-posedness (`\label{discrete_var_form}`,
  `\label{discrete:variationalSPP}`, L539–556): `existsUnique_discretePG_of_ker_le`,
  `existsUnique_discreteSPLS`.
* Theorem (`\label{th:sharpEE}`, `\label{eq:er4LS}`, L562–571): `spls_error_estimate`,
  `spls_error_estimate_infDist`, `spls_error_estimate_of_bilin`.
* Theorem (`\label{th:ap-PG}`, `\label{eq:Approx-Disc}`, L576–610):
  `petrovGalerkin_error_estimate`, `petrovGalerkin_error_estimate_of_bilin`.

## Formalization notes

* `\label{th:ap-PG}` (`\label{eq:Approx-Disc}`, L576–610): the proof invokes Kato's Hilbert-space
  identity `‖I - T_h‖ = ‖T_h‖` for `‖·‖_{*,h}`, which fails when `‖·‖_{*,h}` is a non-Hilbert
  norm on `Q`. Here `‖·‖_{*,h}` is equipped with an inner-product structure (matching all
  applications in Section 5). A compiling `ℝ²` counterexample is in
  `Papers/arxiv-2402.03314/Errata.lean`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2402_03314

/-! ### Section 2: Abstract Mixed Variational Problem and Saddle-Point Equivalence -/

section AbstractContinuous

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

omit [CompleteSpace V] in
/-- The bounded Riesz operator `\B : V →L[ℝ] Q` associated with `b` via `(\B v, q)_Q = b(v, q)`
(L480–483). -/
def mixedOperator (b : V →L[ℝ] Q →L[ℝ] ℝ) : V →L[ℝ] Q :=
  (InnerProductSpace.toDual ℝ Q).symm.toLinearIsometry.toContinuousLinearMap.comp b

omit [CompleteSpace V] in
/-- Definitional unfolding of `mixedOperator`. -/
theorem mixedOperator_def (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    mixedOperator b =
      (InnerProductSpace.toDual ℝ Q).symm.toLinearIsometry.toContinuousLinearMap.comp b := by
  rfl

omit [CompleteSpace V] in
/-- Defining Riesz identity `(\B v, q)_Q = b(v, q)` (L481–483). -/
@[simp]
theorem inner_mixedOperator_eq (b : V →L[ℝ] Q →L[ℝ] ℝ) (v : V) (q : Q) :
    ⟪mixedOperator b v, q⟫_ℝ = b v q := by
  simp [mixedOperator]

omit [CompleteSpace V] in
/-- The kernel `V_0 = Ker(\B)` coincides with `b.ker` (L484–487). -/
theorem ker_mixedOperator_eq (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    LinearMap.ker (mixedOperator b : V →ₗ[ℝ] Q) = b.ker := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hv
    ext q
    rw [zero_apply, ← inner_mixedOperator_eq, hv, inner_zero_left]
  · intro hv
    refine ext_inner_right ℝ fun q ↦ ?_
    rw [inner_mixedOperator_eq, inner_zero_left]
    have h0 : b v = 0 := hv
    simp [h0]

omit [CompleteSpace V] in
/-- The kernel `V_0 = Ker(\B)` is a closed subspace of `V` (L488). -/
theorem isClosed_ker_mixedOperator (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    IsClosed (LinearMap.ker (mixedOperator b : V →ₗ[ℝ] Q) : Set V) :=
  (mixedOperator b).isClosed_ker

/-- Under continuity and the inf–sup condition, `\B : V →L[ℝ] Q` is surjective (L488). -/
theorem mixedOperator_surjective {b : V →L[ℝ] Q →L[ℝ] ℝ} {m : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m) :
    Function.Surjective (mixedOperator b) := by
  intro q
  obtain ⟨wu, hwu, _⟩ := ContinuousLinearMap.existsUnique_saddlePoint
    (a := innerSL ℝ (E := V)) (b := b) zero_lt_one
    (fun v _ ↦ by rw [one_mul, innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq])
    hm 0 (InnerProductSpace.toDual ℝ Q q)
  refine ⟨wu.1, ext_inner_right ℝ fun p ↦ ?_⟩
  rw [inner_mixedOperator_eq, hwu.2 p, InnerProductSpace.toDual_apply_apply]

/-- **Continuous well-posedness of the abstract mixed problem** (`prop:well4mixed`, L495–496).
If `b : V →L[ℝ] Q →L[ℝ] ℝ` satisfies the inf–sup condition `m > 0` (`b.flip.SatisfiesInfSupWith m`)
and `F ∈ V*` satisfies the compatibility condition `∀ v ∈ b.ker, F v = 0`, then there exists a
unique `u : Q` satisfying `∀ v : V, b v u = F v`. -/
theorem abstractVariational_existsUnique {b : V →L[ℝ] Q →L[ℝ] ℝ} {m : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hF : ∀ v ∈ b.ker, F v = 0) :
    ∃! u : Q, ∀ v : V, b v u = F v := by
  obtain ⟨wu, hwu, _⟩ := ContinuousLinearMap.existsUnique_saddlePoint
    (a := innerSL ℝ (E := V)) (b := b) zero_lt_one
    (fun v _ ↦ by
      rw [one_mul, innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq])
    hm F 0
  have hwker : wu.1 ∈ b.ker := by
    rw [LinearMap.mem_ker]
    ext q
    exact hwu.2 q
  have hww : ‖wu.1‖ ^ 2 = 0 := by
    have h1 := hwu.1 wu.1
    have hbw : b wu.1 wu.2 = 0 := by
      have hk : b wu.1 = 0 := hwker
      simp [hk]
    have hFw : F wu.1 = 0 := hF wu.1 hwker
    rw [innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq, hbw, hFw] at h1
    linarith
  have hw0 : wu.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hww)
  refine ⟨wu.2, fun v ↦ ?_, fun u' hu' ↦ ?_⟩
  · simpa [hw0] using hwu.1 v
  · have hsub : u' - wu.2 ∈ b.flip.ker := by
      rw [LinearMap.mem_ker]
      ext v
      have h1 := hu' v
      have h2 : b v wu.2 = F v := by simpa [hw0] using hwu.1 v
      simp [h1, h2]
    exact sub_eq_zero.mp ((Submodule.eq_bot_iff _).mp hm.ker_eq_bot (u' - wu.2) hsub)

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Continuous dependence on the data `F`** (`prop:well4mixed`, L495–496): solutions depend
`1/m`-Lipschitz continuously on `F ∈ V*`. -/
theorem abstractVariational_norm_sub_le {b : V →L[ℝ] Q →L[ℝ] ℝ} {m : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m) {F₁ F₂ : StrongDual ℝ V} {u₁ u₂ : Q}
    (hu₁ : ∀ v : V, b v u₁ = F₁ v) (hu₂ : ∀ v : V, b v u₂ = F₂ v) :
    ‖u₁ - u₂‖ ≤ m⁻¹ * ‖F₁ - F₂‖ := by
  have hnorm : ‖b.flip (u₁ - u₂)‖ = ‖F₁ - F₂‖ := by
    congr 1
    ext v
    simp [hu₁ v, hu₂ v]
  have hle := hm.mul_norm_le (u₁ - u₂)
  rw [hnorm] at hle
  rw [inv_mul_eq_div, le_div_iff₀' hm.pos]
  exact hle

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Equivalence with the saddle-point reformulation** (`abstract:variational2`, L498–506) for any
coercive continuous bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ`. -/
theorem saddlePoint_iff_variational {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {α : ℝ} (hα : 0 < α) (ha : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    {F : StrongDual ℝ V} (hF : ∀ v ∈ b.ker, F v = 0) (w : V) (u : Q) :
    ((∀ v : V, a w v + b v u = F v) ∧ (∀ q : Q, b w q = 0)) ↔
      (w = 0 ∧ ∀ v : V, b v u = F v) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hwker : w ∈ b.ker := by
      rw [LinearMap.mem_ker]
      ext q
      exact h2 q
    have haww : a w w = 0 := by
      have hw1 := h1 w
      have hbw : b w u = 0 := by
        have hk : b w = 0 := hwker
        simp [hk]
      have hFw : F w = 0 := hF w hwker
      linarith
    have hle := ha w
    rw [haww] at hle
    have hw0 : w = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hα)
        (sq_nonneg _)))
    refine ⟨hw0, fun v ↦ ?_⟩
    simpa [hw0] using h1 v
  · rintro ⟨rfl, hu⟩
    refine ⟨fun v ↦ ?_, fun q ↦ by simp⟩
    simpa using hu v

/-- **Existence and uniqueness for the saddle-point reformulation with coercive form `a`**
(`abstract:variational2`, L498–506). -/
theorem existsUnique_saddlePoint_of_coercive {a : V →L[ℝ] V →L[ℝ] ℝ}
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {α m : ℝ} (hα : 0 < α)
    (ha : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hm : b.flip.SatisfiesInfSupWith m)
    (F : StrongDual ℝ V) :
    ∃! wu : V × Q, (∀ v : V, a wu.1 v + b v wu.2 = F v) ∧ (∀ q : Q, b wu.1 q = 0) := by
  exact ContinuousLinearMap.existsUnique_saddlePoint hα (fun v _ ↦ ha v) hm F 0

end AbstractContinuous

/-! ### Private Inner-Product Space Transport for Equivalent Bilinear Forms -/

section BilinTransport

@[ext]
private structure EquivFormCarrier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E →L[ℝ] E →L[ℝ] ℝ) (_ha_symm : ∀ x y : E, a x y = a y x)
    {α : ℝ} (_hα : 0 < α) (_ha_coer : ∀ x : E, α * ‖x‖ ^ 2 ≤ a x x) where
  of :: val : E

section CarrierInstances

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a : E →L[ℝ] E →L[ℝ] ℝ} {ha_symm : ∀ x y : E, a x y = a y x}
  {α : ℝ} {hα : 0 < α} {ha_coer : ∀ x : E, α * ‖x‖ ^ 2 ≤ a x x}

private instance : AddCommGroup (EquivFormCarrier a ha_symm hα ha_coer) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  zero_add x := by ext; exact zero_add x.val
  add_zero x := by ext; exact add_zero x.val
  neg_add_cancel x := by ext; exact neg_add_cancel x.val
  add_comm x y := by ext; exact add_comm x.val y.val
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg x.val y.val
  nsmul_zero x := by ext; exact zero_nsmul x.val
  nsmul_succ n x := by ext; exact succ_nsmul x.val n
  zsmul_zero' x := by ext; exact zero_zsmul x.val
  zsmul_succ' n x := by
    ext
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul]
  zsmul_neg' n x := by
    ext
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [natCast_zsmul]
    exact negSucc_zsmul x.val n

private instance : Module ℝ (EquivFormCarrier a ha_symm hα ha_coer) where
  smul r x := ⟨r • x.val⟩
  one_smul x := by ext; exact one_smul ℝ x.val
  mul_smul r s x := by ext; exact mul_smul r s x.val
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r x.val y.val
  add_smul r s x := by ext; exact add_smul r s x.val
  zero_smul x := by ext; exact zero_smul ℝ x.val

private def equivFormLinEquiv : E ≃ₗ[ℝ] EquivFormCarrier a ha_symm hα ha_coer where
  toFun := EquivFormCarrier.of
  invFun := EquivFormCarrier.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[instance_reducible]
private def equivFormCore :
    InnerProductSpace.Core ℝ (EquivFormCarrier a ha_symm hα ha_coer) where
  inner x y := a x.val y.val
  conj_inner_symm x y := by simpa using ha_symm y.val x.val
  re_inner_nonneg x := (mul_nonneg hα.le (sq_nonneg ‖x.val‖)).trans (ha_coer x.val)
  definite x hx := by
    have hle := ha_coer x.val
    rw [hx] at hle
    have hx0 : x.val = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hα)
        (sq_nonneg _)))
    exact congrArg EquivFormCarrier.of hx0
  add_left x y z := by
    change a (x.val + y.val) z.val = a x.val z.val + a y.val z.val
    simp
  smul_left x y r := by
    change a (r • x.val) y.val = r * a x.val y.val
    simp

private instance instNormedAddCommGroupEquivForm :
    NormedAddCommGroup (EquivFormCarrier a ha_symm hα ha_coer) :=
  (equivFormCore (a := a) (ha_symm := ha_symm) (hα := hα)
    (ha_coer := ha_coer)).toNormedAddCommGroup

private instance instInnerProductSpaceEquivForm :
    InnerProductSpace ℝ (EquivFormCarrier a ha_symm hα ha_coer) :=
  InnerProductSpace.ofCore
    (equivFormCore (a := a) (ha_symm := ha_symm) (hα := hα) (ha_coer := ha_coer)).toCore

private lemma equivForm_inner_eq (x y : EquivFormCarrier a ha_symm hα ha_coer) :
    ⟪x, y⟫_ℝ = a x.val y.val := rfl

private lemma equivForm_norm_eq (x : EquivFormCarrier a ha_symm hα ha_coer) :
    ‖x‖ = Real.sqrt (a x.val x.val) := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← real_inner_self_eq_norm_sq, equivForm_inner_eq]

private def equivFormInvCLM :
    EquivFormCarrier a ha_symm hα ha_coer →L[ℝ] E := by
  let f : EquivFormCarrier a ha_symm hα ha_coer →ₗ[ℝ] E :=
    { toFun := EquivFormCarrier.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearMap.mkContinuous f (1 / Real.sqrt α) fun x ↦ ?_
  have hsq : ‖x‖ ^ 2 = a x.val x.val := by
    rw [← real_inner_self_eq_norm_sq, equivForm_inner_eq]
  have hle : α * ‖x.val‖ ^ 2 ≤ ‖x‖ ^ 2 := hsq ▸ ha_coer x.val
  have hsqrt : Real.sqrt α * ‖x.val‖ ≤ ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg x.val),
      ← Real.sqrt_mul hα.le]
    exact Real.sqrt_le_sqrt hle
  change ‖x.val‖ ≤ (1 / Real.sqrt α) * ‖x‖
  rw [one_div, inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr hα)]
  exact hsqrt

private def equivFormFwdCLM :
    E →L[ℝ] EquivFormCarrier a ha_symm hα ha_coer := by
  let f : E →ₗ[ℝ] EquivFormCarrier a ha_symm hα ha_coer :=
    { toFun := EquivFormCarrier.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearMap.mkContinuous f (Real.sqrt ‖a‖) fun x ↦ ?_
  have hsq : ‖(⟨x⟩ : EquivFormCarrier a ha_symm hα ha_coer)‖ ^ 2 = a x x := by
    rw [← real_inner_self_eq_norm_sq, equivForm_inner_eq]
  have hle : a x x ≤ ‖a‖ * ‖x‖ ^ 2 := by
    calc a x x ≤ |a x x| := le_abs_self _
      _ = ‖a x x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖a‖ * ‖x‖ * ‖x‖ := a.le_opNorm₂ x x
      _ = ‖a‖ * ‖x‖ ^ 2 := by ring
  change ‖(⟨x⟩ : EquivFormCarrier a ha_symm hα ha_coer)‖ ≤ Real.sqrt ‖a‖ * ‖x‖
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, ← Real.sqrt_sq (norm_nonneg x),
    ← Real.sqrt_mul (norm_nonneg a)]
  exact Real.sqrt_le_sqrt hle

private def equivFormCLE : E ≃L[ℝ] EquivFormCarrier a ha_symm hα ha_coer where
  toLinearEquiv := equivFormLinEquiv
  continuous_toFun := by
    let fFwd := equivFormFwdCLM (a := a) (ha_symm := ha_symm) (hα := hα) (ha_coer := ha_coer)
    change Continuous fFwd
    exact fFwd.continuous
  continuous_invFun := by
    let fInv := equivFormInvCLM (a := a) (ha_symm := ha_symm) (hα := hα) (ha_coer := ha_coer)
    change Continuous fInv
    exact fInv.continuous

private instance instCompleteSpaceEquivForm [CompleteSpace E] :
    CompleteSpace (EquivFormCarrier a ha_symm hα ha_coer) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let fInv := equivFormInvCLM (a := a) (ha_symm := ha_symm) (hα := hα) (ha_coer := ha_coer)
  let fFwd := equivFormFwdCLM (a := a) (ha_symm := ha_symm) (hα := hα) (ha_coer := ha_coer)
  have huE : CauchySeq (fun n ↦ (u n).val) := fInv.uniformContinuous.comp_cauchySeq hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete huE
  refine ⟨⟨x⟩, ?_⟩
  change Filter.Tendsto (fun n ↦ fFwd (u n).val) Filter.atTop (nhds (fFwd x))
  exact (fFwd.continuous.tendsto x).comp hx

end CarrierInstances

end BilinTransport

/-! ### Section 3: SPLS and Petrov–Galerkin Quasi-Optimal Error Estimates -/

section DiscreteSPLS

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Discrete Petrov–Galerkin well-posedness under kernel inclusion** (`discrete_var_form`,
L539–546): when `V_{h,0} ⊆ V_0`, continuous compatibility implies discrete compatibility and
discrete inf–sup yields a unique `u_h ∈ M_h` solving `b(v_h, u_h) = F(v_h)`. -/
theorem existsUnique_discretePG_of_ker_le {b : V →L[ℝ] Q →L[ℝ] ℝ} {m_h : ℝ}
    {V_h : Submodule ℝ V} [CompleteSpace V_h] {M_h : Submodule ℝ Q} [CompleteSpace M_h]
    (hbh : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (hker : ∀ v_h : V_h, v_h ∈ (b.bilinearComp V_h.subtypeL M_h.subtypeL).ker → v_h.1 ∈ b.ker)
    {F : StrongDual ℝ V} (hF : ∀ v ∈ b.ker, F v = 0) :
    ∃! u_h : M_h, ∀ v_h : V_h, b v_h.1 u_h.1 = F v_h.1 := by
  exact abstractVariational_existsUnique hbh (F := F.comp V_h.subtypeL)
    fun v_h hv_h ↦ hF v_h.1 (hker v_h hv_h)

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Discrete SPLS well-posedness** (`discrete:variationalSPP`, L548–555): under discrete
inf–sup alone (even without `V_{h,0} ⊆ V_0`), the discrete SPLS saddle-point system has a unique
solution `(w_h, u_h) ∈ V_h × M_h`. -/
theorem existsUnique_discreteSPLS {b : V →L[ℝ] Q →L[ℝ] ℝ} {m_h : ℝ}
    {V_h : Submodule ℝ V} [CompleteSpace V_h] {M_h : Submodule ℝ Q} [CompleteSpace M_h]
    (hbh : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) :
    ∃! wu : V_h × M_h,
      (∀ v_h : V_h, ⟪wu.1.1, v_h.1⟫_ℝ + b v_h.1 wu.2.1 = F v_h.1) ∧
        (∀ q_h : M_h, b wu.1.1 q_h.1 = 0) := by
  exact existsUnique_saddlePoint_of_coercive (a := innerSL ℝ (E := V_h))
    (b := b.bilinearComp V_h.subtypeL M_h.subtypeL) zero_lt_one
    (fun v_h ↦ by rw [one_mul, innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq])
    hbh (F.comp V_h.subtypeL)

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Sharp two-sided SPLS error estimate** (`th:sharpEE` / `eq:er4LS`, L562–568), stated in
canonical Hilbert norms: if `(V_h, M_h)` satisfies the discrete inf–sup condition with constant
`m_h > 0` (`Nontrivial M_h`) and `(w_h, u_h) ∈ V_h × M_h` solves the discrete SPLS problem, then
`(1 / M) * ‖w_h‖ ≤ ‖u - u_h‖ ≤ (M / m_h) * ‖u - q_h‖` for all `q_h ∈ M_h`. -/
theorem spls_error_estimate {b : V →L[ℝ] Q →L[ℝ] ℝ} {M m_h : ℝ}
    (hM : 0 < M) (hbM : ∀ v : V, ∀ q : Q, |b v q| ≤ M * ‖v‖ * ‖q‖)
    {V_h : Submodule ℝ V} [CompleteSpace V_h] {M_h : Submodule ℝ Q} [CompleteSpace M_h]
    [Nontrivial M_h]
    (hbh : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    {F : StrongDual ℝ V} {u : Q} (hu : ∀ v : V, b v u = F v)
    {w_h : V_h} {u_h : M_h}
    (hw_eq : ∀ v_h : V_h, ⟪w_h.1, v_h.1⟫_ℝ + b v_h.1 u_h.1 = F v_h.1)
    (hu_eq : ∀ q_h : M_h, b w_h.1 q_h.1 = 0) :
    (1 / M) * ‖w_h.1‖ ≤ ‖u - u_h.1‖ ∧
      ∀ q_h ∈ M_h, ‖u - u_h.1‖ ≤ (M / m_h) * ‖u - q_h‖ := by
  let b_h := b.bilinearComp V_h.subtypeL M_h.subtypeL
  let a_h : V_h →L[ℝ] V_h →L[ℝ] ℝ := innerSL ℝ (E := V_h)
  have ha_coer : ∀ v_h ∈ b_h.ker, (1 : ℝ) * ‖v_h‖ ^ 2 ≤ a_h v_h v_h := fun v_h _ ↦ by
    rw [one_mul, innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq]
  let ell : Q →L[ℝ] StrongDual ℝ V_h :=
    b.flip.bilinearComp (ContinuousLinearMap.id ℝ Q) V_h.subtypeL
  have hell_apply (z : Q) (v_h : V_h) : ell z v_h = b v_h.1 z := rfl
  have hell_norm (z : Q) : ‖ell z‖ ≤ M * ‖z‖ := by
    refine (ell z).opNorm_le_bound (mul_nonneg hM.le (norm_nonneg z)) fun v_h ↦ ?_
    rw [hell_apply, Real.norm_eq_abs, ← Submodule.norm_coe]
    calc |b v_h.1 z| ≤ M * ‖v_h.1‖ * ‖z‖ := hbM v_h.1 z
      _ = (M * ‖z‖) * ‖v_h.1‖ := by ring
  let primal (z : Q) : V_h := a_h.brezziPrimal b_h zero_lt_one ha_coer hbh (ell z) 0
  let mult (z : Q) : M_h := a_h.brezziMultiplier b_h zero_lt_one ha_coer hbh (ell z) 0
  have hmult_add (z₁ z₂ : Q) : mult (z₁ + z₂) = mult z₁ + mult z₂ := by
    have hsol := a_h.eq_brezziSolution zero_lt_one ha_coer hbh
      (f := ell (z₁ + z₂)) (g := 0) (up := (primal z₁ + primal z₂, mult z₁ + mult z₂))
      (fun v_h ↦ by
        have h1 := a_h.brezziPrimal_eq b_h zero_lt_one ha_coer hbh (ell z₁) 0 v_h
        have h2 := a_h.brezziPrimal_eq b_h zero_lt_one ha_coer hbh (ell z₂) 0 v_h
        simp only [primal, mult, map_add, _root_.add_apply] at h1 h2 ⊢
        linarith)
      (fun q_h ↦ by
        have h1 := a_h.brezziConstraint_eq b_h zero_lt_one ha_coer hbh (ell z₁) 0 q_h
        have h2 := a_h.brezziConstraint_eq b_h zero_lt_one ha_coer hbh (ell z₂) 0 q_h
        simp only [primal, map_add, _root_.add_apply, _root_.zero_apply] at h1 h2 ⊢
        linarith)
    simpa [mult] using congrArg Prod.snd hsol.symm
  have hmult_smul (c : ℝ) (z : Q) : mult (c • z) = c • mult z := by
    have hsol := a_h.eq_brezziSolution zero_lt_one ha_coer hbh
      (f := ell (c • z)) (g := 0) (up := (c • primal z, c • mult z))
      (fun v_h ↦ by
        have h1 := a_h.brezziPrimal_eq b_h zero_lt_one ha_coer hbh (ell z) 0 v_h
        simp only [primal, mult, map_smul, _root_.smul_apply, smul_eq_mul] at h1 ⊢
        rw [← mul_add, h1])
      (fun q_h ↦ by
        have h1 := a_h.brezziConstraint_eq b_h zero_lt_one ha_coer hbh (ell z) 0 q_h
        simp only [primal, map_smul, _root_.smul_apply, smul_eq_mul, _root_.zero_apply] at h1 ⊢
        rw [h1, mul_zero])
    simpa [mult] using congrArg Prod.snd hsol.symm
  have hmult_bound (z : Q) : ‖(mult z : Q)‖ ≤ (M / m_h) * ‖z‖ := by
    let w_z : V_h := primal z
    let u_z : M_h := mult z
    let r : V_h := (InnerProductSpace.toDual ℝ V_h).symm (ell z)
    let s : V_h := (InnerProductSpace.toDual ℝ V_h).symm (b_h.flip u_z)
    have hrs : w_z + s = r := by
      apply (InnerProductSpace.toDual ℝ V_h).injective
      ext v_h
      have h1 := a_h.brezziPrimal_eq b_h zero_lt_one ha_coer hbh (ell z) 0 v_h
      change ⟪w_z, v_h⟫_ℝ + b_h v_h u_z = ell z v_h at h1
      simpa [r, s, a_h] using h1
    have horth : ⟪w_z, s⟫_ℝ = 0 := by
      have h2 := a_h.brezziConstraint_eq b_h zero_lt_one ha_coer hbh (ell z) 0 u_z
      change b_h w_z u_z = 0 at h2
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      exact h2
    have hpyth : ‖s‖ ^ 2 ≤ ‖r‖ ^ 2 := by
      have hsum : ‖w_z + s‖ ^ 2 = ‖w_z‖ ^ 2 + ‖s‖ ^ 2 := by
        rw [norm_add_sq_real, horth]; ring
      rw [← hrs, hsum]
      linarith [sq_nonneg ‖w_z‖]
    have hsr : ‖s‖ ≤ ‖r‖ := by
      nlinarith [norm_nonneg s, norm_nonneg r, sq_nonneg (‖r‖ - ‖s‖)]
    have hs_norm : ‖s‖ = ‖b_h.flip u_z‖ := (InnerProductSpace.toDual ℝ V_h).symm.norm_map _
    have hr_norm : ‖r‖ = ‖ell z‖ := (InnerProductSpace.toDual ℝ V_h).symm.norm_map _
    have hmul : m_h * ‖u_z‖ ≤ M * ‖z‖ := by
      calc m_h * ‖u_z‖ ≤ ‖b_h.flip u_z‖ := hbh.mul_norm_le u_z
        _ = ‖s‖ := hs_norm.symm
        _ ≤ ‖r‖ := hsr
        _ = ‖ell z‖ := hr_norm
        _ ≤ M * ‖z‖ := hell_norm z
    rw [Submodule.norm_coe, div_mul_eq_mul_div, le_div_iff₀ hbh.pos, mul_comm]
    exact hmul
  let multLM : Q →ₗ[ℝ] M_h :=
    { toFun := mult
      map_add' := hmult_add
      map_smul' := hmult_smul }
  let T_h : Q →L[ℝ] Q := M_h.subtypeL.comp
    (LinearMap.mkContinuous multLM (M / m_h) (fun z ↦ by
      simpa [multLM, Submodule.norm_coe] using hmult_bound z))
  have hT_idem (z : Q) : T_h (T_h z) = T_h z := by
    have hsol := a_h.eq_brezziSolution zero_lt_one ha_coer hbh
      (f := ell (T_h z)) (g := 0) (up := (0, mult z))
      (fun v_h ↦ by
        change a_h 0 v_h + b v_h.1 (mult z).1 = b v_h.1 (mult z).1
        simp [a_h])
      (fun q_h ↦ by simp [b_h])
    simpa [T_h, multLM, mult] using congrArg (fun p : V_h × M_h ↦ (p.2 : Q)) hsol.symm
  have hT_self {q_h : Q} (hq : q_h ∈ M_h) : T_h q_h = q_h := by
    have hsol := a_h.eq_brezziSolution zero_lt_one ha_coer hbh
      (f := ell q_h) (g := 0) (up := (0, ⟨q_h, hq⟩))
      (fun v_h ↦ by simp [a_h, ell, b_h])
      (fun r_h ↦ by simp [b_h])
    simpa [T_h, multLM] using congrArg (fun p : V_h × M_h ↦ (p.2 : Q)) hsol.symm
  have hTu : T_h u = u_h.1 := by
    have hsol := a_h.eq_brezziSolution zero_lt_one ha_coer hbh
      (f := ell u) (g := 0) (up := (w_h, u_h))
      (fun v_h ↦ by
        change ⟪w_h, v_h⟫_ℝ + b v_h.1 u_h.1 = b v_h.1 u
        rw [hu v_h.1]
        exact hw_eq v_h)
      (fun q_h ↦ hu_eq q_h)
    simpa [T_h, multLM] using congrArg (fun p : V_h × M_h ↦ (p.2 : Q)) hsol.symm
  have h1C : 1 ≤ M / m_h := by
    obtain ⟨q₀, hq₀⟩ := exists_ne (0 : M_h)
    have hqpos : 0 < ‖(q₀ : Q)‖ := norm_pos_iff.mpr (fun h0 ↦ hq₀ (Subtype.ext h0))
    have hqle := hmult_bound q₀.1
    rw [show (mult q₀.1 : Q) = T_h q₀.1 from rfl, hT_self q₀.2] at hqle
    exact le_of_mul_le_mul_right (by simpa [one_mul] using hqle) hqpos
  refine ⟨?_, fun q_h hq_h ↦ ?_⟩
  · have hww := hw_eq w_h
    have hbw : b w_h.1 u_h.1 = 0 := hu_eq u_h
    have hnorm_sq : ‖w_h.1‖ ^ 2 = b w_h.1 (u - u_h.1) := by
      rw [map_sub, hu w_h.1, ← hww, hbw, add_zero, real_inner_self_eq_norm_sq]
      ring
    have hle_b : ‖w_h.1‖ ^ 2 ≤ M * ‖w_h.1‖ * ‖u - u_h.1‖ := by
      calc ‖w_h.1‖ ^ 2 = b w_h.1 (u - u_h.1) := hnorm_sq
        _ ≤ |b w_h.1 (u - u_h.1)| := le_abs_self _
        _ ≤ M * ‖w_h.1‖ * ‖u - u_h.1‖ := hbM w_h.1 (u - u_h.1)
    rcases eq_or_ne w_h.1 0 with hw0 | hwne
    · simp [hw0, norm_nonneg]
    · have hwpos : 0 < ‖w_h.1‖ := norm_pos_iff.mpr hwne
      have h1 : ‖w_h.1‖ ≤ M * ‖u - u_h.1‖ := by
        refine le_of_mul_le_mul_right ?_ hwpos
        nlinarith
      rw [one_div, inv_mul_eq_div, div_le_iff₀' hM]
      exact h1
  · have hdiff : u - u_h.1 = (u - q_h) - T_h (u - q_h) := by
      rw [map_sub, hTu, hT_self hq_h]
      abel
    rw [hdiff]
    exact ContinuousLinearMap.norm_sub_apply_le_of_idempotent hT_idem h1C
      (fun z ↦ hmult_bound z) (u - q_h)

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Best-approximation distance form of `spls_error_estimate`** (`eq:er4LS`, L564–567). -/
theorem spls_error_estimate_infDist {b : V →L[ℝ] Q →L[ℝ] ℝ} {M m_h : ℝ}
    (hM : 0 < M) (hbM : ∀ v : V, ∀ q : Q, |b v q| ≤ M * ‖v‖ * ‖q‖)
    {V_h : Submodule ℝ V} [CompleteSpace V_h] {M_h : Submodule ℝ Q} [CompleteSpace M_h]
    [Nontrivial M_h]
    (hbh : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    {F : StrongDual ℝ V} {u : Q} (hu : ∀ v : V, b v u = F v)
    {w_h : V_h} {u_h : M_h}
    (hw_eq : ∀ v_h : V_h, ⟪w_h.1, v_h.1⟫_ℝ + b v_h.1 u_h.1 = F v_h.1)
    (hu_eq : ∀ q_h : M_h, b w_h.1 q_h.1 = 0) :
    (1 / M) * ‖w_h.1‖ ≤ ‖u - u_h.1‖ ∧
      ‖u - u_h.1‖ ≤ (M / m_h) * Metric.infDist u (M_h : Set Q) := by
  have h := spls_error_estimate hM hbM hbh hu hw_eq hu_eq
  refine ⟨h.1, ?_⟩
  have hpos : 0 < M / m_h := div_pos hM hbh.pos
  rw [← div_le_iff₀' hpos, Metric.le_infDist ⟨0, M_h.zero_mem⟩]
  intro q_h hq_h
  rw [div_le_iff₀' hpos, dist_eq_norm]
  exact h.2 q_h hq_h

omit [CompleteSpace V] [CompleteSpace Q] in
private theorem petrovGalerkin_error_estimate_aux {Qh : Type*} [NormedAddCommGroup Qh]
    [InnerProductSpace ℝ Qh] (e : Q ≃ₗ[ℝ] Qh) {c₀ M m_h : ℝ}
    (hc₀ : 0 < c₀) (hM : 0 < M) (hcmp : ∀ q : Q, ‖q‖ ≤ c₀ * ‖e q‖)
    {b : V →L[ℝ] Q →L[ℝ] ℝ} (hbM : ∀ v : V, ∀ q : Q, |b v q| ≤ M * ‖v‖ * ‖q‖)
    {V_h : Submodule ℝ V} [CompleteSpace V_h]
    {M_h : Submodule ℝ Q} [Nontrivial M_h] [CompleteSpace (M_h.map e.toLinearMap)]
    (hm_h : 0 < m_h)
    (hinf_h : ∀ u_h : M_h, m_h * ‖e u_h.1‖ ≤ ‖(b.bilinearComp V_h.subtypeL M_h.subtypeL).flip u_h‖)
    (hnd_h : (b.flip.bilinearComp M_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate)
    {u u_h : Q} (hu_h : u_h ∈ M_h) (hgal : ∀ v_h ∈ V_h, b v_h u_h = b v_h u) :
    ∀ p_h ∈ M_h, ‖e (u - u_h)‖ ≤ c₀ * (M / m_h) * ‖e (u - p_h)‖ := by
  let eInv : Qh →L[ℝ] Q :=
    LinearMap.mkContinuous e.symm.toLinearMap c₀ fun y ↦ by
      simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using hcmp (e.symm y)
  let b_q : V →L[ℝ] Qh →L[ℝ] ℝ := (b.flip.comp eInv).flip
  have hb_q_apply (v : V) (y : Qh) : b_q v y = b v (e.symm y) := rfl
  let M_hq : Submodule ℝ Qh := M_h.map e.toLinearMap
  let b_hq : V_h →L[ℝ] M_hq →L[ℝ] ℝ := b_q.bilinearComp V_h.subtypeL M_hq.subtypeL
  have hbhq_infsup : b_hq.flip.SatisfiesInfSupWith m_h := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨hm_h, fun y_h ↦ ?_⟩
    rcases Submodule.mem_map.mp y_h.2 with ⟨u_h0, hu_h0, hy_eq⟩
    have hu_eq : (⟨u_h0, hu_h0⟩ : M_h).1 = e.symm y_h.1 := by
      have := congrArg e.symm hy_eq
      simpa using this
    have hnorm_eq : ‖y_h‖ = ‖e u_h0‖ := by
      change ‖y_h.1‖ = ‖(e : Q →ₗ[ℝ] Qh) u_h0‖
      rw [← hy_eq]
    have hdual_eq :
        ‖b_hq.flip y_h‖ = ‖(b.bilinearComp V_h.subtypeL M_h.subtypeL).flip ⟨u_h0, hu_h0⟩‖ := by
      congr 1
      ext v_h
      change b_q v_h.1 y_h.1 = b v_h.1 u_h0
      rw [hb_q_apply, ← hu_eq]
    rw [hnorm_eq, hdual_eq]
    exact hinf_h ⟨u_h0, hu_h0⟩
  let B_hq : Qh →L[ℝ] V →L[ℝ] ℝ := b_q.flip
  have hB_infsup : (B_hq.bilinearComp M_hq.subtypeL V_h.subtypeL).SatisfiesInfSupWith m_h :=
    hbhq_infsup
  have hB_nd : (B_hq.bilinearComp M_hq.subtypeL V_h.subtypeL).IsAdjointNondegenerate := by
    rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
    intro v_h hv_h
    rw [ContinuousLinearMap.isAdjointNondegenerate_iff] at hnd_h
    refine hnd_h v_h fun u_h0 ↦ ?_
    have hy_mem : e u_h0.1 ∈ M_hq := Submodule.mem_map_of_mem u_h0.2
    have h0 := hv_h ⟨e u_h0.1, hy_mem⟩
    change b_q v_h.1 (e u_h0.1) = 0 at h0
    simpa [hb_q_apply] using h0
  let T_h : Qh →L[ℝ] Qh := B_hq.petrovGalerkinProjector M_hq V_h hB_infsup hB_nd
  have hTu : T_h (e u) = e u_h := by
    symm
    refine B_hq.eq_petrovGalerkinProjector M_hq V_h hB_infsup hB_nd
      (Submodule.mem_map_of_mem hu_h) fun v_h hv_h ↦ ?_
    change b_q v_h (e u_h) = b_q v_h (e u)
    simpa [hb_q_apply] using hgal v_h hv_h
  have hT_bound (z : Qh) : ‖T_h z‖ ≤ (c₀ * M / m_h) * ‖z‖ := by
    have hM_q : 0 ≤ c₀ * M := mul_nonneg hc₀.le hM.le
    have hBbnd : ∀ y : Qh, ∀ v : V, |B_hq y v| ≤ (c₀ * M) * ‖y‖ * ‖v‖ := fun y v ↦ by
      change |b v (e.symm y)| ≤ (c₀ * M) * ‖y‖ * ‖v‖
      have hy : ‖e.symm y‖ ≤ c₀ * ‖y‖ := by
        simpa only [LinearEquiv.apply_symm_apply] using hcmp (e.symm y)
      calc |b v (e.symm y)| ≤ M * ‖v‖ * ‖e.symm y‖ := hbM v (e.symm y)
        _ ≤ M * ‖v‖ * (c₀ * ‖y‖) := by gcongr
        _ = (c₀ * M) * ‖y‖ * ‖v‖ := by ring
    exact B_hq.norm_petrovGalerkinProjector_le_of_bound M_hq V_h hM_q hBbnd hB_infsup hB_nd z
  have hT_idem (z : Qh) : T_h (T_h z) = T_h z :=
    B_hq.petrovGalerkinProjector_eq_self M_hq V_h hB_infsup hB_nd
      (B_hq.petrovGalerkinProjector_mem M_hq V_h hB_infsup hB_nd z)
  have h1C : 1 ≤ c₀ * M / m_h := by
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : M_h)
    have hne : e u₀.1 ≠ 0 := fun h0 ↦ hu₀ (Subtype.ext (e.injective (by simpa using h0)))
    have hpos : 0 < ‖e u₀.1‖ := norm_pos_iff.mpr hne
    have hmem : e u₀.1 ∈ M_hq := Submodule.mem_map_of_mem u₀.2
    have hle := hT_bound (e u₀.1)
    rw [B_hq.petrovGalerkinProjector_eq_self M_hq V_h hB_infsup hB_nd hmem] at hle
    exact le_of_mul_le_mul_right (by simpa [one_mul] using hle) hpos
  intro p_h hp_h
  have hTp : T_h (e p_h) = e p_h :=
    B_hq.petrovGalerkinProjector_eq_self M_hq V_h hB_infsup hB_nd (Submodule.mem_map_of_mem hp_h)
  have hdiff : e (u - u_h) = e (u - p_h) - T_h (e (u - p_h)) := by
    rw [map_sub, map_sub, map_sub, hTu, hTp]
    abel
  rw [hdiff, show c₀ * (M / m_h) = c₀ * M / m_h by ring]
  exact ContinuousLinearMap.norm_sub_apply_le_of_idempotent hT_idem h1C hT_bound (e (u - p_h))

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Repaired Petrov–Galerkin quasi-optimality with distinct inner-product norms** (`th:ap-PG` /
`eq:Approx-Disc`, L576–610): `Q` is equipped with continuous norm `‖·‖_*` and discrete-analysis
Hilbert norm `‖·‖_{*,h}` via `e : Q ≃ₗ[ℝ] Qh` satisfying `‖q‖ ≤ c₀ * ‖e q‖`. -/
theorem petrovGalerkin_error_estimate {Qh : Type*} [NormedAddCommGroup Qh] [InnerProductSpace ℝ Qh]
    (e : Q ≃ₗ[ℝ] Qh) {c₀ M m_h : ℝ} (hc₀ : 0 < c₀) (hM : 0 < M)
    (hcmp : ∀ q : Q, ‖q‖ ≤ c₀ * ‖e q‖)
    {b : V →L[ℝ] Q →L[ℝ] ℝ} (hbM : ∀ v : V, ∀ q : Q, |b v q| ≤ M * ‖v‖ * ‖q‖)
    {V_h : Submodule ℝ V} [CompleteSpace V_h]
    {M_h : Submodule ℝ Q} [Nontrivial M_h]
    (hMh_complete : CompleteSpace (M_h.map e.toLinearMap))
    (hm_h : 0 < m_h)
    (hinf_h : ∀ u_h : M_h, m_h * ‖e u_h.1‖ ≤ ‖(b.bilinearComp V_h.subtypeL M_h.subtypeL).flip u_h‖)
    (hnd_h : (b.flip.bilinearComp M_h.subtypeL V_h.subtypeL).IsAdjointNondegenerate)
    {u u_h : Q} (hu_h : u_h ∈ M_h) (hgal : ∀ v_h ∈ V_h, b v_h u_h = b v_h u) :
    ∀ p_h ∈ M_h, ‖e (u - u_h)‖ ≤ c₀ * (M / m_h) * ‖e (u - p_h)‖ :=
  petrovGalerkin_error_estimate_aux e hc₀ hM hcmp hbM hm_h hinf_h hnd_h hu_h hgal

private theorem spls_error_estimate_of_bilin_aux {aV : V →L[ℝ] V →L[ℝ] ℝ}
    {aQ : Q →L[ℝ] Q →L[ℝ] ℝ} {αV αQ M m_h : ℝ} (hαV : 0 < αV) (hαQ : 0 < αQ)
    (hM : 0 < M) (hm_h : 0 < m_h)
    (haV_symm : ∀ x y, aV x y = aV y x) (haV_coer : ∀ x, αV * ‖x‖ ^ 2 ≤ aV x x)
    (haQ_symm : ∀ x y, aQ x y = aQ y x) (haQ_coer : ∀ x, αQ * ‖x‖ ^ 2 ≤ aQ x x)
    {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (hbM : ∀ v q, |b v q| ≤ M * Real.sqrt (aV v v) * Real.sqrt (aQ q q))
    {V_h : Submodule ℝ V} {M_h : Submodule ℝ Q} [Nontrivial M_h]
    (hVh_closed : IsClosed (V_h : Set V)) (hMh_closed : IsClosed (M_h : Set Q))
    (hinf_h : ∀ u_h ∈ M_h, ∀ C : ℝ, 0 ≤ C →
      (∀ v_h ∈ V_h, |b v_h u_h| ≤ C * Real.sqrt (aV v_h v_h)) →
      m_h * Real.sqrt (aQ u_h u_h) ≤ C)
    {F : StrongDual ℝ V} {u : Q} (hu : ∀ v : V, b v u = F v)
    {w_h : V} (hw_mem : w_h ∈ V_h) {u_h : Q} (hu_mem : u_h ∈ M_h)
    (hw_eq : ∀ v_h ∈ V_h, aV w_h v_h + b v_h u_h = F v_h)
    (hu_eq : ∀ q_h ∈ M_h, b w_h q_h = 0) :
    (1 / M) * Real.sqrt (aV w_h w_h) ≤ Real.sqrt (aQ (u - u_h) (u - u_h)) ∧
      ∀ q_h ∈ M_h,
        Real.sqrt (aQ (u - u_h) (u - u_h)) ≤ (M / m_h) * Real.sqrt (aQ (u - q_h) (u - q_h)) := by
  let eV := equivFormCLE (a := aV) (ha_symm := haV_symm) (hα := hαV) (ha_coer := haV_coer)
  let eQ := equivFormCLE (a := aQ) (ha_symm := haQ_symm) (hα := hαQ) (ha_coer := haQ_coer)
  have hnormV (v : V) : ‖eV v‖ = Real.sqrt (aV v v) := equivForm_norm_eq (eV v)
  have hnormQ (q : Q) : ‖eQ q‖ = Real.sqrt (aQ q q) := equivForm_norm_eq (eQ q)
  let b' := b.bilinearComp eV.symm.toContinuousLinearMap eQ.symm.toContinuousLinearMap
  let F' := F.comp eV.symm.toContinuousLinearMap
  let V_h' := V_h.map eV.toLinearMap
  let M_h' := M_h.map eQ.toLinearMap
  have hVh'_closed : IsClosed (V_h' : Set (EquivFormCarrier aV haV_symm hαV haV_coer)) := by
    have heq : (V_h' : Set (EquivFormCarrier aV haV_symm hαV haV_coer)) =
        eV.symm ⁻¹' (V_h : Set V) := by
      ext y
      simp only [SetLike.mem_coe, Set.mem_preimage, V_h', Submodule.mem_map,
        LinearEquiv.coe_coe]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
        fun hy ↦ ⟨eV.symm y, hy, eV.apply_symm_apply y⟩⟩
    rw [heq]
    exact hVh_closed.preimage eV.symm.continuous
  have hMh'_closed : IsClosed (M_h' : Set (EquivFormCarrier aQ haQ_symm hαQ haQ_coer)) := by
    have heq : (M_h' : Set (EquivFormCarrier aQ haQ_symm hαQ haQ_coer)) =
        eQ.symm ⁻¹' (M_h : Set Q) := by
      ext y
      simp only [SetLike.mem_coe, Set.mem_preimage, M_h', Submodule.mem_map,
        LinearEquiv.coe_coe]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
        fun hy ↦ ⟨eQ.symm y, hy, eQ.apply_symm_apply y⟩⟩
    rw [heq]
    exact hMh_closed.preimage eQ.symm.continuous
  have hNontriv : Nontrivial M_h' := by
    obtain ⟨q₀, hq₀⟩ := exists_ne (0 : M_h)
    exact ⟨⟨⟨eQ q₀.1, Submodule.mem_map_of_mem q₀.2⟩, 0, fun h ↦
      hq₀ (Subtype.ext (eQ.injective (by simpa using congrArg Subtype.val h)))⟩⟩
  have hb'M (v' : EquivFormCarrier aV haV_symm hαV haV_coer)
      (q' : EquivFormCarrier aQ haQ_symm hαQ haQ_coer) : |b' v' q'| ≤ M * ‖v'‖ * ‖q'‖ := by
    change |b (eV.symm v') (eQ.symm q')| ≤ M * ‖v'‖ * ‖q'‖
    simpa only [← hnormV (eV.symm v'), ← hnormQ (eQ.symm q'), eV.apply_symm_apply,
      eQ.apply_symm_apply] using hbM (eV.symm v') (eQ.symm q')
  have hbh' : (b'.bilinearComp V_h'.subtypeL M_h'.subtypeL).flip.SatisfiesInfSupWith m_h := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨hm_h, fun q_h' ↦ ?_⟩
    rcases Submodule.mem_map.mp q_h'.2 with ⟨q_h, hq_h, hq_eq⟩
    have hq_norm : ‖q_h'‖ = Real.sqrt (aQ q_h q_h) := by
      change ‖q_h'.1‖ = Real.sqrt (aQ q_h q_h)
      rw [← hq_eq]
      exact hnormQ q_h
    rw [hq_norm]
    refine hinf_h q_h hq_h ‖(b'.bilinearComp V_h'.subtypeL M_h'.subtypeL).flip q_h'‖
      (ContinuousLinearMap.opNorm_nonneg _) fun v_h hv_h ↦ ?_
    have hv_norm : ‖(⟨eV v_h, Submodule.mem_map_of_mem hv_h⟩ : V_h')‖ = Real.sqrt (aV v_h v_h) := by
      change ‖eV v_h‖ = Real.sqrt (aV v_h v_h)
      exact hnormV v_h
    have hle := ((b'.bilinearComp V_h'.subtypeL M_h'.subtypeL).flip q_h').le_opNorm
      ⟨eV v_h, Submodule.mem_map_of_mem hv_h⟩
    rw [hv_norm, Real.norm_eq_abs] at hle
    simpa [b', ← hq_eq] using hle
  have hres := @spls_error_estimate
    (EquivFormCarrier aV haV_symm hαV haV_coer)
    (EquivFormCarrier aQ haQ_symm hαQ haQ_coer)
    _ _ _ _ b' M m_h hM hb'M V_h' hVh'_closed.completeSpace_coe M_h'
    hMh'_closed.completeSpace_coe hNontriv hbh' F' (eQ u)
    (fun v' ↦ by simpa [b', F'] using hu (eV.symm v'))
    ⟨eV w_h, Submodule.mem_map_of_mem hw_mem⟩
    ⟨eQ u_h, Submodule.mem_map_of_mem hu_mem⟩
    (fun v_h' ↦ by
      rcases Submodule.mem_map.mp v_h'.2 with ⟨v_h, hv_h, hv_eq⟩
      change ⟪eV w_h, v_h'.1⟫_ℝ + b' v_h'.1 (eQ u_h) = F' v_h'.1
      rw [← hv_eq, equivForm_inner_eq]
      have h1 := hw_eq v_h hv_h
      change aV w_h v_h + b v_h u_h = F v_h at h1
      exact h1)
    (fun q_h' ↦ by
      rcases Submodule.mem_map.mp q_h'.2 with ⟨q_h, hq_h, hq_eq⟩
      change b' (eV w_h) q_h'.1 = 0
      rw [← hq_eq]
      have h2 := hu_eq q_h hq_h
      change b w_h q_h = 0 at h2
      exact h2)
  refine ⟨?_, fun q_h hq_h ↦ ?_⟩
  · rw [← hnormV w_h, ← hnormQ (u - u_h), map_sub]
    exact hres.1
  · rw [← hnormQ (u - u_h), ← hnormQ (u - q_h), map_sub, map_sub]
    exact hres.2 (eQ q_h) (Submodule.mem_map_of_mem hq_h)

/-- **Same-carrier inner-product version of `spls_error_estimate`** (`th:sharpEE`, L570–571),
taking symmetric coercive continuous bilinear forms `aV` on `V` and `aQ` on `Q` inducing
`‖v‖_V = √(aV v v)` and `‖q‖_Q = √(aQ q q)`. -/
theorem spls_error_estimate_of_bilin {aV : V →L[ℝ] V →L[ℝ] ℝ} {aQ : Q →L[ℝ] Q →L[ℝ] ℝ}
    {αV αQ M m_h : ℝ} (hαV : 0 < αV) (hαQ : 0 < αQ) (hM : 0 < M) (hm_h : 0 < m_h)
    (haV_symm : ∀ x y, aV x y = aV y x) (haV_coer : ∀ x, αV * ‖x‖ ^ 2 ≤ aV x x)
    (haQ_symm : ∀ x y, aQ x y = aQ y x) (haQ_coer : ∀ x, αQ * ‖x‖ ^ 2 ≤ aQ x x)
    {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (hbM : ∀ v q, |b v q| ≤ M * Real.sqrt (aV v v) * Real.sqrt (aQ q q))
    {V_h : Submodule ℝ V} {M_h : Submodule ℝ Q} [Nontrivial M_h]
    (hVh_closed : IsClosed (V_h : Set V)) (hMh_closed : IsClosed (M_h : Set Q))
    (hinf_h : ∀ u_h ∈ M_h, ∀ C : ℝ, 0 ≤ C →
      (∀ v_h ∈ V_h, |b v_h u_h| ≤ C * Real.sqrt (aV v_h v_h)) →
      m_h * Real.sqrt (aQ u_h u_h) ≤ C)
    {F : StrongDual ℝ V} {u : Q} (hu : ∀ v : V, b v u = F v)
    {w_h : V} (hw_mem : w_h ∈ V_h) {u_h : Q} (hu_mem : u_h ∈ M_h)
    (hw_eq : ∀ v_h ∈ V_h, aV w_h v_h + b v_h u_h = F v_h)
    (hu_eq : ∀ q_h ∈ M_h, b w_h q_h = 0) :
    (1 / M) * Real.sqrt (aV w_h w_h) ≤ Real.sqrt (aQ (u - u_h) (u - u_h)) ∧
      ∀ q_h ∈ M_h,
        Real.sqrt (aQ (u - u_h) (u - u_h)) ≤ (M / m_h) * Real.sqrt (aQ (u - q_h) (u - q_h)) :=
  spls_error_estimate_of_bilin_aux hαV hαQ hM hm_h haV_symm haV_coer haQ_symm haQ_coer hbM
    hVh_closed hMh_closed hinf_h hu hw_mem hu_mem hw_eq hu_eq

/-- **Same-carrier inner-product version of `petrovGalerkin_error_estimate`** (`th:ap-PG`,
L576–610): `Q` is equipped with symmetric coercive bilinear forms `aQ` (for `‖·‖_*`) and `aQh`
(for `‖·‖_{*,h}`), and `V` with `aV` (for `|·|_V`). -/
theorem petrovGalerkin_error_estimate_of_bilin
    {aV : V →L[ℝ] V →L[ℝ] ℝ} {aQ aQh : Q →L[ℝ] Q →L[ℝ] ℝ}
    {αV αQ αQh c₀ M m_h : ℝ} (hαV : 0 < αV) (hαQ : 0 < αQ) (hαQh : 0 < αQh)
    (hc₀ : 0 < c₀) (hM : 0 < M) (hm_h : 0 < m_h)
    (haV_symm : ∀ x y, aV x y = aV y x) (haV_coer : ∀ x, αV * ‖x‖ ^ 2 ≤ aV x x)
    (haQ_symm : ∀ x y, aQ x y = aQ y x) (haQ_coer : ∀ x, αQ * ‖x‖ ^ 2 ≤ aQ x x)
    (haQh_symm : ∀ x y, aQh x y = aQh y x) (haQh_coer : ∀ x, αQh * ‖x‖ ^ 2 ≤ aQh x x)
    (hcmp : ∀ q : Q, Real.sqrt (aQ q q) ≤ c₀ * Real.sqrt (aQh q q))
    {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (hbM : ∀ v q, |b v q| ≤ M * Real.sqrt (aV v v) * Real.sqrt (aQ q q))
    {V_h : Submodule ℝ V} {M_h : Submodule ℝ Q} [Nontrivial M_h]
    (hVh_closed : IsClosed (V_h : Set V)) (hMh_closed : IsClosed (M_h : Set Q))
    (hinf_h : ∀ u_h ∈ M_h, ∀ C : ℝ, 0 ≤ C →
      (∀ v_h ∈ V_h, |b v_h u_h| ≤ C * Real.sqrt (aV v_h v_h)) →
      m_h * Real.sqrt (aQh u_h u_h) ≤ C)
    (hnd_h : ∀ v_h ∈ V_h, (∀ u_h ∈ M_h, b v_h u_h = 0) → v_h = 0)
    {u u_h : Q} (hu_h : u_h ∈ M_h) (hgal : ∀ v_h ∈ V_h, b v_h u_h = b v_h u) :
    ∀ p_h ∈ M_h,
      Real.sqrt (aQh (u - u_h) (u - u_h)) ≤
        c₀ * (M / m_h) * Real.sqrt (aQh (u - p_h) (u - p_h)) := by
  let eV := equivFormCLE (a := aV) (ha_symm := haV_symm) (hα := hαV) (ha_coer := haV_coer)
  let eQ := equivFormCLE (a := aQ) (ha_symm := haQ_symm) (hα := hαQ) (ha_coer := haQ_coer)
  let eQh := equivFormCLE (a := aQh) (ha_symm := haQh_symm) (hα := hαQh) (ha_coer := haQh_coer)
  let e : EquivFormCarrier aQ haQ_symm hαQ haQ_coer ≃ₗ[ℝ]
      EquivFormCarrier aQh haQh_symm hαQh haQh_coer :=
    eQ.symm.toLinearEquiv.trans eQh.toLinearEquiv
  have hnormV (v : V) : ‖eV v‖ = Real.sqrt (aV v v) := equivForm_norm_eq (eV v)
  have hnormQ (q : Q) : ‖eQ q‖ = Real.sqrt (aQ q q) := equivForm_norm_eq (eQ q)
  have hnormQh (q : Q) : ‖eQh q‖ = Real.sqrt (aQh q q) := equivForm_norm_eq (eQh q)
  have he_apply (q : Q) : e (eQ q) = eQh q := by simp [e]
  let b' := b.bilinearComp eV.symm.toContinuousLinearMap eQ.symm.toContinuousLinearMap
  let V_h' := V_h.map eV.toLinearMap
  let M_h' := M_h.map eQ.toLinearMap
  have hVh'_closed : IsClosed (V_h' : Set (EquivFormCarrier aV haV_symm hαV haV_coer)) := by
    have heq : (V_h' : Set (EquivFormCarrier aV haV_symm hαV haV_coer)) =
        eV.symm ⁻¹' (V_h : Set V) := by
      ext y
      simp only [SetLike.mem_coe, Set.mem_preimage, V_h', Submodule.mem_map,
        LinearEquiv.coe_coe]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
        fun hy ↦ ⟨eV.symm y, hy, eV.apply_symm_apply y⟩⟩
    rw [heq]
    exact hVh_closed.preimage eV.symm.continuous
  have hMh'_map_closed : IsClosed ((M_h'.map e.toLinearMap :
      Submodule ℝ (EquivFormCarrier aQh haQh_symm hαQh haQh_coer)) :
      Set (EquivFormCarrier aQh haQh_symm hαQh haQh_coer)) := by
    have heq : ((M_h'.map e.toLinearMap :
        Submodule ℝ (EquivFormCarrier aQh haQh_symm hαQh haQh_coer)) :
        Set (EquivFormCarrier aQh haQh_symm hαQh haQh_coer)) =
        eQh.symm ⁻¹' (M_h : Set Q) := by
      ext y
      simp only [SetLike.mem_coe, Set.mem_preimage, M_h', Submodule.mem_map,
        LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        simpa [e] using hq
      · intro hy
        refine ⟨eQ (eQh.symm y), ⟨eQh.symm y, hy, rfl⟩, ?_⟩
        simp [e]
    rw [heq]
    exact hMh_closed.preimage eQh.symm.continuous
  have hNontriv : Nontrivial M_h' := by
    obtain ⟨q₀, hq₀⟩ := exists_ne (0 : M_h)
    exact ⟨⟨⟨eQ q₀.1, Submodule.mem_map_of_mem q₀.2⟩, 0, fun h ↦
      hq₀ (Subtype.ext (eQ.injective (by simpa using congrArg Subtype.val h)))⟩⟩
  have hcmp' (q' : EquivFormCarrier aQ haQ_symm hαQ haQ_coer) : ‖q'‖ ≤ c₀ * ‖e q'‖ := by
    have hq' : q' = eQ (eQ.symm q') := (eQ.apply_symm_apply q').symm
    rw [hq', he_apply, hnormQ, hnormQh]
    exact hcmp (eQ.symm q')
  have hb'M (v' : EquivFormCarrier aV haV_symm hαV haV_coer)
      (q' : EquivFormCarrier aQ haQ_symm hαQ haQ_coer) : |b' v' q'| ≤ M * ‖v'‖ * ‖q'‖ := by
    change |b (eV.symm v') (eQ.symm q')| ≤ M * ‖v'‖ * ‖q'‖
    simpa only [← hnormV (eV.symm v'), ← hnormQ (eQ.symm q'), eV.apply_symm_apply,
      eQ.apply_symm_apply] using hbM (eV.symm v') (eQ.symm q')
  have hinf' : ∀ u_h' : M_h',
      m_h * ‖e u_h'.1‖ ≤ ‖(b'.bilinearComp V_h'.subtypeL M_h'.subtypeL).flip u_h'‖ := by
    intro u_h'
    rcases Submodule.mem_map.mp u_h'.2 with ⟨u_h0, hu_h0, hu_eq⟩
    rw [← hu_eq]
    change m_h * ‖e (eQ u_h0)‖ ≤ _
    rw [he_apply, hnormQh]
    refine hinf_h u_h0 hu_h0 ‖(b'.bilinearComp V_h'.subtypeL M_h'.subtypeL).flip u_h'‖
      (ContinuousLinearMap.opNorm_nonneg _) fun v_h hv_h ↦ ?_
    have hv_norm : ‖(⟨eV v_h, Submodule.mem_map_of_mem hv_h⟩ : V_h')‖ = Real.sqrt (aV v_h v_h) := by
      change ‖eV v_h‖ = Real.sqrt (aV v_h v_h)
      exact hnormV v_h
    have hle := ((b'.bilinearComp V_h'.subtypeL M_h'.subtypeL).flip u_h').le_opNorm
      ⟨eV v_h, Submodule.mem_map_of_mem hv_h⟩
    rw [hv_norm, Real.norm_eq_abs] at hle
    simpa [b', ← hu_eq] using hle
  have hnd' : (b'.flip.bilinearComp M_h'.subtypeL V_h'.subtypeL).IsAdjointNondegenerate := by
    rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
    intro v_h' hv_h'
    rcases Submodule.mem_map.mp v_h'.2 with ⟨v_h, hv_h, hv_eq⟩
    apply Subtype.ext
    rw [← hv_eq]
    have hv0 : v_h = 0 := hnd_h v_h hv_h fun u_h0 hu_h0 ↦ by
      have h0 := hv_h' ⟨eQ u_h0, Submodule.mem_map_of_mem hu_h0⟩
      change b' v_h'.1 (eQ u_h0) = 0 at h0
      simpa [b', ← hv_eq] using h0
    simp [hv0]
  have hres := @petrovGalerkin_error_estimate_aux
    (EquivFormCarrier aV haV_symm hαV haV_coer)
    (EquivFormCarrier aQ haQ_symm hαQ haQ_coer)
    _ _ _ _
    (EquivFormCarrier aQh haQh_symm hαQh haQh_coer)
    _ _ e c₀ M m_h hc₀ hM hcmp' b' hb'M V_h' hVh'_closed.completeSpace_coe M_h'
    hNontriv hMh'_map_closed.completeSpace_coe hm_h hinf' hnd' (eQ u) (eQ u_h)
    (Submodule.mem_map_of_mem hu_h)
    (fun v_h' hv_h' ↦ by
      rcases Submodule.mem_map.mp hv_h' with ⟨v_h, hv_h, hv_eq⟩
      change b' v_h' (eQ u_h) = b' v_h' (eQ u)
      rw [← hv_eq]
      simpa [b'] using hgal v_h hv_h)
  intro p_h hp_h
  have h1 := hres (eQ p_h) (Submodule.mem_map_of_mem hp_h)
  rw [← map_sub, he_apply, hnormQh] at h1
  exact h1

end DiscreteSPLS

end Papers.arxiv_2402_03314

end
