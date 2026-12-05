module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_2410_08322.DecouplingLemma
public import Papers.arxiv_2410_08322.HolevoBound
public import Papers.arxiv_2410_08322.QuantumDefs
public import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Post-Measurement Conditional States and Separable Approximations

Post-measurement conditional state infrastructure and globally separable product-state
approximations for local product POVMs `M : Ω → Matrix S S ℂ` acting on multipartite quantum
states `ρ : Matrix (V → S) (V → S) ℂ` in `arXiv:2410.08322v1`, proved under standard Lean axioms.

## Main declarations

- `extendSite`, `extendSiteEquiv`: outcome extension from `C : Finset V` to `insert j C`.
- `povmSubsetOp`, `povmSqrtOp`: subset product POVM effects and their canonical matrix square
  roots acting as identity outside `C`.
- `singleSiteRdm`: single-site reduced density matrix at site `i : V`, compatible with
  `Matrix.marginal`, `subsetRdm`, and `twoSiteRdm`.
- `condProbC`, `postMeasUnnorm`: Born-rule subset outcome distribution and symmetric positive
  semidefinite unnormalized post-measurement state `povmSqrtOp M C y * ρ * povmSqrtOp M C y`.
- `condSiteState`, `condTwoSiteState`: normalized conditional single-site and two-site reduced
  states (defaulting to maximally mixed / product marginals on measured sites or zero-probability
  outcomes), together with partial-trace consistency (`partialTraceRight_condTwoSiteState`,
  `partialTraceLeft_condTwoSiteState`).
- `sepApproxState`, `sepApproxState_isSeparableState`,
  `schattenNorm_one_twoSiteRdm_sub_sepApproxState_le`: globally separable post-measurement
  approximating state and trace-norm two-site approximation bound.

## Source correspondence

- `FermionicDeFinetti.tex`, Appendix B.1–B.3 (`sec:spin_star`, proof of `thm:gen_distinguish_psa`,
  `sec:Special case: complete bipartite graphs`, lines 1130–1171, 1228–1275, 1398–1437) in
  `arXiv:2410.08322v1`.

## Formalization notes

None.
-/

public section
noncomputable section

open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators

namespace Papers.arxiv_2410_08322

/-! ### 1. Matrix Trace Duality Helpers and Outcome Extensions -/

private lemma trace_mul_im_eq_zero_of_isHermitian {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

private lemma trace_mul_eq_ofReal_re_of_isHermitian {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = (Complex.re (A * B).trace : ℂ) :=
  Complex.ext rfl (by simp [trace_mul_im_eq_zero_of_isHermitian hA hB])

private lemma matrix_eq_of_forall_trace_mul_eq {n : Type*} [Fintype n]
    {M₁ M₂ : Matrix n n ℂ} (h : ∀ X : Matrix n n ℂ, (M₁ * X).trace = (M₂ * X).trace) :
    M₁ = M₂ := by
  classical
  ext i j
  let X : Matrix n n ℂ := Matrix.of fun a b ↦ if a = j ∧ b = i then 1 else 0
  have heval (M : Matrix n n ℂ) : (M * X).trace = M i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, X]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
    · intro a _ ha; simp [ha]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  rw [← heval M₁, ← heval M₂, h X]

private lemma kronecker_matrix_eq_of_forall_trace_mul_eq {S : Type*} [Fintype S]
    {T₁ T₂ : Matrix (S × S) (S × S) ℂ}
    (h : ∀ E₁ E₂ : Matrix S S ℂ, ((E₁ ⊗ₖ E₂) * T₁).trace = ((E₁ ⊗ₖ E₂) * T₂).trace) :
    T₁ = T₂ := by
  classical
  ext p q
  let E₁ : Matrix S S ℂ := Matrix.of fun a b ↦ if a = q.1 ∧ b = p.1 then 1 else 0
  let E₂ : Matrix S S ℂ := Matrix.of fun a b ↦ if a = q.2 ∧ b = p.2 then 1 else 0
  have heval (T : Matrix (S × S) (S × S) ℂ) : ((E₁ ⊗ₖ E₂) * T).trace = T p q := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.of_apply, E₁, E₂]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro s _ hs
        have hsp : ¬(s.1 = p.1 ∧ s.2 = p.2) := fun hh ↦ hs (Prod.ext hh.1 hh.2)
        by_cases h1 : s.1 = p.1
        · have h2 : s.2 ≠ p.2 := fun hh ↦ hsp ⟨h1, hh⟩; simp [h1, h2]
        · simp [h1]
      · exact fun hp ↦ (hp (Finset.mem_univ p)).elim
    · intro r _ hr
      have hrq : ¬(r.1 = q.1 ∧ r.2 = q.2) := fun hh ↦ hr (Prod.ext hh.1 hh.2)
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases h1 : r.1 = q.1
      · have h2 : r.2 ≠ q.2 := fun hh ↦ hrq ⟨h1, hh⟩; simp [h1, h2]
      · simp [h1]
    · exact fun hq ↦ (hq (Finset.mem_univ q)).elim
  rw [← heval T₁, ← heval T₂, h E₁ E₂]

/-- Extend an outcome assignment `y : C → Ω` on `C` by outcome `r` at site `j` to `insert j C`. -/
def extendSite {V Ω : Type*} [DecidableEq V] (j : V) (C : Finset V) (y : C → Ω) (r : Ω) :
    ↥(insert j C) → Ω :=
  fun v ↦ if hv : v.1 = j then r else y ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hv⟩
/-- Definitional expansion of `extendSite`. -/
theorem extendSite_def {V Ω : Type*} [DecidableEq V] (j : V) (C : Finset V) (y : C → Ω) (r : Ω) :
    extendSite j C y r =
      fun v ↦ if hv : v.1 = j then r else y ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hv⟩ := by
  unfold extendSite; rfl
/-- Evaluating `extendSite` at the newly inserted site `j` returns `r`. -/
@[simp] theorem extendSite_self {V Ω : Type*} [DecidableEq V] (j : V) (C : Finset V)
    (y : C → Ω) (r : Ω) (hj : j ∈ insert j C) :
    extendSite j C y r ⟨j, hj⟩ = r := by simp [extendSite]
/-- Evaluating `extendSite` at a site `v ≠ j` in `C` agrees with `y`. -/
theorem extendSite_of_ne {V Ω : Type*} [DecidableEq V] {j : V} {C : Finset V}
    (y : C → Ω) (r : Ω) {v : ↥(insert j C)} (hv : v.1 ≠ j) :
    extendSite j C y r v = y ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hv⟩ := by
  simp [extendSite, hv]

/-- Equivalence between `(C → Ω) × Ω` and `(↥(insert j C) → Ω)` when `j ∉ C`. -/
def extendSiteEquiv {V Ω : Type*} [DecidableEq V] {j : V} {C : Finset V} (hj : j ∉ C) :
    (C → Ω) × Ω ≃ (↥(insert j C) → Ω) where
  toFun p := extendSite j C p.1 p.2
  invFun y' :=
    (fun v ↦ y' ⟨v.1, Finset.mem_insert_of_mem v.2⟩, y' ⟨j, Finset.mem_insert_self j C⟩)
  left_inv p := Prod.ext
    (funext fun ⟨v, hv⟩ ↦ by simp [extendSite, show v ≠ j from fun h ↦ hj (h ▸ hv)]) (by simp)
  right_inv y' := funext fun ⟨v, _⟩ ↦ by
    by_cases hvj : v = j
    · subst hvj; simp
    · simp [extendSite, hvj]
/-- Forward evaluation of `extendSiteEquiv`. -/
@[simp] theorem extendSiteEquiv_apply {V Ω : Type*} [DecidableEq V] {j : V} {C : Finset V}
    (hj : j ∉ C) (p : (C → Ω) × Ω) :
    extendSiteEquiv hj p = extendSite j C p.1 p.2 := by rw [extendSiteEquiv]; rfl

/-! ### 2. Subset POVM Effects and Canonical Square Roots -/

/-- Product POVM effect on subset `C : Finset V` with outcome `y : C → Ω`, acting as identity
outside `C`. -/
def povmSubsetOp {V S Ω : Type*} [Fintype V] [DecidableEq V] [DecidableEq S]
    (M : Ω → Matrix S S ℂ) (C : Finset V) (y : C → Ω) : Matrix (V → S) (V → S) ℂ :=
  Matrix.piKronecker fun i ↦ if hi : i ∈ C then M (y ⟨i, hi⟩) else 1

/-- Definitional expansion of `povmSubsetOp`. -/
theorem povmSubsetOp_def {V S Ω : Type*} [Fintype V] [DecidableEq V] [DecidableEq S]
    (M : Ω → Matrix S S ℂ) (C : Finset V) (y : C → Ω) :
    povmSubsetOp M C y =
      Matrix.piKronecker fun i ↦ if hi : i ∈ C then M (y ⟨i, hi⟩) else 1 := by
  rw [povmSubsetOp]

/-- Entrywise evaluation of `povmSubsetOp`. -/
theorem povmSubsetOp_apply {V S Ω : Type*} [Fintype V] [DecidableEq V] [DecidableEq S]
    (M : Ω → Matrix S S ℂ) (C : Finset V) (y : C → Ω) (σ τ : V → S) :
    povmSubsetOp M C y σ τ =
      ∏ i : V, (if hi : i ∈ C then M (y ⟨i, hi⟩) else 1) (σ i) (τ i) := by
  rw [povmSubsetOp, Matrix.piKronecker_apply]

/-- On the empty conditioning set, `povmSubsetOp` is the identity matrix. -/
@[simp] theorem povmSubsetOp_empty {V S Ω : Type*} [Fintype V] [DecidableEq V] [DecidableEq S]
    (M : Ω → Matrix S S ℂ) (y : ↥(∅ : Finset V) → Ω) :
    povmSubsetOp M ∅ y = 1 := by
  simp [povmSubsetOp, Matrix.piKronecker_one]

/-- Each `povmSubsetOp` is positive semidefinite when every POVM effect is positive semidefinite. -/
theorem povmSubsetOp_posSemidef {V S Ω : Type*} [Fintype V] [DecidableEq V] [Finite S]
    [DecidableEq S] {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    (C : Finset V) (y : C → Ω) : (povmSubsetOp M C y).PosSemidef := by
  have := Fintype.ofFinite S
  rw [povmSubsetOp]
  refine Matrix.PosSemidef.piKronecker fun i ↦ ?_
  split_ifs
  · exact hM _
  · exact Matrix.PosSemidef.one

/-- Each `povmSubsetOp` is Hermitian when every POVM effect is Hermitian. -/
theorem povmSubsetOp_isHermitian {V S Ω : Type*} [Fintype V] [DecidableEq V] [DecidableEq S]
    {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).IsHermitian)
    (C : Finset V) (y : C → Ω) : (povmSubsetOp M C y).IsHermitian := by
  rw [povmSubsetOp]
  refine Matrix.IsHermitian.piKronecker fun i ↦ ?_
  split_ifs
  · exact hM _
  · exact Matrix.isHermitian_one

/-- Summing `povmSubsetOp M C y` over all outcomes `y : C → Ω` gives the identity matrix. -/
theorem sum_povmSubsetOp_eq_one {V S Ω : Type*} [Fintype V] [DecidableEq V] [DecidableEq S]
    [Fintype Ω] {M : Ω → Matrix S S ℂ} (hM : ∑ ω, M ω = 1)
    (C : Finset V) : ∑ y : C → Ω, povmSubsetOp M C y = 1 := by
  ext σ τ
  rw [Matrix.sum_apply]; simp_rw [povmSubsetOp_apply]
  have hterm (y : C → Ω) :
      (∏ i : V, (if hi : i ∈ C then M (y ⟨i, hi⟩) else 1) (σ i) (τ i)) =
        (∏ v : C, M (y v) (σ v.1) (τ v.1)) *
          (∏ v ∈ Cᶜ, (1 : Matrix S S ℂ) (σ v) (τ v)) := by
    rw [← Finset.prod_mul_prod_compl C]; congr 1
    · rw [← Finset.prod_coe_sort C]; exact Finset.prod_congr rfl fun v _ ↦ by simp [v.2]
    · exact Finset.prod_congr rfl fun v hv ↦ by simp [Finset.mem_compl.mp hv]
  simp_rw [hterm, ← Finset.sum_mul, ← Fintype.prod_sum (fun (v : C) (ω : Ω) ↦ M ω (σ v.1) (τ v.1))]
  have hC : (∏ v : C, ∑ ω : Ω, M ω (σ v.1) (τ v.1)) =
      ∏ v ∈ C, (1 : Matrix S S ℂ) (σ v) (τ v) := by
    rw [← Finset.prod_coe_sort C]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [← Matrix.sum_apply, hM]
  rw [hC, Finset.prod_mul_prod_compl C, ← Matrix.piKronecker_apply, Matrix.piKronecker_one]

/-- Product of local matrix square roots `CFC.sqrt (M (y i))` on `C : Finset V`, acting as
identity outside `C`. -/
def povmSqrtOp {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (M : Ω → Matrix S S ℂ) (C : Finset V) (y : C → Ω) : Matrix (V → S) (V → S) ℂ :=
  Matrix.piKronecker fun i ↦ if hi : i ∈ C then CFC.sqrt (M (y ⟨i, hi⟩)) else 1

/-- Definitional expansion of `povmSqrtOp`. -/
theorem povmSqrtOp_def {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (M : Ω → Matrix S S ℂ) (C : Finset V) (y : C → Ω) :
    povmSqrtOp M C y =
      Matrix.piKronecker fun i ↦ if hi : i ∈ C then CFC.sqrt (M (y ⟨i, hi⟩)) else 1 := by
  rw [povmSqrtOp]

/-- On the empty conditioning set, `povmSqrtOp` is the identity matrix. -/
@[simp] theorem povmSqrtOp_empty {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    [DecidableEq S] (M : Ω → Matrix S S ℂ) (y : ↥(∅ : Finset V) → Ω) :
    povmSqrtOp M ∅ y = 1 := by
  simp [povmSqrtOp, Matrix.piKronecker_one]

/-- Each `povmSqrtOp` is positive semidefinite. -/
theorem povmSqrtOp_posSemidef {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    [DecidableEq S] (M : Ω → Matrix S S ℂ) (C : Finset V) (y : C → Ω) :
    (povmSqrtOp M C y).PosSemidef := by
  rw [povmSqrtOp]
  refine Matrix.PosSemidef.piKronecker fun i ↦ ?_
  split_ifs
  · exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  · exact Matrix.PosSemidef.one

/-- Each `povmSqrtOp` is Hermitian. -/
theorem povmSqrtOp_isHermitian {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    [DecidableEq S] (M : Ω → Matrix S S ℂ) (C : Finset V) (y : C → Ω) :
    (povmSqrtOp M C y).IsHermitian :=
  (povmSqrtOp_posSemidef M C y).isHermitian

/-- Squaring `povmSqrtOp M C y` recovers `povmSubsetOp M C y` when every POVM effect is positive
semidefinite. -/
theorem povmSqrtOp_mul_self {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    [DecidableEq S] {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    (C : Finset V) (y : C → Ω) :
    povmSqrtOp M C y * povmSqrtOp M C y = povmSubsetOp M C y := by
  rw [povmSqrtOp, Matrix.piKronecker_mul, povmSubsetOp]
  congr 1; funext i
  split_ifs with hi
  · exact CFC.sqrt_mul_sqrt_self _ (hM _).nonneg
  · exact Matrix.mul_one 1

private lemma subsystemLift_eq_piKronecker {V S : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq S] (j : V) (A : Matrix S S ℂ) :
    Matrix.subsystemLift j A = Matrix.piKronecker (fun k ↦ if k = j then A else 1) := by
  ext σ τ; rw [Matrix.subsystemLift_apply, Matrix.piKronecker_apply]
  have hprod : (∏ k : V, (if k = j then A else (1 : Matrix S S ℂ)) (σ k) (τ k)) =
      A (σ j) (τ j) * ∏ k ∈ Finset.univ.erase j, (1 : Matrix S S ℂ) (σ k) (τ k) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp only [↓reduceIte]; congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  rw [hprod]
  by_cases h : ∀ k, k ≠ j → σ k = τ k
  · rw [ite_eq_left_iff.mpr fun hh ↦ absurd h hh,
      Finset.prod_eq_one fun k hk ↦ by
        rw [h k (Finset.mem_erase.mp hk).1, Matrix.one_apply_eq], mul_one]
  · push Not at h; obtain ⟨k, hkj, hne⟩ := h
    have hk0 : (1 : Matrix S S ℂ) (σ k) (τ k) = 0 := Matrix.one_apply_ne hne
    rw [ite_eq_right_iff.mpr fun hh ↦ absurd (hh k hkj) hne,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) hk0, mul_zero]

private lemma twoSiteLift_kronecker_eq_piKronecker {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] (A B : Matrix S S ℂ) (i j : V) (hij : i ≠ j) :
    twoSiteLift (A ⊗ₖ B) i j hij =
      Matrix.piKronecker (fun k ↦ if k = i then A else if k = j then B else 1) := by
  refine matrix_eq_of_forall_trace_mul_eq fun X ↦ ?_
  rw [twoSiteRdm_trace_mul_lift]
  let Rest := {v : V // v ∉ ({i, j} : Finset V)} → S
  let e : (S × S) × Rest ≃ (V → S) :=
    { toFun := fun ⟨p, ζ⟩ v ↦
        if h₁ : v = i then p.1 else if h₂ : v = j then p.2 else ζ ⟨v, by simp [h₁, h₂]⟩
      invFun := fun σ ↦ ((σ i, σ j), fun v ↦ σ v.1)
      left_inv := fun ⟨⟨a, b⟩, ζ⟩ ↦ Prod.ext (Prod.ext (by simp) (by simp [hij.symm]))
        (funext fun ⟨v, hv⟩ ↦ by
          have hv' : v ≠ i ∧ v ≠ j := by simpa [not_or] using hv
          simp [hv'.1, hv'.2])
      right_inv := fun σ ↦ funext fun v ↦ by
        by_cases h₁ : v = i
        · subst h₁; simp
        · by_cases h₂ : v = j
          · subst h₂; simp [h₁]
          · simp [h₁, h₂] }
  let P : Matrix (V → S) (V → S) ℂ :=
    Matrix.piKronecker (fun k ↦ if k = i then A else if k = j then B else 1)
  have hP_eval (p q : S × S) (ζ₁ ζ₂ : Rest) :
      P (e (p, ζ₁)) (e (q, ζ₂)) = if ζ₁ = ζ₂ then A p.1 q.1 * B p.2 q.2 else 0 := by
    dsimp only [P]; rw [Matrix.piKronecker_apply]
    have hsplit :
        (∏ k : V, (if k = i then A else if k = j then B else (1 : Matrix S S ℂ))
            (e (p, ζ₁) k) (e (q, ζ₂) k)) =
          A p.1 q.1 * B p.2 q.2 *
            ∏ k ∈ (Finset.univ.erase i).erase j,
              (1 : Matrix S S ℂ) (e (p, ζ₁) k) (e (q, ζ₂) k) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi_eval (r : S × S) (ζ : Rest) : e (r, ζ) i = r.1 := by simp [e]
      have hj_eval (r : S × S) (ζ : Rest) : e (r, ζ) j = r.2 := by simp [e, hij.symm]
      simp only [↓reduceIte, hi_eval, mul_assoc]; congr 1
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      simp only [hij.symm, ↓reduceIte, hj_eval]; congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hsplit]
    by_cases hζ : ζ₁ = ζ₂
    · subst hζ; simp only [↓reduceIte]
      rw [Finset.prod_eq_one fun k hk ↦ by
        have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
        have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have heq : e (p, ζ₁) k = e (q, ζ₁) k := by simp [e, hk1, hk2]
        change (1 : Matrix S S ℂ) (e (p, ζ₁) k) (e (q, ζ₁) k) = 1
        rw [heq]; exact Matrix.one_apply_eq (e (q, ζ₁) k), mul_one]
    · simp only [hζ, ↓reduceIte]
      obtain ⟨⟨k, hk⟩, hne⟩ := Function.ne_iff.mp hζ
      have hk' : k ≠ i ∧ k ≠ j := by simpa [not_or] using hk
      have hkmem : k ∈ (Finset.univ.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hk'.2, Finset.mem_erase.mpr ⟨hk'.1, Finset.mem_univ k⟩⟩
      have hne' : e (p, ζ₁) k ≠ e (q, ζ₂) k := by simpa [e, hk'.1, hk'.2] using hne
      have hek : (1 : Matrix S S ℂ) (e (p, ζ₁) k) (e (q, ζ₂) k) = 0 := Matrix.one_apply_ne hne'
      rw [Finset.prod_eq_zero hkmem hek, mul_zero]
  change ((A ⊗ₖ B) * twoSiteRdm X i j hij).trace = (P * X).trace
  symm
  calc (P * X).trace
      = ∑ σ : V → S, ∑ τ : V → S, P σ τ * X τ σ := by
          simp [Matrix.trace, Matrix.mul_apply]
    _ = ∑ a : (S × S) × Rest, ∑ b : (S × S) × Rest, P (e a) (e b) * X (e b) (e a) :=
          (Fintype.sum_equiv e (fun a ↦ ∑ b, P (e a) (e b) * X (e b) (e a))
            (fun σ ↦ ∑ τ, P σ τ * X τ σ) fun a ↦
              Fintype.sum_equiv e (fun b ↦ P (e a) (e b) * X (e b) (e a))
                (fun τ ↦ P (e a) τ * X τ (e a)) fun _ ↦ rfl).symm
    _ = ∑ p : S × S, ∑ ζ₁ : Rest, ∑ q : S × S, ∑ ζ₂ : Rest,
          (if ζ₁ = ζ₂ then A p.1 q.1 * B p.2 q.2 else 0) * X (e (q, ζ₂)) (e (p, ζ₁)) := by
          simp_rw [Fintype.sum_prod_type, hP_eval]
    _ = ∑ p : S × S, ∑ q : S × S, A p.1 q.1 * B p.2 q.2 *
          ∑ ζ₁ : Rest, X (e (q, ζ₁)) (e (p, ζ₁)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ζ₁ _ ↦ ?_
          rw [Finset.sum_eq_single ζ₁]
          · simp
          · intro ζ₂ _ hne; simp [Ne.symm hne]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
    _ = ((A ⊗ₖ B) * twoSiteRdm X i j hij).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [twoSiteRdm_apply]; rfl

/-- Multiplying `povmSubsetOp M C y` on the left by `Matrix.subsystemLift j (M r)` for `j ∉ C`
gives `povmSubsetOp M (insert j C) (extendSite j C y r)`. -/
theorem subsystemLift_mul_povmSubsetOp {V S Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] (M : Ω → Matrix S S ℂ) {C : Finset V} {j : V}
    (hj : j ∉ C) (y : C → Ω) (r : Ω) :
    Matrix.subsystemLift j (M r) * povmSubsetOp M C y =
      povmSubsetOp M (insert j C) (extendSite j C y r) := by
  rw [subsystemLift_eq_piKronecker, povmSubsetOp, Matrix.piKronecker_mul, povmSubsetOp]
  congr 1; funext k
  by_cases hkj : k = j
  · subst hkj; simp [hj]
  · by_cases hkC : k ∈ C
    · simp [hkj, hkC, extendSite]
    · simp [hkj, hkC]

/-- Multiplying `povmSubsetOp M C y` on the right by `Matrix.subsystemLift j (M r)` for `j ∉ C`
gives `povmSubsetOp M (insert j C) (extendSite j C y r)`. -/
theorem povmSubsetOp_mul_subsystemLift {V S Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] (M : Ω → Matrix S S ℂ) {C : Finset V} {j : V}
    (hj : j ∉ C) (y : C → Ω) (r : Ω) :
    povmSubsetOp M C y * Matrix.subsystemLift j (M r) =
      povmSubsetOp M (insert j C) (extendSite j C y r) := by
  rw [subsystemLift_eq_piKronecker, povmSubsetOp, Matrix.piKronecker_mul, povmSubsetOp]
  congr 1; funext k
  by_cases hkj : k = j
  · subst hkj; simp [hj]
  · by_cases hkC : k ∈ C
    · simp [hkj, hkC, extendSite]
    · simp [hkj, hkC]

/-- Multiplying `povmSubsetOp M C y` on the left by `twoSiteLift (M r₁ ⊗ₖ M r₂) i j hij` for
`i ∉ C, j ∉ C, i ≠ j` gives `povmSubsetOp` on `insert i (insert j C)`. -/
theorem twoSiteLift_kronecker_mul_povmSubsetOp {V S Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] (M : Ω → Matrix S S ℂ) {C : Finset V}
    {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) (y : C → Ω) (r₁ r₂ : Ω) :
    twoSiteLift (M r₁ ⊗ₖ M r₂) i j hij * povmSubsetOp M C y =
      povmSubsetOp M (insert i (insert j C))
        (extendSite i (insert j C) (extendSite j C y r₂) r₁) := by
  rw [twoSiteLift_kronecker_eq_piKronecker, povmSubsetOp, Matrix.piKronecker_mul, povmSubsetOp]
  congr 1; funext k
  by_cases hki : k = i
  · subst hki; simp [hi, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm, hj, extendSite]
    · by_cases hkC : k ∈ C
      · simp [hki, hkj, hkC, extendSite]
      · simp [hki, hkj, hkC]

/-- Multiplying `povmSubsetOp M C y` on the right by `twoSiteLift (M r₁ ⊗ₖ M r₂) i j hij` for
`i ∉ C, j ∉ C, i ≠ j` gives `povmSubsetOp` on `insert i (insert j C)`. -/
theorem povmSubsetOp_mul_twoSiteLift_kronecker {V S Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] (M : Ω → Matrix S S ℂ) {C : Finset V}
    {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) (y : C → Ω) (r₁ r₂ : Ω) :
    povmSubsetOp M C y * twoSiteLift (M r₁ ⊗ₖ M r₂) i j hij =
      povmSubsetOp M (insert i (insert j C))
        (extendSite i (insert j C) (extendSite j C y r₂) r₁) := by
  rw [twoSiteLift_kronecker_eq_piKronecker, povmSubsetOp, Matrix.piKronecker_mul, povmSubsetOp]
  congr 1; funext k
  by_cases hki : k = i
  · subst hki; simp [hi, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm, hj, extendSite]
    · by_cases hkC : k ∈ C
      · simp [hki, hkj, hkC, extendSite]
      · simp [hki, hkj, hkC]

/-- Summing `povmSubsetOp M (insert j C) (extendSite j C y r)` over `r : Ω` yields
`povmSubsetOp M C y`. -/
theorem sum_extendSite_povmSubsetOp {V S Ω : Type*} [Fintype V] [DecidableEq V]
    [Finite S] [DecidableEq S] [Fintype Ω] {M : Ω → Matrix S S ℂ} (hM : ∑ ω, M ω = 1)
    {C : Finset V} {j : V} (hj : j ∉ C) (y : C → Ω) :
    ∑ r : Ω, povmSubsetOp M (insert j C) (extendSite j C y r) = povmSubsetOp M C y := by
  have := Fintype.ofFinite S
  simp_rw [← subsystemLift_mul_povmSubsetOp M hj y, ← Finset.sum_mul]
  have hsum : ∑ r : Ω, Matrix.subsystemLift j (M r) =
      (1 : Matrix (V → S) (V → S) ℂ) := by
    rw [← Matrix.subsystemLift_one j, ← hM]
    ext σ τ; rw [Matrix.sum_apply]; simp only [Matrix.subsystemLift_apply]
    by_cases h : ∀ k, k ≠ j → σ k = τ k
    · rw [ite_eq_left_iff.mpr fun hh ↦ absurd h hh, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun r _ ↦ ite_eq_left_iff.mpr fun hh ↦ absurd h hh
    · simp [h]
  rw [hsum, Matrix.one_mul]

/-- Summing `Matrix.piKronecker (fun i ↦ M (x i))` over all `x : V → Ω` restricting to `y` on `C`
yields `povmSubsetOp M C y`. -/
theorem sum_ite_proj_piKronecker_eq_povmSubsetOp {V S Ω : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq S] [Fintype Ω] [DecidableEq Ω]
    {M : Ω → Matrix S S ℂ} (hM : ∑ ω, M ω = 1) (C : Finset V) (y : C → Ω) :
    ∑ x : V → Ω, (if proj C x = y then Matrix.piKronecker (fun i ↦ M (x i)) else 0) =
      povmSubsetOp M C y := by
  let e : (C → Ω) × ({v : V // v ∉ C} → Ω) ≃ (V → Ω) :=
    { toFun := fun p v ↦ if hv : v ∈ C then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
      invFun := fun x ↦ (proj C x, fun v ↦ x v.1)
      left_inv := fun ⟨y', z⟩ ↦ Prod.ext
        (funext fun ⟨v, hv⟩ ↦ by simp [hv]) (funext fun ⟨v, hv⟩ ↦ by simp [hv])
      right_inv := fun x ↦ funext fun v ↦ by by_cases hv : v ∈ C <;> simp [hv] }
  rw [← Fintype.sum_equiv e (fun p ↦ if proj C (e p) = y then
      Matrix.piKronecker (fun i ↦ M (e p i)) else 0)
    (fun x ↦ if proj C x = y then Matrix.piKronecker (fun i ↦ M (x i)) else 0) fun _ ↦ rfl]
  have hproj (y' : C → Ω) (z : {v : V // v ∉ C} → Ω) : proj C (e (y', z)) = y' :=
    funext fun ⟨v, hv⟩ ↦ by simp [e, hv]
  rw [Fintype.sum_prod_type]
  simp_rw [hproj]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    ext σ τ; rw [Matrix.sum_apply, povmSubsetOp_apply]
    simp_rw [Matrix.piKronecker_apply]
    have hterm (z : {v : V // v ∉ C} → Ω) :
        (∏ i : V, M (e (y, z) i) (σ i) (τ i)) =
          (∏ v : C, M (y v) (σ v.1) (τ v.1)) *
            (∏ v : {v : V // v ∉ C}, M (z v) (σ v.1) (τ v.1)) := by
      rw [← Finset.prod_mul_prod_compl C]; congr 1
      · rw [← Finset.prod_coe_sort C]; exact Finset.prod_congr rfl fun v _ ↦ by simp [e, v.2]
      · rw [← Finset.prod_coe_sort Cᶜ]
        refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl) _ _ fun v ↦ ?_
        have hv : v.1 ∉ C := Finset.mem_compl.mp v.2
        change M (if hv' : v.1 ∈ C then y ⟨v.1, hv'⟩ else z ⟨v.1, hv'⟩) (σ v.1) (τ v.1) = _
        simp only [hv, ↓reduceDIte]; rfl
    simp_rw [hterm, ← Finset.mul_sum,
      ← Fintype.prod_sum (fun (v : {v : V // v ∉ C}) (ω : Ω) ↦ M ω (σ v.1) (τ v.1))]
    have hCc : (∏ v : {v : V // v ∉ C}, ∑ ω : Ω, M ω (σ v.1) (τ v.1)) =
        ∏ v ∈ Cᶜ, (1 : Matrix S S ℂ) (σ v) (τ v) := by
      rw [← Finset.prod_coe_sort Cᶜ]
      exact (Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl) _ _ fun v ↦ by
        rw [← Matrix.sum_apply, hM]; rfl).symm
    rw [hCc, ← Finset.prod_mul_prod_compl C]; congr 1
    · rw [← Finset.prod_coe_sort C]; exact Finset.prod_congr rfl fun v _ ↦ by simp [v.2]
    · exact Finset.prod_congr rfl fun v hv ↦ by simp [Finset.mem_compl.mp hv]
  · intro y' _ hy'; simp [hy']
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-! ### 3. Single-Site Reduced Density Matrix (`singleSiteRdm`) -/

section SingleSiteRdm
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]

/-- Single-site reduced density matrix of a multipartite operator `X : Matrix (V → S) (V → S) ℂ`
at site `i : V`, defined as `Matrix.marginal i X`. -/
def singleSiteRdm (X : Matrix (V → S) (V → S) ℂ) (i : V) : Matrix S S ℂ :=
  Matrix.marginal i X
/-- Definitional expansion of `singleSiteRdm`. -/
theorem singleSiteRdm_def (X : Matrix (V → S) (V → S) ℂ) (i : V) :
    singleSiteRdm X i = Matrix.marginal i X := by rw [singleSiteRdm]
/-- Compatibility of `singleSiteRdm` with the singleton `subsetRdm {i}`. -/
theorem singleSiteRdm_eq_subsetRdm (X : Matrix (V → S) (V → S) ℂ) (i : V) :
    singleSiteRdm X i = (subsetRdm {i} X).submatrix (fun a _ ↦ a) (fun a _ ↦ a) := by
  ext a b
  rw [singleSiteRdm_def, Matrix.marginal_apply, Matrix.submatrix_apply, subsetRdm_apply]
  let e : ({v : V // v ≠ i} → S) ≃ ({v : V // v ∉ ({i} : Finset V)} → S) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight fun v ↦ Finset.notMem_singleton.symm) (Equiv.refl S)
  refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
  have hcfg (c : S) :
      (Matrix.piSplitRight i (fun _ : V ↦ S)).symm (τ, c) =
        fun v ↦ if hv : v ∈ ({i} : Finset V) then c else e τ ⟨v, hv⟩ := by
    funext v
    by_cases hv : v = i
    · subst hv; simp
    · have hv' : v ∉ ({i} : Finset V) := Finset.notMem_singleton.mpr hv
      simp only [hv', ↓reduceDIte, Matrix.piSplitRight_symm_apply_ne hv]; rfl
  rw [hcfg a, hcfg b]
/-- `singleSiteRdm` maps the zero matrix to zero. -/
@[simp] theorem singleSiteRdm_zero (i : V) :
    singleSiteRdm (0 : Matrix (V → S) (V → S) ℂ) i = 0 := by
  rw [singleSiteRdm_def, Matrix.marginal_zero]
/-- `singleSiteRdm` is additive. -/
theorem singleSiteRdm_add (X Y : Matrix (V → S) (V → S) ℂ) (i : V) :
    singleSiteRdm (X + Y) i = singleSiteRdm X i + singleSiteRdm Y i := by
  rw [singleSiteRdm_def, singleSiteRdm_def, singleSiteRdm_def, Matrix.marginal_add]
/-- `singleSiteRdm` preserves subtraction. -/
theorem singleSiteRdm_sub (X Y : Matrix (V → S) (V → S) ℂ) (i : V) :
    singleSiteRdm (X - Y) i = singleSiteRdm X i - singleSiteRdm Y i := by
  rw [singleSiteRdm_def, singleSiteRdm_def, singleSiteRdm_def, Matrix.marginal_sub]
/-- `singleSiteRdm` commutes with scalar multiplication. -/
theorem singleSiteRdm_smul {R : Type*} [DistribSMul R ℂ] (c : R)
    (X : Matrix (V → S) (V → S) ℂ) (i : V) :
    singleSiteRdm (c • X) i = c • singleSiteRdm X i := by
  rw [singleSiteRdm_def, singleSiteRdm_def, Matrix.marginal_smul]
/-- `singleSiteRdm` commutes with finite sums. -/
theorem singleSiteRdm_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (V → S) (V → S) ℂ) (i : V) :
    singleSiteRdm (∑ r ∈ s, f r) i = ∑ r ∈ s, singleSiteRdm (f r) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, singleSiteRdm_add, ih, Finset.sum_insert ha]
/-- `twoSiteRdm` commutes with finite sums. -/
theorem twoSiteRdm_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    twoSiteRdm (∑ r ∈ s, f r) i j hij = ∑ r ∈ s, twoSiteRdm (f r) i j hij := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p q; simp [twoSiteRdm_apply]
  | insert a t ha ih => rw [Finset.sum_insert ha, twoSiteRdm_add, ih, Finset.sum_insert ha]
/-- `singleSiteRdm` preserves the trace. -/
@[simp] theorem trace_singleSiteRdm (X : Matrix (V → S) (V → S) ℂ) (i : V) :
    (singleSiteRdm X i).trace = X.trace := by rw [singleSiteRdm_def, Matrix.trace_marginal]
/-- `singleSiteRdm` preserves Hermiticity. -/
theorem singleSiteRdm_isHermitian {X : Matrix (V → S) (V → S) ℂ} (hX : X.IsHermitian) (i : V) :
    (singleSiteRdm X i).IsHermitian := by rw [singleSiteRdm_def]; exact hX.marginal
/-- `singleSiteRdm` preserves positive semidefiniteness. -/
theorem singleSiteRdm_posSemidef {X : Matrix (V → S) (V → S) ℂ} (hX : X.PosSemidef) (i : V) :
    (singleSiteRdm X i).PosSemidef := by rw [singleSiteRdm_def]; exact hX.marginal
/-- `singleSiteRdm` maps density matrices to density matrices. -/
theorem singleSiteRdm_isDensityMatrix {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    (i : V) : (singleSiteRdm ρ i).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨singleSiteRdm_posSemidef hρ.posSemidef i,
    by rw [trace_singleSiteRdm, hρ.trace]⟩
/-- Tracing out the second factor of `twoSiteRdm X i j hij` yields `singleSiteRdm X i`. -/
theorem twoSiteRdm_partialTraceRight (X : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    (twoSiteRdm X i j hij).partialTraceRight = singleSiteRdm X i := by
  rw [singleSiteRdm_def, partialTraceRight_twoSiteRdm]
/-- Tracing out the first factor of `twoSiteRdm X i j hij` yields `singleSiteRdm X j`. -/
theorem twoSiteRdm_partialTraceLeft (X : Matrix (V → S) (V → S) ℂ) (i j : V) (hij : i ≠ j) :
    (twoSiteRdm X i j hij).partialTraceLeft = singleSiteRdm X j := by
  rw [singleSiteRdm_def, partialTraceLeft_twoSiteRdm]
/-- The single-site RDM of a product matrix whose other factors have trace `1` recovers the local
factor at `i`. -/
theorem singleSiteRdm_piKronecker (σ : V → Matrix S S ℂ) (i : V)
    (htr : ∀ k, k ≠ i → (σ k).trace = 1) :
    singleSiteRdm (Matrix.piKronecker σ) i = σ i := by
  rw [singleSiteRdm_def, Matrix.marginal_piKronecker_of_trace_one σ htr]
/-- Duality between `singleSiteRdm` and `Matrix.subsystemLift`. -/
theorem trace_singleSiteRdm_mul [DecidableEq S] (X : Matrix (V → S) (V → S) ℂ) (i : V)
    (A : Matrix S S ℂ) :
    (singleSiteRdm X i * A).trace = (X * Matrix.subsystemLift i A).trace := by
  rw [singleSiteRdm_def, Matrix.trace_marginal_mul]

end SingleSiteRdm

/-! ### 4. Outcome Probabilities (`condProbC`) and Unnormalized Post-Measurement States -/

section PostMeasUnnorm
variable {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- Born-rule probability `P(X_C = y) = Re Tr(ρ * povmSubsetOp M C y)` of observing outcome
`y : C → Ω` upon measuring subset `C : Finset V` with local POVM `M`. -/
def condProbC (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (C : Finset V)
    (y : C → Ω) : ℝ :=
  Complex.re (ρ * povmSubsetOp M C y).trace
/-- Definitional expansion of `condProbC`. -/
theorem condProbC_def (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (C : Finset V)
    (y : C → Ω) :
    condProbC M ρ C y = Complex.re (ρ * povmSubsetOp M C y).trace := by rw [condProbC]
/-- `condProbC M ρ C y` coincides with the subset marginal `margProb (povmJointProb M ρ) C y` of
the global product-POVM distribution. -/
theorem condProbC_eq_margProb [Fintype Ω] [DecidableEq Ω] {M : Ω → Matrix S S ℂ}
    (hM : ∑ ω, M ω = 1) (ρ : Matrix (V → S) (V → S) ℂ) (C : Finset V) (y : C → Ω) :
    condProbC M ρ C y = margProb (povmJointProb M ρ) C y := by
  rw [margProb_apply]
  have hite (x : V → Ω) :
      (if proj C x = y then povmJointProb M ρ x else 0) =
        Complex.re ((if proj C x = y then Matrix.piKronecker (fun i ↦ M (x i)) else 0) * ρ).trace :=
    by split_ifs <;> simp [povmJointProb_apply]
  simp_rw [hite, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
    sum_ite_proj_piKronecker_eq_povmSubsetOp hM C y]
  rw [Matrix.trace_mul_comm, ← condProbC_def]
/-- On the empty conditioning set, `condProbC` equals `1` for any density matrix `ρ`. -/
theorem condProbC_empty {M : Ω → Matrix S S ℂ} {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsDensityMatrix) (y : ↥(∅ : Finset V) → Ω) :
    condProbC M ρ ∅ y = 1 := by
  rw [condProbC_def, povmSubsetOp_empty, Matrix.mul_one, hρ.trace, Complex.one_re]
/-- Outcome probabilities `condProbC M ρ C y` are nonnegative for positive semidefinite POVM
effects and positive semidefinite `ρ`. -/
theorem condProbC_nonneg {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.PosSemidef) (C : Finset V) (y : C → Ω) :
    0 ≤ condProbC M ρ C y := by
  rw [condProbC_def]; exact re_trace_mul_nonneg_of_posSemidef hρ (povmSubsetOp_posSemidef hM C y)
/-- Outcome probabilities `condProbC M ρ C y` sum to `1` over `y : C → Ω` for any POVM `M` and
density matrix `ρ`. -/
theorem sum_condProbC_eq_one [Fintype Ω] {M : Ω → Matrix S S ℂ} (hM : ∑ ω, M ω = 1)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (C : Finset V) :
    ∑ y : C → Ω, condProbC M ρ C y = 1 := by
  simp only [condProbC_def, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum,
    sum_povmSubsetOp_eq_one hM C, Matrix.mul_one, hρ.trace, Complex.one_re]
/-- Marginalizing `condProbC` over outcome `r : Ω` at a newly inserted site `j ∉ C` recovers
`condProbC M ρ C y`. -/
theorem sum_extendSite_condProbC [Fintype Ω] {M : Ω → Matrix S S ℂ} (hM : ∑ ω, M ω = 1)
    (ρ : Matrix (V → S) (V → S) ℂ) {C : Finset V} {j : V} (hj : j ∉ C) (y : C → Ω) :
    ∑ r : Ω, condProbC M ρ (insert j C) (extendSite j C y r) = condProbC M ρ C y := by
  simp only [condProbC_def, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum,
    sum_extendSite_povmSubsetOp hM hj y]

/-- Symmetric unnormalized post-measurement global operator
`povmSqrtOp M C y * ρ * povmSqrtOp M C y` after observing outcome `y : C → Ω` on `C`. -/
def postMeasUnnorm (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (C : Finset V)
    (y : C → Ω) : Matrix (V → S) (V → S) ℂ :=
  povmSqrtOp M C y * ρ * povmSqrtOp M C y
/-- Definitional expansion of `postMeasUnnorm`. -/
theorem postMeasUnnorm_def (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    (C : Finset V) (y : C → Ω) :
    postMeasUnnorm M ρ C y = povmSqrtOp M C y * ρ * povmSqrtOp M C y := by rw [postMeasUnnorm]
/-- On the empty conditioning set, `postMeasUnnorm` leaves `ρ` unchanged. -/
@[simp] theorem postMeasUnnorm_empty (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    (y : ↥(∅ : Finset V) → Ω) : postMeasUnnorm M ρ ∅ y = ρ := by simp [postMeasUnnorm]
/-- `postMeasUnnorm M ρ C y` is positive semidefinite whenever `ρ` is positive semidefinite. -/
theorem postMeasUnnorm_posSemidef (M : Ω → Matrix S S ℂ) {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.PosSemidef) (C : Finset V) (y : C → Ω) :
    (postMeasUnnorm M ρ C y).PosSemidef := by
  rw [postMeasUnnorm_def]
  simpa [(povmSqrtOp_isHermitian M C y).eq] using
    hρ.mul_mul_conjTranspose_same (povmSqrtOp M C y)
/-- `postMeasUnnorm M ρ C y` is Hermitian whenever `ρ` is Hermitian. -/
theorem postMeasUnnorm_isHermitian (M : Ω → Matrix S S ℂ) {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsHermitian) (C : Finset V) (y : C → Ω) :
    (postMeasUnnorm M ρ C y).IsHermitian := by
  rw [Matrix.IsHermitian, postMeasUnnorm_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (povmSqrtOp_isHermitian M C y).eq, hρ.eq, Matrix.mul_assoc]
/-- The trace of `postMeasUnnorm M ρ C y` equals `(ρ * povmSubsetOp M C y).trace`. -/
theorem trace_postMeasUnnorm {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    (ρ : Matrix (V → S) (V → S) ℂ) (C : Finset V) (y : C → Ω) :
    (postMeasUnnorm M ρ C y).trace = (ρ * povmSubsetOp M C y).trace := by
  rw [postMeasUnnorm_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, povmSqrtOp_mul_self hM,
    Matrix.trace_mul_comm]
/-- The real part of the trace of `postMeasUnnorm M ρ C y` equals `condProbC M ρ C y`. -/
theorem re_trace_postMeasUnnorm {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    (ρ : Matrix (V → S) (V → S) ℂ) (C : Finset V) (y : C → Ω) :
    Complex.re (postMeasUnnorm M ρ C y).trace = condProbC M ρ C y := by
  rw [trace_postMeasUnnorm hM, condProbC_def]
/-- For Hermitian `ρ`, the complex trace of `postMeasUnnorm M ρ C y` is `(condProbC M ρ C y : ℂ)`.
-/
theorem trace_postMeasUnnorm_eq_ofReal {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsHermitian) (C : Finset V) (y : C → Ω) :
    (postMeasUnnorm M ρ C y).trace = (condProbC M ρ C y : ℂ) := by
  rw [trace_postMeasUnnorm hM,
    trace_mul_eq_ofReal_re_of_isHermitian hρ
      (povmSubsetOp_isHermitian (fun ω ↦ (hM ω).isHermitian) C y), condProbC_def]
/-- When `condProbC M ρ C y = 0` and `ρ` is positive semidefinite, `postMeasUnnorm M ρ C y = 0`. -/
theorem postMeasUnnorm_eq_zero_of_condProbC_eq_zero {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.PosSemidef)
    {C : Finset V} {y : C → Ω} (h0 : condProbC M ρ C y = 0) :
    postMeasUnnorm M ρ C y = 0 := by
  refine (postMeasUnnorm_posSemidef M hρ C y).re_trace_eq_zero_iff.mp ?_
  simpa [RCLike.re_to_complex, re_trace_postMeasUnnorm hM] using h0

private lemma povmSqrtOp_comm_subsystemLift_of_notMem (M : Ω → Matrix S S ℂ)
    {C : Finset V} {i : V} (hi : i ∉ C) (y : C → Ω) (A : Matrix S S ℂ) :
    povmSqrtOp M C y * Matrix.subsystemLift i A =
      Matrix.subsystemLift i A * povmSqrtOp M C y := by
  rw [povmSqrtOp, subsystemLift_eq_piKronecker, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1; funext k
  by_cases hki : k = i
  · subst hki; simp [hi]
  · by_cases hkC : k ∈ C <;> simp [hki, hkC]

private lemma povmSqrtOp_comm_twoSiteLift_kronecker_of_notMem (M : Ω → Matrix S S ℂ)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) (y : C → Ω)
    (E₁ E₂ : Matrix S S ℂ) :
    povmSqrtOp M C y * twoSiteLift (E₁ ⊗ₖ E₂) i j hij =
      twoSiteLift (E₁ ⊗ₖ E₂) i j hij * povmSqrtOp M C y := by
  rw [povmSqrtOp, twoSiteLift_kronecker_eq_piKronecker, Matrix.piKronecker_mul,
    Matrix.piKronecker_mul]
  congr 1; funext k
  by_cases hki : k = i
  · subst hki; simp [hi]
  · by_cases hkj : k = j
    · subst hkj; simp [hki, hj]
    · by_cases hkC : k ∈ C <;> simp [hki, hkj, hkC]

/-- On any unmeasured site `i ∉ C`, the single-site RDM of `postMeasUnnorm M ρ C y` coincides with
`singleSiteRdm (ρ * povmSubsetOp M C y) i`. -/
theorem singleSiteRdm_postMeasUnnorm_of_notMem {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) (ρ : Matrix (V → S) (V → S) ℂ)
    {C : Finset V} {i : V} (hi : i ∉ C) (y : C → Ω) :
    singleSiteRdm (postMeasUnnorm M ρ C y) i = singleSiteRdm (ρ * povmSubsetOp M C y) i := by
  refine matrix_eq_of_forall_trace_mul_eq fun A ↦ ?_
  rw [trace_singleSiteRdm_mul, trace_singleSiteRdm_mul, postMeasUnnorm_def]
  have hcomm : povmSubsetOp M C y * Matrix.subsystemLift i A =
      Matrix.subsystemLift i A * povmSubsetOp M C y := by
    rw [povmSubsetOp, subsystemLift_eq_piKronecker, Matrix.piKronecker_mul,
      Matrix.piKronecker_mul]
    congr 1; funext k
    by_cases hki : k = i
    · subst hki; simp [hi]
    · by_cases hkC : k ∈ C <;> simp [hki, hkC]
  calc (povmSqrtOp M C y * ρ * povmSqrtOp M C y * Matrix.subsystemLift i A).trace
      = (povmSqrtOp M C y * ρ * (povmSqrtOp M C y * Matrix.subsystemLift i A)).trace := by
          rw [Matrix.mul_assoc]
    _ = ((povmSqrtOp M C y * ρ * Matrix.subsystemLift i A) * povmSqrtOp M C y).trace := by
          rw [povmSqrtOp_comm_subsystemLift_of_notMem M hi y A,
            ← Matrix.mul_assoc (povmSqrtOp M C y * ρ)]
    _ = ((povmSubsetOp M C y * ρ) * Matrix.subsystemLift i A).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            povmSqrtOp_mul_self hM]
    _ = (ρ * povmSubsetOp M C y * Matrix.subsystemLift i A).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← hcomm,
            ← Matrix.mul_assoc]
/-- On any pair of unmeasured sites `i ∉ C, j ∉ C` (`i ≠ j`), the two-site RDM of
`postMeasUnnorm M ρ C y` coincides with `twoSiteRdm (ρ * povmSubsetOp M C y) i j hij`. -/
theorem twoSiteRdm_postMeasUnnorm_of_notMem {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) (ρ : Matrix (V → S) (V → S) ℂ)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) (y : C → Ω) :
    twoSiteRdm (postMeasUnnorm M ρ C y) i j hij =
      twoSiteRdm (ρ * povmSubsetOp M C y) i j hij := by
  refine kronecker_matrix_eq_of_forall_trace_mul_eq fun E₁ E₂ ↦ ?_
  rw [← twoSiteRdm_trace_mul_lift, ← twoSiteRdm_trace_mul_lift, postMeasUnnorm_def]
  calc (twoSiteLift (E₁ ⊗ₖ E₂) i j hij * (povmSqrtOp M C y * ρ * povmSqrtOp M C y)).trace
      = ((povmSqrtOp M C y * twoSiteLift (E₁ ⊗ₖ E₂) i j hij * ρ) * povmSqrtOp M C y).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
            povmSqrtOp_comm_twoSiteLift_kronecker_of_notMem M hi hj hij y E₁ E₂]
    _ = ((povmSubsetOp M C y * twoSiteLift (E₁ ⊗ₖ E₂) i j hij) * ρ).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            povmSqrtOp_mul_self hM]
    _ = (twoSiteLift (E₁ ⊗ₖ E₂) i j hij * (ρ * povmSubsetOp M C y)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
/-- Summing `singleSiteRdm (postMeasUnnorm M ρ C y) i` over all outcomes `y : C → Ω` recovers
`singleSiteRdm ρ i` whenever `i ∉ C`. -/
theorem sum_singleSiteRdm_postMeasUnnorm_of_notMem [Fintype Ω] {M : Ω → Matrix S S ℂ}
    (hM : Matrix.IsPOVM M) (ρ : Matrix (V → S) (V → S) ℂ) {C : Finset V} {i : V} (hi : i ∉ C) :
    ∑ y : C → Ω, singleSiteRdm (postMeasUnnorm M ρ C y) i = singleSiteRdm ρ i := by
  simp_rw [singleSiteRdm_postMeasUnnorm_of_notMem hM.1 ρ hi, ← singleSiteRdm_sum,
    ← Finset.mul_sum, sum_povmSubsetOp_eq_one hM.2 C, Matrix.mul_one]
/-- Summing `twoSiteRdm (postMeasUnnorm M ρ C y) i j hij` over all outcomes `y : C → Ω` recovers
`twoSiteRdm ρ i j hij` whenever `i ∉ C` and `j ∉ C`. -/
theorem sum_twoSiteRdm_postMeasUnnorm_of_notMem [Fintype Ω] {M : Ω → Matrix S S ℂ}
    (hM : Matrix.IsPOVM M) (ρ : Matrix (V → S) (V → S) ℂ)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) :
    ∑ y : C → Ω, twoSiteRdm (postMeasUnnorm M ρ C y) i j hij = twoSiteRdm ρ i j hij := by
  simp_rw [twoSiteRdm_postMeasUnnorm_of_notMem hM.1 ρ hi hj hij, ← twoSiteRdm_sum,
    ← Finset.mul_sum, sum_povmSubsetOp_eq_one hM.2 C, Matrix.mul_one]
/-- One-sided measurement block identity on unnormalized post-measurement states: applying
`1 ⊗ₖ M r` to `twoSiteRdm (postMeasUnnorm M ρ C y) i j hij` and tracing out `j` yields
`singleSiteRdm (postMeasUnnorm M ρ (insert j C) (extendSite j C y r)) i`. -/
theorem partialTraceRight_twoSiteRdm_postMeasUnnorm_mul_one_kronecker {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) (ρ : Matrix (V → S) (V → S) ℂ)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) (y : C → Ω) (r : Ω) :
    (twoSiteRdm (postMeasUnnorm M ρ C y) i j hij * ((1 : Matrix S S ℂ) ⊗ₖ M r)).partialTraceRight =
      singleSiteRdm (postMeasUnnorm M ρ (insert j C) (extendSite j C y r)) i := by
  have hi' : i ∉ insert j C := by simp [hij, hi]
  refine matrix_eq_of_forall_trace_mul_eq fun E₁ ↦ ?_
  rw [← Matrix.partialTraceRight_mul_kronecker_one, Matrix.trace_partialTraceRight,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace_mul_comm, twoSiteRdm_postMeasUnnorm_of_notMem hM ρ hi hj hij y,
    ← twoSiteRdm_trace_mul_lift, singleSiteRdm_postMeasUnnorm_of_notMem hM ρ hi',
    trace_singleSiteRdm_mul]
  have hprod : povmSubsetOp M C y * twoSiteLift (E₁ ⊗ₖ M r) i j hij =
      povmSubsetOp M (insert j C) (extendSite j C y r) * Matrix.subsystemLift i E₁ := by
    rw [povmSubsetOp, twoSiteLift_kronecker_eq_piKronecker, Matrix.piKronecker_mul,
      povmSubsetOp, subsystemLift_eq_piKronecker, Matrix.piKronecker_mul]
    congr 1; funext k
    by_cases hki : k = i
    · subst hki; simp [hi, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, hj]
      · by_cases hkC : k ∈ C
        · simp [hki, hkj, hkC, extendSite]
        · simp [hki, hkj, hkC]
  rw [Matrix.trace_mul_comm (twoSiteLift (E₁ ⊗ₖ M r) i j hij), Matrix.mul_assoc, hprod,
    ← Matrix.mul_assoc]
/-- Trace of `singleSiteRdm (postMeasUnnorm M ρ C y) j * M r` equals the extended outcome
probability `(condProbC M ρ (insert j C) (extendSite j C y r) : ℂ)` when `j ∉ C` and `ρ` is
Hermitian. -/
theorem trace_singleSiteRdm_postMeasUnnorm_mul {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsHermitian)
    {C : Finset V} {j : V} (hj : j ∉ C) (y : C → Ω) (r : Ω) :
    (singleSiteRdm (postMeasUnnorm M ρ C y) j * M r).trace =
      (condProbC M ρ (insert j C) (extendSite j C y r) : ℂ) := by
  rw [singleSiteRdm_postMeasUnnorm_of_notMem hM ρ hj y, trace_singleSiteRdm_mul,
    Matrix.mul_assoc, povmSubsetOp_mul_subsystemLift M hj y r,
    trace_mul_eq_ofReal_re_of_isHermitian hρ
      (povmSubsetOp_isHermitian (fun ω ↦ (hM ω).isHermitian) _ _), condProbC_def]
/-- Complex-trace evaluation of `twoSiteRdm (postMeasUnnorm M ρ C y) i j hij * (M r₁ ⊗ₖ M r₂)` on
unmeasured sites `i ∉ C, j ∉ C` for Hermitian `ρ`. -/
theorem trace_twoSiteRdm_postMeasUnnorm_mul_kronecker {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsHermitian)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j)
    (y : C → Ω) (r₁ r₂ : Ω) :
    (twoSiteRdm (postMeasUnnorm M ρ C y) i j hij * (M r₁ ⊗ₖ M r₂)).trace =
      (condProbC M ρ (insert i (insert j C))
        (extendSite i (insert j C) (extendSite j C y r₂) r₁) : ℂ) := by
  rw [Matrix.trace_mul_comm, twoSiteRdm_postMeasUnnorm_of_notMem hM ρ hi hj hij y,
    ← twoSiteRdm_trace_mul_lift, Matrix.trace_mul_comm, Matrix.mul_assoc,
    povmSubsetOp_mul_twoSiteLift_kronecker M hi hj hij y r₁ r₂,
    trace_mul_eq_ofReal_re_of_isHermitian hρ
      (povmSubsetOp_isHermitian (fun ω ↦ (hM ω).isHermitian) _ _), condProbC_def]
/-- Real-trace evaluation of `twoSiteRdm (postMeasUnnorm M ρ C y) i j hij * (M r₁ ⊗ₖ M r₂)` on
unmeasured sites `i ∉ C, j ∉ C`. -/
theorem re_trace_twoSiteRdm_postMeasUnnorm_mul_kronecker {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) (ρ : Matrix (V → S) (V → S) ℂ)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j)
    (y : C → Ω) (r₁ r₂ : Ω) :
    Complex.re (twoSiteRdm (postMeasUnnorm M ρ C y) i j hij * (M r₁ ⊗ₖ M r₂)).trace =
      condProbC M ρ (insert i (insert j C))
        (extendSite i (insert j C) (extendSite j C y r₂) r₁) := by
  rw [Matrix.trace_mul_comm, twoSiteRdm_postMeasUnnorm_of_notMem hM ρ hi hj hij y,
    ← twoSiteRdm_trace_mul_lift, Matrix.trace_mul_comm, Matrix.mul_assoc,
    povmSubsetOp_mul_twoSiteLift_kronecker M hi hj hij y r₁ r₂, condProbC_def]

end PostMeasUnnorm

/-! ### 5. Normalized Conditional States (`condSiteState`, `condTwoSiteState`) -/

section ConditionalStates
variable {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- Normalized post-measurement single-site state `τ_{C, y}^i`: equals `(1 / |S|) • 1` when `i ∈ C`
or `condProbC M ρ C y = 0`, and `(condProbC M ρ C y)⁻¹ • singleSiteRdm (postMeasUnnorm M ρ C y) i`
otherwise. -/
def condSiteState (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (i : V)
    (C : Finset V) (y : C → Ω) : Matrix S S ℂ :=
  if i ∈ C ∨ condProbC M ρ C y = 0 then
    (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)
  else
    (condProbC M ρ C y)⁻¹ • singleSiteRdm (postMeasUnnorm M ρ C y) i
/-- Definitional expansion of `condSiteState`. -/
theorem condSiteState_def (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (i : V)
    (C : Finset V) (y : C → Ω) :
    condSiteState M ρ i C y =
      if i ∈ C ∨ condProbC M ρ C y = 0 then
        (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)
      else
        (condProbC M ρ C y)⁻¹ • singleSiteRdm (postMeasUnnorm M ρ C y) i := by
  rw [condSiteState]
/-- On a measured site `i ∈ C`, `condSiteState` is the maximally mixed state `(1 / |S|) • 1`. -/
theorem condSiteState_of_mem (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    {i : V} {C : Finset V} (hi : i ∈ C) (y : C → Ω) :
    condSiteState M ρ i C y = (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ) := by
  simp [condSiteState_def, hi]
/-- On the empty conditioning set, `condSiteState M ρ i ∅ y = singleSiteRdm ρ i` for any density
matrix `ρ`. -/
theorem condSiteState_empty {M : Ω → Matrix S S ℂ} {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsDensityMatrix) (i : V) (y : ↥(∅ : Finset V) → Ω) :
    condSiteState M ρ i ∅ y = singleSiteRdm ρ i := by
  rw [condSiteState_def, ite_eq_right_iff.mpr (by simp [condProbC_empty hρ y]),
    condProbC_empty hρ y, inv_one, one_smul, postMeasUnnorm_empty]
/-- `condSiteState M ρ i C y` is always a valid density matrix whenever `M` has positive
semidefinite effects and `ρ` is a density matrix. -/
theorem condSiteState_isDensityMatrix {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (i : V) (C : Finset V) (y : C → Ω) :
    (condSiteState M ρ i C y).IsDensityMatrix := by
  have : Nonempty S := ⟨hρ.nonempty.some i⟩
  rw [condSiteState_def]
  split_ifs with h
  · exact Matrix.isDensityMatrix_inv_card_smul_one
  · push Not at h
    refine Matrix.isDensityMatrix_iff.mpr
      ⟨(singleSiteRdm_posSemidef (postMeasUnnorm_posSemidef M hρ.posSemidef C y) i).smul
        (inv_nonneg.mpr (condProbC_nonneg hM hρ.posSemidef C y)), ?_⟩
    rw [Matrix.trace_smul, trace_singleSiteRdm, trace_postMeasUnnorm_eq_ofReal hM hρ.isHermitian,
      Complex.real_smul]
    exact_mod_cast inv_mul_cancel₀ h.2
/-- Scaling `condSiteState M ρ i C y` by `condProbC M ρ C y` recovers the unnormalized single-site
RDM `singleSiteRdm (postMeasUnnorm M ρ C y) i` whenever `i ∉ C`. -/
theorem condProbC_smul_condSiteState_of_notMem {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.PosSemidef)
    {i : V} {C : Finset V} (hi : i ∉ C) (y : C → Ω) :
    condProbC M ρ C y • condSiteState M ρ i C y =
      singleSiteRdm (postMeasUnnorm M ρ C y) i := by
  rw [condSiteState_def]
  by_cases h0 : condProbC M ρ C y = 0
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inr h0) hn), h0, zero_smul,
      postMeasUnnorm_eq_zero_of_condProbC_eq_zero hM hρ h0, singleSiteRdm_zero]
  · rw [ite_eq_right_iff.mpr (fun hh ↦ absurd hh (not_or.mpr ⟨hi, h0⟩)), smul_smul,
      mul_inv_cancel₀ h0, one_smul]

/-- Normalized post-measurement two-site state `τ_{C, y}^{i, j}` on distinct sites `i ≠ j`:
factors as `condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y` when `i ∈ C`, `j ∈ C`, or
`condProbC M ρ C y = 0`, and equals
`(condProbC M ρ C y)⁻¹ • twoSiteRdm (postMeasUnnorm M ρ C y) i j hij` otherwise. -/
def condTwoSiteState (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    (i j : V) (hij : i ≠ j) (C : Finset V) (y : C → Ω) : Matrix (S × S) (S × S) ℂ :=
  if i ∈ C ∨ j ∈ C ∨ condProbC M ρ C y = 0 then
    condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y
  else
    (condProbC M ρ C y)⁻¹ • twoSiteRdm (postMeasUnnorm M ρ C y) i j hij
/-- Definitional expansion of `condTwoSiteState`. -/
theorem condTwoSiteState_def (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    (i j : V) (hij : i ≠ j) (C : Finset V) (y : C → Ω) :
    condTwoSiteState M ρ i j hij C y =
      if i ∈ C ∨ j ∈ C ∨ condProbC M ρ C y = 0 then
        condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y
      else
        (condProbC M ρ C y)⁻¹ • twoSiteRdm (postMeasUnnorm M ρ C y) i j hij := by
  rw [condTwoSiteState]
/-- `condTwoSiteState M ρ i j hij C y` is always a valid density matrix whenever `M` has positive
semidefinite effects and `ρ` is a density matrix. -/
theorem condTwoSiteState_isDensityMatrix {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (i j : V) (hij : i ≠ j)
    (C : Finset V) (y : C → Ω) :
    (condTwoSiteState M ρ i j hij C y).IsDensityMatrix := by
  rw [condTwoSiteState_def]
  split_ifs with h
  · have hi := condSiteState_isDensityMatrix hM hρ i C y
    have hj := condSiteState_isDensityMatrix hM hρ j C y
    exact Matrix.isDensityMatrix_iff.mpr ⟨hi.posSemidef.kronecker hj.posSemidef,
      by rw [Matrix.trace_kronecker, hi.trace, hj.trace, mul_one]⟩
  · push Not at h
    refine Matrix.isDensityMatrix_iff.mpr
      ⟨(twoSiteRdm_posSemidef (postMeasUnnorm_posSemidef M hρ.posSemidef C y) i j hij).smul
        (inv_nonneg.mpr (condProbC_nonneg hM hρ.posSemidef C y)), ?_⟩
    rw [Matrix.trace_smul, trace_twoSiteRdm, trace_postMeasUnnorm_eq_ofReal hM hρ.isHermitian,
      Complex.real_smul]
    exact_mod_cast inv_mul_cancel₀ h.2.2
/-- Scaling `condTwoSiteState M ρ i j hij C y` by `condProbC M ρ C y` recovers
`twoSiteRdm (postMeasUnnorm M ρ C y) i j hij` whenever `i ∉ C` and `j ∉ C`. -/
theorem condProbC_smul_condTwoSiteState_of_notMem {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.PosSemidef)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) (y : C → Ω) :
    condProbC M ρ C y • condTwoSiteState M ρ i j hij C y =
      twoSiteRdm (postMeasUnnorm M ρ C y) i j hij := by
  rw [condTwoSiteState_def]
  by_cases h0 : condProbC M ρ C y = 0
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inr (Or.inr h0)) hn), h0, zero_smul,
      postMeasUnnorm_eq_zero_of_condProbC_eq_zero hM hρ h0]
    ext p q; simp [twoSiteRdm_apply]
  · rw [ite_eq_right_iff.mpr (fun hh ↦ absurd hh (not_or.mpr ⟨hi, not_or.mpr ⟨hj, h0⟩⟩)),
      smul_smul, mul_inv_cancel₀ h0, one_smul]
/-- Right partial trace of `condTwoSiteState M ρ i j hij C y` equals `condSiteState M ρ i C y`. -/
theorem partialTraceRight_condTwoSiteState {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (i j : V) (hij : i ≠ j)
    (C : Finset V) (y : C → Ω) :
    (condTwoSiteState M ρ i j hij C y).partialTraceRight = condSiteState M ρ i C y := by
  rw [condTwoSiteState_def]
  split_ifs with h
  · rw [Matrix.partialTraceRight_kronecker, (condSiteState_isDensityMatrix hM hρ j C y).trace,
      one_smul]
  · push Not at h
    rw [Matrix.partialTraceRight_smul, twoSiteRdm_partialTraceRight, condSiteState_def,
      ite_eq_right_iff.mpr (fun hh ↦ absurd hh (not_or.mpr ⟨h.1, h.2.2⟩))]
/-- Left partial trace of `condTwoSiteState M ρ i j hij C y` equals `condSiteState M ρ j C y`. -/
theorem partialTraceLeft_condTwoSiteState {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (i j : V) (hij : i ≠ j)
    (C : Finset V) (y : C → Ω) :
    (condTwoSiteState M ρ i j hij C y).partialTraceLeft = condSiteState M ρ j C y := by
  rw [condTwoSiteState_def]
  split_ifs with h
  · rw [Matrix.partialTraceLeft_kronecker, (condSiteState_isDensityMatrix hM hρ i C y).trace,
      one_smul]
  · push Not at h
    rw [Matrix.partialTraceLeft_smul, twoSiteRdm_partialTraceLeft, condSiteState_def,
      ite_eq_right_iff.mpr (fun hh ↦ absurd hh (not_or.mpr ⟨h.2.1, h.2.2⟩))]
/-- The conditional two-site correlation operator
`condTwoSiteState M ρ i j hij C y - condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y` is
Hermitian. -/
theorem condTwoSiteState_sub_kronecker_isHermitian {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    (i j : V) (hij : i ≠ j) (C : Finset V) (y : C → Ω) :
    (condTwoSiteState M ρ i j hij C y -
      condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y).IsHermitian :=
  (condTwoSiteState_isDensityMatrix hM hρ i j hij C y).isHermitian.sub <|
    Matrix.IsHermitian.kronecker (condSiteState_isDensityMatrix hM hρ i C y).isHermitian
      (condSiteState_isDensityMatrix hM hρ j C y).isHermitian
/-- Right partial trace of the conditional correlation operator vanishes. -/
theorem partialTraceRight_condTwoSiteState_sub_kronecker {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    (i j : V) (hij : i ≠ j) (C : Finset V) (y : C → Ω) :
    (condTwoSiteState M ρ i j hij C y -
      condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y).partialTraceRight = 0 := by
  rw [sub_eq_add_neg, Matrix.partialTraceRight_add,
    show -(condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) =
      (-1 : ℂ) • (condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) by simp,
    Matrix.partialTraceRight_smul, Matrix.partialTraceRight_kronecker,
    partialTraceRight_condTwoSiteState hM hρ i j hij C y,
    (condSiteState_isDensityMatrix hM hρ j C y).trace, one_smul, neg_one_smul, add_neg_cancel]
/-- Left partial trace of the conditional correlation operator vanishes. -/
theorem partialTraceLeft_condTwoSiteState_sub_kronecker {M : Ω → Matrix S S ℂ}
    (hM : ∀ ω, (M ω).PosSemidef) {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    (i j : V) (hij : i ≠ j) (C : Finset V) (y : C → Ω) :
    (condTwoSiteState M ρ i j hij C y -
      condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y).partialTraceLeft = 0 := by
  rw [sub_eq_add_neg, Matrix.partialTraceLeft_add,
    show -(condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) =
      (-1 : ℂ) • (condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) by simp,
    Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_kronecker,
    partialTraceLeft_condTwoSiteState hM hρ i j hij C y,
    (condSiteState_isDensityMatrix hM hρ i C y).trace, one_smul, neg_one_smul, add_neg_cancel]
/-- Whenever `i ∈ C`, `j ∈ C`, or `condProbC M ρ C y = 0`, the conditional correlation operator
vanishes identically. -/
theorem condTwoSiteState_sub_kronecker_eq_zero {M : Ω → Matrix S S ℂ}
    {ρ : Matrix (V → S) (V → S) ℂ} {i j : V} (hij : i ≠ j) {C : Finset V} {y : C → Ω}
    (h : i ∈ C ∨ j ∈ C ∨ condProbC M ρ C y = 0) :
    condTwoSiteState M ρ i j hij C y -
      condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y = 0 := by
  rw [condTwoSiteState_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), sub_self]

end ConditionalStates

/-! ### 6. Separable Approximating State (`sepApproxState`) and Two-Site Error Bounds -/

section SepApproxState
variable {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Fintype Ω]

/-- Globally separable post-measurement approximating state
`σ_C = ∑ y : C → Ω, condProbC M ρ C y • ⨂_v condSiteState M ρ v C y`. -/
def sepApproxState (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ) (C : Finset V) :
    Matrix (V → S) (V → S) ℂ :=
  ∑ y : C → Ω, condProbC M ρ C y • Matrix.piKronecker (fun v ↦ condSiteState M ρ v C y)
/-- Definitional expansion of `sepApproxState`. -/
theorem sepApproxState_def (M : Ω → Matrix S S ℂ) (ρ : Matrix (V → S) (V → S) ℂ)
    (C : Finset V) :
    sepApproxState M ρ C =
      ∑ y : C → Ω, condProbC M ρ C y • Matrix.piKronecker (fun v ↦ condSiteState M ρ v C y) := by
  rw [sepApproxState]
/-- `sepApproxState M ρ C` is globally separable (`IsSeparableState`) for any POVM `M` and density
matrix `ρ`. -/
theorem sepApproxState_isSeparableState {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (C : Finset V) :
    IsSeparableState (sepApproxState M ρ C) := by
  rw [sepApproxState_def]
  exact isSeparableState_sum_smul Finset.univ (condProbC M ρ C)
    (fun y ↦ Matrix.piKronecker fun v ↦ condSiteState M ρ v C y)
    (fun y _ ↦ condProbC_nonneg hM.1 hρ.posSemidef C y)
    (sum_condProbC_eq_one hM.2 hρ C)
    fun y _ ↦ IsProductState.isSeparableState
      ⟨fun v ↦ condSiteState M ρ v C y, fun v ↦ condSiteState_isDensityMatrix hM.1 hρ v C y, rfl⟩
/-- `sepApproxState M ρ C` is a valid density matrix for any POVM `M` and density matrix `ρ`. -/
theorem sepApproxState_isDensityMatrix {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (C : Finset V) :
    (sepApproxState M ρ C).IsDensityMatrix :=
  (sepApproxState_isSeparableState hM hρ C).isDensityMatrix
/-- Two-site reduced density matrix of `sepApproxState M ρ C` on distinct sites `i ≠ j`. -/
theorem twoSiteRdm_sepApproxState {M : Ω → Matrix S S ℂ} (hM : ∀ ω, (M ω).PosSemidef)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (C : Finset V)
    (i j : V) (hij : i ≠ j) :
    twoSiteRdm (sepApproxState M ρ C) i j hij =
      ∑ y : C → Ω, condProbC M ρ C y •
        (condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) := by
  rw [sepApproxState_def, twoSiteRdm_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [twoSiteRdm_smul, twoSiteRdm_piKronecker _ i j hij fun k _ _ ↦
    (condSiteState_isDensityMatrix hM hρ k C y).trace]
/-- On unmeasured sites `i ∉ C, j ∉ C`, the two-site difference
`twoSiteRdm ρ i j hij - twoSiteRdm (sepApproxState M ρ C) i j hij` equals the `condProbC`-weighted
average of the conditional correlation operators. -/
theorem twoSiteRdm_sub_sepApproxState_of_notMem {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) {C : Finset V}
    {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) :
    twoSiteRdm ρ i j hij - twoSiteRdm (sepApproxState M ρ C) i j hij =
      ∑ y : C → Ω, condProbC M ρ C y •
        (condTwoSiteState M ρ i j hij C y -
          condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) := by
  rw [← sum_twoSiteRdm_postMeasUnnorm_of_notMem hM ρ hi hj hij,
    twoSiteRdm_sepApproxState hM.1 hρ C i j hij, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← condProbC_smul_condTwoSiteState_of_notMem hM.1 hρ.posSemidef hi hj hij y, smul_sub]
/-- Trace-norm bound on `twoSiteRdm ρ i j hij - twoSiteRdm (sepApproxState M ρ C) i j hij` when
both `i ∉ C` and `j ∉ C`. -/
theorem schattenNorm_one_twoSiteRdm_sub_sepApproxState_le_of_notMem {M : Ω → Matrix S S ℂ}
    (hM : Matrix.IsPOVM M) {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    {C : Finset V} {i j : V} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) :
    Matrix.schattenNorm 1 (twoSiteRdm ρ i j hij - twoSiteRdm (sepApproxState M ρ C) i j hij) ≤
      ∑ y : C → Ω, condProbC M ρ C y *
        Matrix.schattenNorm 1
          (condTwoSiteState M ρ i j hij C y -
            condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) := by
  rw [twoSiteRdm_sub_sepApproxState_of_notMem hM hρ hi hj hij]
  refine (schattenNorm_one_sum_smul_le Finset.univ (condProbC M ρ C) _).trans_eq ?_
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [abs_of_nonneg (condProbC_nonneg hM.1 hρ.posSemidef C y)]
/-- General two-site trace-norm approximation bound for `sepApproxState M ρ C` across all pairs
`i ≠ j`, splitting into measured boundary contributions (`i ∈ C` or `j ∈ C`) and unmeasured
conditional correlations (`i ∉ C ∧ j ∉ C`). -/
theorem schattenNorm_one_twoSiteRdm_sub_sepApproxState_le {M : Ω → Matrix S S ℂ}
    (hM : Matrix.IsPOVM M) {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    (C : Finset V) (i j : V) (hij : i ≠ j) :
    Matrix.schattenNorm 1 (twoSiteRdm ρ i j hij - twoSiteRdm (sepApproxState M ρ C) i j hij) ≤
      (if i ∈ C then (2 : ℝ) else 0) + (if j ∈ C then (2 : ℝ) else 0) +
        ∑ y : C → Ω, condProbC M ρ C y *
          Matrix.schattenNorm 1
            (condTwoSiteState M ρ i j hij C y -
              condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) := by
  by_cases hmem : i ∈ C ∨ j ∈ C
  · have hle2 : Matrix.schattenNorm 1
        (twoSiteRdm ρ i j hij - twoSiteRdm (sepApproxState M ρ C) i j hij) ≤ 2 :=
      schattenNorm_one_sub_le_two_of_isDensityMatrix (twoSiteRdm_isDensityMatrix hρ i j hij)
        (twoSiteRdm_isDensityMatrix (sepApproxState_isDensityMatrix hM hρ C) i j hij)
    have hsum_nn : 0 ≤ ∑ y : C → Ω, condProbC M ρ C y *
        Matrix.schattenNorm 1
          (condTwoSiteState M ρ i j hij C y -
            condSiteState M ρ i C y ⊗ₖ condSiteState M ρ j C y) :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (condProbC_nonneg hM.1 hρ.posSemidef C y)
        (Matrix.schattenNorm_nonneg 1 _)
    have hpen : (2 : ℝ) ≤ (if i ∈ C then (2 : ℝ) else 0) + (if j ∈ C then (2 : ℝ) else 0) := by
      rcases hmem with hi | hj <;> by_cases h' : j ∈ C <;> by_cases h'' : i ∈ C <;>
        simp_all
    linarith
  · push Not at hmem
    simpa [hmem.1, hmem.2] using
      schattenNorm_one_twoSiteRdm_sub_sepApproxState_le_of_notMem hM hρ hmem.1 hmem.2 hij

end SepApproxState

end Papers.arxiv_2410_08322
