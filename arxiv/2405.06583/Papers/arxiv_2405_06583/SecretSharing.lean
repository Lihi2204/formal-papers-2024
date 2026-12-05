module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Kruglik, Han Mao Kiah, Son Hoang
   Dau, Eitan Yaakobi, "Private Repair of a Single Erasure in Reed-Solomon Codes",
   arXiv:2405.06583 (v1), https://arxiv.org/abs/2405.06583. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2405_06583.Defs

/-!
# Secret-Sharing Based $t$-Private Repair Scheme for Reed–Solomon Codes

This module formalizes Section III.C (*A Secret-Sharing Based Private Repair Scheme*, Construction
II, Theorem 2, and Example 2) of Kruglik, Kiah, Dau, and Yaakobi, *"Private Repair of a Single
Erasure in Reed-Solomon Codes"* (`arXiv:2405.06583v1`), under standard Lean axioms:

1. **Secret-sharing parity-check polynomials and trace download identity
   (`\label{eq:paritychecknew}`, `\label{eq:paritycheckGW-new}`, `\label{eq:trace-download}`)**:
   `secretSharingParityCheckPoly`, `secretSharing_parityCheck_equation`,
   `secretSharing_trace_download_identity`, `secretSharingQuery`, `secretSharingRecover`, and
   `secretSharing_recover_of_eval_ne_zero`.
2. **Unconditioned Construction II and zero-evaluation counterexample**:
   `unconditionedSecretSharingScheme`, `unconditionedSecretSharing_isTPrivate_and_cond_correct`,
   and `errata2a_unconditioned_zero_eval_failure` on $[4, 2]_{\mathbb{F}_4}$ over $\mathbb{F}_2$
   showing that uniform sampling from $K[X]_{< t}$ puts positive mass $|K|^{-1}$ on $R(\beta) = 0$
   (specifically $R = 0$ when $t = 1$), producing identical zero helper responses for every
   codeword so no deterministic recovery map can rebuild $f(\beta)$.
3. **Repaired Construction II (`ValidMaskPoly`, `secretSharingScheme`) and Theorem 2
   (`\label{main-theorem}`, `\label{construction:secret_sharing}`)**:
   Uniform sampling over `ValidMaskPoly K t (α jStar)` (`{R ∈ K[X]_{< t} // R(α jStar) ≠ 0}`)
   of constant cardinality $|K|^{t - 1}(|K| - 1)$ (`card_validMaskPoly`) achieves deterministic
   `IsCorrect`, exact conditional `IsTPrivate t`, and download bandwidth $(|I| - 1)([K : B] - m)$
   (`theorem_secret_sharing_private_repair`).
4. **Example 2 (`\label{ex:toy-2}`)**:
   Concrete instantiation (`example2_secret_sharing_f8`) on $[8, 5]_{\mathbb{F}_8}$ over
   $\mathbb{F}_2$ ($m = 1, t = 2$) achieving $2$-private repair with bandwidth
   $14 < 15 = 5 \cdot 3$ together with explicit verification of the generator $\xi$
   ($\xi^3 + \xi^2 + 1 = 0$), image basis $\{1 + \xi, \xi + \xi^2\}$, and indistinguishable mask
   polynomials at nodes $0$ and $1$.
-/

public section

open scoped ENNReal
open Polynomial TauCeti InformationTheory

namespace Papers.arxiv_2405_06583

/-! ### Part 1: Secret-Sharing Parity-Check Polynomials and Trace Download Equation -/

section ParityCheckAndTrace

/-- **Equation (6) (`\label{eq:paritychecknew}`)**: the secret-sharing parity-check polynomial
$r_i(X) = \frac{L_W(u_i(X - \beta))}{X - \beta} R(X)$ associated to a finite-dimensional
$B$-subspace $W \le K$, basis element $u_i \in K$, target evaluation point $\beta \in K$, and mask
polynomial $R \in K[X]$. -/
noncomputable def secretSharingParityCheckPoly {B K : Type*} [Field B] [Finite B] [Field K]
    [Algebra B K] (W : Submodule B K) [Module.Finite B W] (ui β : K) (R : K[X]) : K[X] :=
  subspaceParityCheckPoly W ui β * R

/-- Definitional unfolding of `secretSharingParityCheckPoly`. -/
theorem secretSharingParityCheckPoly_def {B K : Type*} [Field B] [Finite B] [Field K]
    [Algebra B K] (W : Submodule B K) [Module.Finite B W] (ui β : K) (R : K[X]) :
    secretSharingParityCheckPoly W ui β R = subspaceParityCheckPoly W ui β * R := by rfl

/-- Evaluation of `secretSharingParityCheckPoly` at any field element. -/
@[simp]
theorem eval_secretSharingParityCheckPoly {B K : Type*} [Field B] [Finite B] [Field K]
    [Algebra B K] (W : Submodule B K) [Module.Finite B W] (ui β : K) (R : K[X]) (x : K) :
    (secretSharingParityCheckPoly W ui β R).eval x =
      (subspaceParityCheckPoly W ui β).eval x * R.eval x := by
  rw [secretSharingParityCheckPoly_def, eval_mul]

private lemma secretSharingParityCheckPoly_mem_degreeLT {B K : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    (W : Submodule B K) {d t : ℕ} (ht : 1 ≤ t)
    (hd : Fintype.card B ^ Module.finrank B W + t - 1 ≤ d)
    {ui : K} (hui : ui ≠ 0) (β : K)
    {R : K[X]} (hR : R ∈ Polynomial.degreeLT K t) :
    secretSharingParityCheckPoly W ui β R ∈ Polynomial.degreeLT K d := by
  rw [secretSharingParityCheckPoly_def]
  by_cases hR0 : R = 0
  · rw [hR0, mul_zero]
    exact Submodule.zero_mem _
  · have hq0 : subspaceParityCheckPoly W ui β ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval β) h0
      rw [subspaceParityCheckPoly_def, eval_subspacePolynomialQuot_self, eval_zero] at hev
      exact mul_ne_zero hui (subspacePolynomialLinearCoeff_ne_zero W) hev
    have hmul0 : subspaceParityCheckPoly W ui β * R ≠ 0 := mul_ne_zero hq0 hR0
    have hq_nat : (subspaceParityCheckPoly W ui β).natDegree =
        Fintype.card B ^ Module.finrank B W - 1 := by
      rw [subspaceParityCheckPoly_def]
      exact natDegree_subspacePolynomialQuot W hui β
    have hR_nat : R.natDegree < t :=
      (natDegree_lt_iff_degree_lt hR0).mpr (mem_degreeLT.mp hR)
    have hpow : 1 ≤ Fintype.card B ^ Module.finrank B W :=
      Nat.one_le_pow _ _ Fintype.card_pos
    rw [mem_degreeLT, degree_eq_natDegree hmul0, natDegree_mul hq0 hR0, hq_nat, Nat.cast_lt]
    omega

/-- **Equation (7) (`\label{eq:paritycheckGW-new}`)**: whenever $1 \le t$,
$|B|^{\dim_B W} + t - 1 \le |I| - k$, $u_i \neq 0$, $R \in K[X]_{< t}$, and $f \in K[X]_{< k}$,
the masked parity-check polynomial $r_i(X) = \frac{L_W(u_i(X - \beta))}{X - \beta} R(X)$ satisfies
$u_i l_0(W) \lambda_\beta R(\beta) f(\beta) =
-\sum_{\alpha \neq \beta} r_i(\alpha) \lambda_\alpha f(\alpha)$. -/
theorem secretSharing_parityCheck_equation {B K ι : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {k t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k)
    {ui : K} (hui : ui ≠ 0) (jStar : ι)
    {R : K[X]} (hR : R ∈ Polynomial.degreeLT K t)
    {f : K[X]} (hf : f ∈ Polynomial.degreeLT K k) :
    ui * subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) *
        R.eval (α jStar) * f.eval (α jStar) =
      - ∑ j ∈ Finset.univ.erase jStar,
        (secretSharingParityCheckPoly W ui (α jStar) R).eval (α j) *
          (grsNodalUnit hα j : K) * f.eval (α j) := by
  have hr := secretSharingParityCheckPoly_mem_degreeLT W ht hk hui (α jStar) hR
  have hiso := grsNodalUnit_mul_eval_eq_neg_sum hα jStar hf hr
  have hlhs :
      ui * subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) *
          R.eval (α jStar) * f.eval (α jStar) =
        (grsNodalUnit hα jStar : K) *
          (secretSharingParityCheckPoly W ui (α jStar) R).eval (α jStar) *
          f.eval (α jStar) := by
    rw [eval_secretSharingParityCheckPoly, subspaceParityCheckPoly_def,
      eval_subspacePolynomialQuot_self]
    ring
  rw [hlhs, hiso]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Helper query vector
$\bigl(\frac{R(\alpha_j)}{\alpha_j - \beta}\, \chi_h\, \lambda_{\alpha_j}\bigr)_h$ sent to helper
node $j \neq j^*$ in Construction II (`\label{construction:secret_sharing}`). -/
noncomputable def secretSharingQuery {B K ι ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K] [Fintype ι]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) (R : K[X]) (j : {j : ι // j ≠ jStar}) : ιV → K :=
  fun h ↦ (R.eval (α j.1) / (α j.1 - α jStar)) * (χ h : K) * (grsNodalUnit hα j.1 : K)

/-- Coordinate evaluation of `secretSharingQuery`. -/
@[simp]
theorem secretSharingQuery_apply {B K ι ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K] [Fintype ι]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) (R : K[X]) (j : {j : ι // j ≠ jStar}) (h : ιV) :
    secretSharingQuery hα W χ jStar R j h =
      (R.eval (α j.1) / (α j.1 - α jStar)) * (χ h : K) * (grsNodalUnit hα j.1 : K) := by rfl

/-- **Equation (9) (`\label{eq:trace-download}`)**: in Construction II, for every basis index $i$,
$\mathrm{Tr}_{K/B}(u_i l_0(W) \lambda_\beta R(\beta) f(\beta)) =
-\sum_{j \neq j^*} \sum_h \sigma_{i, j, h}\,
\mathrm{Tr}_{K/B}\!\bigl(\frac{R(\alpha_j)}{\alpha_j - \beta} \chi_h \lambda_{\alpha_j}
f(\alpha_j)\bigr)$. -/
theorem secretSharing_trace_download_identity {B K ι ιB ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιV]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {k t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k)
    (u : Module.Basis ιB B K)
    (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) {R : K[X]} (hR : R ∈ Polynomial.degreeLT K t)
    {f : K[X]} (hf : f ∈ Polynomial.degreeLT K k) (i : ιB) :
    Algebra.trace B K
        (u i * subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) *
          R.eval (α jStar) * f.eval (α jStar)) =
      - ∑ j : {j : ι // j ≠ jStar}, ∑ h : ιV,
        (χ.repr ⟨W.subspacePolynomial.eval (u i * (α j.1 - α jStar)),
          (mem_subspacePolynomialRange W).mpr ⟨_, rfl⟩⟩) h *
          Algebra.trace B K
            (((R.eval (α j.1) / (α j.1 - α jStar)) * (χ h : K) *
              (grsNodalUnit hα j.1 : K)) * f.eval (α j.1)) := by
  have hpce := secretSharing_parityCheck_equation hα W ht hk (u.ne_zero i) jStar hR hf
  rw [hpce, map_neg, map_sum]
  congr 1
  refine Finset.sum_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
    fun j hj ↦ ?_
  dsimp only
  have hsub : (subspaceParityCheckPoly W (u i) (α jStar)).eval (α j) =
      W.subspacePolynomial.eval (u i * (α j - α jStar)) / (α j - α jStar) := by
    rw [subspaceParityCheckPoly_def]
    exact eval_subspacePolynomialQuot_of_ne W (u i) (hα.ne (Finset.ne_of_mem_erase hj))
  let y : subspacePolynomialRange W :=
    ⟨W.subspacePolynomial.eval (u i * (α j - α jStar)),
      (mem_subspacePolynomialRange W).mpr ⟨_, rfl⟩⟩
  have hy : W.subspacePolynomial.eval (u i * (α j - α jStar)) =
      ∑ h : ιV, (χ.repr y) h • (χ h : K) := by
    have hsum : ∑ h : ιV, (χ.repr y) h • χ h = y := by simp
    have hval := congrArg Subtype.val hsum
    rw [Submodule.coe_sum] at hval
    exact hval.symm
  have hterm :
      (secretSharingParityCheckPoly W (u i) (α jStar) R).eval (α j) *
          (grsNodalUnit hα j : K) * f.eval (α j) =
        ∑ h : ιV, (χ.repr y) h •
          (((R.eval (α j) / (α j - α jStar)) * (χ h : K) *
            (grsNodalUnit hα j : K)) * f.eval (α j)) := by
    rw [eval_secretSharingParityCheckPoly, hsub, hy, div_eq_mul_inv, Finset.sum_mul,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, div_eq_mul_inv]
    ring
  rw [hterm, map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul]

/-- Explicit reconstruction operator for Construction II (`\label{construction:secret_sharing}`,
`full_version.tex:491-495`), recovering $f(\alpha_{j^*})$ via the trace-dual basis of the rescaled
basis $(l_0(W) \lambda_\beta R(\beta)) \cdot u$ whenever $R(\alpha_{j^*}) \neq 0$ (and returning
$0$ when $R(\alpha_{j^*}) = 0$). -/
noncomputable def secretSharingRecover {B K ι ιB ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype ιV]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (u : Module.Basis ιB B K)
    (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) (R : K[X]) (resp : {j : ι // j ≠ jStar} → ιV → B) : K :=
  @dite K (R.eval (α jStar) = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hR ↦
    - ∑ i : ιB, ∑ j : {j : ι // j ≠ jStar}, ∑ h : ιV,
      ((χ.repr ⟨W.subspacePolynomial.eval (u i * (α j.1 - α jStar)),
        (mem_subspacePolynomialRange W).mpr ⟨_, rfl⟩⟩) h * resp j h) •
        (Units.mk0
          (subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) * R.eval (α jStar))
          (mul_ne_zero
            (mul_ne_zero (subspacePolynomialLinearCoeff_ne_zero W)
              (grsNodalUnit hα jStar).ne_zero) hR) • u).traceDual i

/-- Definitional unfolding of `secretSharingRecover`. -/
theorem secretSharingRecover_def {B K ι ιB ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype ιV]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (u : Module.Basis ιB B K)
    (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) (R : K[X]) (resp : {j : ι // j ≠ jStar} → ιV → B) :
    secretSharingRecover hα W u χ jStar R resp =
      @dite K (R.eval (α jStar) = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hR ↦
        - ∑ i : ιB, ∑ j : {j : ι // j ≠ jStar}, ∑ h : ιV,
          ((χ.repr ⟨W.subspacePolynomial.eval (u i * (α j.1 - α jStar)),
            (mem_subspacePolynomialRange W).mpr ⟨_, rfl⟩⟩) h * resp j h) •
            (Units.mk0
              (subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) * R.eval (α jStar))
              (mul_ne_zero
                (mul_ne_zero (subspacePolynomialLinearCoeff_ne_zero W)
                  (grsNodalUnit hα jStar).ne_zero) hR) • u).traceDual i := by rfl

/-- **Exact trace recovery when $R(\alpha_{j^*}) \neq 0$ (`full_version.tex:491-495`)**: whenever
$R \in K[X]_{< t}$ satisfies $R(\alpha_{j^*}) \neq 0$, `secretSharingRecover` deterministically
reconstructs $f(\alpha_{j^*})$ from the helper traces of `secretSharingQuery`. -/
theorem secretSharing_recover_of_eval_ne_zero {B K ι ιB ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype ιV]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {k t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k)
    (u : Module.Basis ιB B K)
    (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) {R : K[X]} (hR : R ∈ Polynomial.degreeLT K t)
    (hR_ne : R.eval (α jStar) ≠ 0)
    {f : K[X]} (hf : f ∈ Polynomial.degreeLT K k) :
    secretSharingRecover hα W u χ jStar R
        (fun j h ↦ Algebra.trace B K (secretSharingQuery hα W χ jStar R j h * f.eval (α j.1))) =
      f.eval (α jStar) := by
  have hfd : FiniteDimensional B K := Module.Finite.of_basis u
  have hsep : Algebra.IsSeparable B K := inferInstance
  let cUnit : Kˣ := Units.mk0
    (subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) * R.eval (α jStar))
    (mul_ne_zero
      (mul_ne_zero (subspacePolynomialLinearCoeff_ne_zero W) (grsNodalUnit hα jStar).ne_zero)
      hR_ne)
  have hrec := trace_reconstruction (cUnit • u) (f.eval (α jStar))
  rw [secretSharingRecover_def, dite_eq_right_of_eq_false (eq_false hR_ne)]
  symm
  rw [hrec, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : (cUnit • u) i * f.eval (α jStar) =
      u i * subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) *
        R.eval (α jStar) * f.eval (α jStar) := by
    change cUnit • u i * f.eval (α jStar) = _
    rw [Units.smul_def, smul_eq_mul]
    dsimp [cUnit]
    ring
  rw [hmul, secretSharing_trace_download_identity hα W ht hk u χ jStar hR hf i, neg_smul]
  simp only [Finset.sum_smul, secretSharingQuery_apply, cUnit]

end ParityCheckAndTrace

/-! ### Lagrange Evaluation Fibers on `Polynomial.degreeLT` -/

section EvaluationFibers

/-- Scoped finite-type instance on `Polynomial.degreeLT K t` over a finite semiring `K`,
induced by the coefficient linear isomorphism `Polynomial.degreeLTEquiv K t`. -/
noncomputable scoped instance instFintypeDegreeLT {K : Type*} [Semiring K] [Fintype K] (t : ℕ) :
    Fintype (Polynomial.degreeLT K t) :=
  Fintype.ofEquiv (Fin t → K) (Polynomial.degreeLTEquiv K t).symm.toEquiv

private lemma card_degreeLT (K : Type*) [Semiring K] [Fintype K] (t : ℕ) :
    Fintype.card (Polynomial.degreeLT K t) = Fintype.card K ^ t := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv K t).toEquiv, Fintype.card_fun,
    Fintype.card_fin]

private def evalFinsetLinearMap (K : Type*) [CommSemiring K] {ι : Type*}
    (α : ι → K) (s : Finset ι) (t : ℕ) : Polynomial.degreeLT K t →ₗ[K] (s → K) where
  toFun R u := R.1.eval (α u.1)
  map_add' R₁ R₂ := funext fun _ ↦ eval_add
  map_smul' c R := funext fun _ ↦ by simp

private lemma surjective_evalFinsetLinearMap {K ι : Type*} [Field K]
    {α : ι → K} {s : Finset ι} (hα : Set.InjOn α s) {t : ℕ} (hs : s.card ≤ t) :
    Function.Surjective (evalFinsetLinearMap K α s t) := by
  classical
  intro y
  let p : K[X] := Lagrange.interpolate s α fun x ↦ if hx : x ∈ s then y ⟨x, hx⟩ else 0
  have hp : p ∈ Polynomial.degreeLT K t := by
    rw [mem_degreeLT]
    exact (Lagrange.degree_interpolate_lt _ hα).trans_le (Nat.cast_le.mpr hs)
  refine ⟨⟨p, hp⟩, funext fun u ↦ ?_⟩
  change p.eval (α u.1) = y u
  rw [Lagrange.eval_interpolate_at_node _ hα u.2, dite_eq_left_of_eq_true (eq_true u.2)]

private lemma card_eval_fiber_eq_pow {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    {α : ι → K} {s : Finset ι} (hα : Set.InjOn α s) {t : ℕ} (hs : s.card ≤ t) (y : s → K) :
    (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
        ∀ u : s, R.1.eval (α u.1) = y u).card =
      Fintype.card K ^ (t - s.card) := by
  classical
  let L := evalFinsetLinearMap K α s t
  have hsurj : Function.Surjective L := surjective_evalFinsetLinearMap hα hs
  have hfiber_eq : ∀ w : s → K,
      (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ L R = w).card =
        (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ L R = 0).card := by
    intro w
    obtain ⟨R₀, rfl⟩ := hsurj w
    refine Finset.card_bij (fun R _ ↦ R - R₀) ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR ⊢
      exact ⟨Finset.mem_univ _, by rw [map_sub, hR.2, sub_self]⟩
    · intro R₁ _ R₂ _ h
      exact sub_left_injective h
    · intro R hR
      rw [Finset.mem_filter] at hR
      refine ⟨R + R₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right R R₀⟩
      rw [map_add, hR.2, zero_add]
  have htotal : Fintype.card (Polynomial.degreeLT K t) =
      Fintype.card (s → K) *
        (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ L R = 0).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := L) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl fun w _ ↦ hfiber_eq w, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  have hcard_s : Fintype.card (s → K) = Fintype.card K ^ s.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
  have hpow_split : Fintype.card K ^ t =
      Fintype.card K ^ s.card * Fintype.card K ^ (t - s.card) := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  rw [card_degreeLT, hcard_s, hpow_split] at htotal
  have hker_card :
      (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ L R = 0).card =
        Fintype.card K ^ (t - s.card) :=
    (Nat.mul_left_cancel (pow_pos Fintype.card_pos _) htotal).symm
  have hcongr : (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
      ∀ u : s, R.1.eval (α u.1) = y u) =
        Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ L R = y := by
    ext R
    simp [L, evalFinsetLinearMap, funext_iff]
  rw [hcongr, hfiber_eq y, hker_card]

private lemma card_degreeLT_eval_eq_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {t : ℕ} (ht : 1 ≤ t) (β : K) :
    (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ R.1.eval β = 0).card =
      Fintype.card K ^ (t - 1) := by
  have hinj : Set.InjOn (fun _ : Unit ↦ β) ({()} : Finset Unit) :=
    fun _ _ _ _ _ ↦ Subsingleton.elim _ _
  have hcard1 : ({()} : Finset Unit).card ≤ t := by simpa using ht
  have h := card_eval_fiber_eq_pow hinj hcard1 (fun _ ↦ 0)
  have hcongr : (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ R.1.eval β = 0) =
      Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
        ∀ u : ({()} : Finset Unit), R.1.eval β = 0 := by
    ext R
    simp
  rw [hcongr]
  simpa using h

end EvaluationFibers

/-! ### Part 2: Unconditioned Construction II and Errata 2a Counterexample -/

section UnconditionedConstruction

/-- **Unconditioned Construction II (`full_version.tex:404, 488`)**: the literal randomized trace
repair scheme sampling $\{R_s\}_{0 \le s \le t - 1}$ independently and uniformly from $K$ (so
$R \sim \mathrm{Unif}(K[X]_{< t})$ without excluding $R(\alpha_{j^*}) = 0$). -/
@[expose]
noncomputable def unconditionedSecretSharingScheme {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {m : ℕ}
    (u : Module.Basis ιB B K)
    (χ : Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W))
    (k t : ℕ) :
    PrivateRepairScheme B K α k (Module.finrank B K - m) where
  Rand _ := Polynomial.degreeLT K t
  randPMF _ := uniformPMF (Polynomial.degreeLT K t)
  query jStar R j := secretSharingQuery hα W χ jStar R.1 j
  recover jStar R resp := secretSharingRecover hα W u χ jStar R.1 resp

private lemma query_scalar_factor_ne_zero {B K ι : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K] [Fintype ι]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {z : ℕ} (χ : Module.Basis (Fin z) B (subspacePolynomialRange W))
    (u : ι) (h : Fin z) :
    (χ h : K) * (grsNodalUnit hα u : K) ≠ 0 :=
  mul_ne_zero (Subtype.coe_ne_coe.mpr (χ.ne_zero h)) (grsNodalUnit hα u).ne_zero

private lemma unconditioned_fiber_card_eq_of_aligned {B K ι : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq K]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {z t : ℕ} (hz : 0 < z)
    (χ : Module.Basis (Fin z) B (subspacePolynomialRange W))
    {J : Finset ι} (hJ : J.card ≤ t) (κ : J → K)
    {qObs : J → Fin z → K}
    (halign : ∀ (u : J) (h : Fin z), qObs u h = κ u * ((χ h : K) * (grsNodalUnit hα u.1 : K)))
    {jStar : ι} (hjStar : jStar ∉ J) :
    (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
        ∀ u : J, secretSharingQuery hα W χ jStar R.1 ⟨u.1, fun h ↦ hjStar (h ▸ u.2)⟩ =
          qObs u).card =
      Fintype.card K ^ (t - J.card) := by
  let h₀ : Fin z := ⟨0, hz⟩
  have hiff : ∀ R : Polynomial.degreeLT K t,
      (∀ u : J, secretSharingQuery hα W χ jStar R.1 ⟨u.1, fun h ↦ hjStar (h ▸ u.2)⟩ = qObs u) ↔
        ∀ u : J, R.1.eval (α u.1) = κ u * (α u.1 - α jStar) := by
    intro R
    constructor
    · intro hR u
      have hu := congrFun (hR u) h₀
      rw [secretSharingQuery_apply, halign u h₀, mul_assoc] at hu
      have hdiv : R.1.eval (α u.1) / (α u.1 - α jStar) = κ u :=
        mul_right_cancel₀ (query_scalar_factor_ne_zero hα W χ u.1 h₀) hu
      have hdiff : α u.1 - α jStar ≠ 0 :=
        sub_ne_zero.mpr (hα.ne fun h ↦ hjStar (h ▸ u.2))
      exact (div_eq_iff hdiff).mp hdiv
    · intro hR u
      ext h
      have hdiff : α u.1 - α jStar ≠ 0 :=
        sub_ne_zero.mpr (hα.ne fun heq ↦ hjStar (heq ▸ u.2))
      rw [secretSharingQuery_apply, halign u h, hR u, mul_div_cancel_right₀ _ hdiff, mul_assoc]
  have hfilt : (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
        ∀ u : J, secretSharingQuery hα W χ jStar R.1 ⟨u.1, fun h ↦ hjStar (h ▸ u.2)⟩ = qObs u) =
      Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
        ∀ u : J, R.1.eval (α u.1) = κ u * (α u.1 - α jStar) := by
    ext R
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ hiff R
  rw [hfilt]
  exact card_eval_fiber_eq_pow hα.injOn hJ (fun u ↦ κ u * (α u.1 - α jStar))

/-- **$t$-privacy and conditional correctness of unconditioned Construction II**: when $1 \le t$,
$\dim_B W = m$, and $|B|^m + t - 1 \le |I| - k$, `unconditionedSecretSharingScheme` is $t$-private
with bandwidth $(|I| - 1)([K : B] - m)$, recovers $c_{j^*}$ whenever $R(\alpha_{j^*}) \neq 0$
(an event of probability $1 - |K|^{-1}$), and hits the singular event $R(\alpha_{j^*}) = 0$ with
strictly positive probability $|K|^{-1} > 0$. -/
theorem unconditionedSecretSharing_isTPrivate_and_cond_correct {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {m : ℕ} (hW : Module.finrank B W = m)
    (u : Module.Basis ιB B K)
    (χ : Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W))
    {k t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ m + t - 1 ≤ Fintype.card ι - k) :
    let S := unconditionedSecretSharingScheme hα W u χ k t
    S.IsTPrivate t ∧
      S.bandwidth = (Fintype.card ι - 1) * (Module.finrank B K - m) ∧
      (∀ (jStar : ι) (R : Polynomial.degreeLT K t), R.1.eval (α jStar) ≠ 0 →
        ∀ c ∈ reedSolomonCode α k,
          S.recover jStar R (fun j ↦ helperResponse B (S.query jStar R j) (c j.1)) = c jStar) ∧
      (∀ jStar : ι,
        (S.randPMF jStar).toOuterMeasure
            {R : Polynomial.degreeLT K t | R.1.eval (α jStar) ≠ 0} =
          1 - (Fintype.card K : ℝ≥0∞)⁻¹) ∧
      (∀ jStar : ι,
        (S.randPMF jStar).toOuterMeasure
            {R : Polynomial.degreeLT K t | R.1.eval (α jStar) = 0} =
          (Fintype.card K : ℝ≥0∞)⁻¹ ∧ 0 < (Fintype.card K : ℝ≥0∞)⁻¹) := by
  classical
  dsimp only
  set S := unconditionedSecretSharingScheme hα W u χ k t
  have hq0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqtop : (Fintype.card K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hpow0 : ((Fintype.card K ^ (t - 1) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  have hpowtop : ((Fintype.card K ^ (t - 1) : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hprob_zero : ∀ jStar : ι,
      (S.randPMF jStar).toOuterMeasure {R : Polynomial.degreeLT K t | R.1.eval (α jStar) = 0} =
        (Fintype.card K : ℝ≥0∞)⁻¹ := by
    intro jStar
    change (uniformPMF (Polynomial.degreeLT K t)).toOuterMeasure
      {R : Polynomial.degreeLT K t | R.1.eval (α jStar) = 0} = _
    rw [toOuterMeasure_uniformPMF_apply]
    have hcard0 := card_degreeLT_eval_eq_zero ht (α jStar)
    have hfilt : (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
          R ∈ {R : Polynomial.degreeLT K t | R.1.eval (α jStar) = 0}) =
        Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ R.1.eval (α jStar) = 0 := rfl
    rw [hfilt, hcard0, card_degreeLT]
    have hsplit : ((Fintype.card K ^ t : ℕ) : ℝ≥0∞) =
        ((Fintype.card K ^ (t - 1) : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞) := by
      rw [← Nat.cast_mul, ← pow_succ, Nat.sub_add_cancel ht]
    rw [hsplit, ENNReal.mul_inv (Or.inl hpow0) (Or.inl hpowtop), ← mul_assoc,
      ENNReal.mul_inv_cancel hpow0 hpowtop, one_mul]
  refine ⟨?_, PrivateRepairScheme.bandwidth_eq _, ?_, ?_, ?_⟩
  · rw [PrivateRepairScheme.isTPrivate_iff_uniform_fiber_card_eq S
      (fun _ ↦ (inferInstance : Fintype (Polynomial.degreeLT K t)))
      (fun _ ↦ (inferInstance : Nonempty (Polynomial.degreeLT K t)))
      (fun _ ↦ card_degreeLT K t) (fun _ ↦ rfl) t]
    intro J hJ qObs j₁ j₂ hj₁ hj₂
    by_cases hz : Module.finrank B K - m = 0
    · have hsub : Subsingleton (Fin (Module.finrank B K - m) → K) := by
        rw [hz]
        infer_instance
      have h1 : ∀ R : S.Rand j₁, R ∈ S.marginalCoalitionEvent j₁ hj₁ qObs := fun _ ↦
        (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mpr fun _ ↦
          Subsingleton.elim _ _
      have h2 : ∀ R : S.Rand j₂, R ∈ S.marginalCoalitionEvent j₂ hj₂ qObs := fun _ ↦
        (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mpr fun _ ↦
          Subsingleton.elim _ _
      rw [Finset.filter_true_of_mem (fun R _ ↦ h1 R),
        Finset.filter_true_of_mem (fun R _ ↦ h2 R)]
      dsimp only [S, unconditionedSecretSharingScheme]
    · have hz_pos : 0 < Module.finrank B K - m := Nat.pos_of_ne_zero hz
      by_cases halign : ∃ κ : J → K, ∀ (u : J) (h : Fin (Module.finrank B K - m)),
          qObs u h = κ u * ((χ h : K) * (grsNodalUnit hα u.1 : K))
      · obtain ⟨κ, hκ⟩ := halign
        have hc1 := unconditioned_fiber_card_eq_of_aligned hα W hz_pos χ hJ κ hκ hj₁
        have hc2 := unconditioned_fiber_card_eq_of_aligned hα W hz_pos χ hJ κ hκ hj₂
        have heq1 : (@Finset.filter (S.Rand j₁) (· ∈ S.marginalCoalitionEvent j₁ hj₁ qObs)
              (Classical.decPred _) (@Finset.univ (S.Rand j₁)
                (inferInstance : Fintype (Polynomial.degreeLT K t)))).card =
            (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
              ∀ u : J, secretSharingQuery hα W χ j₁ R.1 ⟨u.1, fun h ↦ hj₁ (h ▸ u.2)⟩ =
                qObs u).card := by
          congr 1
          refine Finset.ext fun R ↦ ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
          · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, ?_⟩
            exact (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mp
              (Finset.mem_filter.mp hR).2
          · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, ?_⟩
            exact (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mpr
              (Finset.mem_filter.mp hR).2
        have heq2 : (@Finset.filter (S.Rand j₂) (· ∈ S.marginalCoalitionEvent j₂ hj₂ qObs)
              (Classical.decPred _) (@Finset.univ (S.Rand j₂)
                (inferInstance : Fintype (Polynomial.degreeLT K t)))).card =
            (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
              ∀ u : J, secretSharingQuery hα W χ j₂ R.1 ⟨u.1, fun h ↦ hj₂ (h ▸ u.2)⟩ =
                qObs u).card := by
          congr 1
          refine Finset.ext fun R ↦ ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
          · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, ?_⟩
            exact (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mp
              (Finset.mem_filter.mp hR).2
          · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, ?_⟩
            exact (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mpr
              (Finset.mem_filter.mp hR).2
        rw [heq1, heq2, hc1, hc2]
      · have hempty : ∀ (j : ι) (hj : j ∉ J),
            (@Finset.filter (S.Rand j) (· ∈ S.marginalCoalitionEvent j hj qObs)
              (Classical.decPred _) (@Finset.univ (S.Rand j)
                (inferInstance : Fintype (Polynomial.degreeLT K t)))).card = 0 := by
          intro j hj
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro R _ hR
          rw [PrivateRepairScheme.mem_marginalCoalitionEvent] at hR
          apply halign
          refine ⟨fun u ↦ R.1.eval (α u.1) / (α u.1 - α j), fun u h ↦ ?_⟩
          have hu := congrFun (hR u) h
          simpa [S, unconditionedSecretSharingScheme, mul_assoc] using hu.symm
        rw [hempty j₁ hj₁, hempty j₂ hj₂]
  · intro jStar R hR_ne c hc
    obtain ⟨f, hf, hfc⟩ := mem_reedSolomonCode.mp hc
    simp_rw [← hfc]
    have hk' : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k := by
      rwa [hW]
    dsimp only [S, unconditionedSecretSharingScheme]
    have hresp : (fun j ↦ helperResponse B (secretSharingQuery hα W χ jStar R.1 j)
          (f.eval (α j.1))) =
        fun j h ↦ Algebra.trace B K
          (secretSharingQuery hα W χ jStar R.1 j h * f.eval (α j.1)) := by
      ext j h
      exact helperResponse_apply B _ _ h
    rw [hresp]
    exact secretSharing_recover_of_eval_ne_zero hα W ht hk' u χ jStar R.2 hR_ne hf
  · intro jStar
    change (uniformPMF (Polynomial.degreeLT K t)).toOuterMeasure
      {R : Polynomial.degreeLT K t | R.1.eval (α jStar) ≠ 0} = _
    rw [toOuterMeasure_uniformPMF_apply]
    have hcard0 := card_degreeLT_eval_eq_zero ht (α jStar)
    have hcomp : (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
          R ∈ {R : Polynomial.degreeLT K t | R.1.eval (α jStar) ≠ 0}).card +
        (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ R.1.eval (α jStar) = 0).card =
        Fintype.card (Polynomial.degreeLT K t) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun R : Polynomial.degreeLT K t ↦ R.1.eval (α jStar) ≠ 0)
      simpa [Finset.card_univ] using h
    have hcard_ne : (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
          R ∈ {R : Polynomial.degreeLT K t | R.1.eval (α jStar) ≠ 0}).card =
        Fintype.card K ^ (t - 1) * (Fintype.card K - 1) := by
      rw [hcard0, card_degreeLT] at hcomp
      have hsplit : Fintype.card K ^ t = Fintype.card K ^ (t - 1) * Fintype.card K := by
        rw [← pow_succ, Nat.sub_add_cancel ht]
      have hmul_sub : Fintype.card K ^ (t - 1) * (Fintype.card K - 1) +
          Fintype.card K ^ (t - 1) = Fintype.card K ^ (t - 1) * Fintype.card K := by
        have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
        calc Fintype.card K ^ (t - 1) * (Fintype.card K - 1) + Fintype.card K ^ (t - 1)
            = Fintype.card K ^ (t - 1) * ((Fintype.card K - 1) + 1) := by ring
          _ = Fintype.card K ^ (t - 1) * Fintype.card K := by rw [Nat.sub_add_cancel h1]
      omega
    rw [hcard_ne, card_degreeLT]
    have hsplit : ((Fintype.card K ^ t : ℕ) : ℝ≥0∞) =
        ((Fintype.card K ^ (t - 1) : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞) := by
      rw [← Nat.cast_mul, ← pow_succ, Nat.sub_add_cancel ht]
    rw [Nat.cast_mul, hsplit, ENNReal.mul_inv (Or.inl hpow0) (Or.inl hpowtop),
      mul_comm ((Fintype.card K ^ (t - 1) : ℕ) : ℝ≥0∞), mul_assoc, ← mul_assoc
        ((Fintype.card K ^ (t - 1) : ℕ) : ℝ≥0∞),
      ENNReal.mul_inv_cancel hpow0 hpowtop, one_mul]
    symm
    refine ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr hq0) ?_
    have hsum1 : ((Fintype.card K - 1 : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ +
        (Fintype.card K : ℝ≥0∞)⁻¹ =
        (((Fintype.card K - 1 : ℕ) : ℝ≥0∞) + 1) * (Fintype.card K : ℝ≥0∞)⁻¹ := by ring
    rw [hsum1, ← Nat.cast_add_one, Nat.sub_add_cancel Fintype.card_pos,
      ENNReal.mul_inv_cancel hq0 hqtop]
  · intro jStar
    exact ⟨hprob_zero jStar, ENNReal.inv_pos.mpr hqtop⟩

/-- Local primality witness for $p = 2$. -/
local instance instFactPrimeTwoSecretSharing : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Local finite-type instance on $\mathbb{F}_4 = \mathrm{GF}(2^2)$. -/
noncomputable local instance instFintypeGF22SecretSharing : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite _

/-- **Errata 2a Counterexample (`full_version.tex:404, 413-415, 488`)**: on the
$[4, 2]_{\mathbb{F}_4}$ Reed–Solomon code over $\mathbb{F}_2$ (`GaloisField 2 2` over `ZMod 2`,
$\ell = 2$, $n = 4$, $k = 2$, $m = 1$, $t = 1$, satisfying $2^1 + 1 - 1 = 2 \le 4 - 2$), uniform
sampling over $\mathbb{F}_4[X]_{< 1}$ in `unconditionedSecretSharingScheme` assigns positive mass
$1 / 4$ to the zero polynomial $R = 0$, which sends zero queries and receives identically zero
helper responses for every codeword, so no reconstruction function `rec` can make `IsCorrect`
hold. -/
theorem errata2a_unconditioned_zero_eval_failure :
    ∃ (α : Fin 4 → GaloisField 2 2) (hα : Function.Injective α)
      (W : Submodule (ZMod 2) (GaloisField 2 2))
      (u : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2))
      (χ : Module.Basis (Fin (Module.finrank (ZMod 2) (GaloisField 2 2) - 1))
        (ZMod 2) (subspacePolynomialRange W)),
      0 < Module.finrank (ZMod 2) W ∧
      Module.finrank (ZMod 2) W < Module.finrank (ZMod 2) (GaloisField 2 2) ∧
      Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) W + 1 - 1 ≤ Fintype.card (Fin 4) - 2 ∧
      let S := unconditionedSecretSharingScheme hα W u χ 2 1
      (0 : Polynomial.degreeLT (GaloisField 2 2) 1) ∈ (S.randPMF 0).support ∧
      (∀ (j : {j : Fin 4 // j ≠ 0}) (c : Fin 4 → GaloisField 2 2),
        helperResponse (ZMod 2) (S.query 0 (0 : Polynomial.degreeLT (GaloisField 2 2) 1) j)
          (c j.1) = 0) ∧
      ¬ S.IsCorrect ∧
      (∀ rec : ∀ jStar : Fin 4, S.Rand jStar →
          ({j : Fin 4 // j ≠ jStar} →
            Fin (Module.finrank (ZMod 2) (GaloisField 2 2) - 1) → ZMod 2) → GaloisField 2 2,
        ¬ ({ S with recover := rec } : PrivateRepairScheme _ _ α 2 _).IsCorrect) ∧
      Nonempty (Fintype (GaloisField 2 2)) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2), ZMod.card, hfin]
    norm_num
  let α : Fin 4 → GaloisField 2 2 := (Fintype.equivFinOfCardEq hcard).symm
  have hα : Function.Injective α := (Fintype.equivFinOfCardEq hcard).symm.injective
  let W : Submodule (ZMod 2) (GaloisField 2 2) := Submodule.span (ZMod 2) {(1 : GaloisField 2 2)}
  have hW : Module.finrank (ZMod 2) W = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 2) ≠ 0)
  let u : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 2) hfin
  have hrange : Module.finrank (ZMod 2) (subspacePolynomialRange W) =
      Module.finrank (ZMod 2) (GaloisField 2 2) - 1 := by
    rw [finrank_subspacePolynomialRange, hW]
  let χ : Module.Basis (Fin (Module.finrank (ZMod 2) (GaloisField 2 2) - 1))
      (ZMod 2) (subspacePolynomialRange W) :=
    Module.finBasisOfFinrankEq (ZMod 2) (subspacePolynomialRange W) hrange
  refine ⟨α, hα, W, u, χ, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [ZMod.card, hW, Fintype.card_fin]
    omega
  · dsimp only
    set S := unconditionedSecretSharingScheme hα W u χ 2 1
    let r0 : Polynomial.degreeLT (GaloisField 2 2) 1 := 0
    have h0mem : r0 ∈ (S.randPMF 0).support := by
      change r0 ∈ (uniformPMF (Polynomial.degreeLT (GaloisField 2 2) 1)).support
      rw [support_uniformPMF]
      exact Set.mem_univ _
    have hresp0 : ∀ (j : {j : Fin 4 // j ≠ 0}) (c : Fin 4 → GaloisField 2 2),
        helperResponse (ZMod 2) (S.query 0 r0 j) (c j.1) = 0 := by
      intro j c
      ext h
      simp [S, unconditionedSecretSharingScheme, r0, helperResponse_apply]
    have hno_rec : ∀ rec : ∀ jStar : Fin 4, S.Rand jStar →
          ({j : Fin 4 // j ≠ jStar} →
            Fin (Module.finrank (ZMod 2) (GaloisField 2 2) - 1) → ZMod 2) → GaloisField 2 2,
        ¬ ({ S with recover := rec } : PrivateRepairScheme _ _ α 2 _).IsCorrect := by
      intro rec hcorr
      rw [PrivateRepairScheme.isCorrect_def] at hcorr
      have hc0 : (fun _ : Fin 4 ↦ (0 : GaloisField 2 2)) ∈ reedSolomonCode α 2 :=
        mem_reedSolomonCode.mpr ⟨0, Submodule.zero_mem _, fun _ ↦ eval_zero⟩
      have hc1 : (fun _ : Fin 4 ↦ (1 : GaloisField 2 2)) ∈ reedSolomonCode α 2 := by
        refine mem_reedSolomonCode.mpr ⟨1, ?_, fun _ ↦ eval_one⟩
        rw [mem_degreeLT, degree_one]
        exact Nat.cast_pos.mpr (by omega)
      have heq0 := hcorr 0 r0 h0mem _ hc0
      have heq1 := hcorr 0 r0 h0mem _ hc1
      have hsame : (fun j : {j : Fin 4 // j ≠ 0} ↦
            helperResponse (ZMod 2) (S.query 0 r0 j)
              ((fun _ : Fin 4 ↦ (0 : GaloisField 2 2)) j.1)) =
          fun j : {j : Fin 4 // j ≠ 0} ↦
            helperResponse (ZMod 2) (S.query 0 r0 j)
              ((fun _ : Fin 4 ↦ (1 : GaloisField 2 2)) j.1) :=
        funext fun j ↦ (hresp0 j (fun _ ↦ 0)).trans (hresp0 j (fun _ ↦ 1)).symm
      dsimp only [S, unconditionedSecretSharingScheme] at hsame heq0 heq1
      rw [hsame] at heq0
      exact zero_ne_one (heq0.symm.trans heq1)
    exact ⟨h0mem, hresp0, hno_rec S.recover, hno_rec, ⟨inferInstance⟩⟩

end UnconditionedConstruction

/-! ### Part 3: Repaired Construction II (`ValidMaskPoly`, `secretSharingScheme`) and Theorem 2 -/

section RepairedSecretSharing

/-- **Valid mask polynomial space (`ValidMaskPoly`)**: the subtype
$\{R \in K[X]_{< t} \mid R(\beta) \neq 0\}$ of degree-$< t$ polynomials non-vanishing at target
evaluation point $\beta \in K$. -/
@[expose]
def ValidMaskPoly (K : Type*) [Field K] (t : ℕ) (β : K) : Type _ :=
  {R : Polynomial.degreeLT K t // R.1.eval β ≠ 0}

/-- Finite-type instance on `ValidMaskPoly K t β` over a finite field `K`. -/
noncomputable instance instFintypeValidMaskPoly {K : Type*} [Field K] [Fintype K]
    (t : ℕ) (β : K) : Fintype (ValidMaskPoly K t β) :=
  @Subtype.fintype (Polynomial.degreeLT K t) (fun R ↦ R.1.eval β ≠ 0)
    (Classical.decPred _) inferInstance

/-- Whenever $1 \le t$, `ValidMaskPoly K t β` is inhabited by the constant polynomial $1$. -/
theorem nonempty_validMaskPoly {K : Type*} [Field K] {t : ℕ} (ht : 1 ≤ t) (β : K) :
    Nonempty (ValidMaskPoly K t β) := by
  refine ⟨⟨⟨1, ?_⟩, ?_⟩⟩
  · rw [mem_degreeLT, degree_one]
    exact Nat.cast_pos.mpr ht
  · rw [eval_one]
    exact one_ne_zero

/-- **Cardinality of `ValidMaskPoly`**: for every finite field $K$, $1 \le t$, and $\beta \in K$,
$|\mathrm{ValidMaskPoly}(K, t, \beta)| = |K|^{t - 1}(|K| - 1)$, independent of $\beta$. -/
theorem card_validMaskPoly {K : Type*} [Field K] [Fintype K] {t : ℕ} (ht : 1 ≤ t) (β : K) :
    Fintype.card (ValidMaskPoly K t β) = Fintype.card K ^ (t - 1) * (Fintype.card K - 1) := by
  classical
  have hsub : Fintype.card (ValidMaskPoly K t β) =
      (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ R.1.eval β ≠ 0).card := by
    dsimp [ValidMaskPoly]
    convert Fintype.card_subtype (fun R : Polynomial.degreeLT K t ↦ R.1.eval β ≠ 0)
  rw [hsub]
  have hcard0 := card_degreeLT_eval_eq_zero ht β
  have hcomp : (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ R.1.eval β ≠ 0).card +
      (Finset.univ.filter fun R : Polynomial.degreeLT K t ↦ R.1.eval β = 0).card =
      Fintype.card (Polynomial.degreeLT K t) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun R : Polynomial.degreeLT K t ↦ R.1.eval β ≠ 0)
    simpa [Finset.card_univ] using h
  rw [hcard0, card_degreeLT] at hcomp
  have hsplit : Fintype.card K ^ t = Fintype.card K ^ (t - 1) * Fintype.card K := by
    rw [← pow_succ, Nat.sub_add_cancel ht]
  have hmul_sub : Fintype.card K ^ (t - 1) * (Fintype.card K - 1) +
      Fintype.card K ^ (t - 1) = Fintype.card K ^ (t - 1) * Fintype.card K := by
    calc Fintype.card K ^ (t - 1) * (Fintype.card K - 1) + Fintype.card K ^ (t - 1)
        = Fintype.card K ^ (t - 1) * ((Fintype.card K - 1) + 1) := by ring
      _ = Fintype.card K ^ (t - 1) * Fintype.card K := by
          rw [Nat.sub_add_cancel Fintype.card_pos]
  omega

/-- **Repaired Construction II (`\label{construction:secret_sharing}`,
`full_version.tex:485-499`)**: the secret-sharing $t$-private single-erasure trace repair scheme
sampling the random mask polynomial $R$ uniformly from `ValidMaskPoly K t (α jStar)`
($R \in K[X]_{< t}$ with $R(\alpha_{j^*}) \neq 0$). -/
@[expose]
noncomputable def secretSharingScheme {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {m : ℕ}
    (u : Module.Basis ιB B K)
    (χ : Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W))
    (k : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    PrivateRepairScheme B K α k (Module.finrank B K - m) where
  Rand jStar := ValidMaskPoly K t (α jStar)
  randPMF jStar := @uniformPMF (ValidMaskPoly K t (α jStar)) inferInstance
    (nonempty_validMaskPoly ht (α jStar))
  query jStar R j := secretSharingQuery hα W χ jStar R.1.1 j
  recover jStar R resp := secretSharingRecover hα W u χ jStar R.1.1 resp

private lemma validMask_fiber_card_lt {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    {α : ι → K} (hα : Function.Injective α)
    {J : Finset ι} {t : ℕ} (hJ_lt : J.card < t) (κ : J → K)
    {jStar : ι} (hjStar : jStar ∉ J) :
    (Finset.univ.filter fun R : ValidMaskPoly K t (α jStar) ↦
        ∀ u : J, R.1.1.eval (α u.1) = κ u * (α u.1 - α jStar)).card =
      Fintype.card K ^ (t - J.card) - Fintype.card K ^ (t - (J.card + 1)) := by
  classical
  let Fall : Finset (Polynomial.degreeLT K t) :=
    Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
      ∀ u : J, R.1.eval (α u.1) = κ u * (α u.1 - α jStar)
  let Fzero : Finset (Polynomial.degreeLT K t) :=
    Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
      (∀ u : J, R.1.eval (α u.1) = κ u * (α u.1 - α jStar)) ∧ R.1.eval (α jStar) = 0
  have hbij : (Finset.univ.filter fun R : ValidMaskPoly K t (α jStar) ↦
        ∀ u : J, R.1.1.eval (α u.1) = κ u * (α u.1 - α jStar)).card =
      (Fall.filter fun R : Polynomial.degreeLT K t ↦ R.1.eval (α jStar) ≠ 0).card := by
    refine Finset.card_bij (fun R _ ↦ R.1) ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR ⊢
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR.2⟩, R.2⟩
    · intro R₁ _ R₂ _ h
      exact Subtype.ext h
    · intro R hR
      rw [Finset.mem_filter] at hR
      obtain ⟨hRall, hRne⟩ := hR
      rw [Finset.mem_filter] at hRall
      exact ⟨⟨R, hRne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRall.2⟩, rfl⟩
  have hpart : (Fall.filter fun R : Polynomial.degreeLT K t ↦ R.1.eval (α jStar) ≠ 0).card +
      Fzero.card = Fall.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Fall) (p := fun R : Polynomial.degreeLT K t ↦ R.1.eval (α jStar) ≠ 0)
    have hneg : (Fall.filter fun R : Polynomial.degreeLT K t ↦ ¬ R.1.eval (α jStar) ≠ 0) =
        Fzero := by
      ext R
      simp [Fall, Fzero]
    rwa [hneg] at h
  have hFall_card : Fall.card = Fintype.card K ^ (t - J.card) :=
    card_eval_fiber_eq_pow hα.injOn hJ_lt.le (fun u ↦ κ u * (α u.1 - α jStar))
  let s' : Finset ι := insert jStar J
  have hs'_card : s'.card = J.card + 1 := Finset.card_insert_of_notMem hjStar
  have hs'_le : s'.card ≤ t := by omega
  let y' : s' → K := fun v ↦
    if hv : v.1 ∈ J then κ ⟨v.1, hv⟩ * (α v.1 - α jStar) else 0
  have hFzero_eq : Fzero =
      Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
        ∀ v : s', R.1.eval (α v.1) = y' v := by
    ext R
    simp only [Fzero, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hRJ, hR0⟩ ⟨v, hv⟩
      rcases Finset.mem_insert.mp hv with rfl | hvJ
      · simp [y', hjStar, hR0]
      · simp [y', hvJ, hRJ ⟨v, hvJ⟩]
    · intro hRs
      refine ⟨fun u ↦ ?_, ?_⟩
      · have hu := hRs ⟨u.1, Finset.mem_insert_of_mem u.2⟩
        simpa [y', u.2] using hu
      · have hj := hRs ⟨jStar, Finset.mem_insert_self jStar J⟩
        simpa [y', hjStar] using hj
  have hFzero_card : Fzero.card = Fintype.card K ^ (t - (J.card + 1)) := by
    rw [hFzero_eq, card_eval_fiber_eq_pow hα.injOn hs'_le y', hs'_card]
  rw [hbij]
  omega

private lemma exists_zero_eval_interpolant_iff {K ι : Type*} [Field K]
    {α : ι → K} (hα : Function.Injective α)
    {J : Finset ι} {t : ℕ} (ht : 1 ≤ t) (κ : J → K)
    {jStar : ι} (hjStar : jStar ∉ J) :
    (∃ R : Polynomial.degreeLT K t,
        (∀ u : J, R.1.eval (α u.1) = κ u * (α u.1 - α jStar)) ∧ R.1.eval (α jStar) = 0) ↔
      ∃ Q ∈ Polynomial.degreeLT K (t - 1), ∀ u : J, Q.eval (α u.1) = κ u := by
  constructor
  · rintro ⟨R, hRJ, hR0⟩
    have hdvd : X - C (α jStar) ∣ R.1 := dvd_iff_isRoot.mpr hR0
    obtain ⟨Q, hQ⟩ := hdvd
    refine ⟨Q, ?_, fun u ↦ ?_⟩
    · by_cases hQ0 : Q = 0
      · rw [hQ0]
        exact Submodule.zero_mem _
      · have hXne : (X - C (α jStar) : K[X]) ≠ 0 := X_sub_C_ne_zero (α jStar)
        have hRne : R.1 ≠ 0 := by
          rw [hQ]
          exact mul_ne_zero hXne hQ0
        have hRdeg : R.1.natDegree < t :=
          (natDegree_lt_iff_degree_lt hRne).mpr (mem_degreeLT.mp R.2)
        rw [hQ, natDegree_mul hXne hQ0, natDegree_X_sub_C] at hRdeg
        rw [mem_degreeLT, degree_eq_natDegree hQ0, Nat.cast_lt]
        omega
    · have hu := hRJ u
      rw [hQ, eval_mul, eval_sub, eval_X, eval_C, mul_comm (κ u)] at hu
      have hdiff : α u.1 - α jStar ≠ 0 :=
        sub_ne_zero.mpr (hα.ne fun heq ↦ hjStar (heq ▸ u.2))
      exact mul_left_cancel₀ hdiff hu
  · rintro ⟨Q, hQdeg, hQJ⟩
    let p : K[X] := (X - C (α jStar)) * Q
    have hp : p ∈ Polynomial.degreeLT K t := by
      by_cases hQ0 : Q = 0
      · simp [p, hQ0]
      · have hXne : (X - C (α jStar) : K[X]) ≠ 0 := X_sub_C_ne_zero (α jStar)
        have hpne : p ≠ 0 := mul_ne_zero hXne hQ0
        have hQnat : Q.natDegree < t - 1 :=
          (natDegree_lt_iff_degree_lt hQ0).mpr (mem_degreeLT.mp hQdeg)
        rw [mem_degreeLT, degree_eq_natDegree hpne, natDegree_mul hXne hQ0,
          natDegree_X_sub_C, Nat.cast_lt]
        omega
    refine ⟨⟨p, hp⟩, fun u ↦ ?_, ?_⟩
    · simp only [p, eval_mul, eval_sub, eval_X, eval_C, hQJ u, mul_comm]
    · simp [p]

private lemma validMask_fiber_card_eq_top {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    {α : ι → K} (hα : Function.Injective α)
    {J : Finset ι} {t : ℕ} (ht : 1 ≤ t) (hJ_eq : J.card = t) (κ : J → K)
    {jStar : ι} (hjStar : jStar ∉ J) :
    (Finset.univ.filter fun R : ValidMaskPoly K t (α jStar) ↦
        ∀ u : J, R.1.1.eval (α u.1) = κ u * (α u.1 - α jStar)).card =
      @ite ℕ (∃ Q ∈ Polynomial.degreeLT K (t - 1), ∀ u : J, Q.eval (α u.1) = κ u)
        (Classical.propDecidable _) 0 1 := by
  classical
  let Fall : Finset (Polynomial.degreeLT K t) :=
    Finset.univ.filter fun R : Polynomial.degreeLT K t ↦
      ∀ u : J, R.1.eval (α u.1) = κ u * (α u.1 - α jStar)
  have hFall_card : Fall.card = 1 := by
    have h := card_eval_fiber_eq_pow hα.injOn hJ_eq.le (fun u ↦ κ u * (α u.1 - α jStar))
    simpa [Fall, hJ_eq] using h
  obtain ⟨R₀, hR₀⟩ := Finset.card_eq_one.mp hFall_card
  have hR₀_mem : R₀ ∈ Fall := hR₀ ▸ Finset.mem_singleton_self R₀
  have hR₀_eval : ∀ u : J, R₀.1.eval (α u.1) = κ u * (α u.1 - α jStar) :=
    (Finset.mem_filter.mp hR₀_mem).2
  have hiff_zero : R₀.1.eval (α jStar) = 0 ↔
      ∃ Q ∈ Polynomial.degreeLT K (t - 1), ∀ u : J, Q.eval (α u.1) = κ u := by
    rw [← exists_zero_eval_interpolant_iff hα ht κ hjStar]
    constructor
    · intro h0
      exact ⟨R₀, hR₀_eval, h0⟩
    · rintro ⟨R, hRJ, hR0⟩
      have hRmem : R ∈ Fall := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRJ⟩
      have hReq : R = R₀ := Finset.mem_singleton.mp (hR₀ ▸ hRmem)
      exact hReq ▸ hR0
  by_cases hQ : ∃ Q ∈ Polynomial.degreeLT K (t - 1), ∀ u : J, Q.eval (α u.1) = κ u
  · suffices h0 : (Finset.univ.filter fun R : ValidMaskPoly K t (α jStar) ↦
        ∀ u : J, R.1.1.eval (α u.1) = κ u * (α u.1 - α jStar)).card = 0 from
      h0.trans (ite_eq_left_iff.mpr fun hn ↦ absurd hQ hn).symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro R _ hR
    have hRmem : R.1 ∈ Fall := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩
    have hReq : R.1 = R₀ := Finset.mem_singleton.mp (hR₀ ▸ hRmem)
    exact R.2 (hReq ▸ hiff_zero.mpr hQ)
  · suffices h1 : (Finset.univ.filter fun R : ValidMaskPoly K t (α jStar) ↦
        ∀ u : J, R.1.1.eval (α u.1) = κ u * (α u.1 - α jStar)).card = 1 from
      h1.trans (ite_eq_right_iff.mpr fun hc ↦ absurd hc hQ).symm
    have hR₀_ne : R₀.1.eval (α jStar) ≠ 0 := fun h0 ↦ hQ (hiff_zero.mp h0)
    refine Finset.card_eq_one.mpr
      ⟨⟨R₀, hR₀_ne⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR₀_eval⟩
    · intro R hR
      rw [Finset.mem_filter] at hR
      have hRmem : R.1 ∈ Fall := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR.2⟩
      have hReq : R.1 = R₀ := Finset.mem_singleton.mp (hR₀ ▸ hRmem)
      exact Subtype.ext hReq

private lemma validMask_query_fiber_eq {B K ι : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq K]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {z t : ℕ} (hz : 0 < z)
    (χ : Module.Basis (Fin z) B (subspacePolynomialRange W))
    {J : Finset ι} (κ : J → K) {qObs : J → Fin z → K}
    (halign : ∀ (u : J) (h : Fin z), qObs u h = κ u * ((χ h : K) * (grsNodalUnit hα u.1 : K)))
    {jStar : ι} (hjStar : jStar ∉ J) :
    (Finset.univ.filter fun R : ValidMaskPoly K t (α jStar) ↦
        ∀ u : J, secretSharingQuery hα W χ jStar R.1.1 ⟨u.1, fun h ↦ hjStar (h ▸ u.2)⟩ =
          qObs u) =
      Finset.univ.filter fun R : ValidMaskPoly K t (α jStar) ↦
        ∀ u : J, R.1.1.eval (α u.1) = κ u * (α u.1 - α jStar) := by
  let h₀ : Fin z := ⟨0, hz⟩
  ext R
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hR u
    have hu := congrFun (hR u) h₀
    rw [secretSharingQuery_apply, halign u h₀, mul_assoc] at hu
    have hdiv : R.1.1.eval (α u.1) / (α u.1 - α jStar) = κ u :=
      mul_right_cancel₀ (query_scalar_factor_ne_zero hα W χ u.1 h₀) hu
    have hdiff : α u.1 - α jStar ≠ 0 :=
      sub_ne_zero.mpr (hα.ne fun heq ↦ hjStar (heq ▸ u.2))
    exact (div_eq_iff hdiff).mp hdiv
  · intro hR u
    ext h
    have hdiff : α u.1 - α jStar ≠ 0 :=
      sub_ne_zero.mpr (hα.ne fun heq ↦ hjStar (heq ▸ u.2))
    rw [secretSharingQuery_apply, halign u h, hR u, mul_div_cancel_right₀ _ hdiff, mul_assoc]

/-- **Theorem 2 (`\label{main-theorem}`, `full_version.tex:413-482`)**: for an $[|I|, k]_K$
Reed–Solomon code over a finite extension $K / B$ with $1 \le t$, $\dim_B W = m$, and
$|B|^m + t - 1 \le |I| - k$, the repaired Construction II scheme `secretSharingScheme` (sampling
$R$ uniformly from `ValidMaskPoly K t (α jStar)`) is deterministically `IsCorrect`, satisfies
`IsTPrivate t`, and achieves download bandwidth $(|I| - 1)([K : B] - m)$ sub-symbols in $B$. -/
theorem theorem_secret_sharing_private_repair {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {m : ℕ} (hW : Module.finrank B W = m)
    (u : Module.Basis ιB B K)
    (χ : Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W))
    {k t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ m + t - 1 ≤ Fintype.card ι - k) :
    (secretSharingScheme hα W u χ k ht).IsCorrect ∧
      (secretSharingScheme hα W u χ k ht).IsTPrivate t ∧
      (secretSharingScheme hα W u χ k ht).bandwidth =
        (Fintype.card ι - 1) * (Module.finrank B K - m) := by
  classical
  set S := secretSharingScheme hα W u χ k ht
  refine ⟨?_, ?_, PrivateRepairScheme.bandwidth_eq _⟩
  · rw [PrivateRepairScheme.isCorrect_iff_degreeLT]
    intro jStar R _ f hf
    have hk' : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k := by
      rwa [hW]
    dsimp only [S, secretSharingScheme]
    have hresp : (fun j ↦ helperResponse B (secretSharingQuery hα W χ jStar R.1.1 j)
          (f.eval (α j.1))) =
        fun j h ↦ Algebra.trace B K
          (secretSharingQuery hα W χ jStar R.1.1 j h * f.eval (α j.1)) := by
      ext j h
      exact helperResponse_apply B _ _ h
    rw [hresp]
    exact secretSharing_recover_of_eval_ne_zero hα W ht hk' u χ jStar R.1.2 R.2 hf
  · rw [PrivateRepairScheme.isTPrivate_iff_uniform_fiber_card_eq S
      (fun j ↦ instFintypeValidMaskPoly t (α j))
      (fun j ↦ nonempty_validMaskPoly ht (α j))
      (fun j ↦ card_validMaskPoly ht (α j))
      (fun _ ↦ rfl) t]
    intro J hJ qObs j₁ j₂ hj₁ hj₂
    by_cases hz : Module.finrank B K - m = 0
    · have hsub : Subsingleton (Fin (Module.finrank B K - m) → K) := by
        rw [hz]
        infer_instance
      have h1 : ∀ R : S.Rand j₁, R ∈ S.marginalCoalitionEvent j₁ hj₁ qObs := fun _ ↦
        (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mpr fun _ ↦
          Subsingleton.elim _ _
      have h2 : ∀ R : S.Rand j₂, R ∈ S.marginalCoalitionEvent j₂ hj₂ qObs := fun _ ↦
        (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mpr fun _ ↦
          Subsingleton.elim _ _
      rw [Finset.filter_true_of_mem (fun R _ ↦ h1 R),
        Finset.filter_true_of_mem (fun R _ ↦ h2 R)]
      dsimp only [S, secretSharingScheme]
      rw [Finset.card_univ, Finset.card_univ,
        card_validMaskPoly ht (α j₁), card_validMaskPoly ht (α j₂)]
    · have hz_pos : 0 < Module.finrank B K - m := Nat.pos_of_ne_zero hz
      by_cases halign : ∃ κ : J → K, ∀ (u : J) (h : Fin (Module.finrank B K - m)),
          qObs u h = κ u * ((χ h : K) * (grsNodalUnit hα u.1 : K))
      · obtain ⟨κ, hκ⟩ := halign
        have hf1 := validMask_query_fiber_eq (t := t) hα W hz_pos χ κ hκ hj₁
        have hf2 := validMask_query_fiber_eq (t := t) hα W hz_pos χ κ hκ hj₂
        have heq1 : (@Finset.filter (S.Rand j₁) (· ∈ S.marginalCoalitionEvent j₁ hj₁ qObs)
              (Classical.decPred _) (@Finset.univ _ (instFintypeValidMaskPoly t (α j₁)))).card =
            (Finset.univ.filter fun R : ValidMaskPoly K t (α j₁) ↦
              ∀ u : J, secretSharingQuery hα W χ j₁ R.1.1 ⟨u.1, fun h ↦ hj₁ (h ▸ u.2)⟩ =
                qObs u).card := by
          congr 1
          refine Finset.ext fun R ↦ ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
          · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, ?_⟩
            exact (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mp
              (Finset.mem_filter.mp hR).2
          · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, ?_⟩
            exact (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mpr
              (Finset.mem_filter.mp hR).2
        have heq2 : (@Finset.filter (S.Rand j₂) (· ∈ S.marginalCoalitionEvent j₂ hj₂ qObs)
              (Classical.decPred _) (@Finset.univ _ (instFintypeValidMaskPoly t (α j₂)))).card =
            (Finset.univ.filter fun R : ValidMaskPoly K t (α j₂) ↦
              ∀ u : J, secretSharingQuery hα W χ j₂ R.1.1 ⟨u.1, fun h ↦ hj₂ (h ▸ u.2)⟩ =
                qObs u).card := by
          congr 1
          refine Finset.ext fun R ↦ ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
          · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, ?_⟩
            exact (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mp
              (Finset.mem_filter.mp hR).2
          · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, ?_⟩
            exact (PrivateRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mpr
              (Finset.mem_filter.mp hR).2
        rw [heq1, heq2, hf1, hf2]
        rcases hJ.lt_or_eq with hJ_lt | hJ_eq
        · rw [validMask_fiber_card_lt hα hJ_lt κ hj₁, validMask_fiber_card_lt hα hJ_lt κ hj₂]
        · rw [validMask_fiber_card_eq_top hα ht hJ_eq κ hj₁,
            validMask_fiber_card_eq_top hα ht hJ_eq κ hj₂]
      · have hempty : ∀ (j : ι) (hj : j ∉ J),
            (@Finset.filter (S.Rand j) (· ∈ S.marginalCoalitionEvent j hj qObs)
              (Classical.decPred _) (@Finset.univ _ (instFintypeValidMaskPoly t (α j)))).card =
              0 := by
          intro j hj
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro R _ hR
          rw [PrivateRepairScheme.mem_marginalCoalitionEvent] at hR
          apply halign
          refine ⟨fun u ↦ R.1.1.eval (α u.1) / (α u.1 - α j), fun u h ↦ ?_⟩
          have hu := congrFun (hR u) h
          simpa [S, secretSharingScheme, mul_assoc] using hu.symm
        rw [hempty j₁ hj₁, hempty j₂ hj₂]

end RepairedSecretSharing

/-! ### Part 4: Example 2 (`\label{ex:toy-2}`) over $\mathbb{F}_8 / \mathbb{F}_2$ -/

section ExampleTwo

/-- Local primality witness for $p = 2$ in Example 2. -/
local instance instFactPrimeTwoExampleTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Local finite-type instance on $\mathbb{F}_8 = \mathrm{GF}(2^3)$ in Example 2. -/
noncomputable local instance instFintypeGF23SecretSharing : Fintype (GaloisField 2 3) :=
  Fintype.ofFinite _

private lemma exists_root_X_cubed_add_X_sq_add_one_f8 :
    ∃ ξ : GaloisField 2 3, ξ ^ 3 + ξ ^ 2 + 1 = 0 := by
  classical
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by decide)
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 3), ZMod.card, hfin]
    norm_num
  have h2 : (2 : GaloisField 2 3) = 0 := by
    change algebraMap (ZMod 2) (GaloisField 2 3) 2 = 0
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [h2z, map_zero]
  have h2P : (2 : (GaloisField 2 3)[X]) = 0 := by
    rw [← C_ofNat, h2, C_0]
  by_contra hno
  push Not at hno
  let P : (GaloisField 2 3)[X] := X * (X - 1) * (X ^ 3 + X + 1)
  have hprod : P * (X ^ 3 + X ^ 2 + 1) = X ^ 8 - X := by
    have hid : P * (X ^ 3 + X ^ 2 + 1) = (X ^ 8 - X) + 2 * (X ^ 5 - X ^ 4) := by
      dsimp [P]
      ring
    rw [hid, h2P, zero_mul, add_zero]
  have hP_eval : ∀ x : GaloisField 2 3, P.eval x = 0 := by
    intro x
    have hx := congrArg (Polynomial.eval x) hprod
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one] at hx
    have hx8 : x ^ 8 - x = 0 := by
      rw [← hcard, FiniteField.pow_card, sub_self]
    rw [hx8] at hx
    exact (mul_eq_zero.mp hx).resolve_right (hno x)
  have hP_deg : P.degree < (Finset.univ : Finset (GaloisField 2 3)).card := by
    have hmon : P.Monic := by
      dsimp [P]
      refine ((monic_X.mul (monic_X_sub_C 1)).mul ?_)
      have h3 : ((X : (GaloisField 2 3)[X]) + 1).degree <
          (X ^ 3 : (GaloisField 2 3)[X]).degree := by
        rw [degree_X_pow]
        exact (degree_add_le X 1).trans_lt (by simp)
      rw [add_assoc]
      exact (monic_X_pow 3).add_of_left h3
    rw [Finset.card_univ, hcard, degree_eq_natDegree hmon.ne_zero]
    have hnd : P.natDegree = 5 := by
      dsimp [P]
      have hmon1 : (X * (X - 1) : (GaloisField 2 3)[X]).Monic := monic_X.mul (monic_X_sub_C 1)
      have hmon2 : (X ^ 3 + X + 1 : (GaloisField 2 3)[X]).Monic := by
        rw [add_assoc]
        refine (monic_X_pow 3).add_of_left ?_
        rw [degree_X_pow]
        exact (degree_add_le X 1).trans_lt (by simp)
      have hnd1 : (X * (X - 1) : (GaloisField 2 3)[X]).natDegree = 2 := by
        rw [← C_1, monic_X.natDegree_mul (monic_X_sub_C 1), natDegree_X, natDegree_X_sub_C]
      have hnd2 : (X ^ 3 + X + 1 : (GaloisField 2 3)[X]).natDegree = 3 := by
        rw [add_assoc, natDegree_add_eq_left_of_degree_lt]
        · exact natDegree_X_pow 3
        · rw [degree_X_pow]
          exact (degree_add_le X 1).trans_lt (by simp)
      rw [hmon1.natDegree_mul hmon2, hnd1, hnd2]
    rw [hnd]
    norm_num
  have hP0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero Finset.univ hP_deg
    (fun x _ ↦ hP_eval x)
  have hP1 := congrArg (fun p : (GaloisField 2 3)[X] ↦ p.coeff 5) hP0
  have hcoeff5 : P.coeff 5 = 1 := by
    have hP_exp : P = X ^ 5 - X ^ 4 + X ^ 3 - X := by
      dsimp [P]
      ring
    rw [hP_exp]
    simp [coeff_X_pow, coeff_X]
  rw [hcoeff5, coeff_zero] at hP1
  exact one_ne_zero hP1

/-- **Example 2 (`\label{ex:toy-2}`, `full_version.tex:501-509`)**: over
$\mathbb{B} = \mathbb{F}_2$ (`ZMod 2`) and $\mathbb{F} = \mathbb{F}_8$ (`GaloisField 2 3`, degree
$\ell = 3$), for the $[8, 5]_{\mathbb{F}_8}$ Reed–Solomon code with $m = 1$
($W = \mathrm{span}_{\mathbb{F}_2}\{1\}$, $L_W(X) = X(X - 1)$) and $t = 2$
($2^1 + 2 - 1 = 3 \le 8 - 5$), Construction II achieves deterministic `IsCorrect`, `IsTPrivate 2`,
and download bandwidth $14 < 15 = 5 \cdot 3$ bits, with generator $\xi \in \mathbb{F}_8$
($\xi^3 + \xi^2 + 1 = 0$), image elements
$\chi_1 = 1 + \xi, \chi_2 = \xi + \xi^2 \in \mathrm{Im}(L_W)$, and valid masks
$R^{(\xi)}(X) = 1 + \xi X$ and $R^{(\xi^2)}(X) = \xi + (\xi^2 + \xi + 1) X$ producing identical
queries $\kappa(0) = \xi^2 + \xi$ and $\kappa(1) = 1$ at nodes $0$ and $1$. -/
theorem example2_secret_sharing_f8 :
    ∃ (ξ : GaloisField 2 3) (α : Fin 8 → GaloisField 2 3) (hα : Function.Injective α)
      (W : Submodule (ZMod 2) (GaloisField 2 3))
      (u : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3))
      (χ : Module.Basis (Fin (Module.finrank (ZMod 2) (GaloisField 2 3) - 1))
        (ZMod 2) (subspacePolynomialRange W)),
      ξ ^ 3 + ξ ^ 2 + 1 = 0 ∧
      W.subspacePolynomial = X * (X - 1) ∧
      1 + ξ ∈ subspacePolynomialRange W ∧
      ξ + ξ ^ 2 ∈ subspacePolynomialRange W ∧
      (secretSharingScheme hα W u χ 5 (by decide : 1 ≤ 2)).IsCorrect ∧
      (secretSharingScheme hα W u χ 5 (by decide : 1 ≤ 2)).IsTPrivate 2 ∧
      (secretSharingScheme hα W u χ 5 (by decide : 1 ≤ 2)).bandwidth = 14 ∧
      (secretSharingScheme hα W u χ 5 (by decide : 1 ≤ 2)).bandwidth <
        5 * Module.finrank (ZMod 2) (GaloisField 2 3) ∧
      (1 + C ξ * X : (GaloisField 2 3)[X]).eval ξ ≠ 0 ∧
      (C ξ + C (ξ ^ 2 + ξ + 1) * X : (GaloisField 2 3)[X]).eval (ξ ^ 2) ≠ 0 ∧
      (1 + C ξ * X : (GaloisField 2 3)[X]).eval 0 / (0 - ξ) = ξ ^ 2 + ξ ∧
      (1 + C ξ * X : (GaloisField 2 3)[X]).eval 1 / (1 - ξ) = 1 ∧
      (C ξ + C (ξ ^ 2 + ξ + 1) * X : (GaloisField 2 3)[X]).eval 0 / (0 - ξ ^ 2) = ξ ^ 2 + ξ ∧
      (C ξ + C (ξ ^ 2 + ξ + 1) * X : (GaloisField 2 3)[X]).eval 1 / (1 - ξ ^ 2) = 1 ∧
      Nonempty (Fintype (GaloisField 2 3)) := by
  classical
  obtain ⟨ξ, hξ⟩ := exists_root_X_cubed_add_X_sq_add_one_f8
  have h2 : (2 : GaloisField 2 3) = 0 := by
    change algebraMap (ZMod 2) (GaloisField 2 3) 2 = 0
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [h2z, map_zero]
  have hchar2 : ∀ x : GaloisField 2 3, x + x = 0 := fun x ↦ by
    calc x + x = 2 * x := ( two_mul x ).symm
      _ = 0 := by rw [h2, zero_mul]
  have hneg : ∀ x : GaloisField 2 3, -x = x := fun x ↦
    neg_eq_iff_add_eq_zero.mpr (hchar2 x)
  have hsub : ∀ x y : GaloisField 2 3, x - y = x + y := fun x y ↦ by
    rw [sub_eq_add_neg, hneg]
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by decide)
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 3), ZMod.card, hfin]
    norm_num
  let α : Fin 8 → GaloisField 2 3 := (Fintype.equivFinOfCardEq hcard).symm
  have hα : Function.Injective α := (Fintype.equivFinOfCardEq hcard).symm.injective
  let W : Submodule (ZMod 2) (GaloisField 2 3) := Submodule.span (ZMod 2) {(1 : GaloisField 2 3)}
  have hW : Module.finrank (ZMod 2) W = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 3) ≠ 0)
  let u : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 3) hfin
  have hrange : Module.finrank (ZMod 2) (subspacePolynomialRange W) =
      Module.finrank (ZMod 2) (GaloisField 2 3) - 1 := by
    rw [finrank_subspacePolynomialRange, hW]
  let χ : Module.Basis (Fin (Module.finrank (ZMod 2) (GaloisField 2 3) - 1))
      (ZMod 2) (subspacePolynomialRange W) :=
    Module.finBasisOfFinrankEq (ZMod 2) (subspacePolynomialRange W) hrange
  have hLW : W.subspacePolynomial = X * (X - 1) := by
    have : Finite W := Module.finite_of_finite (ZMod 2)
    let _ : Fintype W := Fintype.ofFinite W
    have hmem : ∀ x : GaloisField 2 3,
        x ∈ W ↔ ∃ c : ZMod 2, algebraMap (ZMod 2) (GaloisField 2 3) c = x := by
      intro x
      rw [Submodule.mem_span_singleton]
      simp [Algebra.smul_def, eq_comm]
    let f : ZMod 2 → W := fun c ↦ ⟨algebraMap (ZMod 2) (GaloisField 2 3) c, (hmem _).mpr ⟨c, rfl⟩⟩
    have hf_bij : Function.Bijective f :=
      ⟨fun c₁ c₂ h ↦ FaithfulSMul.algebraMap_injective (ZMod 2) (GaloisField 2 3)
          (congrArg Subtype.val h),
       fun ⟨x, hx⟩ ↦ let ⟨c, hc⟩ := (hmem x).mp hx; ⟨c, Subtype.ext hc⟩⟩
    let e : ZMod 2 ≃ W := Equiv.ofBijective f hf_bij
    rw [Submodule.subspacePolynomial_eq_prod]
    have h1 : (∏ w : W, (X - C (w : GaloisField 2 3) : (GaloisField 2 3)[X])) =
        ∏ c : ZMod 2, (X - C (algebraMap (ZMod 2) (GaloisField 2 3) c)) :=
      (Fintype.prod_equiv e
        (fun c : ZMod 2 ↦ (X - C (algebraMap (ZMod 2) (GaloisField 2 3) c) :
          (GaloisField 2 3)[X]))
        (fun w : W ↦ (X - C (w : GaloisField 2 3) : (GaloisField 2 3)[X])) fun _ ↦ rfl).symm
    have h2' : (∏ c : ZMod 2, (X - C (algebraMap (ZMod 2) (GaloisField 2 3) c) :
          (GaloisField 2 3)[X])) =
        ∏ i : Fin 2, (X - C ((i : ℕ) : GaloisField 2 3)) :=
      (Fintype.prod_equiv (ZMod.finEquiv 2).toEquiv
        (fun i : Fin 2 ↦ (X - C ((i : ℕ) : GaloisField 2 3) : (GaloisField 2 3)[X]))
        (fun c : ZMod 2 ↦ (X - C (algebraMap (ZMod 2) (GaloisField 2 3) c) :
          (GaloisField 2 3)[X]))
        (fun i ↦ by fin_cases i <;> rfl)).symm
    rw [h1, h2', Fin.prod_univ_two]
    simp
  have hξ_cube : ξ ^ 3 = ξ ^ 2 + 1 := by
    have h := congrArg (· + (ξ ^ 2 + 1)) hξ
    have h0 : ξ ^ 3 + ξ ^ 2 + 1 + (ξ ^ 2 + 1) = ξ ^ 3 + (ξ ^ 2 + ξ ^ 2) + (1 + 1) := by ring
    simpa [h0, hchar2] using h
  have hξ_fourth : ξ ^ 4 = ξ ^ 2 + ξ + 1 := by
    calc ξ ^ 4 = ξ * ξ ^ 3 := by ring
      _ = ξ * (ξ ^ 2 + 1) := by rw [hξ_cube]
      _ = ξ ^ 3 + ξ := by ring
      _ = ξ ^ 2 + ξ + 1 := by rw [hξ_cube]; ring
  have hξ_ne0 : ξ ≠ 0 := by
    intro h0
    rw [h0] at hξ
    norm_num at hξ
  have hξ_ne1 : ξ ≠ 1 := by
    intro h1
    rw [h1] at hξ
    have hsum1 : (1 : GaloisField 2 3) ^ 3 + 1 ^ 2 + 1 = (1 + 1) + 1 := by ring
    rw [hsum1, hchar2 1, zero_add] at hξ
    exact one_ne_zero hξ
  have h1_add_ξ_ne0 : 1 + ξ ≠ 0 := by
    intro h0
    have h := congrArg (· + ξ) h0
    have h1 : 1 + ξ + ξ = 1 + (ξ + ξ) := by ring
    rw [h1, hchar2, add_zero, zero_add] at h
    exact hξ_ne1 h.symm
  have h1_add_ξ2_ne0 : 1 + ξ ^ 2 ≠ 0 := by
    intro h0
    have hsq : (1 + ξ) ^ 2 = 1 + ξ ^ 2 := by
      calc (1 + ξ) ^ 2 = 1 + ξ ^ 2 + 2 * ξ := by ring
        _ = 1 + ξ ^ 2 := by rw [h2, zero_mul, add_zero]
    exact pow_ne_zero 2 h1_add_ξ_ne0 (hsq.trans h0)
  have hχ1_mem : 1 + ξ ∈ subspacePolynomialRange W := by
    rw [mem_subspacePolynomialRange]
    refine ⟨ξ ^ 2, ?_⟩
    rw [hLW, eval_mul, eval_sub, eval_X, eval_one, hsub]
    calc ξ ^ 2 * (ξ ^ 2 + 1) = ξ ^ 4 + ξ ^ 2 := by ring
      _ = (ξ ^ 2 + ξ + 1) + ξ ^ 2 := by rw [hξ_fourth]
      _ = 1 + ξ + (ξ ^ 2 + ξ ^ 2) := by ring
      _ = 1 + ξ := by rw [hchar2, add_zero]
  have hχ2_mem : ξ + ξ ^ 2 ∈ subspacePolynomialRange W := by
    rw [mem_subspacePolynomialRange]
    refine ⟨ξ, ?_⟩
    rw [hLW, eval_mul, eval_sub, eval_X, eval_one, hsub]
    ring
  have hk : Fintype.card (ZMod 2) ^ 1 + 2 - 1 ≤ Fintype.card (Fin 8) - 5 := by
    rw [ZMod.card, Fintype.card_fin]
    norm_num
  obtain ⟨hcorr, hpriv, hbw⟩ :=
    theorem_secret_sharing_private_repair hα W hW u χ (by decide : 1 ≤ 2) hk
  have hbw_eq : (secretSharingScheme hα W u χ 5 (by decide : 1 ≤ 2)).bandwidth = 14 := by
    rw [hbw, Fintype.card_fin, hfin]
  refine ⟨ξ, α, hα, W, u, χ, hξ, hLW, hχ1_mem, hχ2_mem, hcorr, hpriv, hbw_eq, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ⟨inferInstance⟩⟩
  · rw [hbw_eq, hfin]
    omega
  · simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
    rw [← sq]
    exact h1_add_ξ2_ne0
  · simp only [eval_add, eval_mul, eval_C, eval_X]
    have hev : ξ + (ξ ^ 2 + ξ + 1) * ξ ^ 2 = ξ ^ 2 := by
      calc ξ + (ξ ^ 2 + ξ + 1) * ξ ^ 2 = ξ ^ 4 + ξ ^ 3 + ξ ^ 2 + ξ := by ring
        _ = (ξ ^ 2 + ξ + 1) + (ξ ^ 2 + 1) + ξ ^ 2 + ξ := by rw [hξ_fourth, hξ_cube]
        _ = ξ ^ 2 + (ξ ^ 2 + ξ ^ 2) + (ξ + ξ) + (1 + 1) := by ring
        _ = ξ ^ 2 := by simp [hchar2]
    rw [hev]
    exact pow_ne_zero 2 hξ_ne0
  · simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, mul_zero, add_zero, zero_sub, hneg]
    refine (div_eq_iff hξ_ne0).mpr ?_
    calc 1 = (ξ ^ 3 + ξ ^ 2 + 1) + (ξ ^ 3 + ξ ^ 2) := by
          have : (ξ ^ 3 + ξ ^ 2 + 1) + (ξ ^ 3 + ξ ^ 2) =
              1 + (ξ ^ 3 + ξ ^ 3) + (ξ ^ 2 + ξ ^ 2) := by ring
          rw [this, hchar2, hchar2, add_zero, add_zero]
      _ = ξ ^ 3 + ξ ^ 2 := by rw [hξ, zero_add]
      _ = (ξ ^ 2 + ξ) * ξ := by ring
  · simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, mul_one, hsub]
    exact div_self h1_add_ξ_ne0
  · simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero, zero_sub, hneg]
    have hξ2_ne0 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ_ne0
    refine (div_eq_iff hξ2_ne0).mpr ?_
    calc ξ = ξ * 1 := (mul_one ξ).symm
      _ = ξ * ((ξ ^ 2 + ξ) * ξ) := by
          have hmul1 : (ξ ^ 2 + ξ) * ξ = 1 := by
            calc (ξ ^ 2 + ξ) * ξ = ξ ^ 3 + ξ ^ 2 := by ring
              _ = ξ ^ 2 + 1 + ξ ^ 2 := by rw [hξ_cube]
              _ = 1 + (ξ ^ 2 + ξ ^ 2) := by ring
              _ = 1 := by rw [hchar2, add_zero]
          rw [hmul1]
      _ = (ξ ^ 2 + ξ) * ξ ^ 2 := by ring
  · simp only [eval_add, eval_mul, eval_C, eval_X, mul_one, hsub]
    have hnum : ξ + (ξ ^ 2 + ξ + 1) = 1 + ξ ^ 2 := by
      calc ξ + (ξ ^ 2 + ξ + 1) = 1 + ξ ^ 2 + (ξ + ξ) := by ring
        _ = 1 + ξ ^ 2 := by rw [hchar2, add_zero]
    rw [hnum]
    exact div_self h1_add_ξ2_ne0

end ExampleTwo

end Papers.arxiv_2405_06583
