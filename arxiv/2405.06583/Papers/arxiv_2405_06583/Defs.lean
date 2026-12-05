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

public import PaperLib.InformationTheory.Coding.DauMilenkovicBound
public import PaperLib.InformationTheory.Coding.SubspaceRepair
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Preliminaries, Subspace-Polynomial Repair, and Private Repair Protocol Model

This module formalizes Section II (*Preliminaries*) and Section III.A (*Definition of Private
Repair*, Definition 3) of Kruglik, Kiah, Dau, and Yaakobi, *"Private Repair of a Single Erasure in
Reed-Solomon Codes"* (`arXiv:2405.06583v1`), together with the odd-characteristic sign
counterexample for the linear coefficient $l_0$ in Section II.B:

1. **Section II.A (`\label{def:rs}`, `\label{GRSM}`, `\label{eq:trace_reconstruction}`)**:
   Canonical bridges (`reedSolomonCode_eq_grsCode_ones`, `grsNodalUnit_inv_eq_prod_sub`,
   `parityCheck_sum_eq_zero`, `trace_reconstruction`) to `TauCeti.reedSolomonCode`,
   `TauCeti.grsCode`, `TauCeti.grsNodalUnit`, and `InformationTheory.trace_eq_sum_traceDual`.
2. **Section II.B (`\label{subspace-PCE}`, `\label{eq:paritycheckSP}`,
   `\label{eq:repair_equations}`, Proposition 1 `\label{pro:subspace_repair}`)**:
   Subspace-polynomial parity-check equations, explicit trace recovery operator
   `subspaceRepairRecover`, Proposition 1 (`proposition_subspace_repair`), and the concrete
   counterexample (`errata1_odd_char_linear_coeff_sign`) over $\mathbb{F}_9 / \mathbb{F}_3$ showing
   that the paper's formula $l_0 = -\prod_{w \in W \setminus \{0\}} w$ negates $r_i(\beta)$ and
   recovers $-f(\beta) \neq f(\beta)$ in odd characteristic when $0 < m < \ell$.
3. **Discrete uniform distributions and conditional probability**:
   `uniformPMF`, `uniformPMFOfFinset`, and `discreteCondProb` (wrapping `ProbabilityTheory.cond` on
   `PMF.toMeasure` over the discrete $\sigma$-algebra `⊤`).
4. **Section III.A Definition 3 (`\label{def:private_repair}`)**:
   `PrivateRepairScheme` with fixed trace helper responses $\mathrm{Tr}_{K/B}(q_h \cdot f(\alpha))$,
   deterministic correctness (`IsCorrect`), conditional privacy (`IsTPrivate`), and exact marginal
   and uniform-fiber characterizations (`isTPrivate_iff_marginal_eq`,
   `isTPrivate_iff_uniform_fiber_card_eq`).
-/

public section

open scoped ENNReal
open Polynomial TauCeti InformationTheory

namespace Papers.arxiv_2405_06583

/-! ### Section II.A: Reed–Solomon Codes, Dual Multipliers, and Trace Reconstruction -/

section Preliminaries

/-- **Definition 1 (`\label{def:rs}`), specialization to unit multipliers**: a generalized
Reed–Solomon code $\mathrm{GRS}(\mathcal{A}, k, \mathbf{1})$ with unit multipliers $(1, \dots, 1)$
coincides with the Reed–Solomon code $\mathrm{RS}(\mathcal{A}, k)$. -/
theorem reedSolomonCode_eq_grsCode_ones {K ι : Type*} [Field K]
    (α : ι → K) (k : ℕ) :
    grsCode α (fun _ ↦ (1 : Kˣ)) k = reedSolomonCode α k := by
  ext c
  simp [mem_grsCode, mem_reedSolomonCode]

/-- **Equation (1) (`\label{GRSM}`)**: the inverse of the canonical dual multiplier
$\lambda_{\alpha_i} = \mathrm{grsNodalUnit}\, h\alpha\, i$ equals
$\prod_{j \in I \setminus \{i\}} (\alpha_i - \alpha_j)$. -/
theorem grsNodalUnit_inv_eq_prod_sub {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α) (i : ι) :
    ((grsNodalUnit hα i : K))⁻¹ =
      ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  rw [coe_grsNodalUnit, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ inv_inv _

/-- **Trace-repair parity-check orthogonality (`full_version.tex:210-215`)**: for any message
polynomial $f \in K[X]_{< k}$ and dual parity-check polynomial $r \in K[X]_{< |I| - k}$ (when
$1 \le |I|$), we have $\sum_{j \in I} \lambda_{\alpha_j} f(\alpha_j) r(\alpha_j) = 0$. -/
theorem parityCheck_sum_eq_zero {K ι : Type*} [Field K] [Fintype ι]
    [Nonempty ι] {α : ι → K} (hα : Function.Injective α) {k : ℕ}
    {f r : K[X]} (hf : f ∈ Polynomial.degreeLT K k)
    (hr : r ∈ Polynomial.degreeLT K (Fintype.card ι - k)) :
    ∑ j : ι, (grsNodalUnit hα j : K) * f.eval (α j) * r.eval (α j) = 0 := by
  classical
  obtain ⟨jStar⟩ := ‹Nonempty ι›
  have hiso := grsNodalUnit_mul_eval_eq_neg_sum hα jStar hf hr
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jStar)]
  have hcomm : ∀ j : ι,
      (grsNodalUnit hα j : K) * f.eval (α j) * r.eval (α j) =
        (grsNodalUnit hα j : K) * r.eval (α j) * f.eval (α j) := fun _ ↦ by ring
  simp_rw [hcomm]
  rw [hiso, neg_add_cancel]

/-- **Equation (2) (`\label{eq:trace_reconstruction}`)**: every symbol $x \in K$ is reconstructed
from its $[K : B]$ traces $\mathrm{Tr}_{K/B}(u_i x)$ along a $B$-basis $u$ via its trace-dual
basis $\widetilde{u}$. -/
theorem trace_reconstruction {B K ιB : Type*} [Field B] [Field K] [Algebra B K]
    [FiniteDimensional B K] [Algebra.IsSeparable B K] [Fintype ιB] [DecidableEq ιB]
    (u : Module.Basis ιB B K) (x : K) :
    x = ∑ i : ιB, Algebra.trace B K (u i * x) • u.traceDual i := by
  exact (trace_eq_sum_traceDual u x).symm

end Preliminaries

/-! ### Section II.B: Subspace-Polynomial Repair (Proposition 1) and Errata 1 Counterexample -/

section SubspaceRepairSection

/-- **Equation (3) (`\label{subspace-PCE}`)**: the subspace parity-check polynomial
$r_i(X) = L_W(u_i(X - \beta)) / (X - \beta)$ associated to a finite-dimensional $B$-subspace
$W \le K$, basis element $u_i \in K$, and target evaluation point $\beta \in K$. -/
noncomputable def subspaceParityCheckPoly {B K : Type*} [Field B] [Finite B] [Field K]
    [Algebra B K] (W : Submodule B K) [Module.Finite B W] (ui β : K) : K[X] :=
  subspacePolynomialQuot W ui β

/-- Definitional unfolding of `subspaceParityCheckPoly`. -/
theorem subspaceParityCheckPoly_def {B K : Type*} [Field B] [Finite B] [Field K]
    [Algebra B K] (W : Submodule B K) [Module.Finite B W] (ui β : K) :
    subspaceParityCheckPoly W ui β = subspacePolynomialQuot W ui β := by rfl

/-- **Equation (4) (`\label{eq:paritycheckSP}`)**: whenever $|B|^{\dim_B W} \le |I| - k$ and
$f \in K[X]_{< k}$, the subspace parity-check polynomial
$r_i(X) = L_W(u_i(X - \beta)) / (X - \beta)$ satisfies
$u_i l_0(W) \lambda_\beta f(\beta) = -\sum_{\alpha \neq \beta} r_i(\alpha) \lambda_\alpha f(\alpha)$
with $l_0(W) = [X^1] L_W(X) = \prod_{w \in W \setminus \{0\}} w$. -/
theorem subspace_parityCheck_equation {B K ι : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {k : ℕ}
    (hk : Fintype.card B ^ Module.finrank B W ≤ Fintype.card ι - k)
    {ui : K} (hui : ui ≠ 0) (jStar : ι)
    {f : K[X]} (hf : f ∈ Polynomial.degreeLT K k) :
    ui * subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) * f.eval (α jStar) =
      - ∑ j ∈ Finset.univ.erase jStar,
        (subspaceParityCheckPoly W ui (α jStar)).eval (α j) *
          (grsNodalUnit hα j : K) * f.eval (α j) := by
  have hr : subspaceParityCheckPoly W ui (α jStar) ∈
      Polynomial.degreeLT K (Fintype.card ι - k) := by
    rw [subspaceParityCheckPoly_def, mem_degreeLT]
    exact (degree_subspacePolynomialQuot_lt W hui (α jStar)).trans_le (Nat.cast_le.mpr hk)
  have hiso := grsNodalUnit_mul_eval_eq_neg_sum hα jStar hf hr
  have hlhs :
      ui * subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K) * f.eval (α jStar) =
        (grsNodalUnit hα jStar : K) *
          (subspaceParityCheckPoly W ui (α jStar)).eval (α jStar) * f.eval (α jStar) := by
    rw [subspaceParityCheckPoly_def, eval_subspacePolynomialQuot_self]
    ring
  rw [hlhs, hiso]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Helper query vector $\left(\frac{\lambda_\alpha \chi_h}{\alpha - \beta}\right)_{h}$ sent to
helper node $j \neq j^*$ in the standard subspace-polynomial repair scheme (Proposition 1). -/
noncomputable def subspaceRepairQuery {B K ι ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K] [Fintype ι]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) (j : {j : ι // j ≠ jStar}) : ιV → K :=
  fun h ↦ (χ h : K) * (grsNodalUnit hα j.1 : K) / (α j.1 - α jStar)

/-- Query evaluation lemma for `subspaceRepairQuery`. -/
@[simp]
theorem subspaceRepairQuery_apply {B K ι ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K] [Fintype ι]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) (j : {j : ι // j ≠ jStar}) (h : ιV) :
    subspaceRepairQuery hα W χ jStar j h =
      (χ h : K) * (grsNodalUnit hα j.1 : K) / (α j.1 - α jStar) := by rfl

/-- Explicit reconstruction operator for Proposition 1 (`\label{pro:subspace_repair}`), recovering
$f(\alpha(j^*))$ from the downloaded helper traces
$\tau_{j, h} = \mathrm{Tr}_{K/B}\!\left(\frac{\lambda_{\alpha_j} f(\alpha_j) \chi_h}{\alpha_j -
\beta}\right)$ for $j \neq j^*$. -/
noncomputable def subspaceRepairRecover {B K ι ιB ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype ιV]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (u : Module.Basis ιB B K)
    (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) (resp : {j : ι // j ≠ jStar} → ιV → B) : K :=
  - ∑ i : ιB, ∑ j : {j : ι // j ≠ jStar}, ∑ h : ιV,
    ((χ.repr ⟨W.subspacePolynomial.eval (u i * (α j.1 - α jStar)),
      (mem_subspacePolynomialRange W).mpr ⟨_, rfl⟩⟩) h * resp j h) •
      (Units.mk0 (subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K))
        (mul_ne_zero (subspacePolynomialLinearCoeff_ne_zero W)
          (grsNodalUnit hα jStar).ne_zero) • u).traceDual i

/-- Definitional unfolding of `subspaceRepairRecover`. -/
theorem subspaceRepairRecover_def {B K ι ιB ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype ιV]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (u : Module.Basis ιB B K)
    (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) (resp : {j : ι // j ≠ jStar} → ιV → B) :
    subspaceRepairRecover hα W u χ jStar resp =
      - ∑ i : ιB, ∑ j : {j : ι // j ≠ jStar}, ∑ h : ιV,
        ((χ.repr ⟨W.subspacePolynomial.eval (u i * (α j.1 - α jStar)),
          (mem_subspacePolynomialRange W).mpr ⟨_, rfl⟩⟩) h * resp j h) •
          (Units.mk0 (subspacePolynomialLinearCoeff W * (grsNodalUnit hα jStar : K))
            (mul_ne_zero (subspacePolynomialLinearCoeff_ne_zero W)
              (grsNodalUnit hα jStar).ne_zero) • u).traceDual i := by rfl

/-- **Proposition 1 (`\label{pro:subspace_repair}`)**: in an $[n, k]_K$ Reed–Solomon code
$\mathrm{RS}(\mathcal{A}, k)$ over a finite extension $K / B$ satisfying $|B|^{\dim_B W} \le
|I| - k$, downloading the $[K : B] - \dim_B W$ traces
$\mathrm{Tr}_{K/B}\!\left(\frac{\lambda_{\alpha_j} f(\alpha_j) \chi_h}{\alpha_j - \beta}\right)$
from every helper node $j \neq j^*$ suffices to deterministically reconstruct $f(\alpha_{j^*})$,
with total download $(|I| - 1)([K : B] - \dim_B W)$ sub-symbols in $B$. -/
theorem proposition_subspace_repair {B K ι ιB ιV : Type*}
    [Field B] [Fintype B] [Field K] [Finite K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype ιV]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {k : ℕ}
    (hk : Fintype.card B ^ Module.finrank B W ≤ Fintype.card ι - k)
    (u : Module.Basis ιB B K)
    (χ : Module.Basis ιV B (subspacePolynomialRange W))
    (jStar : ι) {f : K[X]} (hf : f ∈ Polynomial.degreeLT K k) :
    subspaceRepairRecover hα W u χ jStar
        (fun j h ↦ Algebra.trace B K (subspaceRepairQuery hα W χ jStar j h * f.eval (α j.1))) =
      f.eval (α jStar) ∧
      Fintype.card ({j : ι // j ≠ jStar} × ιV) =
        (Fintype.card ι - 1) * (Module.finrank B K - Module.finrank B W) := by
  refine ⟨?_, ?_⟩
  · have hrec := subspacePolynomialRepair_reconstruction hα W hk u χ jStar hf
    rw [hrec]
    dsimp [subspaceRepairRecover]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let e : {j : ι // j ≠ jStar} ≃ {j : ι // j ∈ Finset.univ.erase jStar} :=
      { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
        invFun := fun j ↦ ⟨j.1, Finset.ne_of_mem_erase j.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.sum_coe_sort (Finset.univ.erase jStar)]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · rw [Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq jStar,
      ← Module.finrank_eq_card_basis χ, finrank_subspacePolynomialRange]

private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Errata 1 Counterexample (`full_version.tex:243-253, 263`)**: over $\mathbb{B} = \mathbb{F}_3$
(`ZMod 3`) and $\mathbb{F} = \mathbb{F}_9$ (`GaloisField 3 2`, degree $\ell = 2 > 1$), for the
$1$-dimensional $\mathbb{F}_3$-subspace $W = \mathrm{span}_{\mathbb{F}_3}\{1\}$ ($0 < m = 1 < 2$)
and the $[9, 5]_{\mathbb{F}_9}$ Reed–Solomon code ($3^1 \le 9 - 5$), the paper's formula
$l_0^{\mathrm{paper}} = -\prod_{w \in W \setminus \{0\}} w$ equals $+1$ whereas $[X^1] L_W(X) = -1$,
so $r_i(\beta) = -u_i \neq u_i l_0^{\mathrm{paper}}$, and substituting $l_0^{\mathrm{paper}}$ into
trace reconstruction for the constant codeword $f = 1 \in \mathbb{F}_9[X]_{< 5}$ recovers $-1 \neq
1 = f(\beta)$. -/
theorem errata1_odd_char_linear_coeff_sign :
    ∃ (W : Submodule (ZMod 3) (GaloisField 3 2)),
      0 < Module.finrank (ZMod 3) W ∧
      Module.finrank (ZMod 3) W < Module.finrank (ZMod 3) (GaloisField 3 2) ∧
      ∀ [Fintype W] [DecidableEq (GaloisField 3 2)],
        let l0Paper : GaloisField 3 2 :=
          - ∏ w : {w : W // (w : GaloisField 3 2) ≠ 0}, (w.1 : GaloisField 3 2)
        l0Paper = 1 ∧
          subspacePolynomialLinearCoeff W = -1 ∧
          (subspaceParityCheckPoly W 1 0).eval 0 ≠ 1 * l0Paper ∧
          l0Paper⁻¹ * (subspacePolynomialLinearCoeff W * (1 : GaloisField 3 2)) = -1 ∧
          (-1 : GaloisField 3 2) ≠ 1 ∧
          Nonempty (Fintype W) := by
  let W : Submodule (ZMod 3) (GaloisField 3 2) := Submodule.span (ZMod 3) {(1 : GaloisField 3 2)}
  refine ⟨W, ?_, ?_, fun [Fintype W] [DecidableEq (GaloisField 3 2)] ↦ ?_⟩
  · rw [finrank_span_one_galoisField_three_two]
    omega
  · rw [finrank_span_one_galoisField_three_two, GaloisField.finrank 3 (by decide)]
    omega
  · obtain ⟨hcoeff, hne⟩ := subspacePolynomialLinearCoeff_span_one_galoisField_three_two
    dsimp only
    have hl0 : (- ∏ w : {w : W // (w : GaloisField 3 2) ≠ 0}, (w.1 : GaloisField 3 2)) = 1 := by
      rw [← subspacePolynomialLinearCoeff_eq_prod (W := W), hcoeff, neg_neg]
    refine ⟨hl0, hcoeff, ?_, ?_, hne, ⟨inferInstance⟩⟩
    · rw [subspaceParityCheckPoly_def, eval_subspacePolynomialQuot_self, one_mul, hcoeff, hl0,
        one_mul]
      exact hne
    · rw [hl0, inv_one, one_mul, hcoeff, mul_one]

end SubspaceRepairSection

/-! ### Discrete Uniform Distributions and Conditional Probability -/

section DiscreteProbability

/-- Uniform probability mass function over any nonempty `Fintype`. -/
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- Point mass evaluation of `uniformPMF`. -/
@[simp]
theorem uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by rfl

/-- Support of `uniformPMF` is `Set.univ`. -/
@[simp]
theorem support_uniformPMF (α : Type*) [Fintype α] [Nonempty α] :
    (uniformPMF α).support = Set.univ := by
  ext a
  simp [uniformPMF, ENNReal.natCast_ne_top]

/-- Outer measure of a subset under `uniformPMF` on a finite type. -/
theorem toOuterMeasure_uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [DecidablePred (· ∈ s)] :
    (uniformPMF α).toOuterMeasure s =
      (Finset.univ.filter (· ∈ s)).card * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_apply_fintype]
  have hsum : (∑ x : α, s.indicator (uniformPMF α) x) =
      ∑ _x ∈ Finset.univ.filter (· ∈ s), (Fintype.card α : ℝ≥0∞)⁻¹ := by
    simp_rw [Set.indicator_apply, ← Finset.sum_filter, uniformPMF_apply]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

/-- Uniform probability mass function supported on a nonempty `Finset`. -/
noncomputable def uniformPMFOfFinset {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      have hcongr : ∑ a ∈ s, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) =
          ∑ _a ∈ s, (s.card : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun a ha ↦ by simp [ha]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
        (ENNReal.natCast_ne_top _))
    (fun a ha ↦ by simp [ha])

/-- Point mass evaluation of `uniformPMFOfFinset`. -/
@[simp]
theorem uniformPMFOfFinset_apply {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformPMFOfFinset s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by rfl

/-- Support of `uniformPMFOfFinset s hs` is `(s : Set α)`. -/
@[simp]
theorem support_uniformPMFOfFinset {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) :
    (uniformPMFOfFinset s hs).support = (s : Set α) := by
  ext a
  simp [uniformPMFOfFinset, ENNReal.natCast_ne_top]

/-- Outer measure of a predicate event under `uniformPMFOfFinset`. -/
theorem toOuterMeasure_uniformPMFOfFinset_apply {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (E : Set α) [DecidablePred (· ∈ E)] :
    (uniformPMFOfFinset s hs).toOuterMeasure E =
      (s.filter (· ∈ E)).card * (s.card : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_apply]
  have hzero : ∀ a ∉ s.filter (· ∈ E),
      E.indicator (uniformPMFOfFinset s hs) a = 0 := by
    intro a ha
    rw [Finset.mem_filter, not_and] at ha
    by_cases hE : a ∈ E
    · have has : a ∉ s := fun h ↦ ha h hE
      simp [hE, has]
    · simp [hE]
  rw [tsum_eq_sum hzero]
  have hcongr : ∑ a ∈ s.filter (· ∈ E), E.indicator (uniformPMFOfFinset s hs) a =
      ∑ _a ∈ s.filter (· ∈ E), (s.card : ℝ≥0∞)⁻¹ := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_filter] at ha
    simp [ha.1, ha.2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-- Discrete conditional probability $\Pr_p(A \mid E) = p.\mathrm{toMeasure}[A \mid E]$ evaluated
via `ProbabilityTheory.cond` on the discrete measurable space `⊤ : MeasurableSpace Ω`. -/
noncomputable def discreteCondProb {Ω : Type*} (p : PMF Ω) (A E : Set Ω) : ℝ≥0∞ :=
  @ProbabilityTheory.cond Ω ⊤ (@PMF.toMeasure Ω ⊤ p) E A

/-- Definitional unfolding of `discreteCondProb`. -/
theorem discreteCondProb_def {Ω : Type*} (p : PMF Ω) (A E : Set Ω) :
    discreteCondProb p A E =
      @ProbabilityTheory.cond Ω ⊤ (@PMF.toMeasure Ω ⊤ p) E A := by rfl

/-- Explicit ratio formula $\Pr_p(A \mid E) = p(E)^{-1} \cdot p(E \cap A)$ in terms of
`PMF.toOuterMeasure`. -/
theorem discreteCondProb_eq {Ω : Type*} (p : PMF Ω) (A E : Set Ω) :
    discreteCondProb p A E = (p.toOuterMeasure E)⁻¹ * p.toOuterMeasure (E ∩ A) := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  rw [discreteCondProb_def,
    ProbabilityTheory.cond_apply (s := E) MeasurableSpace.measurableSet_top,
    PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toMeasure_apply_eq_toOuterMeasure]

end DiscreteProbability

/-! ### Section III.A: Definition 3 (`PrivateRepairScheme`) and Privacy Equivalences -/

section PrivateRepair

/-- Fixed trace helper response $\mathsf{R}^{(\beta)}(\alpha) =
\big(\mathrm{Tr}_{K/B}(q_1 f(\alpha)), \dots, \mathrm{Tr}_{K/B}(q_z f(\alpha))\big) \in B^z$
computed by each helper node in Definitions 3 and 4 (`full_version.tex:303, 518`). -/
noncomputable def helperResponse (B : Type*) {K : Type*} [Field B] [Field K] [Algebra B K]
    {z : ℕ} (q : Fin z → K) (val : K) : Fin z → B :=
  fun h ↦ Algebra.trace B K (q h * val)

/-- Coordinate evaluation of `helperResponse`. -/
@[simp]
theorem helperResponse_apply (B : Type*) {K : Type*} [Field B] [Field K] [Algebra B K]
    {z : ℕ} (q : Fin z → K) (val : K) (h : Fin z) :
    helperResponse B q val h = Algebra.trace B K (q h * val) := by rfl

/-- **Definition 3 (`\label{def:private_repair}`, `full_version.tex:301-309`)**: a randomized
single-erasure trace repair protocol for $\mathrm{RS}(\mathcal{A}, k)$ over $K / B$ downloading $z$
sub-symbols in $B$ from each of the $|I| - 1$ helper nodes $I \setminus \{j^*\}$. -/
structure PrivateRepairScheme (B K : Type*) [Field B] [Field K] [Algebra B K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → K) (k z : ℕ) where
  /-- Type of private randomness generated by the repair node when repairing coordinate `jStar`. -/
  Rand : ι → Type*
  /-- Probability distribution of the repair node's private randomness for target `jStar`. -/
  randPMF : ∀ jStar : ι, PMF (Rand jStar)
  /-- Query vector $\mathsf{Q}^{(\beta)}(\alpha_j) \in K^z$ sent to helper node $j \neq j^*$. -/
  query : ∀ jStar : ι, Rand jStar → {j : ι // j ≠ jStar} → Fin z → K
  /-- Reconstruction map recovering $c_{j^*}$ from the repair node's randomness and the helper
  responses $\{\mathsf{R}^{(\beta)}(\alpha_j)\}_{j \neq j^*} \subset B^z$. -/
  recover : ∀ jStar : ι, Rand jStar → ({j : ι // j ≠ jStar} → Fin z → B) → K

namespace PrivateRepairScheme

variable {B K ι : Type*} [Field B] [Field K] [Algebra B K] [Fintype ι] [DecidableEq ι]
  {α : ι → K} {k z : ℕ}

/-- Total repair download bandwidth $(|I| - 1) z$ in sub-symbols of $B$. -/
def bandwidth (_S : PrivateRepairScheme B K α k z) : ℕ :=
  (Fintype.card ι - 1) * z

/-- Unfolding of `PrivateRepairScheme.bandwidth`. -/
@[simp]
theorem bandwidth_eq (S : PrivateRepairScheme B K α k z) :
    S.bandwidth = (Fintype.card ι - 1) * z := by rfl

/-- **Correctness (`\label{def:private_repair}`, item 1)**: for every target coordinate $j^*$,
every randomness draw $r$ in the support of `randPMF jStar`, and every codeword
$c \in \mathrm{RS}(\mathcal{A}, k)$, `recover` deterministically rebuilds $c_{j^*}$ from the trace
responses of all helper nodes $j \neq j^*$. -/
def IsCorrect (S : PrivateRepairScheme B K α k z) : Prop :=
  ∀ (jStar : ι) (r : S.Rand jStar), r ∈ (S.randPMF jStar).support →
    ∀ c ∈ reedSolomonCode α k,
      S.recover jStar r (fun j ↦ helperResponse B (S.query jStar r j) (c j.1)) = c jStar

/-- Definitional unfolding of `PrivateRepairScheme.IsCorrect`. -/
theorem isCorrect_def (S : PrivateRepairScheme B K α k z) :
    S.IsCorrect =
      (∀ (jStar : ι) (r : S.Rand jStar), r ∈ (S.randPMF jStar).support →
        ∀ c ∈ reedSolomonCode α k,
          S.recover jStar r (fun j ↦ helperResponse B (S.query jStar r j) (c j.1)) = c jStar) := by
  rfl

/-- Equivalence between codeword correctness (`IsCorrect`) and polynomial-evaluation correctness
over $f \in K[X]_{< k}$. -/
theorem isCorrect_iff_degreeLT (S : PrivateRepairScheme B K α k z) :
    S.IsCorrect ↔
      ∀ (jStar : ι) (r : S.Rand jStar), r ∈ (S.randPMF jStar).support →
        ∀ f ∈ Polynomial.degreeLT K k,
          S.recover jStar r (fun j ↦ helperResponse B (S.query jStar r j) (f.eval (α j.1))) =
            f.eval (α jStar) := by
  constructor
  · intro hS jStar r hr f hf
    exact hS jStar r hr (fun i ↦ f.eval (α i)) (mem_reedSolomonCode.mpr ⟨f, hf, fun _ ↦ rfl⟩)
  · intro hS jStar r hr c hc
    obtain ⟨f, hf, hfc⟩ := mem_reedSolomonCode.mp hc
    simp_rw [← hfc]
    exact hS jStar r hr f hf

/-- Network-wide query profile at joint state $\omega = \langle j^*, r \rangle$: helper nodes
$u \neq j^*$ receive `some (query j* r u)`, while target node $j^*$ receives `none`. -/
def queryProfile (S : PrivateRepairScheme B K α k z)
    (ω : Σ j : ι, S.Rand j) (u : ι) : Option (Fin z → K) :=
  if h : u = ω.1 then none else some (S.query ω.1 ω.2 ⟨u, h⟩)

/-- Definitional unfolding of `PrivateRepairScheme.queryProfile`. -/
theorem queryProfile_def (S : PrivateRepairScheme B K α k z)
    (ω : Σ j : ι, S.Rand j) (u : ι) :
    S.queryProfile ω u = if h : u = ω.1 then none else some (S.query ω.1 ω.2 ⟨u, h⟩) := by rfl

/-- Evaluating `queryProfile` at the target coordinate yields `none`. -/
@[simp]
theorem queryProfile_self (S : PrivateRepairScheme B K α k z) (ω : Σ j : ι, S.Rand j) :
    S.queryProfile ω ω.1 = none := by
  simp [queryProfile_def]

/-- Evaluating `queryProfile` at a helper coordinate `u ≠ ω.1` yields `some (query ω.1 ω.2 u)`. -/
@[simp]
theorem queryProfile_of_ne (S : PrivateRepairScheme B K α k z)
    (ω : Σ j : ι, S.Rand j) {u : ι} (hu : u ≠ ω.1) :
    S.queryProfile ω u = some (S.query ω.1 ω.2 ⟨u, hu⟩) := by
  simp [queryProfile_def, hu]

/-- Joint distribution over $\Sigma j : \iota, \mathrm{Rand}(j)$ induced by a uniform target prior
$\beta \sim \mathrm{Unif}(\mathcal{A})$ followed by $r \sim \mathrm{randPMF}(\beta)$. -/
noncomputable def jointPMF [Nonempty ι] (S : PrivateRepairScheme B K α k z) :
    PMF (Σ j : ι, S.Rand j) :=
  (uniformPMF ι).bind fun j ↦ (S.randPMF j).map (Sigma.mk j)

/-- Point mass formula for `PrivateRepairScheme.jointPMF`:
$\Pr(\beta = j, R = r) = |I|^{-1} \cdot \mathrm{randPMF}(j)(r)$. -/
@[simp]
theorem jointPMF_apply [Nonempty ι] (S : PrivateRepairScheme B K α k z)
    (j : ι) (r : S.Rand j) :
    S.jointPMF ⟨j, r⟩ = (Fintype.card ι : ℝ≥0∞)⁻¹ * S.randPMF j r := by
  classical
  simp only [jointPMF, PMF.bind_apply, uniformPMF_apply]
  rw [tsum_eq_single j]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single r]
    · simp
    · intro r' hr'
      have hne : (⟨j, r⟩ : Σ i, S.Rand i) ≠ ⟨j, r'⟩ := by
        intro h
        cases h
        exact hr' rfl
      simp only [hne, ↓reduceIte]
  · intro j' hj'
    simp [PMF.map_apply, hj'.symm]

/-- Joint event observed by a helper coalition $J \subseteq I$ receiving query vectors `qObs`. -/
def coalitionEvent (S : PrivateRepairScheme B K α k z)
    (J : Finset ι) (qObs : J → Fin z → K) : Set (Σ j : ι, S.Rand j) :=
  {ω | ∀ u : J, S.queryProfile ω u.1 = some (qObs u)}

/-- Definitional unfolding of `PrivateRepairScheme.coalitionEvent`. -/
theorem coalitionEvent_def (S : PrivateRepairScheme B K α k z)
    (J : Finset ι) (qObs : J → Fin z → K) :
    S.coalitionEvent J qObs = {ω | ∀ u : J, S.queryProfile ω u.1 = some (qObs u)} := by rfl

/-- Membership characterization for `PrivateRepairScheme.coalitionEvent`. -/
@[simp]
theorem mem_coalitionEvent (S : PrivateRepairScheme B K α k z)
    (J : Finset ι) (qObs : J → Fin z → K) (ω : Σ j : ι, S.Rand j) :
    ω ∈ S.coalitionEvent J qObs ↔ ∀ u : J, S.queryProfile ω u.1 = some (qObs u) := Iff.rfl

/-- Marginal randomness fiber at target $j \notin J$ producing the coalition query vectors
`qObs`. -/
def marginalCoalitionEvent (S : PrivateRepairScheme B K α k z)
    {J : Finset ι} (j : ι) (hj : j ∉ J) (qObs : J → Fin z → K) : Set (S.Rand j) :=
  {r | ∀ u : J, S.query j r ⟨u.1, fun h ↦ hj (h ▸ u.2)⟩ = qObs u}

/-- Definitional unfolding of `PrivateRepairScheme.marginalCoalitionEvent`. -/
theorem marginalCoalitionEvent_def (S : PrivateRepairScheme B K α k z)
    {J : Finset ι} (j : ι) (hj : j ∉ J) (qObs : J → Fin z → K) :
    S.marginalCoalitionEvent j hj qObs =
      {r | ∀ u : J, S.query j r ⟨u.1, fun h ↦ hj (h ▸ u.2)⟩ = qObs u} := by rfl

/-- Membership characterization for `PrivateRepairScheme.marginalCoalitionEvent`. -/
@[simp]
theorem mem_marginalCoalitionEvent (S : PrivateRepairScheme B K α k z)
    {J : Finset ι} (j : ι) (hj : j ∉ J) (qObs : J → Fin z → K) (r : S.Rand j) :
    r ∈ S.marginalCoalitionEvent j hj qObs ↔
      ∀ u : J, S.query j r ⟨u.1, fun h ↦ hj (h ▸ u.2)⟩ = qObs u := Iff.rfl

/-- **Privacy (`\label{def:private_repair}`, item 2)**: for every helper coalition $J \subseteq I$
of size $|J| \le t$, every realizable query tuple `qObs` on $J$ (with non-zero probability), and
every candidate target $j^* \notin J$,
$\Pr(\beta = j^* \mid \{\mathsf{Q}^{(\beta)}(\alpha_u) = q_{\mathrm{obs}}(u)\}_{u \in J}) =
\frac{1}{|I| - |J|}$. -/
def IsTPrivate [Nonempty ι] (S : PrivateRepairScheme B K α k z) (t : ℕ) : Prop :=
  ∀ (J : Finset ι), J.card ≤ t →
    ∀ (qObs : J → Fin z → K),
      S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs) ≠ 0 →
        ∀ jStar : ι, jStar ∉ J →
          discreteCondProb S.jointPMF {ω | ω.1 = jStar} (S.coalitionEvent J qObs) =
            ((Fintype.card ι - J.card : ℕ) : ℝ≥0∞)⁻¹

/-- Definitional unfolding of `PrivateRepairScheme.IsTPrivate`. -/
theorem isTPrivate_def [Nonempty ι] (S : PrivateRepairScheme B K α k z) (t : ℕ) :
    S.IsTPrivate t =
      (∀ (J : Finset ι), J.card ≤ t →
        ∀ (qObs : J → Fin z → K),
          S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs) ≠ 0 →
            ∀ jStar : ι, jStar ∉ J →
              discreteCondProb S.jointPMF {ω | ω.1 = jStar} (S.coalitionEvent J qObs) =
                ((Fintype.card ι - J.card : ℕ) : ℝ≥0∞)⁻¹) := by rfl

private lemma jointPMF_inter_target_eq_of_notMem [Nonempty ι]
    (S : PrivateRepairScheme B K α k z) (J : Finset ι) (qObs : J → Fin z → K)
    {j : ι} (hj : j ∉ J) :
    S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs ∩ {ω | ω.1 = j}) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ *
        (S.randPMF j).toOuterMeasure (S.marginalCoalitionEvent j hj qObs) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  have hlhs : ∀ ω : Σ i : ι, S.Rand i,
      (S.coalitionEvent J qObs ∩ {ω | ω.1 = j}).indicator S.jointPMF ω =
        if h : ω.1 = j then
          (Fintype.card ι : ℝ≥0∞)⁻¹ *
            (S.marginalCoalitionEvent j hj qObs).indicator (S.randPMF j) (h ▸ ω.2)
        else 0 := by
    rintro ⟨j', r'⟩
    by_cases hj' : j' = j
    · subst hj'
      by_cases hr : r' ∈ S.marginalCoalitionEvent j' hj qObs
      · have hmem : (⟨j', r'⟩ : Σ i, S.Rand i) ∈
            S.coalitionEvent J qObs ∩ {ω | ω.1 = j'} := by
          refine ⟨fun u ↦ ?_, rfl⟩
          have hne : u.1 ≠ j' := fun h ↦ hj (h ▸ u.2)
          simp [queryProfile, hne, hr u]
        simp [hmem, hr]
      · have hnot : (⟨j', r'⟩ : Σ i, S.Rand i) ∉
            S.coalitionEvent J qObs ∩ {ω | ω.1 = j'} := by
          rintro ⟨hc, _⟩
          apply hr
          intro u
          have hu := hc u
          have hne : u.1 ≠ j' := fun h ↦ hj (h ▸ u.2)
          simpa [queryProfile, hne] using hu
        simp [hnot, hr]
    · simp [hj']
  simp_rw [hlhs]
  rw [tsum_sigma', tsum_eq_single j]
  · simp
  · intro j' hj'
    simp [hj']

private lemma jointPMF_inter_target_eq_of_mem [Nonempty ι]
    (S : PrivateRepairScheme B K α k z) (J : Finset ι) (qObs : J → Fin z → K)
    {j : ι} (hj : j ∈ J) :
    S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs ∩ {ω | ω.1 = j}) = 0 := by
  have hempty : S.coalitionEvent J qObs ∩ {ω | ω.1 = j} = ∅ := by
    ext ⟨j', r'⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hc rfl
    have hu := hc ⟨j', hj⟩
    simp [queryProfile] at hu
  simp [hempty]

private lemma jointPMF_coalitionEvent_eq [Nonempty ι] (S : PrivateRepairScheme B K α k z)
    (J : Finset ι) (qObs : J → Fin z → K) :
    S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ *
        ∑ j : {j : ι // j ∉ J},
          (S.randPMF j.1).toOuterMeasure (S.marginalCoalitionEvent j.1 j.2 qObs) := by
  classical
  let f : ι → Set (Σ j : ι, S.Rand j) := fun j ↦ S.coalitionEvent J qObs ∩ {ω | ω.1 = j}
  have hunion : S.coalitionEvent J qObs = ⋃ j : ι, f j := by
    ext ω
    simp [f]
  let _ : MeasurableSpace (Σ j : ι, S.Rand j) := ⊤
  have _ : MeasurableSingletonClass (Σ j : ι, S.Rand j) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hdisj : Pairwise (Function.onFun Disjoint f) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω (hi : ω ∈ f i) (hj' : ω ∈ f j) ↦ hij (hi.2.symm.trans hj'.2)
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure, hunion,
    MeasureTheory.measure_iUnion hdisj (fun _ ↦ MeasurableSpace.measurableSet_top)]
  simp_rw [PMF.toMeasure_apply_eq_toOuterMeasure, f]
  rw [tsum_fintype, Finset.mul_sum]
  have hterm : (∑ b : ι,
        S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs ∩ {ω | ω.1 = b})) =
      ∑ b ∈ Finset.univ.filter (· ∉ J),
        S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs ∩ {ω | ω.1 = b}) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hbnot ↦ ?_
    have hb : b ∈ J := by simpa using hbnot
    exact jointPMF_inter_target_eq_of_mem S J qObs hb
  rw [hterm]
  refine Finset.sum_bij (fun b hb ↦ ⟨b, (Finset.mem_filter.mp hb).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun ⟨b, hb⟩ _ ↦ ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)
    (fun b hb ↦ jointPMF_inter_target_eq_of_notMem S J qObs (Finset.mem_filter.mp hb).2)

private lemma toOuterMeasure_ne_top {Ω : Type*} (p : PMF Ω) (E : Set Ω) :
    p.toOuterMeasure E ≠ ∞ := by
  have huniv : p.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
    exact p.tsum_coe
  have hle : p.toOuterMeasure E ≤ p.toOuterMeasure Set.univ :=
    p.toOuterMeasure.mono (Set.subset_univ E)
  exact ne_top_of_le_ne_top (huniv ▸ ENNReal.one_ne_top) hle

/-- **Marginal-probability characterization of $t$-privacy**: a repair scheme `S` is $t$-private if
and only if for every coalition $J$ of size $|J| \le t$, every query tuple `qObs` on $J$, and every
pair of candidate targets $j_1, j_2 \notin J$, both targets induce the same marginal probability of
observing `qObs`. -/
theorem isTPrivate_iff_marginal_eq [Nonempty ι] (S : PrivateRepairScheme B K α k z) (t : ℕ) :
    S.IsTPrivate t ↔
      ∀ (J : Finset ι), J.card ≤ t →
        ∀ (qObs : J → Fin z → K) (j₁ j₂ : ι) (hj₁ : j₁ ∉ J) (hj₂ : j₂ ∉ J),
          (S.randPMF j₁).toOuterMeasure (S.marginalCoalitionEvent j₁ hj₁ qObs) =
            (S.randPMF j₂).toOuterMeasure (S.marginalCoalitionEvent j₂ hj₂ qObs) := by
  have hn0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hntop : (Fintype.card ι : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hninv0 : (Fintype.card ι : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hntop
  have hninvtop : (Fintype.card ι : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hn0
  constructor
  · intro hpriv J hJ qObs j₁ j₂ hj₁ hj₂
    by_cases hE : S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs) = 0
    · rw [jointPMF_coalitionEvent_eq, mul_eq_zero] at hE
      have hsum0 := hE.resolve_left hninv0
      rw [Finset.sum_eq_zero_iff] at hsum0
      have h1 := hsum0 ⟨j₁, hj₁⟩ (Finset.mem_univ _)
      have h2 := hsum0 ⟨j₂, hj₂⟩ (Finset.mem_univ _)
      exact h1.trans h2.symm
    · have h1 := hpriv J hJ qObs hE j₁ hj₁
      have h2 := hpriv J hJ qObs hE j₂ hj₂
      rw [discreteCondProb_eq, jointPMF_inter_target_eq_of_notMem S J qObs hj₁] at h1
      rw [discreteCondProb_eq, jointPMF_inter_target_eq_of_notMem S J qObs hj₂] at h2
      have hEtop : S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs) ≠ ∞ :=
        toOuterMeasure_ne_top _ _
      have hEinv0 : (S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs))⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr hEtop
      have hEinvtop : (S.jointPMF.toOuterMeasure (S.coalitionEvent J qObs))⁻¹ ≠ ∞ :=
        ENNReal.inv_ne_top.mpr hE
      have heq := (ENNReal.mul_right_inj hEinv0 hEinvtop).mp (h1.trans h2.symm)
      exact (ENNReal.mul_right_inj hninv0 hninvtop).mp heq
  · intro hmarg J hJ qObs hE jStar hjStar
    rw [discreteCondProb_eq, jointPMF_inter_target_eq_of_notMem S J qObs hjStar,
      jointPMF_coalitionEvent_eq]
    have hcongr : (∑ j : {j : ι // j ∉ J},
          (S.randPMF j.1).toOuterMeasure (S.marginalCoalitionEvent j.1 j.2 qObs)) =
        ∑ _j : {j : ι // j ∉ J},
          (S.randPMF jStar).toOuterMeasure (S.marginalCoalitionEvent jStar hjStar qObs) :=
      Finset.sum_congr rfl fun j _ ↦ hmarg J hJ qObs j.1 jStar j.2 hjStar
    have hcard_compl : Fintype.card {j : ι // j ∉ J} = Fintype.card ι - J.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hcongr, Finset.sum_const, Finset.card_univ, hcard_compl, nsmul_eq_mul]
    set p := (S.randPMF jStar).toOuterMeasure (S.marginalCoalitionEvent jStar hjStar qObs)
    set m : ℝ≥0∞ := ((Fintype.card ι - J.card : ℕ) : ℝ≥0∞)
    have hE' : (Fintype.card ι : ℝ≥0∞)⁻¹ * (m * p) ≠ 0 := by
      rwa [jointPMF_coalitionEvent_eq, hcongr, Finset.sum_const, Finset.card_univ, hcard_compl,
        nsmul_eq_mul] at hE
    have hmp0 : m * p ≠ 0 := right_ne_zero_of_mul hE'
    have hm0 : m ≠ 0 := left_ne_zero_of_mul hmp0
    have hp0 : p ≠ 0 := right_ne_zero_of_mul hmp0
    have hmtop : m ≠ ∞ := ENNReal.natCast_ne_top _
    have hptop : p ≠ ∞ := toOuterMeasure_ne_top _ _
    have hc0 : (Fintype.card ι : ℝ≥0∞)⁻¹ * p ≠ 0 := mul_ne_zero hninv0 hp0
    have hctop : (Fintype.card ι : ℝ≥0∞)⁻¹ * p ≠ ∞ := ENNReal.mul_ne_top hninvtop hptop
    have hrew : (Fintype.card ι : ℝ≥0∞)⁻¹ * (m * p) = m * ((Fintype.card ι : ℝ≥0∞)⁻¹ * p) := by
      ring
    rw [hrew, ENNReal.mul_inv (Or.inl hm0) (Or.inl hmtop), mul_assoc,
      ENNReal.inv_mul_cancel hc0 hctop, mul_one]

/-- **Uniform-fiber criterion for $t$-privacy**: if each `randPMF j` is the uniform distribution on
a nonempty finite randomness type `Rand j` of constant cardinality $N$ across all $j \in I$, then
`S` is $t$-private if and only if for every coalition $J$ ($|J| \le t$), every `qObs`, and all
$j_1, j_2 \notin J$, the marginal randomness fibers have equal cardinality. -/
theorem isTPrivate_iff_uniform_fiber_card_eq [Nonempty ι] (S : PrivateRepairScheme B K α k z)
    (fR : ∀ j, Fintype (S.Rand j)) (neR : ∀ j, Nonempty (S.Rand j))
    {N : ℕ} (hcard : ∀ j, @Fintype.card (S.Rand j) (fR j) = N)
    (hunif : ∀ j, S.randPMF j = @uniformPMF (S.Rand j) (fR j) (neR j)) (t : ℕ) :
    S.IsTPrivate t ↔
      ∀ (J : Finset ι), J.card ≤ t →
        ∀ (qObs : J → Fin z → K) (j₁ j₂ : ι) (hj₁ : j₁ ∉ J) (hj₂ : j₂ ∉ J),
          (@Finset.filter (S.Rand j₁) (· ∈ S.marginalCoalitionEvent j₁ hj₁ qObs)
              (Classical.decPred _) (@Finset.univ _ (fR j₁))).card =
            (@Finset.filter (S.Rand j₂) (· ∈ S.marginalCoalitionEvent j₂ hj₂ qObs)
              (Classical.decPred _) (@Finset.univ _ (fR j₂))).card := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    rw [← hcard j₀]
    exact Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero (S.Rand j₀) (fR j₀) (neR j₀))
  have hNtop : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hNinv0 : (N : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hNtop
  have hNinvtop : (N : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hN0
  rw [isTPrivate_iff_marginal_eq]
  refine forall_congr' fun J ↦ imp_congr_right fun _ ↦ forall_congr' fun qObs ↦
    forall_congr' fun j₁ ↦ forall_congr' fun j₂ ↦ forall_congr' fun hj₁ ↦
      forall_congr' fun hj₂ ↦ ?_
  rw [hunif j₁, hunif j₂]
  have h1 := @toOuterMeasure_uniformPMF_apply (S.Rand j₁) (fR j₁) (neR j₁)
    (S.marginalCoalitionEvent j₁ hj₁ qObs) (Classical.decPred _)
  have h2 := @toOuterMeasure_uniformPMF_apply (S.Rand j₂) (fR j₂) (neR j₂)
    (S.marginalCoalitionEvent j₂ hj₂ qObs) (Classical.decPred _)
  rw [h1, h2, hcard j₁, hcard j₂, ENNReal.mul_left_inj hNinv0 hNinvtop, Nat.cast_inj]

end PrivateRepairScheme

end PrivateRepair

end Papers.arxiv_2405_06583
