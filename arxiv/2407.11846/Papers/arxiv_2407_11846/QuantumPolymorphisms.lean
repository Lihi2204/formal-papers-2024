module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "From
   Classical to Quantum: Polymorphisms in Non-Commutative Probability", arXiv:2407.11846 (v2),
   https://arxiv.org/abs/2407.11846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.CompletionTensor
public import PaperLib.Analysis.OperatorDilation.NaimarkDilation
public import PaperLib.Analysis.OperatorDilation.OperatorKernel
public import PaperLib.Analysis.OperatorDilation.OperatorMeasure
public import PaperLib.Analysis.OperatorDilation.ProductOperatorMeasure
public import PaperLib.Analysis.OperatorDilation.ProductProjectionMeasure
public import Papers.arxiv_2407_11846.Classical

/-!
# Quantum Polymorphisms and Operator-Kernel Disintegration (`arXiv:2407.11846v2`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Section 4 of Palle E. T. Jorgensen and James Tian, *"From Classical to Quantum: Polymorphisms in
Non-Commutative Probability"* (`arXiv:2407.11846v2`, `qpoly.tex`).

## Mathematical Overview

Given measurable spaces `(X₁, ℬ₁)` and `(X₂, ℬ₂)` and a complex Hilbert space `H`, a **quantum
polymorphism** (`Q`-version) `Q₁ ← Q → Q₂` consists of a joint positive operator-valued measure
`Q : OperatorDilation.PosOpValMeasure (X₁ × X₂) H` whose coordinate pushforwards recover the
marginal POVMs `Q₁ = Q.map Prod.fst measurable_fst` and `Q₂ = Q.map Prod.snd measurable_snd`.

Via Naimark's dilation `(Q.NaimarkSpace, Q.naimarkIsometry, Q.naimarkPVM)`, the coordinate
pushforwards `naimarkFstPVM Q` and `naimarkSndPVM Q` form commuting projection-valued measures on
`Q.NaimarkSpace` satisfying `Q(A × B) = V† P₁(A) P₂(B) V`, dominating the slice kernels
`sliceFstKernel Q B hB` and `sliceSndKernel Q A hA` by `Q₁.interKernel` and `Q₂.interKernel`,
inducing isometric pullback embeddings `Qᵢ.NaimarkSpace →ₗᵢ[ℂ] Q.NaimarkSpace`, and yielding both
the dilation-space Kolmogorov Radon–Nikodym sandwich identities and the canonical RKHS
`radonNikodymDeriv` compression formulas (along with their tensor-product counterparts for
`Q₁.prod Q₂` on `UniformSpace.Completion (H ⊗[ℂ] H)`).

## Main declarations

- `Papers.arxiv_2407_11846.fstMarginal`, `Papers.arxiv_2407_11846.sndMarginal`,
  `Papers.arxiv_2407_11846.IsQuantumPolymorphism`,
  `Papers.arxiv_2407_11846.IsQuantumPolymorphism.isClassicalPolymorphism_diag`,
  `Papers.arxiv_2407_11846.scalarMeasurePOVM`,
  `Papers.arxiv_2407_11846.isQuantumPolymorphism_scalarMeasurePOVM_iff`:
  quantum polymorphisms, classical diagonal-measure correspondence, and scalar-measure embedding.
- `Papers.arxiv_2407_11846.posSemidef_povm_interKernel`,
  `Papers.arxiv_2407_11846.povm_interKernel_quadratic_eq_norm_sum_sq`,
  `Papers.arxiv_2407_11846.povm_interKernel_quadratic_eq_sum_norm_sq`:
  positive semidefiniteness of the POVM intersection kernel `K(A, B) = Q(A ∩ B)` and Naimark
  dilation quadratic-form identities.
- `Papers.arxiv_2407_11846.sliceFstKernel`, `Papers.arxiv_2407_11846.sliceSndKernel`,
  `Papers.arxiv_2407_11846.posSemidef_sliceFstKernel`,
  `Papers.arxiv_2407_11846.posSemidef_sliceSndKernel`,
  `Papers.arxiv_2407_11846.sliceFst_le_fstMarginal_interKernel`,
  `Papers.arxiv_2407_11846.sliceSnd_le_sndMarginal_interKernel`:
  operator-valued slice kernels and Loewner domination by marginal intersection kernels.
- `Papers.arxiv_2407_11846.fstMarginalPullbackIsometry`,
  `Papers.arxiv_2407_11846.sndMarginalPullbackIsometry`,
  `Papers.arxiv_2407_11846.norm_fstMarginalPullbackIsometry_le`,
  `Papers.arxiv_2407_11846.norm_sndMarginalPullbackIsometry_le`:
  canonical RKHS pullback linear isometries and contraction bounds.
- `Papers.arxiv_2407_11846.naimarkFstPVM`, `Papers.arxiv_2407_11846.naimarkSndPVM`,
  `Papers.arxiv_2407_11846.naimarkFstPVM_proj_comm_naimarkSndPVM_proj`,
  `Papers.arxiv_2407_11846.quantumPolymorphism_op_prod_eq_naimark`,
  `Papers.arxiv_2407_11846.sliceFstKernel_eq_kolmogorov_radonNikodym`,
  `Papers.arxiv_2407_11846.sliceSndKernel_eq_kolmogorov_radonNikodym`,
  `Papers.arxiv_2407_11846.radonNikodymDeriv_sliceFstKernel_eq_compression`,
  `Papers.arxiv_2407_11846.radonNikodymDeriv_sliceSndKernel_eq_compression`:
  non-commutative disintegration in both dilation-space Kolmogorov form and canonical RKHS
  Radon–Nikodym compression form.
- `Papers.arxiv_2407_11846.prod_op_prod_eq_dilation`,
  `Papers.arxiv_2407_11846.prod_op_eq_dilation`,
  `Papers.arxiv_2407_11846.prod_sliceFstKernel_eq_kolmogorov_radonNikodym`,
  `Papers.arxiv_2407_11846.prod_sliceSndKernel_eq_kolmogorov_radonNikodym`,
  `Papers.arxiv_2407_11846.radonNikodymDeriv_prod_sliceFstKernel_eq_compression`,
  `Papers.arxiv_2407_11846.radonNikodymDeriv_prod_sliceSndKernel_eq_compression`:
  tensor-product POVM dilation and Radon–Nikodym formulas in both Kolmogorov and RKHS forms.

## Source correspondence

Corresponds to Section 4 (`\label{sec:4}`, lines 448–628) of
`qpoly.tex` (`arXiv:2407.11846v2`):
- Definition 4.1 (`\label{def:4-1}`, lines 465–476):
  `fstMarginal`, `sndMarginal`, `IsQuantumPolymorphism`, and classical/scalar bridges.
- Lemma 4.2 (`\label{lem:4-2}`, lines 480–497):
  `posSemidef_povm_interKernel`, `povm_interKernel_quadratic_eq_norm_sum_sq`, and
  `povm_interKernel_quadratic_eq_sum_norm_sq`.
- Theorem 4.3 (`\label{thm:4-2}`,
  lines 498–554): `naimarkFstPVM`, `naimarkSndPVM`, `quantumPolymorphism_op_prod_eq_naimark`,
  `sliceFstKernel_eq_kolmogorov_radonNikodym`, `sliceSndKernel_eq_kolmogorov_radonNikodym`,
  `radonNikodymDeriv_sliceFstKernel_eq_compression`, and
  `radonNikodymDeriv_sliceSndKernel_eq_compression`.
- Corollary 4.4 (lines 555–567): `sliceFst_le_fstMarginal_interKernel` and
  `sliceSnd_le_sndMarginal_interKernel`.
- Corollary 4.5 (lines 569–579): `fstMarginalPullbackIsometry`, `sndMarginalPullbackIsometry`,
  `norm_fstMarginalPullbackIsometry_le`, and `norm_sndMarginalPullbackIsometry_le`.
- Theorem 4.6 (`\label{thm:4-5}`,
  lines 581–628): `prod_op_prod_eq_dilation`, `prod_op_eq_dilation`,
  `prod_sliceFstKernel_eq_kolmogorov_radonNikodym`,
  `prod_sliceSndKernel_eq_kolmogorov_radonNikodym`,
  `radonNikodymDeriv_prod_sliceFstKernel_eq_compression`, and
  `radonNikodymDeriv_prod_sliceSndKernel_eq_compression`.

## Formalization Notes

1. In Theorem 4.3 (`\label{thm:4-2}`, lines 498–554), the
   statement writes commuting projection-valued measures `P₁ : ℬ_{X₁} → H` and `P₂ : ℬ_{X₂} → H`
   and equates `dQ(· × B) / dQ₁ = P₂(B)` and `dQ(A × ·) / dQ₂ = P₁(A)` directly to projections.
   As shown by the proof (`\eqref{eq:D4}`), `P₁` and `P₂` act on the Naimark dilation space `K`
   (not on `H` or on the marginal RKHS `H_{Qᵢ}`), where `P₂(B)` and `P₁(A)` serve as Kolmogorov
   Radon–Nikodym sandwich operators `W₁(A₁)† P₂(B) W₁(A₂)` and `W₂(B₁)† P₁(A) W₂(B₂)`, whereas
   the canonical RKHS Radon–Nikodym derivatives on `Q₁.NaimarkSpace` and `Q₂.NaimarkSpace` are the
   isometric compressions `ι₁† P₂(B) ι₁` and `ι₂† P₁(A) ι₂` (which need not be idempotent; see
   `QuantumPolymorphismWitnesses.lean`). In addition, line 548 writes `Q₁(A₁ × A₂)` as a clerical
   typo for `Q₁(A₁ ∩ A₂)`.
2. The same dilation-space vs. canonical-RKHS distinction applies to Theorem 4.6
   (`\label{thm:4-5}`, lines 598–628): `I ⊗ P₂(B)` and
   `P₁(A) ⊗ I` live on `Completion (K ⊗[ℂ] K)` as Kolmogorov sandwich operators, while the
   canonical RKHS Radon–Nikodym derivatives on the marginal RKHS spaces are their isometric
   compressions `ι₁⊗† (I ⊗ P₂(B)) ι₁⊗` and `ι₂⊗† (P₁(A) ⊗ I) ι₂⊗` (see
   `QuantumPolymorphismWitnesses.lean`).
3. In the proof of Lemma 4.2 (line 494), `\sum_{i,j} ⟨P(Aᵢ) V hᵢ, P(Aⱼ) V hⱼ⟩` equals
   `‖∑ᵢ P(Aᵢ) V hᵢ‖²` in general and simplifies to `∑ᵢ ‖P(Aᵢ) V hᵢ‖²` when `{Aᵢ}` are pairwise
   disjoint; the statement of Lemma 4.2 itself holds unconditionally.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set OperatorDilation
open scoped InnerProduct InnerProductSpace ENNReal NNReal ComplexOrder ComplexConjugate
  TensorProduct

namespace Papers.arxiv_2407_11846

/-! ### Quantum polymorphisms and classical/scalar bridges -/

section QuantumPolymorphism

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- First marginal POVM `Q ∘ π₁⁻¹` of a joint POVM `Q` on `X₁ × X₂`. -/
noncomputable def fstMarginal (Q : PosOpValMeasure (X₁ × X₂) H) : PosOpValMeasure X₁ H :=
  Q.map Prod.fst measurable_fst

/-- Second marginal POVM `Q ∘ π₂⁻¹` of a joint POVM `Q` on `X₁ × X₂`. -/
noncomputable def sndMarginal (Q : PosOpValMeasure (X₁ × X₂) H) : PosOpValMeasure X₂ H :=
  Q.map Prod.snd measurable_snd

/-- Definitional characterization of `fstMarginal`. -/
theorem fstMarginal_def (Q : PosOpValMeasure (X₁ × X₂) H) :
    fstMarginal Q = Q.map Prod.fst measurable_fst := by
  rfl

/-- Definitional characterization of `sndMarginal`. -/
theorem sndMarginal_def (Q : PosOpValMeasure (X₁ × X₂) H) :
    sndMarginal Q = Q.map Prod.snd measurable_snd := by
  rfl

/-- Operator evaluation of `fstMarginal Q` on a measurable set `A ⊆ X₁`. -/
@[simp]
theorem fstMarginal_op (Q : PosOpValMeasure (X₁ × X₂) H) (A : Set X₁) (hA : MeasurableSet A) :
    (fstMarginal Q).op A hA = Q.op (A ×ˢ Set.univ) (hA.prod MeasurableSet.univ) := by
  rw [fstMarginal_def, PosOpValMeasure.map_op]
  exact Q.op_congr (by ext ⟨x₁, x₂⟩; simp) (measurable_fst hA) (hA.prod MeasurableSet.univ)

/-- Operator evaluation of `sndMarginal Q` on a measurable set `B ⊆ X₂`. -/
@[simp]
theorem sndMarginal_op (Q : PosOpValMeasure (X₁ × X₂) H) (B : Set X₂) (hB : MeasurableSet B) :
    (sndMarginal Q).op B hB = Q.op (Set.univ ×ˢ B) (MeasurableSet.univ.prod hB) := by
  rw [sndMarginal_def, PosOpValMeasure.map_op]
  exact Q.op_congr (by ext ⟨x₁, x₂⟩; simp) (measurable_snd hB) (MeasurableSet.univ.prod hB)

/-- Diagonal scalar measure of `fstMarginal Q` equals the first marginal `(Q.diag ξ).fst`. -/
@[simp]
theorem fstMarginal_diag (Q : PosOpValMeasure (X₁ × X₂) H) (ξ : H) :
    (fstMarginal Q).diag ξ = (Q.diag ξ).fst := by
  exact Q.map_diag Prod.fst measurable_fst ξ

/-- Diagonal scalar measure of `sndMarginal Q` equals the second marginal `(Q.diag ξ).snd`. -/
@[simp]
theorem sndMarginal_diag (Q : PosOpValMeasure (X₁ × X₂) H) (ξ : H) :
    (sndMarginal Q).diag ξ = (Q.diag ξ).snd := by
  exact Q.map_diag Prod.snd measurable_snd ξ

/-- A triple `(Q, Q₁, Q₂)` of POVMs forms a **quantum polymorphism** (`Q₁ ← Q → Q₂`) when the
coordinate pushforwards of `Q` along `Prod.fst` and `Prod.snd` equal `Q₁` and `Q₂`. -/
def IsQuantumPolymorphism (Q : PosOpValMeasure (X₁ × X₂) H)
    (Q₁ : PosOpValMeasure X₁ H) (Q₂ : PosOpValMeasure X₂ H) : Prop :=
  Q.map Prod.fst measurable_fst = Q₁ ∧ Q.map Prod.snd measurable_snd = Q₂

/-- Definitional characterization of `IsQuantumPolymorphism`. -/
theorem isQuantumPolymorphism_def (Q : PosOpValMeasure (X₁ × X₂) H)
    (Q₁ : PosOpValMeasure X₁ H) (Q₂ : PosOpValMeasure X₂ H) :
    IsQuantumPolymorphism Q Q₁ Q₂ =
      (Q.map Prod.fst measurable_fst = Q₁ ∧ Q.map Prod.snd measurable_snd = Q₂) := by
  rfl

/-- Characterization of `IsQuantumPolymorphism` via coordinate pushforwards. -/
@[simp]
theorem isQuantumPolymorphism_iff (Q : PosOpValMeasure (X₁ × X₂) H)
    (Q₁ : PosOpValMeasure X₁ H) (Q₂ : PosOpValMeasure X₂ H) :
    IsQuantumPolymorphism Q Q₁ Q₂ ↔
      Q.map Prod.fst measurable_fst = Q₁ ∧ Q.map Prod.snd measurable_snd = Q₂ := by
  rfl

/-- Characterization of `IsQuantumPolymorphism` via `fstMarginal` and `sndMarginal`. -/
theorem isQuantumPolymorphism_iff_marginals (Q : PosOpValMeasure (X₁ × X₂) H)
    (Q₁ : PosOpValMeasure X₁ H) (Q₂ : PosOpValMeasure X₂ H) :
    IsQuantumPolymorphism Q Q₁ Q₂ ↔ fstMarginal Q = Q₁ ∧ sndMarginal Q = Q₂ := by
  rfl

/-- Every joint POVM forms a quantum polymorphism with its own coordinate marginals. -/
theorem isQuantumPolymorphism_marginals (Q : PosOpValMeasure (X₁ × X₂) H) :
    IsQuantumPolymorphism Q (fstMarginal Q) (sndMarginal Q) := by
  exact ⟨rfl, rfl⟩

/-- Every joint POVM forms a quantum polymorphism with its `Prod.fst` and `Prod.snd` pushforwards.
-/
theorem isQuantumPolymorphism_map_marginals (Q : PosOpValMeasure (X₁ × X₂) H) :
    IsQuantumPolymorphism Q (Q.map Prod.fst measurable_fst) (Q.map Prod.snd measurable_snd) := by
  exact ⟨rfl, rfl⟩

/-- First marginal identity for a quantum polymorphism. -/
theorem IsQuantumPolymorphism.fst_eq {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) :
    fstMarginal Q = Q₁ :=
  hQ.1

/-- Second marginal identity for a quantum polymorphism. -/
theorem IsQuantumPolymorphism.snd_eq {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) :
    sndMarginal Q = Q₂ :=
  hQ.2

/-- First marginal operator identity `Q₁(A) = Q(A × X₂)` for a quantum polymorphism. -/
theorem IsQuantumPolymorphism.op_prod_univ {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (A : Set X₁) (hA : MeasurableSet A) :
    Q₁.op A hA = Q.op (A ×ˢ Set.univ) (hA.prod MeasurableSet.univ) := by
  rw [← hQ.fst_eq, fstMarginal_op]

/-- Second marginal operator identity `Q₂(B) = Q(X₁ × B)` for a quantum polymorphism. -/
theorem IsQuantumPolymorphism.op_univ_prod {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (B : Set X₂) (hB : MeasurableSet B) :
    Q₂.op B hB = Q.op (Set.univ ×ˢ B) (MeasurableSet.univ.prod hB) := by
  rw [← hQ.snd_eq, sndMarginal_op]

/-- Swapping coordinates reverses a quantum polymorphism between `Q₁` and `Q₂`. -/
theorem IsQuantumPolymorphism.symm {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) :
    IsQuantumPolymorphism (Q.map Prod.swap measurable_swap) Q₂ Q₁ := by
  refine ⟨?_, ?_⟩
  · rw [PosOpValMeasure.map_map]
    exact hQ.2
  · rw [PosOpValMeasure.map_map]
    exact hQ.1

/-- Symmetry equivalence for quantum polymorphisms under `Prod.swap`. -/
theorem isQuantumPolymorphism_swap_iff (Q : PosOpValMeasure (X₁ × X₂) H)
    (Q₁ : PosOpValMeasure X₁ H) (Q₂ : PosOpValMeasure X₂ H) :
    IsQuantumPolymorphism (Q.map Prod.swap measurable_swap) Q₂ Q₁ ↔
      IsQuantumPolymorphism Q Q₁ Q₂ := by
  refine ⟨fun h ↦ ?_, IsQuantumPolymorphism.symm⟩
  have hsym := h.symm
  rw [PosOpValMeasure.map_map] at hsym
  have hid : (Prod.swap ∘ Prod.swap : X₁ × X₂ → X₁ × X₂) = id := Prod.swap_swap_eq
  simpa [hid, PosOpValMeasure.map_id] using hsym

/-- Every vector state `ξ : H` sends a quantum polymorphism `(Q, Q₁, Q₂)` to a classical
polymorphism `(Q.diag ξ, Q₁.diag ξ, Q₂.diag ξ)` of scalar measures. -/
theorem IsQuantumPolymorphism.isClassicalPolymorphism_diag {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (ξ : H) :
    IsClassicalPolymorphism (Q.diag ξ) (Q₁.diag ξ) (Q₂.diag ξ) := by
  rw [isClassicalPolymorphism_iff, ← fstMarginal_diag, ← sndMarginal_diag, hQ.fst_eq, hQ.snd_eq]
  exact ⟨rfl, rfl⟩

/-- A triple `(Q, Q₁, Q₂)` is a quantum polymorphism if and only if `(Q.diag ξ, Q₁.diag ξ,
Q₂.diag ξ)` is a classical polymorphism for every `ξ : H`. -/
theorem isQuantumPolymorphism_iff_forall_diag (Q : PosOpValMeasure (X₁ × X₂) H)
    (Q₁ : PosOpValMeasure X₁ H) (Q₂ : PosOpValMeasure X₂ H) :
    IsQuantumPolymorphism Q Q₁ Q₂ ↔
      ∀ ξ : H, IsClassicalPolymorphism (Q.diag ξ) (Q₁.diag ξ) (Q₂.diag ξ) := by
  constructor
  · exact IsQuantumPolymorphism.isClassicalPolymorphism_diag
  · intro h
    rw [isQuantumPolymorphism_iff_marginals, PosOpValMeasure.ext_iff_diag,
      PosOpValMeasure.ext_iff_diag]
    exact ⟨fun ξ ↦ (fstMarginal_diag Q ξ).trans ((isClassicalPolymorphism_iff _ _ _).mp (h ξ)).1,
      fun ξ ↦ (sndMarginal_diag Q ξ).trans ((isClassicalPolymorphism_iff _ _ _).mp (h ξ)).2⟩

/-- For any unit vector `ξ : H` (`‖ξ‖ = 1`), the induced classical polymorphism `Q.diag ξ` is a
probability measure. -/
theorem IsQuantumPolymorphism.isProbabilityMeasure_diag_of_norm_eq_one
    {Q : PosOpValMeasure (X₁ × X₂) H} {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (_hQ : IsQuantumPolymorphism Q Q₁ Q₂) {ξ : H} (hξ : ‖ξ‖ = 1) :
    IsProbabilityMeasure (Q.diag ξ) := by
  refine ⟨?_⟩
  rw [Q.diag_univ ξ, ← ofReal_norm, hξ, ENNReal.ofReal_one, one_pow]

end QuantumPolymorphism

/-- Embedding of a scalar probability measure `ν` on `X` as the scalar POVM `B ↦ ν(B) • id_H`. -/
noncomputable def scalarMeasurePOVM {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    PosOpValMeasure X H where
  op B _ := ((ν.real B : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H
  diag ξ := (‖ξ‖₊ ^ 2) • ν
  diag_finite _ := inferInstance
  inner_op B _ ξ := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul,
      ENNReal.coe_toReal, NNReal.coe_pow, coe_nnNorm, Measure.real_def]
    rw [← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul, mul_comm]
  op_univ := by
    simp [Measure.real_def, measure_univ]

section QuantumPolymorphismScalar

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Operator evaluation of `scalarMeasurePOVM ν H`. -/
@[simp]
theorem scalarMeasurePOVM_op {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (B : Set X) (hB : MeasurableSet B) :
    (scalarMeasurePOVM ν H).op B hB = ((ν.real B : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H := by
  rfl

/-- Diagonal scalar measure of `scalarMeasurePOVM ν H`. -/
@[simp]
theorem scalarMeasurePOVM_diag {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (ξ : H) :
    (scalarMeasurePOVM ν H).diag ξ = (‖ξ‖₊ ^ 2) • ν := by
  rfl

/-- Pushforward compatibility for `scalarMeasurePOVM`. -/
theorem scalarMeasurePOVM_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) [IsProbabilityMeasure ν] (μ : Measure Y) [IsProbabilityMeasure μ]
    {f : X → Y} (hf : Measurable f) (hμ : ν.map f = μ) :
    (scalarMeasurePOVM ν H).map f hf = scalarMeasurePOVM μ H := by
  refine PosOpValMeasure.ext fun B hB ↦ ?_
  rw [PosOpValMeasure.map_op, scalarMeasurePOVM_op, scalarMeasurePOVM_op,
    Measure.real_def, Measure.real_def, ← hμ, Measure.map_apply hf hB]

/-- Every classical probability polymorphism embeds via `scalarMeasurePOVM` as a quantum
polymorphism, and on any nontrivial Hilbert space `H` the embedding is exact (`iff`). -/
theorem isQuantumPolymorphism_scalarMeasurePOVM_iff [Nontrivial H]
    (ν : Measure (X₁ × X₂)) [IsProbabilityMeasure ν]
    (μ₁ : Measure X₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure X₂) [IsProbabilityMeasure μ₂] :
    IsQuantumPolymorphism (scalarMeasurePOVM ν H)
      (scalarMeasurePOVM μ₁ H) (scalarMeasurePOVM μ₂ H) ↔
      IsClassicalPolymorphism ν μ₁ μ₂ := by
  constructor
  · intro hQ
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
    have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    let u : H := ((‖ξ‖ : ℂ)⁻¹) • ξ
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hnorm]
    have hu_nn : (‖u‖₊ ^ 2 : ℝ≥0) = 1 := by
      ext
      simp [hu]
    have hdiag := hQ.isClassicalPolymorphism_diag u
    simpa [scalarMeasurePOVM_diag, hu_nn] using hdiag
  · rw [isClassicalPolymorphism_iff]
    rintro ⟨h1, h2⟩
    rw [isQuantumPolymorphism_iff]
    exact ⟨scalarMeasurePOVM_map ν μ₁ measurable_fst h1,
      scalarMeasurePOVM_map ν μ₂ measurable_snd h2⟩

end QuantumPolymorphismScalar

/-! ### POVM intersection kernel and Naimark dilation quadratic-form identities -/

section IntersectionKernel

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For any Naimark dilation `(K, V, P)` of a POVM `Q`, every finite quadratic form of the
intersection kernel `K(A, B) = Q(A ∩ B)` equals the squared norm `‖∑ i, P(A i) (V (h i))‖ ^ 2`. -/
theorem povm_interKernel_quadratic_eq_norm_sum_sq {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : PosOpValMeasure X H) (V : H →ₗᵢ[ℂ] K) (P : TauCeti.ProjValMeasure X K)
    (hdil : ∀ (E : Set X) (hE : MeasurableSet E),
      V.toContinuousLinearMap.adjoint ∘L P.proj E hE ∘L V.toContinuousLinearMap = Q.op E hE)
    {n : ℕ} (A : Fin n → Set X) (hA : ∀ i, MeasurableSet (A i)) (h : Fin n → H) :
    ∑ i : Fin n, ∑ j : Fin n, ⟪h i, Q.op (A i ∩ A j) ((hA i).inter (hA j)) (h j)⟫_ℂ =
      ((‖∑ i : Fin n, P.proj (A i) (hA i) (V (h i))‖ ^ 2 : ℝ) : ℂ) := by
  have hterm : ∀ i j : Fin n,
      ⟪h i, Q.op (A i ∩ A j) ((hA i).inter (hA j)) (h j)⟫_ℂ =
        ⟪P.proj (A i) (hA i) (V (h i)), P.proj (A j) (hA j) (V (h j))⟫_ℂ := fun i j ↦ by
    have hadj : (P.proj (A i) (hA i)).adjoint = P.proj (A i) (hA i) :=
      (P.isSelfAdjoint_proj (A i) (hA i)).adjoint_eq
    calc
      ⟪h i, Q.op (A i ∩ A j) ((hA i).inter (hA j)) (h j)⟫_ℂ
          = ⟪V (h i), P.proj (A i ∩ A j) ((hA i).inter (hA j)) (V (h j))⟫_ℂ := by
            rw [← hdil (A i ∩ A j) ((hA i).inter (hA j)), ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
              LinearIsometry.coe_toContinuousLinearMap]
      _ = ⟪V (h i), P.proj (A i) (hA i) (P.proj (A j) (hA j) (V (h j)))⟫_ℂ := by
            rw [← P.proj_inter (A i) (A j) (hA i) (hA j), mul_apply_eq_comp]
      _ = ⟪P.proj (A i) (hA i) (V (h i)), P.proj (A j) (hA j) (V (h j))⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  simp_rw [hterm, ← inner_sum, ← sum_inner]
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- When the measurable sets `A i` are pairwise disjoint, the Naimark dilation quadratic form of
`Q.interKernel` splits orthogonally as `∑ i, ‖P(A i) (V (h i))‖ ^ 2`. -/
theorem povm_interKernel_quadratic_eq_sum_norm_sq {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : PosOpValMeasure X H) (V : H →ₗᵢ[ℂ] K) (P : TauCeti.ProjValMeasure X K)
    (hdil : ∀ (E : Set X) (hE : MeasurableSet E),
      V.toContinuousLinearMap.adjoint ∘L P.proj E hE ∘L V.toContinuousLinearMap = Q.op E hE)
    {n : ℕ} (A : Fin n → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Disjoint on A)) (h : Fin n → H) :
    ∑ i : Fin n, ∑ j : Fin n, ⟪h i, Q.op (A i ∩ A j) ((hA i).inter (hA j)) (h j)⟫_ℂ =
      ∑ i : Fin n, ((‖P.proj (A i) (hA i) (V (h i))‖ ^ 2 : ℝ) : ℂ) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Q.op_congr (Set.inter_self (A i)) ((hA i).inter (hA i)) (hA i), ← hdil (A i) (hA i),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
      P.inner_proj_eq_inner_proj_proj, inner_self_eq_norm_sq_to_K]
    norm_cast
  · intro j _ hji
    have hempty : A i ∩ A j = ∅ := (hdisj hji.symm).eq_bot
    rw [Q.op_congr hempty ((hA i).inter (hA j)) MeasurableSet.empty, Q.op_empty,
      zero_apply, inner_zero_right]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Positive semidefiniteness of the POVM intersection kernel `K(A, B) = Q(A ∩ B)`, proved directly
from Naimark's dilation theorem via `povm_interKernel_quadratic_eq_norm_sum_sq`. -/
theorem posSemidef_povm_interKernel (Q : PosOpValMeasure X H) :
    Q.interKernel.PosSemidef := by
  rw [OperatorDilation.posSemidef_iff_forall_fin]
  intro n A h
  simp only [PosOpValMeasure.interKernel_apply]
  rw [povm_interKernel_quadratic_eq_norm_sum_sq Q Q.naimarkIsometry Q.naimarkPVM
    Q.naimark_dilation (fun i ↦ (A i).1) (fun i ↦ (A i).2) h]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

end IntersectionKernel

/-! ### Commuting Naimark coordinate PVMs, slice kernels, pullbacks, and disintegration -/

section Disintegration

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- First coordinate projection-valued measure `P₁(A) = P_Q(A × X₂)` on `Q.NaimarkSpace`. -/
noncomputable def naimarkFstPVM (Q : PosOpValMeasure (X₁ × X₂) H) :
    TauCeti.ProjValMeasure X₁ Q.NaimarkSpace :=
  Q.naimarkPVM.map Prod.fst measurable_fst

/-- Second coordinate projection-valued measure `P₂(B) = P_Q(X₁ × B)` on `Q.NaimarkSpace`. -/
noncomputable def naimarkSndPVM (Q : PosOpValMeasure (X₁ × X₂) H) :
    TauCeti.ProjValMeasure X₂ Q.NaimarkSpace :=
  Q.naimarkPVM.map Prod.snd measurable_snd

/-- Definitional characterization of `naimarkFstPVM`. -/
theorem naimarkFstPVM_def (Q : PosOpValMeasure (X₁ × X₂) H) :
    naimarkFstPVM Q = Q.naimarkPVM.map Prod.fst measurable_fst := by
  rfl

/-- Definitional characterization of `naimarkSndPVM`. -/
theorem naimarkSndPVM_def (Q : PosOpValMeasure (X₁ × X₂) H) :
    naimarkSndPVM Q = Q.naimarkPVM.map Prod.snd measurable_snd := by
  rfl

/-- Projection evaluation of `naimarkFstPVM Q` as `Q.naimarkPVM.proj (A ×ˢ Set.univ)`. -/
@[simp]
theorem naimarkFstPVM_proj (Q : PosOpValMeasure (X₁ × X₂) H) (A : Set X₁) (hA : MeasurableSet A) :
    (naimarkFstPVM Q).proj A hA = Q.naimarkPVM.proj (A ×ˢ Set.univ) (hA.prod MeasurableSet.univ) :=
  (TauCeti.ProjValMeasure.map_proj Q.naimarkPVM Prod.fst measurable_fst A hA).trans
    (Q.naimarkPVM.proj_congr (by ext ⟨x₁, x₂⟩; simp) (measurable_fst hA)
      (hA.prod MeasurableSet.univ))

/-- Projection evaluation of `naimarkSndPVM Q` as `Q.naimarkPVM.proj (Set.univ ×ˢ B)`. -/
@[simp]
theorem naimarkSndPVM_proj (Q : PosOpValMeasure (X₁ × X₂) H) (B : Set X₂) (hB : MeasurableSet B) :
    (naimarkSndPVM Q).proj B hB = Q.naimarkPVM.proj (Set.univ ×ˢ B) (MeasurableSet.univ.prod hB) :=
  (TauCeti.ProjValMeasure.map_proj Q.naimarkPVM Prod.snd measurable_snd B hB).trans
    (Q.naimarkPVM.proj_congr (by ext ⟨x₁, x₂⟩; simp) (measurable_snd hB)
      (MeasurableSet.univ.prod hB))

/-- Product of `naimarkFstPVM Q` and `naimarkSndPVM Q` recovers `Q.naimarkPVM` on rectangles. -/
theorem naimarkFstPVM_proj_mul_naimarkSndPVM_proj (Q : PosOpValMeasure (X₁ × X₂) H)
    (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B) :
    (naimarkFstPVM Q).proj A hA * (naimarkSndPVM Q).proj B hB =
      Q.naimarkPVM.proj (A ×ˢ B) (hA.prod hB) := by
  rw [naimarkFstPVM_proj, naimarkSndPVM_proj,
    Q.naimarkPVM.proj_inter (A ×ˢ Set.univ) (Set.univ ×ˢ B)
      (hA.prod MeasurableSet.univ) (MeasurableSet.univ.prod hB)]
  exact Q.naimarkPVM.proj_congr (by ext ⟨x₁, x₂⟩; simp)
    ((hA.prod MeasurableSet.univ).inter (MeasurableSet.univ.prod hB)) (hA.prod hB)

/-- The Naimark coordinate PVMs `naimarkFstPVM Q` and `naimarkSndPVM Q` commute pointwise. -/
theorem naimarkFstPVM_proj_comm_naimarkSndPVM_proj (Q : PosOpValMeasure (X₁ × X₂) H)
    (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B) :
    (naimarkFstPVM Q).proj A hA * (naimarkSndPVM Q).proj B hB =
      (naimarkSndPVM Q).proj B hB * (naimarkFstPVM Q).proj A hA := by
  rw [naimarkFstPVM_proj, naimarkSndPVM_proj]
  exact Q.naimarkPVM.proj_mul_comm _ _ (hA.prod MeasurableSet.univ) (MeasurableSet.univ.prod hB)

/-- Commuting-PVM rectangle dilation `Q(A × B) = V† P₁(A) P₂(B) V` on `Q.NaimarkSpace`. -/
theorem quantumPolymorphism_op_prod_eq_naimark (Q : PosOpValMeasure (X₁ × X₂) H)
    (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B) :
    Q.op (A ×ˢ B) (hA.prod hB) =
      Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L
        (naimarkFstPVM Q).proj A hA ∘L (naimarkSndPVM Q).proj B hB ∘L
        Q.naimarkIsometry.toContinuousLinearMap := by
  rw [← Q.naimark_dilation (A ×ˢ B) (hA.prod hB),
    ← naimarkFstPVM_proj_mul_naimarkSndPVM_proj Q A hA B hB, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc]

/-- Compression of `naimarkFstPVM Q` along `Q.naimarkIsometry` recovers `Q₁` for any quantum
polymorphism `(Q, Q₁, Q₂)`. -/
theorem IsQuantumPolymorphism.naimarkFstPVM_dilation {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (A : Set X₁) (hA : MeasurableSet A) :
    Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L
        (naimarkFstPVM Q).proj A hA ∘L Q.naimarkIsometry.toContinuousLinearMap =
      Q₁.op A hA := by
  rw [naimarkFstPVM_proj, Q.naimark_dilation, hQ.op_prod_univ]

/-- Compression of `naimarkSndPVM Q` along `Q.naimarkIsometry` recovers `Q₂` for any quantum
polymorphism `(Q, Q₁, Q₂)`. -/
theorem IsQuantumPolymorphism.naimarkSndPVM_dilation {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (B : Set X₂) (hB : MeasurableSet B) :
    Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L
        (naimarkSndPVM Q).proj B hB ∘L Q.naimarkIsometry.toContinuousLinearMap =
      Q₂.op B hB := by
  rw [naimarkSndPVM_proj, Q.naimark_dilation, hQ.op_univ_prod]

/-- First-coordinate operator-valued slice kernel `(A₁, A₂) ↦ Q((A₁ ∩ A₂) × B)` for fixed
measurable `B ⊆ X₂`. -/
def sliceFstKernel (Q : PosOpValMeasure (X₁ × X₂) H) (B : Set X₂) (hB : MeasurableSet B) :
    Matrix {A : Set X₁ // MeasurableSet A} {A : Set X₁ // MeasurableSet A} (H →L[ℂ] H) :=
  Matrix.of fun A₁ A₂ ↦ Q.op ((A₁.1 ∩ A₂.1) ×ˢ B) ((A₁.2.inter A₂.2).prod hB)

/-- Second-coordinate operator-valued slice kernel `(B₁, B₂) ↦ Q(A × (B₁ ∩ B₂))` for fixed
measurable `A ⊆ X₁`. -/
def sliceSndKernel (Q : PosOpValMeasure (X₁ × X₂) H) (A : Set X₁) (hA : MeasurableSet A) :
    Matrix {B : Set X₂ // MeasurableSet B} {B : Set X₂ // MeasurableSet B} (H →L[ℂ] H) :=
  Matrix.of fun B₁ B₂ ↦ Q.op (A ×ˢ (B₁.1 ∩ B₂.1)) (hA.prod (B₁.2.inter B₂.2))

/-- Definitional characterization of `sliceFstKernel`. -/
theorem sliceFstKernel_def (Q : PosOpValMeasure (X₁ × X₂) H) (B : Set X₂) (hB : MeasurableSet B) :
    sliceFstKernel Q B hB =
      Matrix.of fun A₁ A₂ ↦ Q.op ((A₁.1 ∩ A₂.1) ×ˢ B) ((A₁.2.inter A₂.2).prod hB) := by
  rfl

/-- Definitional characterization of `sliceSndKernel`. -/
theorem sliceSndKernel_def (Q : PosOpValMeasure (X₁ × X₂) H) (A : Set X₁) (hA : MeasurableSet A) :
    sliceSndKernel Q A hA =
      Matrix.of fun B₁ B₂ ↦ Q.op (A ×ˢ (B₁.1 ∩ B₂.1)) (hA.prod (B₁.2.inter B₂.2)) := by
  rfl

/-- Entrywise evaluation of `sliceFstKernel`. -/
@[simp]
theorem sliceFstKernel_apply (Q : PosOpValMeasure (X₁ × X₂) H) (B : Set X₂) (hB : MeasurableSet B)
    (A₁ A₂ : {A : Set X₁ // MeasurableSet A}) :
    sliceFstKernel Q B hB A₁ A₂ = Q.op ((A₁.1 ∩ A₂.1) ×ˢ B) ((A₁.2.inter A₂.2).prod hB) := by
  rfl

/-- Entrywise evaluation of `sliceSndKernel`. -/
@[simp]
theorem sliceSndKernel_apply (Q : PosOpValMeasure (X₁ × X₂) H) (A : Set X₁) (hA : MeasurableSet A)
    (B₁ B₂ : {B : Set X₂ // MeasurableSet B}) :
    sliceSndKernel Q A hA B₁ B₂ = Q.op (A ×ˢ (B₁.1 ∩ B₂.1)) (hA.prod (B₁.2.inter B₂.2)) := by
  rfl

private lemma pvm_proj_nonneg {X K : Type*} [MeasurableSpace X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : TauCeti.ProjValMeasure X K) (E : Set X) (hE : MeasurableSet E) :
    0 ≤ P.proj E hE :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (P.isPositive_proj E hE)

private lemma pvm_proj_le_one {X K : Type*} [MeasurableSpace X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : TauCeti.ProjValMeasure X K) (E : Set X) (hE : MeasurableSet E) :
    P.proj E hE ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  have hcompl : (1 : K →L[ℂ] K) - P.proj E hE = P.proj Eᶜ hE.compl :=
    (P.proj_compl E hE).symm
  rw [hcompl]
  exact P.isPositive_proj Eᶜ hE.compl

/-- First-coordinate Kolmogorov factor map `W₁(A) = P₁(A) ∘L V_Q : H →L[ℂ] Q.NaimarkSpace`. -/
noncomputable def fstKolmogorovFactor (Q : PosOpValMeasure (X₁ × X₂) H)
    (A : {A : Set X₁ // MeasurableSet A}) : H →L[ℂ] Q.NaimarkSpace :=
  (naimarkFstPVM Q).proj A.1 A.2 ∘L Q.naimarkIsometry.toContinuousLinearMap

/-- Second-coordinate Kolmogorov factor map `W₂(B) = P₂(B) ∘L V_Q : H →L[ℂ] Q.NaimarkSpace`. -/
noncomputable def sndKolmogorovFactor (Q : PosOpValMeasure (X₁ × X₂) H)
    (B : {B : Set X₂ // MeasurableSet B}) : H →L[ℂ] Q.NaimarkSpace :=
  (naimarkSndPVM Q).proj B.1 B.2 ∘L Q.naimarkIsometry.toContinuousLinearMap

/-- Definitional characterization of `fstKolmogorovFactor`. -/
theorem fstKolmogorovFactor_def (Q : PosOpValMeasure (X₁ × X₂) H)
    (A : {A : Set X₁ // MeasurableSet A}) :
    fstKolmogorovFactor Q A =
      (naimarkFstPVM Q).proj A.1 A.2 ∘L Q.naimarkIsometry.toContinuousLinearMap := by
  rfl

/-- Definitional characterization of `sndKolmogorovFactor`. -/
theorem sndKolmogorovFactor_def (Q : PosOpValMeasure (X₁ × X₂) H)
    (B : {B : Set X₂ // MeasurableSet B}) :
    sndKolmogorovFactor Q B =
      (naimarkSndPVM Q).proj B.1 B.2 ∘L Q.naimarkIsometry.toContinuousLinearMap := by
  rfl

/-- Dilation-space Kolmogorov Radon–Nikodym sandwich identity for `sliceFstKernel`:
`Q((A₁ ∩ A₂) × B) = W₁(A₁)† ∘L P₂(B) ∘L W₁(A₂)`. -/
theorem sliceFstKernel_eq_kolmogorov_radonNikodym (Q : PosOpValMeasure (X₁ × X₂) H)
    (B : Set X₂) (hB : MeasurableSet B) (A₁ A₂ : {A : Set X₁ // MeasurableSet A}) :
    sliceFstKernel Q B hB A₁ A₂ =
      (fstKolmogorovFactor Q A₁).adjoint ∘L (naimarkSndPVM Q).proj B hB ∘L
        fstKolmogorovFactor Q A₂ := by
  have hadj : ((naimarkFstPVM Q).proj A₁.1 A₁.2).adjoint = (naimarkFstPVM Q).proj A₁.1 A₁.2 :=
    ((naimarkFstPVM Q).isSelfAdjoint_proj A₁.1 A₁.2).adjoint_eq
  have hmul :
      (naimarkFstPVM Q).proj A₁.1 A₁.2 ∘L (naimarkSndPVM Q).proj B hB ∘L
          (naimarkFstPVM Q).proj A₂.1 A₂.2 =
        Q.naimarkPVM.proj ((A₁.1 ∩ A₂.1) ×ˢ B) ((A₁.2.inter A₂.2).prod hB) := by
    change (naimarkFstPVM Q).proj A₁.1 A₁.2 *
        ((naimarkSndPVM Q).proj B hB * (naimarkFstPVM Q).proj A₂.1 A₂.2) = _
    rw [← naimarkFstPVM_proj_comm_naimarkSndPVM_proj Q A₂.1 A₂.2 B hB, ← mul_assoc,
      (naimarkFstPVM Q).proj_inter A₁.1 A₂.1 A₁.2 A₂.2,
      naimarkFstPVM_proj_mul_naimarkSndPVM_proj]
  rw [sliceFstKernel_apply, fstKolmogorovFactor_def, fstKolmogorovFactor_def,
    ContinuousLinearMap.adjoint_comp, hadj]
  calc
    Q.op ((A₁.1 ∩ A₂.1) ×ˢ B) ((A₁.2.inter A₂.2).prod hB)
        = Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L
            Q.naimarkPVM.proj ((A₁.1 ∩ A₂.1) ×ˢ B) ((A₁.2.inter A₂.2).prod hB) ∘L
            Q.naimarkIsometry.toContinuousLinearMap :=
          (Q.naimark_dilation _ _).symm
    _ = (Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L (naimarkFstPVM Q).proj A₁.1 A₁.2) ∘L
          (naimarkSndPVM Q).proj B hB ∘L
          ((naimarkFstPVM Q).proj A₂.1 A₂.2 ∘L Q.naimarkIsometry.toContinuousLinearMap) := by
          rw [← hmul]
          simp only [ContinuousLinearMap.comp_assoc]

/-- Dilation-space Kolmogorov Radon–Nikodym sandwich identity for `sliceSndKernel`:
`Q(A × (B₁ ∩ B₂)) = W₂(B₁)† ∘L P₁(A) ∘L W₂(B₂)`. -/
theorem sliceSndKernel_eq_kolmogorov_radonNikodym (Q : PosOpValMeasure (X₁ × X₂) H)
    (A : Set X₁) (hA : MeasurableSet A) (B₁ B₂ : {B : Set X₂ // MeasurableSet B}) :
    sliceSndKernel Q A hA B₁ B₂ =
      (sndKolmogorovFactor Q B₁).adjoint ∘L (naimarkFstPVM Q).proj A hA ∘L
        sndKolmogorovFactor Q B₂ := by
  have hadj : ((naimarkSndPVM Q).proj B₁.1 B₁.2).adjoint = (naimarkSndPVM Q).proj B₁.1 B₁.2 :=
    ((naimarkSndPVM Q).isSelfAdjoint_proj B₁.1 B₁.2).adjoint_eq
  have hmul :
      (naimarkSndPVM Q).proj B₁.1 B₁.2 ∘L (naimarkFstPVM Q).proj A hA ∘L
          (naimarkSndPVM Q).proj B₂.1 B₂.2 =
        Q.naimarkPVM.proj (A ×ˢ (B₁.1 ∩ B₂.1)) (hA.prod (B₁.2.inter B₂.2)) := by
    change (naimarkSndPVM Q).proj B₁.1 B₁.2 *
        ((naimarkFstPVM Q).proj A hA * (naimarkSndPVM Q).proj B₂.1 B₂.2) = _
    rw [← mul_assoc, ← naimarkFstPVM_proj_comm_naimarkSndPVM_proj Q A hA B₁.1 B₁.2, mul_assoc,
      (naimarkSndPVM Q).proj_inter B₁.1 B₂.1 B₁.2 B₂.2,
      naimarkFstPVM_proj_mul_naimarkSndPVM_proj]
  rw [sliceSndKernel_apply, sndKolmogorovFactor_def, sndKolmogorovFactor_def,
    ContinuousLinearMap.adjoint_comp, hadj]
  calc
    Q.op (A ×ˢ (B₁.1 ∩ B₂.1)) (hA.prod (B₁.2.inter B₂.2))
        = Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L
            Q.naimarkPVM.proj (A ×ˢ (B₁.1 ∩ B₂.1)) (hA.prod (B₁.2.inter B₂.2)) ∘L
            Q.naimarkIsometry.toContinuousLinearMap :=
          (Q.naimark_dilation _ _).symm
    _ = (Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L (naimarkSndPVM Q).proj B₁.1 B₁.2) ∘L
          (naimarkFstPVM Q).proj A hA ∘L
          ((naimarkSndPVM Q).proj B₂.1 B₂.2 ∘L Q.naimarkIsometry.toContinuousLinearMap) := by
          rw [← hmul]
          simp only [ContinuousLinearMap.comp_assoc]

/-- Gram factorization of `Q₁.interKernel` via `fstKolmogorovFactor Q`. -/
theorem IsQuantumPolymorphism.fstKolmogorovFactor_adjoint_comp {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (A₁ A₂ : {A : Set X₁ // MeasurableSet A}) :
    (fstKolmogorovFactor Q A₁).adjoint ∘L fstKolmogorovFactor Q A₂ = Q₁.interKernel A₁ A₂ := by
  have h := sliceFstKernel_eq_kolmogorov_radonNikodym Q Set.univ MeasurableSet.univ A₁ A₂
  rw [sliceFstKernel_apply, ← hQ.op_prod_univ (A₁.1 ∩ A₂.1) (A₁.2.inter A₂.2),
    ← Q₁.interKernel_apply A₁ A₂, (naimarkSndPVM Q).proj_univ, ContinuousLinearMap.id_comp] at h
  exact h.symm

/-- Gram factorization of `Q₂.interKernel` via `sndKolmogorovFactor Q`. -/
theorem IsQuantumPolymorphism.sndKolmogorovFactor_adjoint_comp {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (B₁ B₂ : {B : Set X₂ // MeasurableSet B}) :
    (sndKolmogorovFactor Q B₁).adjoint ∘L sndKolmogorovFactor Q B₂ = Q₂.interKernel B₁ B₂ := by
  have h := sliceSndKernel_eq_kolmogorov_radonNikodym Q Set.univ MeasurableSet.univ B₁ B₂
  rw [sliceSndKernel_apply, ← hQ.op_univ_prod (B₁.1 ∩ B₂.1) (B₁.2.inter B₂.2),
    ← Q₂.interKernel_apply B₁ B₂, (naimarkFstPVM Q).proj_univ, ContinuousLinearMap.id_comp] at h
  exact h.symm

/-- Positive semidefiniteness of `sliceFstKernel Q B hB`. -/
theorem posSemidef_sliceFstKernel (Q : PosOpValMeasure (X₁ × X₂) H)
    (B : Set X₂) (hB : MeasurableSet B) :
    (sliceFstKernel Q B hB).PosSemidef := by
  have hmat : sliceFstKernel Q B hB = Matrix.of fun A₁ A₂ ↦
      (fstKolmogorovFactor Q A₁).adjoint ∘L (naimarkSndPVM Q).proj B hB ∘L
        fstKolmogorovFactor Q A₂ :=
    Matrix.ext fun A₁ A₂ ↦ sliceFstKernel_eq_kolmogorov_radonNikodym Q B hB A₁ A₂
  rw [hmat]
  exact OperatorDilation.posSemidef_conj_comp_adjoint (fstKolmogorovFactor Q)
    (pvm_proj_nonneg (naimarkSndPVM Q) B hB)

/-- Positive semidefiniteness of `sliceSndKernel Q A hA`. -/
theorem posSemidef_sliceSndKernel (Q : PosOpValMeasure (X₁ × X₂) H)
    (A : Set X₁) (hA : MeasurableSet A) :
    (sliceSndKernel Q A hA).PosSemidef := by
  have hmat : sliceSndKernel Q A hA = Matrix.of fun B₁ B₂ ↦
      (sndKolmogorovFactor Q B₁).adjoint ∘L (naimarkFstPVM Q).proj A hA ∘L
        sndKolmogorovFactor Q B₂ :=
    Matrix.ext fun B₁ B₂ ↦ sliceSndKernel_eq_kolmogorov_radonNikodym Q A hA B₁ B₂
  rw [hmat]
  exact OperatorDilation.posSemidef_conj_comp_adjoint (sndKolmogorovFactor Q)
    (pvm_proj_nonneg (naimarkFstPVM Q) A hA)

/-- **Loewner domination of first-coordinate slice kernels**: for any quantum polymorphism
`(Q, Q₁, Q₂)` and measurable `B ⊆ X₂`, `sliceFstKernel Q B hB ≤ Q₁.interKernel`. -/
theorem sliceFst_le_fstMarginal_interKernel {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (B : Set X₂) (hB : MeasurableSet B) :
    (Q₁.interKernel - sliceFstKernel Q B hB).PosSemidef := by
  refine (OperatorDilation.radonNikodymDeriv_eq_adjoint_comp_of_factor
    Q₁.posSemidef_interKernel (posSemidef_sliceFstKernel Q B hB) (fstKolmogorovFactor Q)
    hQ.fstKolmogorovFactor_adjoint_comp (pvm_proj_nonneg (naimarkSndPVM Q) B hB)
    (pvm_proj_le_one (naimarkSndPVM Q) B hB)
    (fun A₁ A₂ ↦ (sliceFstKernel_eq_kolmogorov_radonNikodym Q B hB A₁ A₂).symm)).1

/-- **Loewner domination of second-coordinate slice kernels**: for any quantum polymorphism
`(Q, Q₁, Q₂)` and measurable `A ⊆ X₁`, `sliceSndKernel Q A hA ≤ Q₂.interKernel`. -/
theorem sliceSnd_le_sndMarginal_interKernel {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (A : Set X₁) (hA : MeasurableSet A) :
    (Q₂.interKernel - sliceSndKernel Q A hA).PosSemidef := by
  refine (OperatorDilation.radonNikodymDeriv_eq_adjoint_comp_of_factor
    Q₂.posSemidef_interKernel (posSemidef_sliceSndKernel Q A hA) (sndKolmogorovFactor Q)
    hQ.sndKolmogorovFactor_adjoint_comp (pvm_proj_nonneg (naimarkFstPVM Q) A hA)
    (pvm_proj_le_one (naimarkFstPVM Q) A hA)
    (fun B₁ B₂ ↦ (sliceSndKernel_eq_kolmogorov_radonNikodym Q A hA B₁ B₂).symm)).1

/-- Canonical RKHS pullback linear isometry `Q₁.NaimarkSpace →ₗᵢ[ℂ] Q.NaimarkSpace` induced by
pulling back along `Prod.fst`. -/
noncomputable def fstMarginalPullbackIsometry {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) :
    Q₁.NaimarkSpace →ₗᵢ[ℂ] Q.NaimarkSpace :=
  OperatorDilation.kernelRKHSIsometry Q₁.posSemidef_interKernel
    (fstKolmogorovFactor Q) hQ.fstKolmogorovFactor_adjoint_comp

/-- Canonical RKHS pullback linear isometry `Q₂.NaimarkSpace →ₗᵢ[ℂ] Q.NaimarkSpace` induced by
pulling back along `Prod.snd`. -/
noncomputable def sndMarginalPullbackIsometry {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) :
    Q₂.NaimarkSpace →ₗᵢ[ℂ] Q.NaimarkSpace :=
  OperatorDilation.kernelRKHSIsometry Q₂.posSemidef_interKernel
    (sndKolmogorovFactor Q) hQ.sndKolmogorovFactor_adjoint_comp

/-- Definitional characterization of `fstMarginalPullbackIsometry`. -/
theorem fstMarginalPullbackIsometry_def {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) :
    fstMarginalPullbackIsometry hQ =
      OperatorDilation.kernelRKHSIsometry Q₁.posSemidef_interKernel
        (fstKolmogorovFactor Q) hQ.fstKolmogorovFactor_adjoint_comp := by
  rfl

/-- Definitional characterization of `sndMarginalPullbackIsometry`. -/
theorem sndMarginalPullbackIsometry_def {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) :
    sndMarginalPullbackIsometry hQ =
      OperatorDilation.kernelRKHSIsometry Q₂.posSemidef_interKernel
        (sndKolmogorovFactor Q) hQ.sndKolmogorovFactor_adjoint_comp := by
  rfl

/-- Action of `fstMarginalPullbackIsometry hQ` on reproducing kernel vectors in `Q₁.NaimarkSpace`.
-/
@[simp]
theorem fstMarginalPullbackIsometry_apply_kernelFactor {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (A : {A : Set X₁ // MeasurableSet A}) (h : H) :
    fstMarginalPullbackIsometry hQ (kernelFactor Q₁.posSemidef_interKernel A h) =
      kernelFactor Q.posSemidef_interKernel ⟨Prod.fst ⁻¹' A.1, measurable_fst A.2⟩ h := by
  rw [fstMarginalPullbackIsometry_def, OperatorDilation.kernelRKHSIsometry_apply_kernelFactor,
    fstKolmogorovFactor_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, naimarkFstPVM_def,
    TauCeti.ProjValMeasure.map_proj, Q.naimarkPVM_proj_naimarkIsometry]

/-- Action of `sndMarginalPullbackIsometry hQ` on reproducing kernel vectors in `Q₂.NaimarkSpace`.
-/
@[simp]
theorem sndMarginalPullbackIsometry_apply_kernelFactor {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (B : {B : Set X₂ // MeasurableSet B}) (h : H) :
    sndMarginalPullbackIsometry hQ (kernelFactor Q₂.posSemidef_interKernel B h) =
      kernelFactor Q.posSemidef_interKernel ⟨Prod.snd ⁻¹' B.1, measurable_snd B.2⟩ h := by
  rw [sndMarginalPullbackIsometry_def, OperatorDilation.kernelRKHSIsometry_apply_kernelFactor,
    sndKolmogorovFactor_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, naimarkSndPVM_def,
    TauCeti.ProjValMeasure.map_proj, Q.naimarkPVM_proj_naimarkIsometry]

/-- Contraction bound `‖f₁ ∘ π₁‖ ≤ ‖f₁‖` for `fstMarginalPullbackIsometry hQ`. -/
theorem norm_fstMarginalPullbackIsometry_le {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (f₁ : Q₁.NaimarkSpace) :
    ‖fstMarginalPullbackIsometry hQ f₁‖ ≤ ‖f₁‖ :=
  ((fstMarginalPullbackIsometry hQ).norm_map f₁).le

/-- Contraction bound `‖f₂ ∘ π₂‖ ≤ ‖f₂‖` for `sndMarginalPullbackIsometry hQ`. -/
theorem norm_sndMarginalPullbackIsometry_le {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (f₂ : Q₂.NaimarkSpace) :
    ‖sndMarginalPullbackIsometry hQ f₂‖ ≤ ‖f₂‖ :=
  ((sndMarginalPullbackIsometry hQ).norm_map f₂).le

/-- **Canonical RKHS Radon–Nikodym compression formula (first coordinate)**: on `Q₁.NaimarkSpace`,
`dQ(· × B) / dQ₁` equals the isometric compression `ι₁† ∘L P₂(B) ∘L ι₁`. -/
theorem radonNikodymDeriv_sliceFstKernel_eq_compression {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (B : Set X₂) (hB : MeasurableSet B) :
    OperatorDilation.radonNikodymDeriv Q₁.posSemidef_interKernel
        (posSemidef_sliceFstKernel Q B hB) (sliceFst_le_fstMarginal_interKernel hQ B hB) =
      (fstMarginalPullbackIsometry hQ).toContinuousLinearMap.adjoint ∘L
        (naimarkSndPVM Q).proj B hB ∘L
        (fstMarginalPullbackIsometry hQ).toContinuousLinearMap := by
  obtain ⟨hKL, hEq⟩ := OperatorDilation.radonNikodymDeriv_eq_adjoint_comp_of_factor
    Q₁.posSemidef_interKernel (posSemidef_sliceFstKernel Q B hB) (fstKolmogorovFactor Q)
    hQ.fstKolmogorovFactor_adjoint_comp (pvm_proj_nonneg (naimarkSndPVM Q) B hB)
    (pvm_proj_le_one (naimarkSndPVM Q) B hB)
    (fun A₁ A₂ ↦ (sliceFstKernel_eq_kolmogorov_radonNikodym Q B hB A₁ A₂).symm)
  exact hEq

/-- **Canonical RKHS Radon–Nikodym compression formula (second coordinate)**: on `Q₂.NaimarkSpace`,
`dQ(A × ·) / dQ₂` equals the isometric compression `ι₂† ∘L P₁(A) ∘L ι₂`. -/
theorem radonNikodymDeriv_sliceSndKernel_eq_compression {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (A : Set X₁) (hA : MeasurableSet A) :
    OperatorDilation.radonNikodymDeriv Q₂.posSemidef_interKernel
        (posSemidef_sliceSndKernel Q A hA) (sliceSnd_le_sndMarginal_interKernel hQ A hA) =
      (sndMarginalPullbackIsometry hQ).toContinuousLinearMap.adjoint ∘L
        (naimarkFstPVM Q).proj A hA ∘L
        (sndMarginalPullbackIsometry hQ).toContinuousLinearMap := by
  obtain ⟨hKL, hEq⟩ := OperatorDilation.radonNikodymDeriv_eq_adjoint_comp_of_factor
    Q₂.posSemidef_interKernel (posSemidef_sliceSndKernel Q A hA) (sndKolmogorovFactor Q)
    hQ.sndKolmogorovFactor_adjoint_comp (pvm_proj_nonneg (naimarkFstPVM Q) A hA)
    (pvm_proj_le_one (naimarkFstPVM Q) A hA)
    (fun B₁ B₂ ↦ (sliceSndKernel_eq_kolmogorov_radonNikodym Q A hA B₁ B₂).symm)
  exact hEq

end Disintegration

/-! ### Tensor-product POVM dilations and Radon–Nikodym formulas -/

section ProductDisintegration

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma fst_dilation_of_rect_dilation {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap)
    (A : Set X₁) (hA : MeasurableSet A) :
    V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L V.toContinuousLinearMap = Q₁.op A hA := by
  have h := hdil A hA Set.univ MeasurableSet.univ
  rw [P₂.proj_univ, ContinuousLinearMap.id_comp, ← hQ.op_prod_univ A hA] at h
  exact h.symm

private lemma snd_dilation_of_rect_dilation {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap)
    (B : Set X₂) (hB : MeasurableSet B) :
    V.toContinuousLinearMap.adjoint ∘L P₂.proj B hB ∘L V.toContinuousLinearMap = Q₂.op B hB := by
  have h := hdil Set.univ MeasurableSet.univ B hB
  rw [P₁.proj_univ, ContinuousLinearMap.id_comp, ← hQ.op_univ_prod B hB] at h
  exact h.symm

/-- Pure-tensor inner-product factorization identity for `(Q₁.prod Q₂).op (A ×ˢ B)` under any
rectangle dilation `Q(A × B) = V† P₁(A) P₂(B) V`. -/
theorem inner_prod_op_tmul_eq_dilation {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap)
    (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B) (a b : H) :
    ⟪(((a ⊗ₜ[ℂ] b : H ⊗[ℂ] H) : UniformSpace.Completion (H ⊗[ℂ] H))),
        (Q₁.prod Q₂).op (A ×ˢ B) (hA.prod hB)
          (((a ⊗ₜ[ℂ] b : H ⊗[ℂ] H) : UniformSpace.Completion (H ⊗[ℂ] H)))⟫_ℂ =
      ⟪(((a ⊗ₜ[ℂ] b : H ⊗[ℂ] H) : UniformSpace.Completion (H ⊗[ℂ] H))),
        ((V.completionTensor V).toContinuousLinearMap.adjoint ∘L
          ((P₁.proj A hA).completionTensor (P₂.proj B hB)) ∘L
          (V.completionTensor V).toContinuousLinearMap)
          (((a ⊗ₜ[ℂ] b : H ⊗[ℂ] H) : UniformSpace.Completion (H ⊗[ℂ] H)))⟫_ℂ := by
  have h₁ := fst_dilation_of_rect_dilation hQ V P₁ P₂ hdil A hA
  have h₂ := snd_dilation_of_rect_dilation hQ V P₁ P₂ hdil B hB
  rw [PosOpValMeasure.prod_op_prod, LinearIsometry.toContinuousLinearMap_completionTensor,
    ContinuousLinearMap.adjoint_completionTensor, ← ContinuousLinearMap.completionTensor_comp,
    ← ContinuousLinearMap.completionTensor_comp, h₁, h₂]

/-- **Tensor-product rectangle dilation**: if `(Q, Q₁, Q₂)` is a quantum polymorphism and
`Q(A × B) = V† P₁(A) P₂(B) V`, then `(Q₁.prod Q₂)(A × B) = (V ⊗̂ V)† (P₁(A) ⊗̂ P₂(B)) (V ⊗̂ V)`. -/
theorem prod_op_prod_eq_dilation {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap)
    (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B) :
    (Q₁.prod Q₂).op (A ×ˢ B) (hA.prod hB) =
      (V.completionTensor V).toContinuousLinearMap.adjoint ∘L
        ((P₁.proj A hA).completionTensor (P₂.proj B hB)) ∘L
        (V.completionTensor V).toContinuousLinearMap := by
  have h₁ := fst_dilation_of_rect_dilation hQ V P₁ P₂ hdil A hA
  have h₂ := snd_dilation_of_rect_dilation hQ V P₁ P₂ hdil B hB
  rw [PosOpValMeasure.prod_op_prod, LinearIsometry.toContinuousLinearMap_completionTensor,
    ContinuousLinearMap.adjoint_completionTensor, ← ContinuousLinearMap.completionTensor_comp,
    ← ContinuousLinearMap.completionTensor_comp, h₁, h₂]

/-- Full measurable-set dilation of `Q₁.prod Q₂` via `P₁.prod P₂` on `Completion (K ⊗[ℂ] K)`. -/
theorem prod_op_eq_dilation {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap)
    (S : Set (X₁ × X₂)) (hS : MeasurableSet S) :
    (Q₁.prod Q₂).op S hS =
      (V.completionTensor V).toContinuousLinearMap.adjoint ∘L
        (P₁.prod P₂).proj S hS ∘L
        (V.completionTensor V).toContinuousLinearMap :=
  PosOpValMeasure.prod_dilation_compat V V P₁ P₂
    (fst_dilation_of_rect_dilation hQ V P₁ P₂ hdil)
    (snd_dilation_of_rect_dilation hQ V P₁ P₂ hdil) S hS

omit [CompleteSpace H] in
/-- Tensor-product first-coordinate Kolmogorov factor map
`W₁⊗(A) = (P₁(A) ⊗̂ 1) ∘L (V ⊗̂ V)`. -/
noncomputable def prodFstKolmogorovFactor (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K)
    (A : {A : Set X₁ // MeasurableSet A}) :
    UniformSpace.Completion (H ⊗[ℂ] H) →L[ℂ] UniformSpace.Completion (K ⊗[ℂ] K) :=
  (P₁.prodFst K).proj A.1 A.2 ∘L (V.completionTensor V).toContinuousLinearMap

omit [CompleteSpace H] in
/-- Tensor-product second-coordinate Kolmogorov factor map
`W₂⊗(B) = (1 ⊗̂ P₂(B)) ∘L (V ⊗̂ V)`. -/
noncomputable def prodSndKolmogorovFactor (V : H →ₗᵢ[ℂ] K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (B : {B : Set X₂ // MeasurableSet B}) :
    UniformSpace.Completion (H ⊗[ℂ] H) →L[ℂ] UniformSpace.Completion (K ⊗[ℂ] K) :=
  (P₂.prodSnd K).proj B.1 B.2 ∘L (V.completionTensor V).toContinuousLinearMap

omit [CompleteSpace H] in
/-- Definitional characterization of `prodFstKolmogorovFactor`. -/
theorem prodFstKolmogorovFactor_def (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K)
    (A : {A : Set X₁ // MeasurableSet A}) :
    prodFstKolmogorovFactor V P₁ A =
      (P₁.prodFst K).proj A.1 A.2 ∘L (V.completionTensor V).toContinuousLinearMap := by
  rfl

omit [CompleteSpace H] in
/-- Definitional characterization of `prodSndKolmogorovFactor`. -/
theorem prodSndKolmogorovFactor_def (V : H →ₗᵢ[ℂ] K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (B : {B : Set X₂ // MeasurableSet B}) :
    prodSndKolmogorovFactor V P₂ B =
      (P₂.prodSnd K).proj B.1 B.2 ∘L (V.completionTensor V).toContinuousLinearMap := by
  rfl

/-- **Tensor-product Kolmogorov Radon–Nikodym sandwich identity (first coordinate)**:
`sliceFstKernel (Q₁.prod Q₂) B hB A₁ A₂ = W₁⊗(A₁)† ∘L (1 ⊗̂ P₂(B)) ∘L W₁⊗(A₂)`. -/
theorem prod_sliceFstKernel_eq_kolmogorov_radonNikodym {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap)
    (B : Set X₂) (hB : MeasurableSet B) (A₁ A₂ : {A : Set X₁ // MeasurableSet A}) :
    sliceFstKernel (Q₁.prod Q₂) B hB A₁ A₂ =
      (prodFstKolmogorovFactor V P₁ A₁).adjoint ∘L (P₂.prodSnd K).proj B hB ∘L
        prodFstKolmogorovFactor V P₁ A₂ := by
  have hadj : ((P₁.prodFst K).proj A₁.1 A₁.2).adjoint = (P₁.prodFst K).proj A₁.1 A₁.2 :=
    ((P₁.prodFst K).isSelfAdjoint_proj A₁.1 A₁.2).adjoint_eq
  have hmul :
      (P₁.prodFst K).proj A₁.1 A₁.2 ∘L (P₂.prodSnd K).proj B hB ∘L
          (P₁.prodFst K).proj A₂.1 A₂.2 =
        ((P₁.proj (A₁.1 ∩ A₂.1) (A₁.2.inter A₂.2)).completionTensor (P₂.proj B hB)) := by
    change (P₁.prodFst K).proj A₁.1 A₁.2 *
        ((P₂.prodSnd K).proj B hB * (P₁.prodFst K).proj A₂.1 A₂.2) = _
    rw [← TauCeti.ProjValMeasure.prodFst_proj_comm_prodSnd_proj P₁ P₂ A₂.1 A₂.2 B hB,
      ← mul_assoc, (P₁.prodFst K).proj_inter A₁.1 A₂.1 A₁.2 A₂.2,
      TauCeti.ProjValMeasure.prodFst_proj_mul_prodSnd_proj,
      TauCeti.ProjValMeasure.prod_proj_prod]
  rw [sliceFstKernel_apply,
    prod_op_prod_eq_dilation hQ V P₁ P₂ hdil (A₁.1 ∩ A₂.1) (A₁.2.inter A₂.2) B hB,
    prodFstKolmogorovFactor_def, prodFstKolmogorovFactor_def,
    ContinuousLinearMap.adjoint_comp, hadj, ← hmul]
  simp only [ContinuousLinearMap.comp_assoc]

/-- **Tensor-product Kolmogorov Radon–Nikodym sandwich identity (second coordinate)**:
`sliceSndKernel (Q₁.prod Q₂) A hA B₁ B₂ = W₂⊗(B₁)† ∘L (P₁(A) ⊗̂ 1) ∘L W₂⊗(B₂)`. -/
theorem prod_sliceSndKernel_eq_kolmogorov_radonNikodym {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap)
    (A : Set X₁) (hA : MeasurableSet A) (B₁ B₂ : {B : Set X₂ // MeasurableSet B}) :
    sliceSndKernel (Q₁.prod Q₂) A hA B₁ B₂ =
      (prodSndKolmogorovFactor V P₂ B₁).adjoint ∘L (P₁.prodFst K).proj A hA ∘L
        prodSndKolmogorovFactor V P₂ B₂ := by
  have hadj : ((P₂.prodSnd K).proj B₁.1 B₁.2).adjoint = (P₂.prodSnd K).proj B₁.1 B₁.2 :=
    ((P₂.prodSnd K).isSelfAdjoint_proj B₁.1 B₁.2).adjoint_eq
  have hmul :
      (P₂.prodSnd K).proj B₁.1 B₁.2 ∘L (P₁.prodFst K).proj A hA ∘L
          (P₂.prodSnd K).proj B₂.1 B₂.2 =
        ((P₁.proj A hA).completionTensor (P₂.proj (B₁.1 ∩ B₂.1) (B₁.2.inter B₂.2))) := by
    change (P₂.prodSnd K).proj B₁.1 B₁.2 *
        ((P₁.prodFst K).proj A hA * (P₂.prodSnd K).proj B₂.1 B₂.2) = _
    rw [← mul_assoc, ← TauCeti.ProjValMeasure.prodFst_proj_comm_prodSnd_proj P₁ P₂ A hA B₁.1 B₁.2,
      mul_assoc, (P₂.prodSnd K).proj_inter B₁.1 B₂.1 B₁.2 B₂.2,
      TauCeti.ProjValMeasure.prodFst_proj_mul_prodSnd_proj,
      TauCeti.ProjValMeasure.prod_proj_prod]
  rw [sliceSndKernel_apply,
    prod_op_prod_eq_dilation hQ V P₁ P₂ hdil A hA (B₁.1 ∩ B₂.1) (B₁.2.inter B₂.2),
    prodSndKolmogorovFactor_def, prodSndKolmogorovFactor_def,
    ContinuousLinearMap.adjoint_comp, hadj, ← hmul]
  simp only [ContinuousLinearMap.comp_assoc]

/-- Gram factorization of `((Q₁.prod Q₂).map Prod.fst measurable_fst).interKernel` via
`prodFstKolmogorovFactor`. -/
theorem prodFstKolmogorovFactor_adjoint_comp {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap)
    (A₁ A₂ : {A : Set X₁ // MeasurableSet A}) :
    (prodFstKolmogorovFactor V P₁ A₁).adjoint ∘L prodFstKolmogorovFactor V P₁ A₂ =
      ((Q₁.prod Q₂).map Prod.fst measurable_fst).interKernel A₁ A₂ := by
  have h := prod_sliceFstKernel_eq_kolmogorov_radonNikodym hQ V P₁ P₂ hdil
    Set.univ MeasurableSet.univ A₁ A₂
  rw [sliceFstKernel_apply, ← fstMarginal_op (Q₁.prod Q₂) (A₁.1 ∩ A₂.1) (A₁.2.inter A₂.2),
    fstMarginal_def, ← PosOpValMeasure.interKernel_apply, (P₂.prodSnd K).proj_univ,
    ContinuousLinearMap.id_comp] at h
  exact h.symm

/-- Gram factorization of `((Q₁.prod Q₂).map Prod.snd measurable_snd).interKernel` via
`prodSndKolmogorovFactor`. -/
theorem prodSndKolmogorovFactor_adjoint_comp {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap)
    (B₁ B₂ : {B : Set X₂ // MeasurableSet B}) :
    (prodSndKolmogorovFactor V P₂ B₁).adjoint ∘L prodSndKolmogorovFactor V P₂ B₂ =
      ((Q₁.prod Q₂).map Prod.snd measurable_snd).interKernel B₁ B₂ := by
  have h := prod_sliceSndKernel_eq_kolmogorov_radonNikodym hQ V P₁ P₂ hdil
    Set.univ MeasurableSet.univ B₁ B₂
  rw [sliceSndKernel_apply, ← sndMarginal_op (Q₁.prod Q₂) (B₁.1 ∩ B₂.1) (B₁.2.inter B₂.2),
    sndMarginal_def, ← PosOpValMeasure.interKernel_apply, (P₁.prodFst K).proj_univ,
    ContinuousLinearMap.id_comp] at h
  exact h.symm

/-- Canonical linear isometry from the RKHS of `(Q₁.prod Q₂)(\cdot × X₂)` into
`UniformSpace.Completion (K ⊗[ℂ] K)`. -/
noncomputable def prodFstRKHSIsometry {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap) :
    ((Q₁.prod Q₂).map Prod.fst measurable_fst).NaimarkSpace →ₗᵢ[ℂ]
      UniformSpace.Completion (K ⊗[ℂ] K) :=
  OperatorDilation.kernelRKHSIsometry
    ((Q₁.prod Q₂).map Prod.fst measurable_fst).posSemidef_interKernel
    (prodFstKolmogorovFactor V P₁)
    (prodFstKolmogorovFactor_adjoint_comp hQ V P₁ P₂ hdil)

/-- Canonical linear isometry from the RKHS of `(Q₁.prod Q₂)(X₁ × \cdot)` into
`UniformSpace.Completion (K ⊗[ℂ] K)`. -/
noncomputable def prodSndRKHSIsometry {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap) :
    ((Q₁.prod Q₂).map Prod.snd measurable_snd).NaimarkSpace →ₗᵢ[ℂ]
      UniformSpace.Completion (K ⊗[ℂ] K) :=
  OperatorDilation.kernelRKHSIsometry
    ((Q₁.prod Q₂).map Prod.snd measurable_snd).posSemidef_interKernel
    (prodSndKolmogorovFactor V P₂)
    (prodSndKolmogorovFactor_adjoint_comp hQ V P₁ P₂ hdil)

/-- **Tensor-product canonical RKHS Radon–Nikodym compression formula (first coordinate)**:
the canonical RKHS Radon–Nikodym derivative of `sliceFstKernel (Q₁.prod Q₂) B hB` with respect to
`((Q₁.prod Q₂).map Prod.fst measurable_fst).interKernel` equals `ι₁† ∘L (1 ⊗̂ P₂(B)) ∘L ι₁`. -/
theorem radonNikodymDeriv_prod_sliceFstKernel_eq_compression {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap)
    (B : Set X₂) (hB : MeasurableSet B) :
    OperatorDilation.radonNikodymDeriv
        ((Q₁.prod Q₂).map Prod.fst measurable_fst).posSemidef_interKernel
        (posSemidef_sliceFstKernel (Q₁.prod Q₂) B hB)
        (sliceFst_le_fstMarginal_interKernel
          (isQuantumPolymorphism_map_marginals (Q₁.prod Q₂)) B hB) =
      (prodFstRKHSIsometry hQ V P₁ P₂ hdil).toContinuousLinearMap.adjoint ∘L
        ((1 : K →L[ℂ] K).completionTensor (P₂.proj B hB)) ∘L
        (prodFstRKHSIsometry hQ V P₁ P₂ hdil).toContinuousLinearMap := by
  obtain ⟨hKL, hEq⟩ := OperatorDilation.radonNikodymDeriv_eq_adjoint_comp_of_factor
    ((Q₁.prod Q₂).map Prod.fst measurable_fst).posSemidef_interKernel
    (posSemidef_sliceFstKernel (Q₁.prod Q₂) B hB)
    (prodFstKolmogorovFactor V P₁)
    (prodFstKolmogorovFactor_adjoint_comp hQ V P₁ P₂ hdil)
    (pvm_proj_nonneg (P₂.prodSnd K) B hB)
    (pvm_proj_le_one (P₂.prodSnd K) B hB)
    (fun A₁ A₂ ↦ (prod_sliceFstKernel_eq_kolmogorov_radonNikodym hQ V P₁ P₂ hdil B hB A₁ A₂).symm)
  rw [TauCeti.ProjValMeasure.prodSnd_proj] at hEq
  exact hEq

/-- **Tensor-product canonical RKHS Radon–Nikodym compression formula (second coordinate)**:
the canonical RKHS Radon–Nikodym derivative of `sliceSndKernel (Q₁.prod Q₂) A hA` with respect to
`((Q₁.prod Q₂).map Prod.snd measurable_snd).interKernel` equals `ι₂† ∘L (P₁(A) ⊗̂ 1) ∘L ι₂`. -/
theorem radonNikodymDeriv_prod_sliceSndKernel_eq_compression {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (V : H →ₗᵢ[ℂ] K) (P₁ : TauCeti.ProjValMeasure X₁ K) (P₂ : TauCeti.ProjValMeasure X₂ K)
    (hdil : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      Q.op (A ×ˢ B) (hA.prod hB) =
        V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
          V.toContinuousLinearMap)
    (A : Set X₁) (hA : MeasurableSet A) :
    OperatorDilation.radonNikodymDeriv
        ((Q₁.prod Q₂).map Prod.snd measurable_snd).posSemidef_interKernel
        (posSemidef_sliceSndKernel (Q₁.prod Q₂) A hA)
        (sliceSnd_le_sndMarginal_interKernel
          (isQuantumPolymorphism_map_marginals (Q₁.prod Q₂)) A hA) =
      (prodSndRKHSIsometry hQ V P₁ P₂ hdil).toContinuousLinearMap.adjoint ∘L
        ((P₁.proj A hA).completionTensor (1 : K →L[ℂ] K)) ∘L
        (prodSndRKHSIsometry hQ V P₁ P₂ hdil).toContinuousLinearMap := by
  obtain ⟨hKL, hEq⟩ := OperatorDilation.radonNikodymDeriv_eq_adjoint_comp_of_factor
    ((Q₁.prod Q₂).map Prod.snd measurable_snd).posSemidef_interKernel
    (posSemidef_sliceSndKernel (Q₁.prod Q₂) A hA)
    (prodSndKolmogorovFactor V P₂)
    (prodSndKolmogorovFactor_adjoint_comp hQ V P₁ P₂ hdil)
    (pvm_proj_nonneg (P₁.prodFst K) A hA)
    (pvm_proj_le_one (P₁.prodFst K) A hA)
    (fun B₁ B₂ ↦ (prod_sliceSndKernel_eq_kolmogorov_radonNikodym hQ V P₁ P₂ hdil A hA B₁ B₂).symm)
  rw [TauCeti.ProjValMeasure.prodFst_proj] at hEq
  exact hEq

/-- Specialization of `prod_op_prod_eq_dilation` to the canonical Naimark dilation
`(Q.NaimarkSpace, Q.naimarkIsometry, naimarkFstPVM Q, naimarkSndPVM Q)`. -/
theorem prod_op_prod_eq_naimark_dilation {Q : PosOpValMeasure (X₁ × X₂) H}
    {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂)
    (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B) :
    (Q₁.prod Q₂).op (A ×ˢ B) (hA.prod hB) =
      (Q.naimarkIsometry.completionTensor Q.naimarkIsometry).toContinuousLinearMap.adjoint ∘L
        (((naimarkFstPVM Q).proj A hA).completionTensor ((naimarkSndPVM Q).proj B hB)) ∘L
        (Q.naimarkIsometry.completionTensor Q.naimarkIsometry).toContinuousLinearMap :=
  prod_op_prod_eq_dilation hQ Q.naimarkIsometry (naimarkFstPVM Q) (naimarkSndPVM Q)
    (quantumPolymorphism_op_prod_eq_naimark Q) A hA B hB

/-- Specialization of `radonNikodymDeriv_prod_sliceFstKernel_eq_compression` to the canonical
Naimark dilation `(Q.NaimarkSpace, Q.naimarkIsometry, naimarkFstPVM Q, naimarkSndPVM Q)`. -/
theorem radonNikodymDeriv_prod_sliceFstKernel_eq_naimark_compression
    {Q : PosOpValMeasure (X₁ × X₂) H} {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (B : Set X₂) (hB : MeasurableSet B) :
    let ι₁ := prodFstRKHSIsometry hQ Q.naimarkIsometry (naimarkFstPVM Q) (naimarkSndPVM Q)
      (quantumPolymorphism_op_prod_eq_naimark Q)
    OperatorDilation.radonNikodymDeriv
        ((Q₁.prod Q₂).map Prod.fst measurable_fst).posSemidef_interKernel
        (posSemidef_sliceFstKernel (Q₁.prod Q₂) B hB)
        (sliceFst_le_fstMarginal_interKernel
          (isQuantumPolymorphism_map_marginals (Q₁.prod Q₂)) B hB) =
      ι₁.toContinuousLinearMap.adjoint ∘L
        ((1 : Q.NaimarkSpace →L[ℂ] Q.NaimarkSpace).completionTensor
          ((naimarkSndPVM Q).proj B hB)) ∘L
        ι₁.toContinuousLinearMap :=
  radonNikodymDeriv_prod_sliceFstKernel_eq_compression hQ Q.naimarkIsometry (naimarkFstPVM Q)
    (naimarkSndPVM Q) (quantumPolymorphism_op_prod_eq_naimark Q) B hB

/-- Specialization of `radonNikodymDeriv_prod_sliceSndKernel_eq_compression` to the canonical
Naimark dilation `(Q.NaimarkSpace, Q.naimarkIsometry, naimarkFstPVM Q, naimarkSndPVM Q)`. -/
theorem radonNikodymDeriv_prod_sliceSndKernel_eq_naimark_compression
    {Q : PosOpValMeasure (X₁ × X₂) H} {Q₁ : PosOpValMeasure X₁ H} {Q₂ : PosOpValMeasure X₂ H}
    (hQ : IsQuantumPolymorphism Q Q₁ Q₂) (A : Set X₁) (hA : MeasurableSet A) :
    let ι₂ := prodSndRKHSIsometry hQ Q.naimarkIsometry (naimarkFstPVM Q) (naimarkSndPVM Q)
      (quantumPolymorphism_op_prod_eq_naimark Q)
    OperatorDilation.radonNikodymDeriv
        ((Q₁.prod Q₂).map Prod.snd measurable_snd).posSemidef_interKernel
        (posSemidef_sliceSndKernel (Q₁.prod Q₂) A hA)
        (sliceSnd_le_sndMarginal_interKernel
          (isQuantumPolymorphism_map_marginals (Q₁.prod Q₂)) A hA) =
      ι₂.toContinuousLinearMap.adjoint ∘L
        (((naimarkFstPVM Q).proj A hA).completionTensor
          (1 : Q.NaimarkSpace →L[ℂ] Q.NaimarkSpace)) ∘L
        ι₂.toContinuousLinearMap :=
  radonNikodymDeriv_prod_sliceSndKernel_eq_compression hQ Q.naimarkIsometry (naimarkFstPVM Q)
    (naimarkSndPVM Q) (quantumPolymorphism_op_prod_eq_naimark Q) A hA

end ProductDisintegration

end Papers.arxiv_2407_11846
