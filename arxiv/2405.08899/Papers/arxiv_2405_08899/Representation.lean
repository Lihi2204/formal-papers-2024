module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Schmüdgen, "On the Moment
   Functionals with Signed Representing Measures", arXiv:2405.08899,
   https://arxiv.org/abs/2405.08899. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebras.OStarAlgebra
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2405_08899.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Complexification, Diagonal $*$-Representation, and Lemmas 1–3

This module formalizes Section 5 of Konrad Schmüdgen, *"On Moment Functionals with Signed
Representing Measures"* (`arXiv:2405.08899`), up to Lemmas 1–3 prior to the proof of Theorem 1:

- **Complexification**: `ℂ ⊗[ℝ] A` with canonical involution `complexConjAlgHom`, real/imaginary
  part projections `complexRePart` / `complexImPart`, and character extensions `charComplexExt`.
- **Countable dense subset**: `exists_countable_dense_seq_of_nonempty` extracts a dense sequence
  `(x_n)` in any nonempty `K : Set (A →ₐ[ℝ] ℝ)` when `A` is finitely generated.
- **Finite-support sequence space and diagonal $*$-representation**: `finSuppSeq` ($\mathcal{D}
  \subset \ell^2(\mathbb{N})$), diagonal endomorphisms `diagRepHom`, induced $O^*$-algebra
  `diagOStarAlg x`, countable $*$-generation `isCountablyStarGenerated_diagOStarAlg`, and
  injectivity iff `SeparatesPoints A (Set.range x)`.
- **Lemmas 1–3**:
  - `mem_posCone_diagOStarAlg_iff` (Lemma 1 / `posi`): $\pi(\mathrm{Pos}(K)) = \mathcal{A}_+$.
  - `boundedFormSubspace_le_radialPow` (Lemma 2 / `finite1`): $\mathcal{M}_c \subseteq
    \mathcal{M}_{b_k}$ for some $k \in \mathbb{N}_0$.
  - `finite_boundedFormSubspace_radialPow` (Lemma 3 / `finite2`): finite-dimensionality and
    $\dim_{\mathbb{R}} \mathcal{M}_{b_k} \le 2 \dim_{\mathbb{R}} \mathcal{N}_{2k}(K)$ (holding
    even without injectivity of $\pi$).

## Source correspondence

- `main.tex` (`arXiv:2405.08899`, Section 5):
  - Complexification $A_\mathbb{C}$: `complexConjAlgHom`, `complexRePart`, `complexImPart`,
    `charComplexExt`.
  - Dense sequence $(x_n)$ and $\mathcal{D} \subset \ell^2(\mathbb{N})$:
    `exists_countable_dense_seq_of_nonempty`, `finSuppSeq`, `diagRepHom`, `diagOStarAlg`.
  - `\label{posi}` (Lemma 1): `mem_posCone_diagOStarAlg_iff`.
  - `\label{finite1}` (Lemma 2): `boundedFormSubspace_le_radialPow`.
  - `\label{finite2}` (Lemma 3): `finite_boundedFormSubspace_radialPow`.
-/

public section

open Filter Set Topology OperatorAlgebra
open scoped InnerProductSpace TensorProduct TauCeti.PointTopology

namespace Papers.arxiv_2405_08899

section Complexification

variable (A : Type*) [CommRing A] [Algebra ℝ A]

/-- Canonical complex-conjugation involution on the complexification `ℂ ⊗[ℝ] A`, acting by
`z ⊗ₜ a ↦ (star z) ⊗ₜ a`. -/
noncomputable def complexConjAlgHom : (ℂ ⊗[ℝ] A) →ₐ[ℝ] (ℂ ⊗[ℝ] A) :=
  Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)

@[simp, grind =]
theorem complexConjAlgHom_tmul (z : ℂ) (a : A) :
    complexConjAlgHom A (z ⊗ₜ[ℝ] a) = star z ⊗ₜ[ℝ] a := by
  simp [complexConjAlgHom]

@[simp]
theorem complexConjAlgHom_involutive (w : ℂ ⊗[ℝ] A) :
    complexConjAlgHom A (complexConjAlgHom A w) = w := by
  induction w using TensorProduct.inductionOn with
  | tmul z a => simp
  | add x y hx hy => simp [hx, hy]

theorem complexConjAlgHom_complex_smul (c : ℂ) (w : ℂ ⊗[ℝ] A) :
    complexConjAlgHom A (c • w) = star c • complexConjAlgHom A w := by
  induction w using TensorProduct.inductionOn with
  | tmul z a =>
    change complexConjAlgHom A ((c * z) ⊗ₜ[ℝ] a) = (star c * star z) ⊗ₜ[ℝ] a
    simp
  | add x y hx hy => simp [smul_add, hx, hy]

/-- Real part projection `ℂ ⊗[ℝ] A →ₗ[ℝ] A`, sending `z ⊗ₜ a ↦ z.re • a`. -/
noncomputable def complexRePart : (ℂ ⊗[ℝ] A) →ₗ[ℝ] A :=
  (TensorProduct.lid ℝ A).toLinearMap.comp (Complex.reLm.rTensor A)

/-- Imaginary part projection `ℂ ⊗[ℝ] A →ₗ[ℝ] A`, sending `z ⊗ₜ a ↦ z.im • a`. -/
noncomputable def complexImPart : (ℂ ⊗[ℝ] A) →ₗ[ℝ] A :=
  (TensorProduct.lid ℝ A).toLinearMap.comp (Complex.imLm.rTensor A)

@[simp]
theorem complexRePart_tmul (z : ℂ) (a : A) : complexRePart A (z ⊗ₜ[ℝ] a) = z.re • a := by
  simp [complexRePart]

@[simp]
theorem complexImPart_tmul (z : ℂ) (a : A) : complexImPart A (z ⊗ₜ[ℝ] a) = z.im • a := by
  simp [complexImPart]

theorem complexRePart_includeRight (a : A) : complexRePart A ((1 : ℂ) ⊗ₜ[ℝ] a) = a := by
  simp

theorem complexImPart_includeRight (a : A) : complexImPart A ((1 : ℂ) ⊗ₜ[ℝ] a) = 0 := by
  simp

/-- Every element of `ℂ ⊗[ℝ] A` decomposes as `(1 ⊗ₜ rePart) + I • (1 ⊗ₜ imPart)`. -/
theorem complexification_decomp (w : ℂ ⊗[ℝ] A) :
    w = (1 : ℂ) ⊗ₜ[ℝ] complexRePart A w + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] complexImPart A w) := by
  induction w using TensorProduct.inductionOn with
  | tmul z a =>
    have hz : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
    have h1 : (z.re : ℂ) ⊗ₜ[ℝ] a = (1 : ℂ) ⊗ₜ[ℝ] (z.re • a) := by
      rw [show (z.re : ℂ) = z.re • (1 : ℂ) from by simp [Algebra.smul_def],
        TensorProduct.smul_tmul]
    have h2 : (Complex.I * (z.im : ℂ)) ⊗ₜ[ℝ] a = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (z.im • a)) := by
      have him : Complex.I * (z.im : ℂ) = z.im • Complex.I := by
        simp [Algebra.smul_def, mul_comm]
      calc (Complex.I * (z.im : ℂ)) ⊗ₜ[ℝ] a
          = Complex.I ⊗ₜ[ℝ] (z.im • a) := by rw [him, TensorProduct.smul_tmul]
        _ = (Complex.I • (1 : ℂ)) ⊗ₜ[ℝ] (z.im • a) := by rw [smul_eq_mul, mul_one]
        _ = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (z.im • a)) := (TensorProduct.smul_tmul' _ _ _).symm
    rw [complexRePart_tmul, complexImPart_tmul]
    conv_lhs => rw [hz, TensorProduct.add_tmul, h1, h2]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, smul_add]
    conv_lhs => rw [hx, hy]
    abel

theorem complexImPart_conj (w : ℂ ⊗[ℝ] A) :
    complexImPart A (complexConjAlgHom A w) = -complexImPart A w := by
  induction w using TensorProduct.inductionOn with
  | tmul z a => simp [neg_smul]
  | add x y hx hy => simp [map_add, hx, hy]; abel

/-- Fixed-point characterization `(A_ℂ)_h = A` inside `ℂ ⊗[ℝ] A`. -/
theorem complexConjAlgHom_eq_self_iff {w : ℂ ⊗[ℝ] A} :
    complexConjAlgHom A w = w ↔ ∃ a : A, w = (1 : ℂ) ⊗ₜ[ℝ] a := by
  constructor
  · intro hw
    have him : complexImPart A w = 0 := by
      have h1 : -complexImPart A w = complexImPart A w := by
        rw [← complexImPart_conj A w, hw]
      have h2 : (2 : ℝ) • complexImPart A w = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr h1.symm
      rw [← inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) (complexImPart A w), h2, smul_zero]
    refine ⟨complexRePart A w, ?_⟩
    conv_lhs => rw [complexification_decomp A w, him, TensorProduct.tmul_zero, smul_zero, add_zero]
  · rintro ⟨a, rfl⟩
    simp

variable {A}

/-- Unique complex character extension `(ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ` of a real character `χ : A →ₐ[ℝ] ℝ`. -/
noncomputable def charComplexExt (χ : A →ₐ[ℝ] ℝ) : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ :=
  let f : (ℂ ⊗[ℝ] A) →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) ((Algebra.ofId ℝ ℂ).comp χ)
  { toRingHom := f.toRingHom
    commutes' := fun z ↦ by
      change f (z ⊗ₜ[ℝ] 1) = z
      simp [f] }

@[simp, grind =]
theorem charComplexExt_tmul (χ : A →ₐ[ℝ] ℝ) (z : ℂ) (a : A) :
    charComplexExt χ (z ⊗ₜ[ℝ] a) = z * (χ a : ℂ) := by
  change Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) ((Algebra.ofId ℝ ℂ).comp χ)
    (z ⊗ₜ[ℝ] a) = z * (χ a : ℂ)
  simp

theorem charComplexExt_includeRight (χ : A →ₐ[ℝ] ℝ) (a : A) :
    charComplexExt χ ((1 : ℂ) ⊗ₜ[ℝ] a) = (χ a : ℂ) := by
  simp

@[simp]
theorem charComplexExt_conj (χ : A →ₐ[ℝ] ℝ) (w : ℂ ⊗[ℝ] A) :
    charComplexExt χ (complexConjAlgHom A w) = star (charComplexExt χ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul z a =>
    simp [mul_comm, Complex.conj_ofReal]
  | add x y hx hy => simp [map_add, hx, hy]

end Complexification

section DenseSequence

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Existence of a sequence `(x_n)` in a nonempty subset `K` of characters whose range is dense
in `K`, assuming `A` is finitely generated over `ℝ`. -/
theorem exists_countable_dense_seq_of_nonempty {d : ℕ} {a : Fin d → A}
    (ha : Algebra.adjoin ℝ (Set.range a) = ⊤) {K : Set (A →ₐ[ℝ] ℝ)} (hK : K.Nonempty) :
    ∃ x : ℕ → A →ₐ[ℝ] ℝ, (∀ n : ℕ, x n ∈ K) ∧ K ⊆ closure (Set.range x) := by
  have : Algebra.FiniteType ℝ A := finiteType_of_adjoin_range_eq_top ha
  obtain ⟨t, ht_cnt, ht_sub, ht_dense⟩ := TopologicalSpace.exists_countable_dense_subset K
  have ht_ne : t.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    rw [closure_empty, Set.subset_empty_iff] at ht_dense
    exact hK.ne_empty ht_dense
  have : Countable t := ht_cnt.to_subtype
  have : Nonempty t := ht_ne.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat t
  refine ⟨fun n ↦ (e n).1, fun n ↦ ht_sub (e n).2, ht_dense.trans (closure_mono ?_)⟩
  rintro y hy
  obtain ⟨n, hn⟩ := he ⟨y, hy⟩
  exact ⟨n, congrArg Subtype.val hn⟩

end DenseSequence

section DiagonalRepresentation

/-- Ambient Hilbert space $\ell^2(\mathbb{N}; \mathbb{C})$. -/
abbrev SeqL2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Standard basis vector $e_n$ in $\ell^2(\mathbb{N}; \mathbb{C})$. -/
noncomputable def finSuppBasisVec (n : ℕ) : SeqL2 :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)

/-- Dense linear subspace $\mathcal{D} \subset \ell^2(\mathbb{N}; \mathbb{C})$ of finitely
supported sequences. -/
noncomputable def finSuppSeq : Submodule ℂ SeqL2 :=
  Submodule.span ℂ (Set.range finSuppBasisVec)

/-- Standard basis vector $e_n$ viewed inside $\mathcal{D} = \mathrm{finSuppSeq}$. -/
noncomputable def finSuppUnit (n : ℕ) : finSuppSeq :=
  ⟨finSuppBasisVec n, Submodule.subset_span ⟨n, rfl⟩⟩

lemma finSuppUnit_coe (n : ℕ) : (finSuppUnit n : SeqL2) = finSuppBasisVec n := by
  rfl

private lemma linearIndependent_finSuppUnit : LinearIndependent ℂ finSuppUnit := by
  rw [linearIndependent_iff']
  intro s c hc m hm
  have h1 := congrArg (fun φ : finSuppSeq ↦ (φ : SeqL2) m) hc
  simp only [Submodule.coe_sum, Submodule.coe_smul, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, lp.coeFn_zero,
    Pi.zero_apply] at h1
  have hdiag : ∀ n ∈ s, c n * (finSuppUnit n : SeqL2) m = if n = m then c m else 0 := by
    intro n _
    rw [finSuppUnit_coe, finSuppBasisVec, lp.single_apply]
    split_ifs with hnm <;> simp [hnm]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq'] at h1
  simp only [hm, ↓reduceIte] at h1
  exact h1

private lemma span_finSuppUnit : Submodule.span ℂ (Set.range finSuppUnit) = ⊤ := by
  rw [eq_top_iff]
  rintro φ _
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp φ.2
  have hφ_eq : φ = ∑ n ∈ c.support, c n • finSuppUnit n := by
    apply Subtype.ext
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, finSuppUnit_coe] using hc.symm
  rw [hφ_eq]
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Algebraic basis $\{e_n\}_{n \in \mathbb{N}}$ of $\mathcal{D} = \mathrm{finSuppSeq}$. -/
noncomputable def finSuppBasis : Module.Basis ℕ ℂ finSuppSeq :=
  Module.Basis.mk linearIndependent_finSuppUnit span_finSuppUnit.ge

@[simp]
theorem finSuppBasis_apply (n : ℕ) : finSuppBasis n = finSuppUnit n := by
  simp [finSuppBasis]

/-- Density of the finite-support subspace $\mathcal{D}$ in $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem dense_finSuppSeq : Dense (finSuppSeq : Set SeqL2) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hp2 : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
  have hsum_sq : Summable fun m : ℕ ↦ ‖f m‖ ^ 2 := by
    have hs := ((lp.memℓp f).summable (by norm_num) :
      Summable fun m : ℕ ↦ ‖f m‖ ^ (2 : ENNReal).toReal)
    simp only [hp2] at hs
    exact_mod_cast hs
  have htend_tail : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, ‖f (m + N)‖ ^ 2) atTop (𝓝 0) := by
    have ht := hsum_sq.tendsto_sum_tsum_nat
    have hsplit : ∀ N : ℕ,
        ∑' m : ℕ, ‖f (m + N)‖ ^ 2 = (∑' m : ℕ, ‖f m‖ ^ 2) - ∑ m ∈ Finset.range N, ‖f m‖ ^ 2 :=
      fun N ↦ eq_sub_of_add_eq' (hsum_sq.sum_add_tsum_nat_add N)
    simp_rw [hsplit]
    have h0 := (tendsto_const_nhds (x := ∑' m : ℕ, ‖f m‖ ^ 2)).sub ht
    rwa [sub_self] at h0
  obtain ⟨N, hN⟩ := (htend_tail.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  let g : SeqL2 := ∑ n ∈ Finset.range N, f n • finSuppBasisVec n
  have hg_mem : g ∈ finSuppSeq := Submodule.sum_mem _ fun n _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  refine ⟨g, ?_, hg_mem⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff_sq : ‖g - f‖ ^ 2 = ∑' m : ℕ, ‖f (m + N)‖ ^ 2 := by
    rw [norm_sub_rev]
    have hpow : ‖f - g‖ ^ (2 : ENNReal).toReal = ∑' m : ℕ, ‖(f - g) m‖ ^ (2 : ENNReal).toReal :=
      lp.norm_rpow_eq_tsum (by norm_num) (f - g)
    rw [hp2] at hpow
    norm_cast at hpow
    rw [hpow]
    have hpt : ∀ m : ℕ, (f - g) m = if m < N then 0 else f m := by
      intro m
      rw [lp.coeFn_sub, Pi.sub_apply]
      have hg_eval : g m = if m < N then f m else 0 := by
        simp only [g, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        have hdiag : ∀ n ∈ Finset.range N,
            f n * finSuppBasisVec n m = if n = m then f m else 0 := fun n _ ↦ by
          by_cases hnm : n = m
          · subst hnm; simp [finSuppBasisVec, lp.single_apply]
          · simp [finSuppBasisVec, lp.single_apply, hnm, Ne.symm hnm]
        simp only [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq', Finset.mem_range]
      rw [hg_eval]
      split_ifs <;> simp
    have hsplit_fg := ((lp.memℓp (f - g)).summable (by norm_num) :
      Summable fun m : ℕ ↦ ‖(f - g) m‖ ^ (2 : ENNReal).toReal)
    simp only [hp2] at hsplit_fg
    norm_cast at hsplit_fg
    rw [← hsplit_fg.sum_add_tsum_nat_add N]
    have hzero_sum : ∑ m ∈ Finset.range N, ‖(f - g) m‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp [hpt m, Finset.mem_range.mp hm]
    rw [hzero_sum, zero_add]
    refine tsum_congr fun m ↦ ?_
    have hge : ¬ m + N < N := by omega
    simp [hpt (m + N), hge]
  have hsq_lt : ‖g - f‖ ^ 2 < ε ^ 2 := by rw [hdiff_sq]; exact hN
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq_lt

section RepOnAlgebra

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Diagonal linear operator $\pi_0(w)$ on $\mathcal{D}$ multiplying the $n$-th coordinate by
`charComplexExt (x n) w`. -/
noncomputable def diagRepOp (x : ℕ → A →ₐ[ℝ] ℝ) (w : ℂ ⊗[ℝ] A) : Module.End ℂ finSuppSeq :=
  finSuppBasis.constr ℂ fun n ↦ charComplexExt (x n) w • finSuppUnit n

@[simp]
theorem diagRepOp_finSuppUnit (x : ℕ → A →ₐ[ℝ] ℝ) (w : ℂ ⊗[ℝ] A) (n : ℕ) :
    diagRepOp x w (finSuppUnit n) = charComplexExt (x n) w • finSuppUnit n := by
  rw [← finSuppBasis_apply n, diagRepOp, finSuppBasis.constr_basis, finSuppBasis_apply]

/-- Coordinatewise action of `diagRepOp x w` on any `φ : finSuppSeq`. -/
theorem diagRepOp_coe_apply (x : ℕ → A →ₐ[ℝ] ℝ) (w : ℂ ⊗[ℝ] A) (φ : finSuppSeq) (m : ℕ) :
    ((diagRepOp x w φ : SeqL2) m) = charComplexExt (x m) w * (φ : SeqL2) m := by
  have hspan : φ ∈ Submodule.span ℂ (Set.range finSuppUnit) := by
    rw [span_finSuppUnit]
    exact Submodule.mem_top
  induction hspan using Submodule.span_induction with
  | mem ψ hψ =>
    rcases hψ with ⟨n, rfl⟩
    rw [diagRepOp_finSuppUnit, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      finSuppUnit_coe, finSuppBasisVec, lp.single_apply, Pi.single_apply]
    split_ifs with hmn
    · subst hmn; simp
    · simp
  | zero => simp
  | add u v _ _ ihu ihv =>
    simp only [map_add, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
    rw [ihu, ihv, mul_add]
  | smul c u _ ihu =>
    simp only [map_smul, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [ihu]
    ring

/-- The diagonal algebra representation $\pi : \mathsf{A}_\mathbb{C} \to_{\mathrm{Alg}_\mathbb{C}}
\mathrm{End}_\mathbb{C}(\mathcal{D})$. -/
noncomputable def diagRepHom (x : ℕ → A →ₐ[ℝ] ℝ) : (ℂ ⊗[ℝ] A) →ₐ[ℂ] Module.End ℂ finSuppSeq where
  toFun := diagRepOp x
  map_one' := by
    ext φ m
    simp [diagRepOp_coe_apply]
  map_mul' u v := by
    ext φ m
    simp [diagRepOp_coe_apply, mul_assoc]
  map_zero' := by
    ext φ m
    simp [diagRepOp_coe_apply]
  map_add' u v := by
    ext φ m
    simp [diagRepOp_coe_apply, add_mul]
  commutes' c := by
    ext φ m
    change ((diagRepOp x (c ⊗ₜ[ℝ] 1) φ : SeqL2) m) = _
    simp [diagRepOp_coe_apply, Algebra.algebraMap_eq_smul_one]

theorem diagRepHom_apply (x : ℕ → A →ₐ[ℝ] ℝ) (w : ℂ ⊗[ℝ] A) :
    diagRepHom x w = diagRepOp x w := by
  rfl

@[simp]
theorem diagRepHom_finSuppUnit (x : ℕ → A →ₐ[ℝ] ℝ) (w : ℂ ⊗[ℝ] A) (n : ℕ) :
    diagRepHom x w (finSuppUnit n) = charComplexExt (x n) w • finSuppUnit n :=
  diagRepOp_finSuppUnit x w n

@[simp, grind =]
theorem diagRepHom_apply_coe (x : ℕ → A →ₐ[ℝ] ℝ) (w : ℂ ⊗[ℝ] A) (φ : finSuppSeq) (m : ℕ) :
    ((diagRepHom x w φ : SeqL2) m) = charComplexExt (x m) w * (φ : SeqL2) m :=
  diagRepOp_coe_apply x w φ m

/-- Equation `\eqref{scalarp}`: $\langle \pi(w)\varphi, \psi\rangle = \langle \varphi,
\pi(w^+)\psi\rangle$ for all $\varphi, \psi \in \mathcal{D}$. -/
theorem inner_diagRepHom (x : ℕ → A →ₐ[ℝ] ℝ) (w : ℂ ⊗[ℝ] A) (φ ψ : finSuppSeq) :
    ⟪diagRepHom x w φ, ψ⟫_ℂ = ⟪φ, diagRepHom x (complexConjAlgHom A w) ψ⟫_ℂ := by
  have hφ : φ ∈ Submodule.span ℂ (Set.range finSuppUnit) := span_finSuppUnit ▸ Submodule.mem_top
  induction hφ using Submodule.span_induction generalizing ψ with
  | mem u hu =>
    rcases hu with ⟨n, rfl⟩
    have hψ : ψ ∈ Submodule.span ℂ (Set.range finSuppUnit) := span_finSuppUnit ▸ Submodule.mem_top
    induction hψ using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨m, rfl⟩
      change ⟪(diagRepHom x w (finSuppUnit n) : SeqL2), (finSuppUnit m : SeqL2)⟫_ℂ =
        ⟪(finSuppUnit n : SeqL2),
          (diagRepHom x (complexConjAlgHom A w) (finSuppUnit m) : SeqL2)⟫_ℂ
      rw [diagRepHom_finSuppUnit, diagRepHom_finSuppUnit, Submodule.coe_smul, Submodule.coe_smul,
        inner_smul_left, inner_smul_right, charComplexExt_conj]
      simp only [finSuppUnit_coe, finSuppBasisVec, lp.inner_single_left, lp.single_apply,
        Pi.single_apply]
      split_ifs with hmn
      · subst hmn; simp [RCLike.star_def]
      · simp
    | zero => simp
    | add a b _ _ iha ihb => simp only [inner_add_right, map_add, iha, ihb]
    | smul c a _ iha => simp only [inner_smul_right, map_smul, iha]
  | zero => simp
  | add a b _ _ iha ihb =>
    simp only [map_add, inner_add_left]
    rw [iha ψ, ihb ψ]
  | smul c a _ iha =>
    simp only [map_smul, inner_smul_left]
    rw [iha ψ]

/-- The image $O^*$-algebra $\mathcal{A} = \pi(\mathsf{A}_\mathbb{C})$ on $\mathcal{D} =
\mathrm{finSuppSeq}$. -/
noncomputable def diagOStarAlg (x : ℕ → A →ₐ[ℝ] ℝ) : OperatorAlgebra.OStarAlgebra finSuppSeq where
  toSubalgebra := (diagRepHom x).range
  adjoint_mem' := by
    rintro _ ⟨w, rfl⟩
    exact ⟨diagRepHom x (complexConjAlgHom A w), ⟨complexConjAlgHom A w, rfl⟩,
      fun φ ψ ↦ inner_diagRepHom x w φ ψ⟩

/-- Corestriction of `diagRepHom x` to `diagOStarAlg x`. -/
noncomputable def diagRepAlgHom (x : ℕ → A →ₐ[ℝ] ℝ) : (ℂ ⊗[ℝ] A) →ₐ[ℂ] diagOStarAlg x where
  toFun w := ⟨diagRepHom x w, ⟨w, rfl⟩⟩
  map_one' := by apply Subtype.ext; exact map_one (diagRepHom x)
  map_mul' u v := by apply Subtype.ext; exact map_mul (diagRepHom x) u v
  map_zero' := by apply Subtype.ext; exact map_zero (diagRepHom x)
  map_add' u v := by apply Subtype.ext; exact map_add (diagRepHom x) u v
  commutes' c := by
    apply Subtype.ext
    exact (diagRepHom x).commutes c

theorem diagRepAlgHom_surjective (x : ℕ → A →ₐ[ℝ] ℝ) :
    Function.Surjective (diagRepAlgHom x) := by
  rintro ⟨_, w, rfl⟩
  exact ⟨w, rfl⟩

@[simp]
theorem diagRepAlgHom_coe (x : ℕ → A →ₐ[ℝ] ℝ) (w : ℂ ⊗[ℝ] A) :
    ((diagRepAlgHom x w : diagOStarAlg x) : Module.End ℂ finSuppSeq) = diagRepHom x w := by
  rfl

theorem diagRepAlgHom_conj (x : ℕ → A →ₐ[ℝ] ℝ) (w : ℂ ⊗[ℝ] A) :
    diagRepAlgHom x (complexConjAlgHom A w) = star (diagRepAlgHom x w) := by
  refine OStarAlgebra.ext_inner fun φ ψ ↦ ?_
  rw [diagRepAlgHom_coe, OStarAlgebra.inner_star_left, diagRepAlgHom_coe]
  change ⟪diagRepHom x (complexConjAlgHom A w) φ, ψ⟫_ℂ = ⟪φ, diagRepHom x w ψ⟫_ℂ
  rw [inner_diagRepHom, complexConjAlgHom_involutive]

theorem diagRepAlgHom_includeRight_isSelfAdjoint (x : ℕ → A →ₐ[ℝ] ℝ) (y : A) :
    IsSelfAdjoint (diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y)) := by
  rw [isSelfAdjoint_iff, ← diagRepAlgHom_conj, complexConjAlgHom_tmul, star_one]

/-- Self-adjoint operator $\pi(1 \otimes y) \in \mathcal{A}_h$ for `y : A`. -/
noncomputable def diagRepSa (x : ℕ → A →ₐ[ℝ] ℝ) (y : A) : selfAdjoint (diagOStarAlg x) :=
  ⟨diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y), diagRepAlgHom_includeRight_isSelfAdjoint x y⟩

@[simp]
theorem diagRepSa_val (x : ℕ → A →ₐ[ℝ] ℝ) (y : A) :
    ((diagRepSa x y : diagOStarAlg x)) = diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y) := by
  rfl

/-- Real-linear embedding `A →ₗ[ℝ] selfAdjoint (diagOStarAlg x)` given by `y ↦ π(1 ⊗ y)`. -/
noncomputable def diagRepSaLinearMap (x : ℕ → A →ₐ[ℝ] ℝ) :
    A →ₗ[ℝ] selfAdjoint (diagOStarAlg x) where
  toFun := diagRepSa x
  map_add' y₁ y₂ := by
    apply Subtype.ext
    simp [diagRepSa, TensorProduct.tmul_add]
  map_smul' r y := by
    apply Subtype.ext
    rw [RingHom.id_apply, selfAdjoint.val_smul, diagRepSa_val, diagRepSa_val,
      ← Complex.coe_smul r (diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y)), ← map_smul (diagRepAlgHom x),
      TensorProduct.smul_tmul', Complex.coe_smul, TensorProduct.smul_tmul]

@[simp]
theorem diagRepSaLinearMap_apply (x : ℕ → A →ₐ[ℝ] ℝ) (y : A) :
    diagRepSaLinearMap x y = diagRepSa x y := by
  rfl

/-- Every element of `selfAdjoint (diagOStarAlg x)` equals `diagRepSa x y` for some `y : A`. -/
theorem diagRepSaLinearMap_surjective (x : ℕ → A →ₐ[ℝ] ℝ) :
    Function.Surjective (diagRepSaLinearMap x) := by
  rintro ⟨c, hc⟩
  obtain ⟨w, hw⟩ := diagRepAlgHom_surjective x c
  refine ⟨complexRePart A w, Subtype.ext ?_⟩
  have h1 : diagRepAlgHom x w = c := hw
  have h2 : diagRepAlgHom x (complexConjAlgHom A w) = c := by
    rw [diagRepAlgHom_conj, hw, hc.star_eq]
  have hw_dec := complexification_decomp A w
  have hw_conj : complexConjAlgHom A w =
      (1 : ℂ) ⊗ₜ[ℝ] complexRePart A w - Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] complexImPart A w) := by
    conv_lhs => rw [hw_dec]
    rw [map_add, complexConjAlgHom_tmul, star_one, complexConjAlgHom_complex_smul,
      complexConjAlgHom_tmul, star_one, RCLike.star_def, Complex.conj_I, neg_smul,
      sub_eq_add_neg]
  have hsum := congrArg₂ (· + ·) h1 h2
  rw [← map_add] at hsum
  have hadd_w : w + complexConjAlgHom A w = (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] complexRePart A w) := by
    conv_lhs =>
      lhs; rw [hw_dec]
    rw [hw_conj]
    module
  rw [hadd_w, map_smul, ← two_smul ℂ c, smul_right_inj (by norm_num : (2 : ℂ) ≠ 0)] at hsum
  exact hsum

/-- `diagOStarAlg x` is finitely (hence countably) $*$-generated whenever `A` is finitely
generated. -/
theorem isCountablyStarGenerated_diagOStarAlg {d : ℕ} {a : Fin d → A}
    (ha : Algebra.adjoin ℝ (Set.range a) = ⊤) (x : ℕ → A →ₐ[ℝ] ℝ) :
    (diagOStarAlg x).IsCountablyStarGenerated := by
  rw [OStarAlgebra.isCountablyStarGenerated_iff]
  let S : Set (diagOStarAlg x) :=
    Set.range fun i : Fin d ↦ diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] a i)
  refine ⟨S, Set.countable_range _, eq_top_iff.mpr fun c hc ↦ ?_⟩
  clear hc
  obtain ⟨w, rfl⟩ := diagRepAlgHom_surjective x c
  induction w using TensorProduct.inductionOn with
  | tmul z y =>
    have hyspan : y ∈ Algebra.adjoin ℝ (Set.range a) := ha ▸ Algebra.mem_top
    have hmem : diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y) ∈ StarAlgebra.adjoin ℂ S := by
      induction hyspan using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with ⟨i, rfl⟩
        exact StarAlgebra.subset_adjoin ℂ S ⟨i, rfl⟩
      | algebraMap r =>
        have hr : ((1 : ℂ) ⊗ₜ[ℝ] algebraMap ℝ A r) = algebraMap ℂ (ℂ ⊗[ℝ] A) (r : ℂ) := by
          calc (1 : ℂ) ⊗ₜ[ℝ] algebraMap ℝ A r
              = (1 : ℂ) ⊗ₜ[ℝ] (r • (1 : A)) := by rw [Algebra.algebraMap_eq_smul_one]
            _ = (r • (1 : ℂ)) ⊗ₜ[ℝ] (1 : A) := (TensorProduct.smul_tmul r (1 : ℂ) (1 : A)).symm
            _ = (r : ℂ) ⊗ₜ[ℝ] (1 : A) := by rw [Complex.real_smul, mul_one]
            _ = algebraMap ℂ (ℂ ⊗[ℝ] A) (r : ℂ) := by
              rw [Algebra.TensorProduct.algebraMap_apply]
              simp
        rw [hr, AlgHom.commutes]
        exact algebraMap_mem _ (r : ℂ)
      | add u v _ _ ihu ihv =>
        rw [TensorProduct.tmul_add, map_add]
        exact add_mem ihu ihv
      | mul u v _ _ ihu ihv =>
        have hmul : (1 : ℂ) ⊗ₜ[ℝ] (u * v) = ((1 : ℂ) ⊗ₜ[ℝ] u) * ((1 : ℂ) ⊗ₜ[ℝ] v) := by
          simp
        rw [hmul, map_mul]
        exact mul_mem ihu ihv
    have hz_eq : z ⊗ₜ[ℝ] y = z • ((1 : ℂ) ⊗ₜ[ℝ] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz_eq, map_smul]
    exact Subalgebra.smul_mem (StarAlgebra.adjoin ℂ S).toSubalgebra hmem z
  | add u v ihu ihv =>
    rw [map_add]
    exact add_mem ihu ihv

/-- Injectivity of `diagRepAlgHom x` is equivalent to `SeparatesPoints A (Set.range x)`. -/
theorem diagRepAlgHom_injective_iff_separatesPoints (x : ℕ → A →ₐ[ℝ] ℝ) :
    Function.Injective (diagRepAlgHom x) ↔ SeparatesPoints A (Set.range x) := by
  rw [separatesPoints_iff]
  constructor
  · intro hinj a ha
    have hzero : diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] a) = diagRepAlgHom x 0 := by
      refine OStarAlgebra.ext_inner fun φ ψ ↦ ?_
      rw [map_zero, OStarAlgebra.coe_zero, LinearMap.zero_apply, inner_zero_left]
      have hmap : ((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] a) : diagOStarAlg x) :
          Module.End ℂ finSuppSeq) φ = 0 := by
        apply Subtype.ext
        ext m
        rw [diagRepAlgHom_coe, diagRepHom_apply_coe, charComplexExt_includeRight,
          ha (x m) ⟨m, rfl⟩, Complex.ofReal_zero, zero_mul, Submodule.coe_zero, lp.coeFn_zero,
          Pi.zero_apply]
      rw [hmap, inner_zero_left]
    have heq := hinj hzero
    have hre := congrArg (complexRePart A) heq
    simpa using hre
  · intro hsep
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hpt : ∀ n : ℕ, charComplexExt (x n) w = 0 := fun n ↦ by
      have h1 := congrArg (fun c : diagOStarAlg x ↦
        (((c : Module.End ℂ finSuppSeq) (finSuppUnit n) : SeqL2) n)) hw
      rw [OStarAlgebra.coe_zero, LinearMap.zero_apply, Submodule.coe_zero, lp.coeFn_zero,
        Pi.zero_apply, diagRepAlgHom_coe, diagRepHom_apply_coe, finSuppUnit_coe, finSuppBasisVec,
        lp.single_apply_self, mul_one] at h1
      exact h1
    have hre_0 : ∀ n : ℕ, x n (complexRePart A w) = 0 := fun n ↦ by
      have hn := hpt n
      conv at hn =>
        lhs; rw [complexification_decomp A w, map_add, map_smul, smul_eq_mul,
          charComplexExt_includeRight, charComplexExt_includeRight]
      have hre := congrArg Complex.re hn
      simpa using hre
    have him_0 : ∀ n : ℕ, x n (complexImPart A w) = 0 := fun n ↦ by
      have hn := hpt n
      conv at hn =>
        lhs; rw [complexification_decomp A w, map_add, map_smul, smul_eq_mul,
          charComplexExt_includeRight, charComplexExt_includeRight]
      have him := congrArg Complex.im hn
      simpa using him
    have hre : complexRePart A w = 0 := hsep _ fun _ ⟨n, hn⟩ ↦ hn ▸ hre_0 n
    have him : complexImPart A w = 0 := hsep _ fun _ ⟨n, hn⟩ ↦ hn ▸ him_0 n
    rw [complexification_decomp A w, hre, him, TensorProduct.tmul_zero, smul_zero, add_zero]

end RepOnAlgebra

section Section5Lemmas

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- **Lemma 1 (`\label{posi}`)**: for a dense sequence `(x_n)` in `K`, `diagRepSa x y` belongs
to `(diagOStarAlg x).posCone` iff `y ∈ AlgHom.posCone K`. -/
theorem mem_posCone_diagOStarAlg_iff {K : Set (A →ₐ[ℝ] ℝ)} {x : ℕ → A →ₐ[ℝ] ℝ}
    (hx_mem : ∀ n : ℕ, x n ∈ K) (hx_dense : K ⊆ closure (Set.range x)) (y : A) :
    diagRepSa x y ∈ (diagOStarAlg x).posCone ↔ y ∈ AlgHom.posCone K := by
  rw [OStarAlgebra.mem_posCone_iff, AlgHom.mem_posCone_iff]
  constructor
  · intro hpos χ hχ
    have hpt : ∀ n : ℕ, 0 ≤ x n y := fun n ↦ by
      have hn := hpos (finSuppUnit n)
      rw [diagRepSa_val, diagRepAlgHom_coe] at hn
      have h_eq : ⟪diagRepHom x ((1 : ℂ) ⊗ₜ[ℝ] y) (finSuppUnit n), finSuppUnit n⟫_ℂ =
          (x n y : ℂ) := by
        change ⟪(diagRepHom x ((1 : ℂ) ⊗ₜ[ℝ] y) (finSuppUnit n) : SeqL2),
          (finSuppUnit n : SeqL2)⟫_ℂ = (x n y : ℂ)
        rw [diagRepHom_finSuppUnit, charComplexExt_includeRight, Submodule.coe_smul,
          inner_smul_left, finSuppUnit_coe, finSuppBasisVec, lp.inner_single_left,
          lp.single_apply_self, RCLike.inner_apply, map_one, mul_one, Complex.conj_ofReal,
          mul_one]
      rw [h_eq, Complex.ofReal_re] at hn
      exact hn
    have hclosed : IsClosed {γ : A →ₐ[ℝ] ℝ | 0 ≤ γ y} :=
      isClosed_le continuous_const (TauCeti.PointTopology.continuous_eval y)
    exact closure_minimal (Set.range_subset_iff.mpr hpt) hclosed (hx_dense hχ)
  · intro hy φ
    have hinner : ⟪diagRepHom x ((1 : ℂ) ⊗ₜ[ℝ] y) φ, φ⟫_ℂ =
        ∑' n : ℕ, ⟪((diagRepHom x ((1 : ℂ) ⊗ₜ[ℝ] y) φ : SeqL2) n), (φ : SeqL2) n⟫_ℂ :=
      lp.inner_eq_tsum _ _
    have hre_sq : (⟪diagRepHom x ((1 : ℂ) ⊗ₜ[ℝ] y) φ, φ⟫_ℂ).re =
        ∑' n : ℕ, x n y * ‖(φ : SeqL2) n‖ ^ 2 := by
      rw [hinner]
      have hsumm : Summable fun n : ℕ ↦
          ⟪((diagRepHom x ((1 : ℂ) ⊗ₜ[ℝ] y) φ : SeqL2) n), (φ : SeqL2) n⟫_ℂ :=
        lp.summable_inner _ _
      rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumm]
      refine tsum_congr fun n ↦ ?_
      rw [Complex.reCLM_apply, diagRepHom_apply_coe, charComplexExt_includeRight,
        RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        show (φ : SeqL2) n * ((x n y : ℂ) * starRingEnd ℂ ((φ : SeqL2) n)) =
          (x n y : ℂ) * (starRingEnd ℂ ((φ : SeqL2) n) * (φ : SeqL2) n) by ring,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
      norm_cast
    change 0 ≤ (⟪diagRepHom x ((1 : ℂ) ⊗ₜ[ℝ] y) φ, φ⟫_ℂ).re
    rw [hre_sq]
    exact tsum_nonneg fun n ↦ mul_nonneg (hy (x n) (hx_mem n)) (sq_nonneg _)

private lemma exists_radial_bound_mvPolynomial {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ t : Fin d → ℝ, |MvPolynomial.eval t p| ≤ C * (1 + ∑ i : Fin d, t i ^ 2) ^ k := by
  let R (t : Fin d → ℝ) : ℝ := 1 + ∑ i : Fin d, t i ^ 2
  have h1_le_R (t : Fin d → ℝ) : 1 ≤ R t := by
    dsimp only [R]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (t i)]
  have habs_le_R (t : Fin d → ℝ) (i : Fin d) : |t i| ≤ R t := by
    have hsq : |t i| ^ 2 ≤ R t := by
      rw [sq_abs]
      have hle : t i ^ 2 ≤ ∑ j : Fin d, t j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (t j)) (Finset.mem_univ i)
      dsimp only [R]
      linarith
    rcases le_or_gt |t i| 1 with h1 | h1
    · exact h1.trans (h1_le_R t)
    · exact (by nlinarith : |t i| ≤ |t i| ^ 2).trans hsq
  refine ⟨p.totalDegree, (∑ m ∈ p.support, |p.coeff m|) + 1, by positivity, fun t ↦ ?_⟩
  rw [MvPolynomial.eval_eq']
  have hmain : |∑ m ∈ p.support, p.coeff m * ∏ i : Fin d, t i ^ m i| ≤
      (∑ m ∈ p.support, |p.coeff m|) * R t ^ p.totalDegree := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hprod_eq : ∏ i : Fin d, t i ^ m i = ∏ i ∈ m.support, t i ^ m i :=
      (Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
    rw [hprod_eq]
    have hprod : |∏ i ∈ m.support, t i ^ m i| ≤ R t ^ (∑ i ∈ m.support, m i) := by
      rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
      gcongr with i _
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (habs_le_R t i) (m i)
    have hdeg : ∑ i ∈ m.support, m i ≤ p.totalDegree :=
      Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
    exact hprod.trans (pow_le_pow_right₀ (h1_le_R t) hdeg)
  exact hmain.trans (mul_le_mul_of_nonneg_right (by linarith)
    (pow_nonneg (zero_le_one.trans (h1_le_R t)) _))

/-- **Lemma 2 (`\label{finite1}`)**: for every `c : diagOStarAlg x`, there exists `k : ℕ` such
that `boundedFormSubspace c ≤ boundedFormSubspace (diagRepAlgHom x (1 ⊗ₜ (radialWeight a ^ k)))`. -/
theorem boundedFormSubspace_le_radialPow {d : ℕ} {a : Fin d → A}
    (ha : Algebra.adjoin ℝ (Set.range a) = ⊤) (x : ℕ → A →ₐ[ℝ] ℝ) (c : diagOStarAlg x) :
    ∃ k : ℕ, (diagOStarAlg x).boundedFormSubspace c ≤
      (diagOStarAlg x).boundedFormSubspace
        (diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] (radialWeight a ^ k))) := by
  have hc_decomp : c = (realPart c : diagOStarAlg x) +
      Complex.I • (imaginaryPart c : diagOStarAlg x) :=
    (realPart_add_I_smul_imaginaryPart c).symm
  obtain ⟨y₁, hy₁⟩ := diagRepSaLinearMap_surjective x (realPart c)
  obtain ⟨y₂, hy₂⟩ := diagRepSaLinearMap_surjective x (imaginaryPart c)
  have hy₁_coe : (realPart c : diagOStarAlg x) =
      diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y₁) := congrArg Subtype.val hy₁.symm
  have hy₂_coe : (imaginaryPart c : diagOStarAlg x) =
      diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y₂) := congrArg Subtype.val hy₂.symm
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := ℝ) a) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, ha]
  obtain ⟨p₁, rfl⟩ := hsurj y₁
  obtain ⟨p₂, rfl⟩ := hsurj y₂
  obtain ⟨k₁, C₁, hC₁, hp₁⟩ := exists_radial_bound_mvPolynomial p₁
  obtain ⟨k₂, C₂, hC₂, hp₂⟩ := exists_radial_bound_mvPolynomial p₂
  let k : ℕ := max k₁ k₂
  let lam : ℝ := max C₁ C₂
  have hlam : 0 < lam := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hp2 : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
  have hpow_le (u : Fin d → ℝ) (m : ℕ) (hm : m ≤ k) :
      (1 + ∑ i : Fin d, u i ^ 2) ^ m ≤ (1 + ∑ i : Fin d, u i ^ 2) ^ k :=
    pow_le_pow_right₀ (by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (u i)]) hm
  have hbd_y (y : MvPolynomial (Fin d) ℝ) (C₀ : ℝ) (k₀ : ℕ) (hk₀ : k₀ ≤ k)
      (hC₀ : C₀ ≤ lam)
      (hp : ∀ u : Fin d → ℝ, |MvPolynomial.eval u y| ≤ C₀ * (1 + ∑ i : Fin d, u i ^ 2) ^ k₀)
      (φ : finSuppSeq) :
      ‖((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.aeval a y) : diagOStarAlg x) :
          Module.End ℂ finSuppSeq) φ‖ ≤
        lam * ‖((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] (radialWeight a ^ k)) : diagOStarAlg x) :
          Module.End ℂ finSuppSeq) φ‖ := by
    have hl_sq : ∀ (z : A),
        ‖((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] z) : diagOStarAlg x) :
            Module.End ℂ finSuppSeq) φ‖ ^ 2 =
          ∑' n : ℕ, (x n z) ^ 2 * ‖(φ : SeqL2) n‖ ^ 2 := fun z ↦ by
      let ψ : finSuppSeq :=
        ((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] z) : diagOStarAlg x) : Module.End ℂ finSuppSeq) φ
      have h1 : ‖(ψ : SeqL2)‖ ^ 2 = ∑' n : ℕ, ‖(ψ : SeqL2) n‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (ψ : SeqL2)
        rw [hp2] at h
        exact_mod_cast h
      change ‖(ψ : SeqL2)‖ ^ 2 = _
      rw [h1]
      refine tsum_congr fun n ↦ ?_
      have hn : (ψ : SeqL2) n = (x n z : ℂ) * (φ : SeqL2) n := by
        simp only [ψ, diagRepAlgHom_coe, diagRepHom_apply_coe, charComplexExt_includeRight]
      rw [hn, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq : ‖((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.aeval a y) : diagOStarAlg x) :
          Module.End ℂ finSuppSeq) φ‖ ^ 2 ≤
        (lam * ‖((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] (radialWeight a ^ k)) : diagOStarAlg x) :
          Module.End ℂ finSuppSeq) φ‖) ^ 2 := by
      rw [mul_pow, hl_sq, hl_sq, ← tsum_mul_left]
      have hsumm1 :
          Summable fun n : ℕ ↦ (x n (MvPolynomial.aeval a y)) ^ 2 * ‖(φ : SeqL2) n‖ ^ 2 := by
        let ψ : finSuppSeq :=
          ((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.aeval a y) : diagOStarAlg x) :
            Module.End ℂ finSuppSeq) φ
        have hs := ((lp.memℓp (ψ : SeqL2)).summable (by norm_num) :
          Summable fun n : ℕ ↦ ‖(ψ : SeqL2) n‖ ^ (2 : ENNReal).toReal)
        simp only [hp2] at hs
        norm_cast at hs
        refine hs.congr fun n ↦ ?_
        have hn : (ψ : SeqL2) n = (x n (MvPolynomial.aeval a y) : ℂ) * (φ : SeqL2) n := by
          simp only [ψ, diagRepAlgHom_coe, diagRepHom_apply_coe, charComplexExt_includeRight]
        rw [hn, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsumm2 : Summable fun n : ℕ ↦
          lam ^ 2 * ((x n (radialWeight a ^ k)) ^ 2 * ‖(φ : SeqL2) n‖ ^ 2) := by
        let ψ : finSuppSeq :=
          ((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] (radialWeight a ^ k)) : diagOStarAlg x) :
            Module.End ℂ finSuppSeq) φ
        have hs := ((lp.memℓp (ψ : SeqL2)).summable (by norm_num) :
          Summable fun n : ℕ ↦ ‖(ψ : SeqL2) n‖ ^ (2 : ENNReal).toReal)
        simp only [hp2] at hs
        norm_cast at hs
        refine (hs.const_smul (lam ^ 2)).congr fun n ↦ ?_
        have hn : (ψ : SeqL2) n = (x n (radialWeight a ^ k) : ℂ) * (φ : SeqL2) n := by
          simp only [ψ, diagRepAlgHom_coe, diagRepHom_apply_coe, charComplexExt_includeRight]
        rw [smul_eq_mul, hn, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      refine hsumm1.tsum_le_tsum (fun n ↦ ?_) hsumm2
      have hpt : |x n (MvPolynomial.aeval a y)| ≤ lam * x n (radialWeight a ^ k) := by
        rw [MvPolynomial.comp_aeval_apply, map_pow, eval_radialWeight]
        have hp_u := hp (fun i ↦ x n (a i))
        have hpos_W : 0 ≤ (1 + ∑ i : Fin d, x n (a i) ^ 2) ^ k₀ :=
          pow_nonneg (by
            linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (x n (a i))]) _
        have hpow_k := hpow_le (fun i ↦ x n (a i)) k₀ hk₀
        exact hp_u.trans (mul_le_mul hC₀ hpow_k hpos_W hlam.le)
      have hsq_pt : (x n (MvPolynomial.aeval a y)) ^ 2 ≤
          lam ^ 2 * (x n (radialWeight a ^ k)) ^ 2 := by
        have hpos_rhs : 0 ≤ lam * x n (radialWeight a ^ k) := by
          refine mul_nonneg hlam.le ?_
          rw [map_pow]
          exact pow_nonneg (zero_le_one.trans (one_le_eval_radialWeight a (x n))) k
        rw [← sq_abs (x n (MvPolynomial.aeval a y)), ← mul_pow]
        exact (sq_le_sq₀ (abs_nonneg _) hpos_rhs).mpr hpt
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsq_pt (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam.le (norm_nonneg _))).mp hsq
  refine ⟨k, fun b hb ↦ ?_⟩
  rw [OStarAlgebra.mem_boundedFormSubspace_iff] at hb ⊢
  rcases hb with ⟨C, hC, hbd⟩
  let bk := diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] (radialWeight a ^ k))
  refine ⟨C * (2 * lam) ^ 2, mul_nonneg hC (sq_nonneg _), fun φ ↦ ?_⟩
  have h1 := hbd_y p₁ C₁ k₁ (le_max_left _ _) (le_max_left _ _) hp₁ φ
  have h2 := hbd_y p₂ C₂ k₂ (le_max_right _ _) (le_max_right _ _) hp₂ φ
  have hc_norm : ‖(c : Module.End ℂ finSuppSeq) φ‖ ≤
      (2 * lam) * ‖(bk : Module.End ℂ finSuppSeq) φ‖ := by
    have hsplit : (c : Module.End ℂ finSuppSeq) φ =
        ((realPart c : diagOStarAlg x) : Module.End ℂ finSuppSeq) φ +
          Complex.I • ((imaginaryPart c : diagOStarAlg x) :
            Module.End ℂ finSuppSeq) φ := by
      conv_lhs => rw [hc_decomp]
      rfl
    rw [hsplit, hy₁_coe, hy₂_coe]
    calc ‖((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.aeval a p₁) : diagOStarAlg x) :
            Module.End ℂ finSuppSeq) φ +
          Complex.I • ((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.aeval a p₂) :
            diagOStarAlg x) : Module.End ℂ finSuppSeq) φ‖
        ≤ ‖((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.aeval a p₁) : diagOStarAlg x) :
              Module.End ℂ finSuppSeq) φ‖ +
            ‖Complex.I • ((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.aeval a p₂) :
              diagOStarAlg x) : Module.End ℂ finSuppSeq) φ‖ := norm_add_le _ _
      _ = ‖((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.aeval a p₁) : diagOStarAlg x) :
              Module.End ℂ finSuppSeq) φ‖ +
            ‖((diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.aeval a p₂) : diagOStarAlg x) :
              Module.End ℂ finSuppSeq) φ‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ lam * ‖(bk : Module.End ℂ finSuppSeq) φ‖ +
            lam * ‖(bk : Module.End ℂ finSuppSeq) φ‖ := add_le_add h1 h2
      _ = (2 * lam) * ‖(bk : Module.End ℂ finSuppSeq) φ‖ := by ring
  have hsq : ‖(c : Module.End ℂ finSuppSeq) φ‖ ^ 2 ≤
      ((2 * lam) * ‖(bk : Module.End ℂ finSuppSeq) φ‖) ^ 2 :=
    sq_le_sq' (by
      linarith [norm_nonneg ((c : Module.End ℂ finSuppSeq) φ),
        mul_nonneg (by positivity : 0 ≤ 2 * lam) (norm_nonneg ((bk : Module.End ℂ finSuppSeq) φ))])
      hc_norm
  rw [mul_pow] at hsq
  exact (hbd φ).trans (by nlinarith)

private lemma star_mem_boundedFormSubspace {D : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℂ D] {A : OStarAlgebra D} {a b : A}
    (hb : b ∈ A.boundedFormSubspace a) : star b ∈ A.boundedFormSubspace a := by
  rw [OStarAlgebra.mem_boundedFormSubspace_iff] at hb ⊢
  rcases hb with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun φ ↦ ?_⟩
  have hconj : ⟪((star b : A) : Module.End ℂ D) φ, φ⟫_ℂ =
      starRingEnd ℂ ⟪(b : Module.End ℂ D) φ, φ⟫_ℂ := by
    rw [OStarAlgebra.inner_star_left, inner_conj_symm]
  rw [hconj, RCLike.norm_conj]
  exact hbd φ

/-- **Lemma 3 (`\label{finite2}`, finrank bound)**: whenever `K ⊆ closure (Set.range x)` and
`growthSubspace a K (2 * k)` is finite-dimensional, `boundedFormSubspace b_k` is finite-dimensional
over `ℂ` and satisfies `finrank ℝ (boundedFormSubspace b_k) ≤ 2 * finrank ℝ (growthSubspace a K
(2 * k))` (generalizing the paper statement by not requiring injectivity of `diagRepAlgHom x`). -/
theorem finite_boundedFormSubspace_radialPow {d : ℕ} (a : Fin d → A)
    {K : Set (A →ₐ[ℝ] ℝ)} {x : ℕ → A →ₐ[ℝ] ℝ} (hx_dense : K ⊆ closure (Set.range x)) (k : ℕ)
    (hfin : Module.Finite ℝ (growthSubspace a K (2 * k))) :
    Module.Finite ℂ
        ((diagOStarAlg x).boundedFormSubspace
          (diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] (radialWeight a ^ k)))) ∧
      Module.finrank ℝ
          ((diagOStarAlg x).boundedFormSubspace
            (diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] (radialWeight a ^ k)))) ≤
        2 * Module.finrank ℝ (growthSubspace a K (2 * k)) := by
  let bk := diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] (radialWeight a ^ k))
  let Mk := (diagOStarAlg x).boundedFormSubspace bk
  have hsa_mem : ∀ c : selfAdjoint (diagOStarAlg x), (c : diagOStarAlg x) ∈ Mk →
      ∃ y ∈ growthSubspace a K (2 * k), c = diagRepSa x y := by
    intro c hc
    obtain ⟨y, hy⟩ := diagRepSaLinearMap_surjective x c
    refine ⟨y, ?_, hy.symm⟩
    rw [OStarAlgebra.mem_boundedFormSubspace_iff] at hc
    rcases hc with ⟨C, hC, hbd⟩
    rw [mem_growthSubspace_iff_nonneg]
    refine ⟨C, hC, fun χ hχ ↦ ?_⟩
    have hpt : ∀ n : ℕ, |x n y| ≤ C * (x n (radialWeight a)) ^ (2 * k) := fun n ↦ by
      have hn := hbd (finSuppUnit n)
      have hinner : ‖⟪((c : diagOStarAlg x) : Module.End ℂ finSuppSeq) (finSuppUnit n),
            finSuppUnit n⟫_ℂ‖ = |x n y| := by
        have hc_val : ((c : diagOStarAlg x) : Module.End ℂ finSuppSeq) =
            diagRepHom x ((1 : ℂ) ⊗ₜ[ℝ] y) := by
          rw [← hy]
          rfl
        have h1 : ⟪(diagRepHom x ((1 : ℂ) ⊗ₜ[ℝ] y) (finSuppUnit n) : SeqL2),
            (finSuppUnit n : SeqL2)⟫_ℂ = (x n y : ℂ) := by
          rw [diagRepHom_finSuppUnit, charComplexExt_includeRight, Submodule.coe_smul,
            inner_smul_left, finSuppUnit_coe, finSuppBasisVec, lp.inner_single_left,
            lp.single_apply_self, RCLike.inner_apply, map_one, mul_one,
            Complex.conj_ofReal, mul_one]
        rw [hc_val]
        change ‖⟪(diagRepHom x ((1 : ℂ) ⊗ₜ[ℝ] y) (finSuppUnit n) : SeqL2),
          (finSuppUnit n : SeqL2)⟫_ℂ‖ = |x n y|
        rw [h1, Complex.norm_real, Real.norm_eq_abs]
      have hnorm : ‖(bk : Module.End ℂ finSuppSeq) (finSuppUnit n)‖ ^ 2 =
          (x n (radialWeight a)) ^ (2 * k) := by
        have h1 : ((bk : Module.End ℂ finSuppSeq) (finSuppUnit n) : SeqL2) =
            ((x n (radialWeight a ^ k) : ℂ)) • finSuppBasisVec n := by
          change (diagRepHom x ((1 : ℂ) ⊗ₜ[ℝ] (radialWeight a ^ k)) (finSuppUnit n) : SeqL2) = _
          rw [diagRepHom_finSuppUnit, charComplexExt_includeRight, Submodule.coe_smul,
            finSuppUnit_coe]
        rw [show ‖(bk : Module.End ℂ finSuppSeq) (finSuppUnit n)‖ =
          ‖((bk : Module.End ℂ finSuppSeq) (finSuppUnit n) : SeqL2)‖ from rfl, h1,
          norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hunit_norm : ‖finSuppBasisVec n‖ = 1 := by
          simp [finSuppBasisVec, lp.norm_single]
        rw [hunit_norm, mul_one, sq_abs, map_pow, ← pow_mul, mul_comm k 2]
      rw [hinner, hnorm] at hn
      exact hn
    have hclosed : IsClosed {γ : A →ₐ[ℝ] ℝ | |γ y| ≤ C * (γ (radialWeight a)) ^ (2 * k)} :=
      isClosed_le (TauCeti.PointTopology.continuous_eval y).abs
        (continuous_const.mul
          ((TauCeti.PointTopology.continuous_eval (radialWeight a)).pow (2 * k)))
    exact closure_minimal (Set.range_subset_iff.mpr hpt) hclosed (hx_dense hχ)
  let Φ : growthSubspace a K (2 * k) × growthSubspace a K (2 * k) →ₗ[ℝ] diagOStarAlg x :=
    { toFun := fun ⟨y₁, y₂⟩ ↦
        diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y₁.1) + Complex.I • diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y₂.1)
      map_add' := fun ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ ↦ by
        simp only [Submodule.coe_add, TensorProduct.tmul_add, map_add, smul_add]
        abel
      map_smul' := fun r ⟨u₁, u₂⟩ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply]
        have h1 : ∀ u : A, diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] (r • u)) =
            r • diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] u) := fun u ↦ by
          rw [← Complex.coe_smul r (diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] u)),
            ← map_smul (diagRepAlgHom x), TensorProduct.smul_tmul', Complex.coe_smul,
            TensorProduct.smul_tmul]
        rw [h1 u₁.1, h1 u₂.1, smul_add, smul_comm r Complex.I] }
  have hle_range : Mk.restrictScalars ℝ ≤ LinearMap.range Φ := by
    intro c hc
    have hc_star : star c ∈ Mk := star_mem_boundedFormSubspace hc
    have hre_mem : (realPart c : diagOStarAlg x) ∈ Mk := by
      rw [realPart_apply_coe, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      exact Submodule.smul_mem Mk ((2 : ℂ)⁻¹) (Submodule.add_mem Mk hc hc_star)
    have him_mem : (imaginaryPart c : diagOStarAlg x) ∈ Mk := by
      rw [imaginaryPart_apply_coe, ← Complex.coe_smul (2 : ℝ)⁻¹, Complex.ofReal_inv,
        Complex.ofReal_ofNat]
      exact Submodule.smul_mem Mk (-Complex.I)
        (Submodule.smul_mem Mk ((2 : ℂ)⁻¹) (Submodule.sub_mem Mk hc hc_star))
    obtain ⟨y₁, hy₁, hy₁_eq⟩ := hsa_mem (realPart c) hre_mem
    obtain ⟨y₂, hy₂, hy₂_eq⟩ := hsa_mem (imaginaryPart c) him_mem
    refine ⟨⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩, ?_⟩
    change diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y₁) +
        Complex.I • diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y₂) = c
    have heq₁ : diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y₁) = (realPart c : diagOStarAlg x) :=
      (congrArg Subtype.val hy₁_eq).symm
    have heq₂ : diagRepAlgHom x ((1 : ℂ) ⊗ₜ[ℝ] y₂) = (imaginaryPart c : diagOStarAlg x) :=
      (congrArg Subtype.val hy₂_eq).symm
    rw [heq₁, heq₂, realPart_add_I_smul_imaginaryPart]
  have hfin_prod : Module.Finite ℝ (growthSubspace a K (2 * k) × growthSubspace a K (2 * k)) :=
    inferInstance
  have hfin_range : Module.Finite ℝ (LinearMap.range Φ) := inferInstance
  have hfin_real : Module.Finite ℝ (Mk.restrictScalars ℝ) :=
    Module.Finite.of_injective (Submodule.inclusion hle_range)
      (Submodule.inclusion_injective hle_range)
  have hfin_real_mk : Module.Finite ℝ Mk := hfin_real
  have hfin_complex : Module.Finite ℂ Mk := Module.Finite.of_restrictScalars_finite ℝ ℂ Mk
  refine ⟨hfin_complex, ?_⟩
  have h1 : Module.finrank ℝ (Mk.restrictScalars ℝ) ≤ Module.finrank ℝ (LinearMap.range Φ) :=
    Submodule.finrank_mono hle_range
  have h2 : Module.finrank ℝ (LinearMap.range Φ) ≤
      Module.finrank ℝ (growthSubspace a K (2 * k) × growthSubspace a K (2 * k)) :=
    LinearMap.finrank_range_le Φ
  have h3 : Module.finrank ℝ (growthSubspace a K (2 * k) × growthSubspace a K (2 * k)) =
      2 * Module.finrank ℝ (growthSubspace a K (2 * k)) := by
    rw [Module.finrank_prod]; ring
  exact h1.trans (h2.trans_eq h3)

end Section5Lemmas

end DiagonalRepresentation

end Papers.arxiv_2405_08899
