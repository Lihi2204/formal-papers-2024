module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04295.FourierTransform
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Section 2 (Part 4a): Defining-Set Codes, Galois Descent of Spectra, and Idempotent DFT

This module formalizes defining-set codes, Galois descent of Frobenius-equivariant discrete
Fourier spectra, injectivity of evaluation, and the idempotent DFT identity from Section 2
(`\label{preliminares}`, lines 110–133) and Section 3 (`\label{seccion distancia aparente}`,
line 184) of José Joaquín Bernal, Diana H. Bueno-Carreño, and Juan Jacobo Simón, *"Constructions
of Abelian Codes multiplying dimension of cyclic codes"* (`arXiv:2402.04295v1`):

1. **Defining-set codes**: `codeOfDefiningSet1D` and `codeOfDefiningSet2D`.
2. **Galois descent of Frobenius-equivariant spectra**: `exists_evalAtRoot1D_eq_of_frobenius`,
   `exists_evalAtRoot2D_eq_of_frobenius`, `evalAtRoot1D_injective`, and `evalAtRoot2D_injective`.
3. **Section 3 (line 184) idempotent DFT identity**:
   `dft1D_idempotent_eq_affordedVector_definingSet_span` and
   `dft2D_idempotent_eq_affordedMatrix_definingSet_span`
   ($M(\varphi_{\hat\alpha, e}) = M(\mathcal{D}_{\hat\alpha}(\langle e \rangle))$).

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`):
  * Section 2 (`\label{preliminares}`, lines 110–133): defining-set codes and Galois descent.
  * Section 3 (`\label{seccion distancia aparente}`, line 184):
    $M(\varphi_{\hat\alpha, e}) = M(\mathcal{D}_{\hat\alpha}(E))$ for idempotents $e$.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2402_04295

section GaloisDescentAndIdempotents

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {r r₁ r₂ : ℕ}

/-- In the semisimple case $\gcd(r, |F|) = 1$, $r$ is invertible in $F$ and in any extension field
$L$ of $F$. -/
theorem natCast_ne_zero_of_coprime_card {n : ℕ} (hcop : Nat.Coprime n (Fintype.card F)) :
    (n : L) ≠ 0 := by
  intro hn0
  have hnF : (n : F) = 0 := (algebraMap F L).injective (by rw [map_natCast, hn0, map_zero])
  rcases FiniteField.card' F with ⟨p, hcharF, k, hprime, hcard⟩
  have hdvd_n : p ∣ n := (CharP.cast_eq_zero_iff F p n).mp hnF
  have hdvd_q : p ∣ Fintype.card F := hcard ▸ dvd_pow_self p k.ne_zero
  exact hprime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_n hdvd_q)

variable (F) in
omit [Fintype F] in
/-- The cyclic code in $F(r)$ determined by a defining set $D \subseteq \mathbb{Z}_r$ with respect
to $\alpha \in L$ (when $\alpha^r = 1$). -/
noncomputable def codeOfDefiningSet1D [NeZero r] (α : L)
    (D : Finset (ZMod r)) : CyclicIdealCode F r := by
  classical
  exact if hα : α ^ r = 1 then
    { carrier := {c | ∀ a ∈ D, evalAtRoot1D c α a = 0}
      add_mem' := fun {f g} hf hg a ha ↦ by rw [evalAtRoot1D_add, hf a ha, hg a ha, add_zero]
      zero_mem' := fun a _ ↦ evalAtRoot1D_zero α a
      smul_mem' := fun f {c} hc a ha ↦ by
        change evalAtRoot1D (f * c) α a = 0
        rw [evalAtRoot1D_mul hα, hc a ha, mul_zero] }
  else ⊥

omit [Fintype F] in
/-- Defining equation for `codeOfDefiningSet1D`. -/
theorem codeOfDefiningSet1D_def [NeZero r] (α : L) (D : Finset (ZMod r)) :
    codeOfDefiningSet1D F α D = by
      classical
      exact if hα : α ^ r = 1 then
        { carrier := {c | ∀ a ∈ D, evalAtRoot1D c α a = 0}
          add_mem' := fun {f g} hf hg a ha ↦ by rw [evalAtRoot1D_add, hf a ha, hg a ha, add_zero]
          zero_mem' := fun a _ ↦ evalAtRoot1D_zero α a
          smul_mem' := fun f {c} hc a ha ↦ by
            change evalAtRoot1D (f * c) α a = 0
            rw [evalAtRoot1D_mul hα, hc a ha, mul_zero] }
      else ⊥ := (rfl)

omit [Fintype F] in
theorem mem_codeOfDefiningSet1D_iff [NeZero r] {α : L} (hα : α ^ r = 1)
    {D : Finset (ZMod r)} {c : CyclicGroupAlg F r} :
    c ∈ codeOfDefiningSet1D F α D ↔ ∀ a ∈ D, evalAtRoot1D c α a = 0 := by
  classical
  change c ∈ (if h : α ^ r = 1 then _ else ⊥ : CyclicIdealCode F r) ↔ _
  rw [dite_eq_left_of_eq_true (eq_true hα)]
  rfl

variable (F) in
omit [Fintype F] in
/-- The bivariate abelian code in $F(r_1, r_2)$ determined by a defining set
$D \subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ with respect to
$\hat\alpha = (\alpha, \beta) \in L \times L$ (when $\alpha^{r_1} = 1$ and $\beta^{r_2} = 1$). -/
noncomputable def codeOfDefiningSet2D [NeZero r₁] [NeZero r₂] (αp : L × L)
    (D : Finset (ZMod r₁ × ZMod r₂)) : AbelianCode F r₁ r₂ := by
  classical
  exact if hα : αp.1 ^ r₁ = 1 ∧ αp.2 ^ r₂ = 1 then
    { carrier := {c | ∀ p ∈ D, evalAtRoot2D c αp p = 0}
      add_mem' := fun {f g} hf hg p hp ↦ by rw [evalAtRoot2D_add, hf p hp, hg p hp, add_zero]
      zero_mem' := fun p _ ↦ evalAtRoot2D_zero αp p
      smul_mem' := fun f {c} hc p hp ↦ by
        change evalAtRoot2D (f * c) αp p = 0
        rw [evalAtRoot2D_mul hα.1 hα.2, hc p hp, mul_zero] }
  else ⊥

omit [Fintype F] in
/-- Defining equation for `codeOfDefiningSet2D`. -/
theorem codeOfDefiningSet2D_def [NeZero r₁] [NeZero r₂] (αp : L × L)
    (D : Finset (ZMod r₁ × ZMod r₂)) :
    codeOfDefiningSet2D F αp D = by
      classical
      exact if hα : αp.1 ^ r₁ = 1 ∧ αp.2 ^ r₂ = 1 then
        { carrier := {c | ∀ p ∈ D, evalAtRoot2D c αp p = 0}
          add_mem' := fun {f g} hf hg p hp ↦ by rw [evalAtRoot2D_add, hf p hp, hg p hp, add_zero]
          zero_mem' := fun p _ ↦ evalAtRoot2D_zero αp p
          smul_mem' := fun f {c} hc p hp ↦ by
            change evalAtRoot2D (f * c) αp p = 0
            rw [evalAtRoot2D_mul hα.1 hα.2, hc p hp, mul_zero] }
      else ⊥ := (rfl)

omit [Fintype F] in
theorem mem_codeOfDefiningSet2D_iff [NeZero r₁] [NeZero r₂] {αp : L × L}
    (h1 : αp.1 ^ r₁ = 1) (h2 : αp.2 ^ r₂ = 1)
    {D : Finset (ZMod r₁ × ZMod r₂)} {c : AbelianGroupAlg F r₁ r₂} :
    c ∈ codeOfDefiningSet2D F αp D ↔ ∀ p ∈ D, evalAtRoot2D c αp p = 0 := by
  classical
  change c ∈ (if h : αp.1 ^ r₁ = 1 ∧ αp.2 ^ r₂ = 1 then _ else ⊥ : AbelianCode F r₁ r₂) ↔ _
  rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]
  rfl

/-- **1D Galois descent of Fourier spectra**: if $\alpha \in U_r$, $\gcd(r, |F|) = 1$, and
$g : \mathbb{Z}_r \to L$ satisfies $g(a \cdot |F|) = (g(a))^{|F|}$ for all $a \in \mathbb{Z}_r$,
then there exists $f \in F(r)$ whose DFT at $\alpha$ is $g$ (and whose scalar extension to $L(r)$
is $\varphi_\alpha^{-1}(g)$). -/
theorem exists_evalAtRoot1D_eq_of_frobenius [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    (g : ZMod r → L)
    (hg : ∀ a : ZMod r, g (a * (Fintype.card F : ZMod r)) = (g a) ^ Fintype.card F) :
    ∃ f : CyclicGroupAlg F r,
      (∀ i : ZMod r, algebraMap F L (f.coeff i) = (invDft1D α g).coeff i) ∧
        ∀ a : ZMod r, evalAtRoot1D f α a = g a := by
  have hr : (r : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) hcop
  have hcoeff_mem : ∀ i : ZMod r, (invDft1D α g).coeff i ∈ Set.range (algebraMap F L) := by
    intro i
    rw [← pow_card_eq_self_iff_mem_range_algebraMap, ← frobeniusCardHom_apply, coeff_invDft1D,
      map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Fintype.sum_equiv (mulCardEquiv1D hcop) _ _ fun a ↦ ?_
    rw [mulCardEquiv1D_apply, hg a, map_mul, frobeniusCardHom_apply, frobeniusCardHom_apply,
      zmodPow_pow_nat hα.pow_eq_one (-(i * a)) (Fintype.card F), neg_mul, mul_assoc]
  choose v hv using hcoeff_mem
  refine ⟨ofCoeffVec1D v, fun i ↦ by rw [coeff_ofCoeffVec1D, hv], fun a ↦ ?_⟩
  have hsum : evalAtRoot1D (ofCoeffVec1D v) α a = evalAtRoot1D (invDft1D α g) α a := by
    rw [evalAtRoot1D_def, evalAtRoot1D_def]; simp_rw [coeff_ofCoeffVec1D, hv]; simp
  exact hsum.trans (evalAtRoot1D_invDft1D hα hr g a)

/-- **2D Galois descent of Fourier spectra**: if $\hat\alpha \in U$, $\gcd(r_1, |F|) =
\gcd(r_2, |F|) = 1$, and $g : I \to L$ satisfies
$g(a \cdot |F|, b \cdot |F|) = (g(a, b))^{|F|}$ for all $(a, b) \in I$, then there exists
$f \in F(r_1, r_2)$ whose DFT at $\hat\alpha$ is $g$ (and whose scalar extension to $L(r_1, r_2)$
is $\varphi_{\hat\alpha}^{-1}(g)$). -/
theorem exists_evalAtRoot2D_eq_of_frobenius [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    (g : ZMod r₁ × ZMod r₂ → L)
    (hg : ∀ p : ZMod r₁ × ZMod r₂,
      g (p.1 * (Fintype.card F : ZMod r₁), p.2 * (Fintype.card F : ZMod r₂)) =
        (g p) ^ Fintype.card F) :
    ∃ f : AbelianGroupAlg F r₁ r₂,
      (∀ ij : ZMod r₁ × ZMod r₂, algebraMap F L (f.coeff ij) = (invDft2D αp g).coeff ij) ∧
        ∀ p : ZMod r₁ × ZMod r₂, evalAtRoot2D f αp p = g p := by
  have hr₁ : (r₁ : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) hcop₁
  have hr₂ : (r₂ : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) hcop₂
  have hcoeff_mem : ∀ ij : ZMod r₁ × ZMod r₂,
      (invDft2D αp g).coeff ij ∈ Set.range (algebraMap F L) := by
    intro ij
    rw [← pow_card_eq_self_iff_mem_range_algebraMap, ← frobeniusCardHom_apply, coeff_invDft2D,
      map_mul, map_inv₀, map_mul, map_natCast, map_natCast, map_sum]
    congr 1
    let eqv : ZMod r₁ × ZMod r₂ ≃ ZMod r₁ × ZMod r₂ :=
      Equiv.prodCongr (mulCardEquiv1D hcop₁) (mulCardEquiv1D hcop₂)
    refine Fintype.sum_equiv eqv _ _ fun p ↦ ?_
    have heqv : eqv p = (p.1 * (Fintype.card F : ZMod r₁), p.2 * (Fintype.card F : ZMod r₂)) := by
      cases p; simp [eqv]
    rw [heqv, hg p, map_mul, map_mul, frobeniusCardHom_apply, frobeniusCardHom_apply,
      frobeniusCardHom_apply, zmodPow_pow_nat hα.fst.pow_eq_one (-(ij.1 * p.1)) (Fintype.card F),
      zmodPow_pow_nat hα.snd.pow_eq_one (-(ij.2 * p.2)) (Fintype.card F), neg_mul, neg_mul]
    simp only [mul_assoc]
  choose M hM using hcoeff_mem
  refine ⟨ofCoeffMatrix2D M, fun ij ↦ by rw [coeff_ofCoeffMatrix2D, hM], fun p ↦ ?_⟩
  have hsum : evalAtRoot2D (ofCoeffMatrix2D M) αp p = evalAtRoot2D (invDft2D αp g) αp p := by
    rw [evalAtRoot2D_def, evalAtRoot2D_def]; simp_rw [coeff_ofCoeffMatrix2D, hM]; simp
  exact hsum.trans (evalAtRoot2D_invDft2D hα hr₁ hr₂ g p)

theorem evalAtRoot1D_injective [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F)) :
    Function.Injective (fun f : CyclicGroupAlg F r ↦ fun a : ZMod r ↦ evalAtRoot1D f α a) := by
  have hr : (r : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) hcop
  intro f g hfg
  ext i
  apply (algebraMap F L).injective
  have h1 := coeff_invDft1D_dft1D hα hr f i
  have h2 := coeff_invDft1D_dft1D hα hr g i
  have heq : coeffVec1D (dft1D α f) = coeffVec1D (dft1D α g) := by
    ext a; rw [coeffVec1D_dft1D, coeffVec1D_dft1D]; exact congr_fun hfg a
  rw [heq] at h1
  exact h1.symm.trans h2

theorem evalAtRoot2D_injective [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F)) :
    Function.Injective
      (fun f : AbelianGroupAlg F r₁ r₂ ↦ fun p : ZMod r₁ × ZMod r₂ ↦ evalAtRoot2D f αp p) := by
  have hr₁ : (r₁ : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) hcop₁
  have hr₂ : (r₂ : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) hcop₂
  intro f g hfg
  ext ij
  apply (algebraMap F L).injective
  have h1 := coeff_invDft2D_dft2D hα hr₁ hr₂ f ij
  have h2 := coeff_invDft2D_dft2D hα hr₁ hr₂ g ij
  have heq : coeffMatrix2D (dft2D αp f) = coeffMatrix2D (dft2D αp g) := by
    ext p; rw [coeffMatrix2D_dft2D, coeffMatrix2D_dft2D]; exact congr_fun hfg p
  rw [heq] at h1
  exact h1.symm.trans h2

omit [Fintype F] in
/-- For any idempotent $e \in F(r)$ with generated ideal $E = \langle e \rangle$,
$M(\varphi_{\alpha, e}) = M(\mathcal{D}_\alpha(E))$. -/
theorem dft1D_idempotent_eq_affordedVector_definingSet_span [NeZero r] {α : L}
    (hα : α ^ r = 1) {e : CyclicGroupAlg F r} (he : IsIdempotentElem e) :
    coeffVec1D (dft1D α e) = affordedVector1D L (definingSet1D α (Ideal.span {e})) := by
  ext a
  rw [coeffVec1D_dft1D, affordedVector1D_apply]
  have hmem_iff : a ∈ definingSet1D α (Ideal.span {e}) ↔ evalAtRoot1D e α a = 0 := by
    rw [mem_definingSet1D_iff]
    refine ⟨fun h ↦ h e (Ideal.subset_span (Set.mem_singleton e)), fun h c hc ↦ ?_⟩
    rcases Ideal.mem_span_singleton.mp hc with ⟨f, rfl⟩
    rw [evalAtRoot1D_mul hα, h, zero_mul]
  have hidem : evalAtRoot1D e α a * evalAtRoot1D e α a = evalAtRoot1D e α a := by
    rw [← evalAtRoot1D_mul hα, he.eq]
  split_ifs with ha
  · exact hmem_iff.mp ha
  · have hne : evalAtRoot1D e α a ≠ 0 := fun h0 ↦ ha (hmem_iff.mpr h0)
    exact mul_left_cancel₀ hne (by simpa using hidem)

omit [Fintype F] in
/-- **Section 3 (line 184)**: for any idempotent $e \in F(r_1, r_2)$ with generated ideal
$E = \langle e \rangle$, $M(\varphi_{\hat\alpha, e}) = M(\mathcal{D}_{\hat\alpha}(E))$. -/
theorem dft2D_idempotent_eq_affordedMatrix_definingSet_span [NeZero r₁] [NeZero r₂] {αp : L × L}
    (h1 : αp.1 ^ r₁ = 1) (h2 : αp.2 ^ r₂ = 1)
    {e : AbelianGroupAlg F r₁ r₂} (he : IsIdempotentElem e) :
    coeffMatrix2D (dft2D αp e) = affordedMatrix2D L (definingSet2D αp (Ideal.span {e})) := by
  ext p
  rw [coeffMatrix2D_dft2D, affordedMatrix2D_apply]
  have hmem_iff : p ∈ definingSet2D αp (Ideal.span {e}) ↔ evalAtRoot2D e αp p = 0 := by
    rw [mem_definingSet2D_iff]
    refine ⟨fun h ↦ h e (Ideal.subset_span (Set.mem_singleton e)), fun h c hc ↦ ?_⟩
    rcases Ideal.mem_span_singleton.mp hc with ⟨f, rfl⟩
    rw [evalAtRoot2D_mul h1 h2, h, zero_mul]
  have hidem : evalAtRoot2D e αp p * evalAtRoot2D e αp p = evalAtRoot2D e αp p := by
    rw [← evalAtRoot2D_mul h1 h2, he.eq]
  split_ifs with hp
  · exact hmem_iff.mp hp
  · have hne : evalAtRoot2D e αp p ≠ 0 := fun h0 ↦ hp (hmem_iff.mpr h0)
    exact mul_left_cancel₀ hne (by simpa using hidem)

end GaloisDescentAndIdempotents

end Papers.arxiv_2402_04295
