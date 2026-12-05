module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Conca, "A note on the 𝑉-invariant",
   arXiv:2401.00022v1, https://arxiv.org/abs/2401.00022v1, DOI: https://doi.org/10.1090/proc/16767.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Filtration.BrodmannStability
public import PaperLib.RingTheory.Filtration.HilbertCoeff
public import PaperLib.RingTheory.ReesAlgebra.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.ReesAlgebra
public import Papers.arxiv_2401_00022.BigradedLinearity
public import Papers.arxiv_2401_00022.Defs
public import TauCeti.RingTheory.ReesAlgebra.Grading

import PaperLib.RingTheory.Filtration.IntegralClosure
import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-!
# Eventual Linearity of the $v$-Invariant of Powers of Homogeneous Ideals

This module formalizes Conca's proof of Theorem 1.1 (`\label{main1}`) and Remark 1.3 from
*"A note on the $V$-invariant"* (`arXiv:2401.00022`): for any nonzero homogeneous ideal $I$ of a
finitely generated $\mathbb{N}$-graded algebra domain $R$ over a Noetherian ring and every
asymptotic associated prime $P \in \mathcal{A}(I)$, the $v$-invariant $v_P(I^n)$ is eventually a
linear function of $n$ whose leading coefficient is the degree of a homogeneous generator of $I$
(and more generally, the degree of a homogeneous generator of any homogeneous reduction $J$ of $I$).

All proofs rely only on standard Lean axioms.

## Main declarations

* `reesBigrade`, `mem_reesBigrade_iff`, `monomial_mem_reesBigrade`, `algebraMap_mem_reesBigrade`,
  `monomialDegreeOne_mem_reesBigrade`, `instSetLikeGradedMonoidReesBigrade`,
  `reesBigradeDecomposition`, `reesBigradeGradedRing`
* `asymptoticProductLarger`, `asymptoticProductLarger_eq_finset_prod`,
  `asymptoticProductLarger_eq_productLargerAssPrimes`, `isHomogeneous_asymptoticProductLarger`
* `extIdeal`, `extIdeal_def`, `mem_extIdeal_iff`, `mem_extIdeal_self_iff`,
  `reesColonA`, `reesColonA_def`, `mem_reesColonA_iff`, `reesColonB`, `reesColonB_def`,
  `reesColonB_le_reesColonA`, `mem_reesColonB_iff`
* `reesQuotH`, `reesQuotHBigrade`, `mem_reesQuotHBigrade_iff`, `instSetLikeGradedSMulReesQuotH`,
  `reesQuotHDecomposition`, `reesQuotH_moduleFinite`, `reesQuotH_nontrivial_iff`,
  `vInvariant_pow_succ_eq_sInf`
* `reesPresentation`, `reesPresentation_X`, `reesPresentation_C`, `reesPresentation_surjective`,
  `reesPresentation_mem_reesBigrade`, `inclusionAlgHom_mem_reesBigrade`
* `reesAlgebra_moduleFinite_of_isReduction`, `reesAlgebra_inclusion_finite_of_isReduction`
* `theorem_main1_of_noetherian`, `theorem_main1`
* `remark_reduction_of_noetherian`, `remark_reduction`,
  `remark_reduction_leadingCoeff_of_noetherian`, `remark_reduction_leadingCoeff`
-/

public section

namespace Papers.arxiv_2401_00022

open Polynomial DirectSum

/-! ### Section 1: Bigraded structure on the Rees algebra $\mathcal{R}(I)$ -/

section BigradedRees

variable {R σ : Type*} [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R]

/-- The `Lex (ℕ × ℕ)`-bigraded component $\mathcal{R}(I)_{(w, n)} = (I^n)_w t^n$ of the Rees
algebra `reesAlgebra I` with respect to an `ℕ`-grading `𝒜` on `R`. -/
def reesBigrade (𝒜 : ℕ → σ) (I : Ideal R) (mn : Lex (ℕ × ℕ)) : AddSubmonoid (reesAlgebra I) where
  carrier := { f | (f : R[X]) = monomial (ofLex mn).2 ((f : R[X]).coeff (ofLex mn).2) ∧
    (f : R[X]).coeff (ofLex mn).2 ∈ 𝒜 (ofLex mn).1 }
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    refine ⟨?_, ?_⟩
    · change (f : R[X]) + (g : R[X]) =
        monomial (ofLex mn).2 (((f : R[X]) + (g : R[X])).coeff (ofLex mn).2)
      rw [Polynomial.coeff_add, map_add, ← hf.1, ← hg.1]
    · change ((f : R[X]) + (g : R[X])).coeff (ofLex mn).2 ∈ 𝒜 (ofLex mn).1
      rw [Polynomial.coeff_add]
      exact add_mem hf.2 hg.2

/-- Membership characterization for `reesBigrade`. -/
@[simp]
theorem mem_reesBigrade_iff {𝒜 : ℕ → σ} {I : Ideal R} {mn : Lex (ℕ × ℕ)} {f : reesAlgebra I} :
    f ∈ reesBigrade 𝒜 I mn ↔
      (f : R[X]) = monomial (ofLex mn).2 ((f : R[X]).coeff (ofLex mn).2) ∧
      (f : R[X]).coeff (ofLex mn).2 ∈ 𝒜 (ofLex mn).1 :=
  Iff.rfl

/-- A monomial $r t^n \in \mathcal{R}(I)$ with $r \in I^n \cap \mathcal{A}_w$ lies in bidegree
$(w, n)$. -/
theorem monomial_mem_reesBigrade {𝒜 : ℕ → σ} {I : Ideal R} {w n : ℕ} {r : R}
    (hrI : r ∈ I ^ n) (hr𝒜 : r ∈ 𝒜 w) :
    (⟨monomial n r, reesAlgebra.monomial_mem.mpr hrI⟩ : reesAlgebra I) ∈
      reesBigrade 𝒜 I (toLex (w, n)) := by
  rw [mem_reesBigrade_iff]
  simp [hr𝒜]

/-- An element $x \in \mathcal{A}_s$ embedded via `algebraMap R (reesAlgebra I)` lies in bidegree
$(s, 0)$. -/
theorem algebraMap_mem_reesBigrade {𝒜 : ℕ → σ} {I : Ideal R} {s : ℕ} {x : R} (hx : x ∈ 𝒜 s) :
    algebraMap R (reesAlgebra I) x ∈ reesBigrade 𝒜 I (toLex (s, 0)) := by
  rw [mem_reesBigrade_iff]
  have hcoe : (algebraMap R (reesAlgebra I) x : R[X]) = C x := rfl
  simp [hcoe, hx, monomial_zero_left]

/-- A degree-one generator $g t \in \mathcal{R}(I)$ with $g \in I \cap \mathcal{A}_d$ lies in
bidegree $(d, 1)$. -/
theorem monomialDegreeOne_mem_reesBigrade {𝒜 : ℕ → σ} {I : Ideal R} {d : ℕ} {g : R}
    (hg : g ∈ I) (hgd : g ∈ 𝒜 d) :
    reesAlgebra.monomialDegreeOne hg ∈ reesBigrade 𝒜 I (toLex (d, 1)) := by
  rw [mem_reesBigrade_iff]
  simp [reesAlgebra.coe_monomialDegreeOne, hgd]

/-- The `Lex (ℕ × ℕ)`-bigraded components `reesBigrade 𝒜 I` form a graded monoid. -/
instance instSetLikeGradedMonoidReesBigrade {𝒜 : ℕ → σ} [SetLike.GradedMonoid 𝒜] {I : Ideal R} :
    SetLike.GradedMonoid (reesBigrade 𝒜 I) where
  one_mem := by
    have h0 : (0 : Lex (ℕ × ℕ)) = toLex (0, 0) := rfl
    rw [h0]
    simpa [map_one] using
      algebraMap_mem_reesBigrade (𝒜 := 𝒜) (I := I) SetLike.GradedOne.one_mem
  mul_mem {mn₁ mn₂ f g} hf hg := by
    rw [mem_reesBigrade_iff] at hf hg ⊢
    have hmul : ((f * g : reesAlgebra I) : R[X]) =
        monomial ((ofLex mn₁).2 + (ofLex mn₂).2)
          ((f : R[X]).coeff (ofLex mn₁).2 * (g : R[X]).coeff (ofLex mn₂).2) := by
      change (f : R[X]) * (g : R[X]) = _
      conv_lhs => rw [hf.1, hg.1, monomial_mul_monomial]
    have hfst : (ofLex (mn₁ + mn₂)).1 = (ofLex mn₁).1 + (ofLex mn₂).1 := rfl
    have hsnd : (ofLex (mn₁ + mn₂)).2 = (ofLex mn₁).2 + (ofLex mn₂).2 := rfl
    rw [hfst, hsnd, hmul, coeff_monomial_same]
    exact ⟨rfl, SetLike.GradedMul.mul_mem hf.2 hg.2⟩

private noncomputable def reesComp {𝒜 : ℕ → σ} [GradedRing 𝒜] {I : Ideal R}
    (hI : I.IsHomogeneous 𝒜) (f : reesAlgebra I) (mn : Lex (ℕ × ℕ)) : reesBigrade 𝒜 I mn :=
  have hc : (decompose 𝒜 ((f : R[X]).coeff (ofLex mn).2) (ofLex mn).1 : R) ∈ I ^ (ofLex mn).2 :=
    (hI.pow (ofLex mn).2).mem_iff.mp ((mem_reesAlgebra_iff I _).mp f.2 (ofLex mn).2) (ofLex mn).1
  ⟨⟨monomial (ofLex mn).2 (decompose 𝒜 ((f : R[X]).coeff (ofLex mn).2) (ofLex mn).1 : R),
      reesAlgebra.monomial_mem.mpr hc⟩,
    by
      rw [mem_reesBigrade_iff]
      refine ⟨by simp, ?_⟩
      simp⟩

private lemma directSum_finset_sum_apply {ι : Type*} {β : Lex (ℕ × ℕ) → Type*}
    [∀ mn, AddCommMonoid (β mn)] (s : Finset ι) (f : ι → ⨁ mn, β mn) (mn : Lex (ℕ × ℕ)) :
    (∑ i ∈ s, f i) mn = ∑ i ∈ s, f i mn := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma doubleSum_directSum_apply {β : Lex (ℕ × ℕ) → Type*}
    [∀ mn, AddCommMonoid (β mn)] (s : Finset ℕ) (t : ℕ → Finset ℕ)
    (g : ∀ mn, β mn) (hzero_n : ∀ n, n ∉ s → ∀ w, g (toLex (w, n)) = 0)
    (hzero_w : ∀ n w, w ∉ t n → g (toLex (w, n)) = 0) (mn : Lex (ℕ × ℕ)) :
    (∑ n ∈ s, ∑ w ∈ t n, DirectSum.of β (toLex (w, n)) (g (toLex (w, n)))) mn = g mn := by
  classical
  let w := (ofLex mn).1
  let n := (ofLex mn).2
  have hmn : toLex (w, n) = mn := rfl
  rw [← hmn, directSum_finset_sum_apply]
  have hinner : ∀ n', (∑ w' ∈ t n', DirectSum.of β (toLex (w', n')) (g (toLex (w', n'))))
      (toLex (w, n)) =
      ∑ w' ∈ t n', (DirectSum.of β (toLex (w', n')) (g (toLex (w', n')))) (toLex (w, n)) :=
    fun n' ↦ directSum_finset_sum_apply (t n') _ _
  simp_rw [hinner]
  by_cases hn : n ∈ s
  · rw [Finset.sum_eq_single n
      (fun n' _ hn' ↦ Finset.sum_eq_zero fun w' _ ↦ by
        have hne : toLex (w, n) ≠ toLex (w', n') := fun heq ↦
          hn' (congrArg (fun z : Lex (ℕ × ℕ) ↦ (ofLex z).2) heq).symm
        exact DirectSum.of_eq_of_ne (toLex (w', n')) (toLex (w, n)) _ hne)
      (fun h' ↦ absurd hn h')]
    by_cases hw : w ∈ t n
    · rw [Finset.sum_eq_single w
        (fun w' _ hw' ↦ by
          have hne : toLex (w, n) ≠ toLex (w', n) := fun heq ↦
            hw' (congrArg (fun z : Lex (ℕ × ℕ) ↦ (ofLex z).1) heq).symm
          exact DirectSum.of_eq_of_ne (toLex (w', n)) (toLex (w, n)) _ hne)
        (fun h' ↦ absurd hw h')]
      exact DirectSum.of_eq_same (toLex (w, n)) _
    · rw [hzero_w n w hw]
      exact Finset.sum_eq_zero fun w' hw' ↦ by
        have hne : toLex (w, n) ≠ toLex (w', n) := fun heq ↦ by
          have hw_eq : w' = w := (congrArg (fun z : Lex (ℕ × ℕ) ↦ (ofLex z).1) heq).symm
          exact hw (hw_eq ▸ hw')
        exact DirectSum.of_eq_of_ne (toLex (w', n)) (toLex (w, n)) _ hne
  · rw [hzero_n n hn w]
    exact Finset.sum_eq_zero fun n' hn' ↦ Finset.sum_eq_zero fun w' _ ↦ by
      have hne : toLex (w, n) ≠ toLex (w', n') := fun heq ↦ by
        have hn_eq : n' = n := (congrArg (fun z : Lex (ℕ × ℕ) ↦ (ofLex z).2) heq).symm
        exact hn (hn_eq ▸ hn')
      exact DirectSum.of_eq_of_ne (toLex (w', n')) (toLex (w, n)) _ hne

private noncomputable def reesSubComp {𝒜 : ℕ → σ} [GradedRing 𝒜] {I : Ideal R}
    (hI : I.IsHomogeneous 𝒜) {A : Ideal (reesAlgebra I)}
    (hA : ∀ a ∈ A, ∀ mn, (reesComp hI a mn : reesAlgebra I) ∈ A)
    (a : A) (mn : Lex (ℕ × ℕ)) : A :=
  ⟨(reesComp hI (a : reesAlgebra I) mn : reesAlgebra I), hA a.1 a.2 mn⟩

@[instance_reducible]
private noncomputable def reesQuotDecompositionAux {𝒜 : ℕ → σ} [GradedRing 𝒜] {I : Ideal R}
    (hI : I.IsHomogeneous 𝒜) {A : Ideal (reesAlgebra I)}
    (hA : ∀ a ∈ A, ∀ mn, (reesComp hI a mn : reesAlgebra I) ∈ A)
    {M : Type*} [AddCommGroup M] (q : A →+ M) (hq_surj : Function.Surjective q)
    (hker : ∀ a : A, q a = 0 → ∀ mn, q (reesSubComp hI hA a mn) = 0)
    (ℳ : Lex (ℕ × ℕ) → AddSubmonoid M)
    (hℳ : ∀ mn u, u ∈ ℳ mn ↔ ∃ a : A, (a : reesAlgebra I) ∈ reesBigrade 𝒜 I mn ∧ q a = u) :
    DirectSum.Decomposition ℳ := by
  classical
  let comp : A → ∀ mn : Lex (ℕ × ℕ), ℳ mn := fun a mn ↦
    ⟨q (reesSubComp hI hA a mn),
      (hℳ mn _).mpr ⟨reesSubComp hI hA a mn, (reesComp hI (a : reesAlgebra I) mn).2, rfl⟩⟩
  let toFun : A → ⨁ mn : Lex (ℕ × ℕ), ℳ mn := fun a ↦
    ∑ n ∈ ((a : reesAlgebra I) : R[X]).support,
      ∑ w ∈ (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff n)).support,
        DirectSum.of (fun mn ↦ ℳ mn) (toLex (w, n)) (comp a (toLex (w, n)))
  have hval : ∀ (a : A) (mn : Lex (ℕ × ℕ)), toFun a mn = comp a mn := fun a mn ↦
    doubleSum_directSum_apply _ _ (comp a)
      (fun n hn w ↦ by
        apply Subtype.ext
        have h0 : reesSubComp hI hA a (toLex (w, n)) = 0 := by
          apply Subtype.ext; apply Subtype.ext
          change monomial n (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff n) w : R) = 0
          simp [Polynomial.notMem_support_iff.mp hn]
        change q (reesSubComp hI hA a (toLex (w, n))) = 0
        rw [h0, map_zero])
      (fun n w hw ↦ by
        apply Subtype.ext
        have h0 : reesSubComp hI hA a (toLex (w, n)) = 0 := by
          apply Subtype.ext; apply Subtype.ext
          change monomial n (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff n) w : R) = 0
          simp [DFinsupp.notMem_support_iff.mp hw]
        change q (reesSubComp hI hA a (toLex (w, n))) = 0
        rw [h0, map_zero])
      mn
  let pre : A →+ ⨁ mn : Lex (ℕ × ℕ), ℳ mn :=
    { toFun := toFun
      map_zero' := by simp [toFun]
      map_add' := fun a b ↦ by
        refine DFinsupp.ext fun mn ↦ ?_
        rw [DFinsupp.add_apply, hval (a + b), hval a, hval b]
        apply Subtype.ext
        have hadd : reesSubComp hI hA (a + b) mn =
            reesSubComp hI hA a mn + reesSubComp hI hA b mn := by
          apply Subtype.ext; apply Subtype.ext
          change monomial (ofLex mn).2
            (decompose 𝒜 ((((a : reesAlgebra I) : R[X]) + ((b : reesAlgebra I) : R[X])).coeff
              (ofLex mn).2) (ofLex mn).1 : R) =
            monomial (ofLex mn).2
              (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff (ofLex mn).2) (ofLex mn).1 : R) +
            monomial (ofLex mn).2
              (decompose 𝒜 (((b : reesAlgebra I) : R[X]).coeff (ofLex mn).2) (ofLex mn).1 : R)
          rw [Polynomial.coeff_add, decompose_add, DFinsupp.add_apply, AddMemClass.coe_add,
            map_add]
        change q (reesSubComp hI hA (a + b) mn) =
          q (reesSubComp hI hA a mn) + q (reesSubComp hI hA b mn)
        rw [hadd, map_add] }
  have hpre_eq : ∀ a b : A, q a = q b → pre a = pre b := fun a b hab ↦ by
    have hsub : q (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h0 : pre (a - b) = 0 := by
      refine DFinsupp.ext fun mn ↦ Subtype.ext ?_
      change (toFun (a - b) mn : M) = 0
      rw [hval]
      exact hker (a - b) hsub mn
    calc pre a = pre ((a - b) + b) := by rw [sub_add_cancel]
      _ = pre (a - b) + pre b := map_add pre (a - b) b
      _ = pre b := by rw [h0, zero_add]
  let decompFun : M → ⨁ mn : Lex (ℕ × ℕ), ℳ mn := fun u ↦ pre (Classical.choose (hq_surj u))
  have hdecomp_q : ∀ a : A, decompFun (q a) = pre a := fun a ↦
    hpre_eq _ a (Classical.choose_spec (hq_surj (q a)))
  let decomp : M →+ ⨁ mn : Lex (ℕ × ℕ), ℳ mn :=
    { toFun := decompFun
      map_zero' := by rw [← map_zero q, hdecomp_q, map_zero]
      map_add' := fun u v ↦ by
        obtain ⟨a, rfl⟩ := hq_surj u
        obtain ⟨b, rfl⟩ := hq_surj v
        rw [← map_add, hdecomp_q, hdecomp_q, hdecomp_q, map_add] }
  refine ⟨decomp, fun u ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hq_surj u
    change DirectSum.coeAddMonoidHom ℳ (decompFun (q a)) = q a
    rw [hdecomp_q]
    have hcoe : DirectSum.coeAddMonoidHom ℳ (pre a) =
        ∑ n ∈ ((a : reesAlgebra I) : R[X]).support,
          ∑ w ∈ (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff n)).support,
            (comp a (toLex (w, n)) : M) := by
      simp [pre, toFun]
    rw [hcoe]
    have hsum : ∑ n ∈ ((a : reesAlgebra I) : R[X]).support,
        ∑ w ∈ (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff n)).support,
          reesSubComp hI hA a (toLex (w, n)) = a := by
      apply Subtype.ext; apply Subtype.ext
      change (reesAlgebra I).val
          (A.subtype
            (∑ n ∈ ((a : reesAlgebra I) : R[X]).support,
              ∑ w ∈ (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff n)).support,
                reesSubComp hI hA a (toLex (w, n)))) = ((a : reesAlgebra I) : R[X])
      simp only [map_sum]
      conv_rhs => rw [((a : reesAlgebra I) : R[X]).as_sum_support]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change ∑ w ∈ (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff n)).support,
        monomial n (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff n) w : R) =
        monomial n (((a : reesAlgebra I) : R[X]).coeff n)
      rw [← map_sum, DirectSum.sum_support_decompose]
    conv_rhs => rw [← hsum]
    simp only [map_sum, comp]
  · have hcomp : decomp.comp (DirectSum.coeAddMonoidHom ℳ) = AddMonoidHom.id _ := by
      apply DirectSum.addHom_ext
      intro mn x
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      obtain ⟨a, ha, hmk⟩ := (hℳ mn _).mp x.2
      have hx : (x : M) = q a := hmk.symm
      rw [hx]
      change decompFun (q a) = DirectSum.of (fun k ↦ ℳ k) mn x
      rw [hdecomp_q]
      obtain ⟨ha_mon, ha_deg⟩ := mem_reesBigrade_iff.mp ha
      refine DFinsupp.ext fun mn' ↦ Subtype.ext ?_
      change (toFun a mn' : M) = (DirectSum.of (fun k ↦ ℳ k) mn x mn' : M)
      rw [hval]
      by_cases hEq : mn = mn'
      · subst hEq
        rw [DirectSum.of_eq_same]
        have ha_eq : reesSubComp hI hA a mn = a := by
          apply Subtype.ext; apply Subtype.ext
          change monomial (ofLex mn).2
            (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff (ofLex mn).2) (ofLex mn).1 : R) =
            ((a : reesAlgebra I) : R[X])
          rw [decompose_of_mem_same 𝒜 ha_deg]
          exact ha_mon.symm
        change q (reesSubComp hI hA a mn) = (x : M)
        rw [ha_eq, hx]
      · have hzero : DirectSum.of (fun k ↦ ℳ k) mn x mn' = 0 :=
          DFinsupp.single_eq_of_ne (Ne.symm hEq)
        rw [hzero]
        have ha0 : reesSubComp hI hA a mn' = 0 := by
          apply Subtype.ext; apply Subtype.ext
          change monomial (ofLex mn').2
            (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff (ofLex mn').2) (ofLex mn').1 : R) = 0
          by_cases h2 : (ofLex mn).2 = (ofLex mn').2
          · have h1 : (ofLex mn).1 ≠ (ofLex mn').1 := fun h1 ↦
              hEq (ofLex.injective (Prod.ext h1 h2))
            rw [← h2, decompose_of_mem_ne 𝒜 ha_deg h1]
            simp
          · rw [ha_mon, coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm h2)]
            simp
        change q (reesSubComp hI hA a mn') = 0
        rw [ha0, map_zero]
    exact fun y ↦ DFunLike.congr_fun hcomp y

/-- Direct-sum decomposition of `reesAlgebra I` into its `Lex (ℕ × ℕ)`-bigraded components when
`I` is homogeneous with respect to `𝒜`. -/
@[instance_reducible]
noncomputable def reesBigradeDecomposition {𝒜 : ℕ → σ} [GradedRing 𝒜] {I : Ideal R}
    (hI : I.IsHomogeneous 𝒜) : DirectSum.Decomposition (reesBigrade 𝒜 I) :=
  reesQuotDecompositionAux hI
    (A := ⊤) (hA := fun _ _ _ ↦ trivial)
    (⊤ : Ideal (reesAlgebra I)).subtype.toAddMonoidHom
    (fun f ↦ ⟨⟨f, trivial⟩, rfl⟩)
    (fun a ha mn ↦ by
      apply Subtype.ext
      change monomial (ofLex mn).2
        (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff (ofLex mn).2) (ofLex mn).1 : R) = 0
      have ha0 : (a : reesAlgebra I) = 0 := ha
      simp [ha0])
    (reesBigrade 𝒜 I)
    (fun _ _ ↦ ⟨fun hf ↦ ⟨⟨_, trivial⟩, hf, rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩)

/-- The `GradedRing` structure on `reesAlgebra I` with respect to `reesBigrade 𝒜 I` for a
homogeneous ideal `I`. -/
@[instance_reducible]
noncomputable def reesBigradeGradedRing {𝒜 : ℕ → σ} [GradedRing 𝒜] {I : Ideal R}
    (hI : I.IsHomogeneous 𝒜) : GradedRing (reesBigrade 𝒜 I) where
  toGradedMonoid := instSetLikeGradedMonoidReesBigrade
  toDecomposition := reesBigradeDecomposition hI

end BigradedRees

/-! ### Section 2: Extended ideals $\mathcal{I}, \mathcal{P}, \mathcal{Q}$ and module $H = A/B$ -/

section ExtendedIdealsAndH

variable {R σ : Type*} [CommRing R]

/-- The product $Q = \prod_{P_1 \in \mathcal{A}(I),\, P \subsetneq P_1} P_1$ of asymptotic
associated primes of $I$ strictly containing $P$, with the convention $Q = \top$ when empty. -/
noncomputable def asymptoticProductLarger (I P : Ideal R) : Ideal R := by
  classical
  exact if h : { P₁ ∈ I.asymptoticAssociatedPrimes | P < P₁ }.Finite then
    h.toFinset.prod id
  else ⊤

/-- When $\{P_1 \in \mathcal{A}(I) \mid P < P_1\}$ is finite, `asymptoticProductLarger I P` equals
the finite product of its elements. -/
theorem asymptoticProductLarger_eq_finset_prod {I P : Ideal R}
    (h : { P₁ ∈ I.asymptoticAssociatedPrimes | P < P₁ }.Finite) :
    asymptoticProductLarger I P = h.toFinset.prod id := by
  classical
  change (if h' : { P₁ ∈ I.asymptoticAssociatedPrimes | P < P₁ }.Finite then
    h'.toFinset.prod id else ⊤) = _
  split_ifs
  rfl

/-- Whenever $\mathrm{Ass}(R/I^n) = \mathcal{A}(I)$ over a Noetherian ring,
`asymptoticProductLarger I P` agrees with `productLargerAssPrimes (I ^ n) P`. -/
theorem asymptoticProductLarger_eq_productLargerAssPrimes [IsNoetherianRing R]
    {I P : Ideal R} {n : ℕ}
    (h : associatedPrimes R (R ⧸ I ^ n) = I.asymptoticAssociatedPrimes) :
    asymptoticProductLarger I P = productLargerAssPrimes (I ^ n) P := by
  classical
  have hfin₁ : { P₁ ∈ I.asymptoticAssociatedPrimes | P < P₁ }.Finite :=
    I.asymptoticAssociatedPrimes_finite.subset fun _ hP₁ ↦ hP₁.1
  have hfin₂ : (strictlyLargerAssPrimes (I ^ n) P).Finite :=
    strictlyLargerAssPrimes_finite (I ^ n) P
  rw [asymptoticProductLarger_eq_finset_prod hfin₁, productLargerAssPrimes_eq_finset_prod hfin₂]
  congr 1
  ext P₁
  simp [h]

/-- Over a Noetherian graded ring, if $I$ is homogeneous then `asymptoticProductLarger I P` is
homogeneous. -/
theorem isHomogeneous_asymptoticProductLarger [IsNoetherianRing R]
    [SetLike σ R] [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I P : Ideal R} (hI : I.IsHomogeneous 𝒜) :
    (asymptoticProductLarger I P).IsHomogeneous 𝒜 := by
  obtain ⟨N, hN⟩ := Ideal.exists_associatedPrimes_quotient_pow_eq_asymptotic I
  rw [asymptoticProductLarger_eq_productLargerAssPrimes (hN N le_rfl)]
  exact isHomogeneous_productLargerAssPrimes (hI.pow N)

/-- The extended ideal $J \mathcal{R}(I)$ of an ideal $J \subseteq R$ in the Rees algebra
$\mathcal{R}(I)$. -/
noncomputable def extIdeal (I J : Ideal R) : Ideal (reesAlgebra I) :=
  J.map (algebraMap R (reesAlgebra I))

/-- Definitional unfolding of `extIdeal`. -/
theorem extIdeal_def (I J : Ideal R) :
    extIdeal I J = J.map (algebraMap R (reesAlgebra I)) := by rfl

private lemma monomial_mem_extIdeal_of_mem_mul {I J : Ideal R} {n : ℕ} {r : R}
    (hr : r ∈ J * I ^ n) :
    (⟨monomial n r, reesAlgebra.monomial_mem.mpr (Ideal.mul_le_right hr)⟩ : reesAlgebra I) ∈
      extIdeal I J := by
  have hex : ∃ h : r ∈ I ^ n,
      (⟨monomial n r, reesAlgebra.monomial_mem.mpr h⟩ : reesAlgebra I) ∈ extIdeal I J := by
    refine Submodule.mul_induction_on hr (fun j hj a ha ↦ ?_) (fun x y hx hy ↦ ?_)
    · refine ⟨Ideal.mul_le_right (Ideal.mul_mem_mul hj ha), ?_⟩
      have heq : (⟨monomial n (j * a),
          reesAlgebra.monomial_mem.mpr (Ideal.mul_le_right (Ideal.mul_mem_mul hj ha))⟩ :
          reesAlgebra I) =
          algebraMap R (reesAlgebra I) j *
            ⟨monomial n a, reesAlgebra.monomial_mem.mpr ha⟩ := by
        apply Subtype.ext
        change monomial n (j * a) = C j * monomial n a
        rw [C_mul_monomial]
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hj)
    · obtain ⟨hxI, hxmem⟩ := hx
      obtain ⟨hyI, hymem⟩ := hy
      refine ⟨Ideal.add_mem _ hxI hyI, ?_⟩
      have hsum : (⟨monomial n (x + y),
          reesAlgebra.monomial_mem.mpr (Ideal.add_mem _ hxI hyI)⟩ : reesAlgebra I) =
          ⟨monomial n x, reesAlgebra.monomial_mem.mpr hxI⟩ +
          ⟨monomial n y, reesAlgebra.monomial_mem.mpr hyI⟩ := by
        apply Subtype.ext
        exact map_add (monomial n) x y
      rw [hsum]
      exact Ideal.add_mem _ hxmem hymem
  exact hex.2

/-- Degreewise membership characterization for extended ideals:
$f \in J \mathcal{R}(I) \iff \forall n,\; f_n \in J I^n$. -/
theorem mem_extIdeal_iff {I J : Ideal R} {f : reesAlgebra I} :
    f ∈ extIdeal I J ↔ ∀ n : ℕ, (f : R[X]).coeff n ∈ J * I ^ n := by
  constructor
  · intro hf
    let K : Ideal (reesAlgebra I) :=
      { carrier := { g | ∀ n : ℕ, (g : R[X]).coeff n ∈ J * I ^ n }
        zero_mem' := fun n ↦ by simp
        add_mem' := fun {a b} ha hb n ↦ by
          change ((a : R[X]) + (b : R[X])).coeff n ∈ J * I ^ n
          rw [Polynomial.coeff_add]
          exact Ideal.add_mem _ (ha n) (hb n)
        smul_mem' := fun g {a} ha m ↦ by
          change ((g : R[X]) * (a : R[X])).coeff m ∈ J * I ^ m
          rw [Polynomial.coeff_mul]
          refine Ideal.sum_mem _ fun p hp ↦ ?_
          have hp_eq : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
          have h1 : (g : R[X]).coeff p.1 ∈ I ^ p.1 := (mem_reesAlgebra_iff I _).mp g.2 p.1
          have h2 : (a : R[X]).coeff p.2 ∈ J * I ^ p.2 := ha p.2
          have hmem : (g : R[X]).coeff p.1 * (a : R[X]).coeff p.2 ∈ I ^ p.1 * (J * I ^ p.2) :=
            Ideal.mul_mem_mul h1 h2
          rwa [mul_left_comm, ← pow_add, hp_eq] at hmem }
    have hle : extIdeal I J ≤ K := Ideal.map_le_iff_le_comap.mpr fun j hj n ↦ by
      change (C j).coeff n ∈ J * I ^ n
      cases n with
      | zero => simpa using hj
      | succ k => simp
    exact hle hf
  · intro hf
    rw [reesAlgebra.as_sum_support f]
    exact Ideal.sum_mem _ fun n _ ↦ monomial_mem_extIdeal_of_mem_mul (hf n)

/-- Specialization of `mem_extIdeal_iff` to $J = I$:
$f \in I \mathcal{R}(I) \iff \forall n,\; f_n \in I^{n+1}$. -/
theorem mem_extIdeal_self_iff {I : Ideal R} {f : reesAlgebra I} :
    f ∈ extIdeal I I ↔ ∀ n : ℕ, (f : R[X]).coeff n ∈ I ^ (n + 1) := by
  simp only [mem_extIdeal_iff, pow_succ']

private lemma mem_colon_extIdeal_iff {I J : Ideal R} {f : reesAlgebra I} :
    f ∈ (extIdeal I I).colon (extIdeal I J : Set (reesAlgebra I)) ↔
      ∀ n : ℕ, (f : R[X]).coeff n ∈ (I ^ (n + 1)).colon (J : Set R) := by
  constructor
  · intro hf n
    rw [Submodule.mem_colon]
    intro j hj
    have hmem : f * algebraMap R (reesAlgebra I) j ∈ extIdeal I I :=
      Submodule.mem_colon.mp hf (algebraMap R (reesAlgebra I) j) (Ideal.mem_map_of_mem _ hj)
    have hcoeff := (mem_extIdeal_self_iff.mp hmem) n
    change ((f : R[X]) * C j).coeff n ∈ I ^ (n + 1) at hcoeff
    simpa [Polynomial.coeff_mul_C] using hcoeff
  · intro hf
    rw [Submodule.mem_colon]
    intro g hg
    rw [mem_extIdeal_self_iff]
    intro m
    change ((f : R[X]) * (g : R[X])).coeff m ∈ I ^ (m + 1)
    rw [Polynomial.coeff_mul]
    refine Ideal.sum_mem _ fun p hp ↦ ?_
    have hp_eq : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    have hf1 : (f : R[X]).coeff p.1 ∈ (I ^ (p.1 + 1)).colon (J : Set R) := hf p.1
    have hg2 : (g : R[X]).coeff p.2 ∈ J * I ^ p.2 := (mem_extIdeal_iff.mp hg) p.2
    have hmul : ∀ r ∈ J * I ^ p.2, (f : R[X]).coeff p.1 * r ∈ I ^ (m + 1) := by
      intro r hr
      refine Submodule.mul_induction_on hr (fun j hj a ha ↦ ?_) (fun x y hx hy ↦ ?_)
      · have hfj : (f : R[X]).coeff p.1 * j ∈ I ^ (p.1 + 1) := Submodule.mem_colon.mp hf1 j hj
        have hmem : ((f : R[X]).coeff p.1 * j) * a ∈ I ^ (p.1 + 1) * I ^ p.2 :=
          Ideal.mul_mem_mul hfj ha
        rw [← pow_add, add_right_comm, hp_eq] at hmem
        simpa [mul_assoc] using hmem
      · rw [mul_add]; exact Ideal.add_mem _ hx hy
    exact hmul _ hg2

/-- The ideal $A = \mathcal{I} :_{\mathcal{R}(I)} \mathcal{P}$ of Conca's proof of Theorem 1.1. -/
noncomputable def reesColonA (I P : Ideal R) : Ideal (reesAlgebra I) :=
  (extIdeal I I).colon (extIdeal I P : Set (reesAlgebra I))

/-- Definitional unfolding of `reesColonA`. -/
theorem reesColonA_def (I P : Ideal R) :
    reesColonA I P = (extIdeal I I).colon (extIdeal I P : Set (reesAlgebra I)) := by rfl

/-- Degreewise membership characterization for $A = \mathcal{I} :_{\mathcal{R}} \mathcal{P}$. -/
theorem mem_reesColonA_iff {I P : Ideal R} {f : reesAlgebra I} :
    f ∈ reesColonA I P ↔ ∀ n : ℕ, (f : R[X]).coeff n ∈ (I ^ (n + 1)).colon (P : Set R) :=
  mem_colon_extIdeal_iff

/-- The ideal $B = \mathcal{I} :_{\mathcal{R}(I)} (\mathcal{P} + \mathcal{Q}^\infty)$ of Conca's
proof of Theorem 1.1. -/
noncomputable def reesColonB (I P Q : Ideal R) : Ideal (reesAlgebra I) :=
  colonAddSaturation (extIdeal I I) (extIdeal I P) (extIdeal I Q)

/-- Definitional unfolding of `reesColonB`. -/
theorem reesColonB_def (I P Q : Ideal R) :
    reesColonB I P Q = colonAddSaturation (extIdeal I I) (extIdeal I P) (extIdeal I Q) := by rfl

/-- Inclusion $B \le A$. -/
theorem reesColonB_le_reesColonA (I P Q : Ideal R) :
    reesColonB I P Q ≤ reesColonA I P :=
  colonAddSaturation_le_colon _ _ _

/-- Degreewise membership characterization for
$B = \mathcal{I} :_{\mathcal{R}} (\mathcal{P} + \mathcal{Q}^\infty)$. -/
theorem mem_reesColonB_iff {I P Q : Ideal R} {f : reesAlgebra I} :
    f ∈ reesColonB I P Q ↔
      ∀ n : ℕ, (f : R[X]).coeff n ∈ colonAddSaturation (I ^ (n + 1)) P Q := by
  classical
  rw [reesColonB_def, mem_colonAddSaturation_iff]
  constructor
  · rintro ⟨hA, m, hQ⟩ n
    rw [mem_colonAddSaturation_iff]
    refine ⟨mem_reesColonA_iff.mp hA n, m, ?_⟩
    have hpow : (extIdeal I Q) ^ m = extIdeal I (Q ^ m) := by
      rw [extIdeal_def, extIdeal_def, Ideal.map_pow]
    rw [hpow] at hQ
    exact mem_colon_extIdeal_iff.mp hQ n
  · intro hf
    refine ⟨mem_reesColonA_iff.mpr fun n ↦ (mem_colonAddSaturation_iff.mp (hf n)).1, ?_⟩
    have hex : ∀ n : ℕ, ∃ m : ℕ,
        (f : R[X]).coeff n ∈ (I ^ (n + 1)).colon ((Q ^ m : Ideal R) : Set R) :=
      fun n ↦ (mem_colonAddSaturation_iff.mp (hf n)).2
    let mFun : ℕ → ℕ := fun n ↦ Classical.choose (hex n)
    let m : ℕ := (f : R[X]).support.sup mFun
    refine ⟨m, ?_⟩
    have hpow : (extIdeal I Q) ^ m = extIdeal I (Q ^ m) := by
      rw [extIdeal_def, extIdeal_def, Ideal.map_pow]
    rw [hpow, mem_colon_extIdeal_iff]
    intro n
    by_cases hn : n ∈ (f : R[X]).support
    · have hle : mFun n ≤ m := Finset.le_sup hn
      exact Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right hle) (Classical.choose_spec (hex n))
    · have h0 : (f : R[X]).coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [h0]
      exact Submodule.zero_mem _

/-- The $\mathcal{R}(I)$-module $H = A / B$ in Conca's proof of Theorem 1.1. -/
abbrev reesQuotH (I P Q : Ideal R) :=
  ↥(reesColonA I P) ⧸
    Submodule.comap (reesColonA I P).subtype (reesColonB I P Q)

/-- The `Lex (ℕ × ℕ)`-bigraded components $H_{(w, n)}$ of the quotient module $H = A / B$. -/
def reesQuotHBigrade [SetLike σ R] [AddSubmonoidClass σ R]
    (𝒜 : ℕ → σ) (I P Q : Ideal R) (mn : Lex (ℕ × ℕ)) : AddSubmonoid (reesQuotH I P Q) where
  carrier := { u | ∃ a : reesColonA I P, (a : reesAlgebra I) ∈ reesBigrade 𝒜 I mn ∧
    Submodule.Quotient.mk a = u }
  zero_mem' := ⟨0, zero_mem _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, rfl⟩

/-- Membership characterization for `reesQuotHBigrade`. -/
@[simp]
theorem mem_reesQuotHBigrade_iff [SetLike σ R] [AddSubmonoidClass σ R]
    {𝒜 : ℕ → σ} {I P Q : Ideal R} {mn : Lex (ℕ × ℕ)} {u : reesQuotH I P Q} :
    u ∈ reesQuotHBigrade 𝒜 I P Q mn ↔
      ∃ a : reesColonA I P, (a : reesAlgebra I) ∈ reesBigrade 𝒜 I mn ∧
        Submodule.Quotient.mk a = u :=
  Iff.rfl

/-- Scalar multiplication by `reesAlgebra I` respects the bigrading of `reesQuotH I P Q`. -/
instance instSetLikeGradedSMulReesQuotH [SetLike σ R] [AddSubmonoidClass σ R]
    {𝒜 : ℕ → σ} [SetLike.GradedMonoid 𝒜] {I P Q : Ideal R} :
    SetLike.GradedSMul (reesBigrade 𝒜 I) (reesQuotHBigrade 𝒜 I P Q) where
  smul_mem {mn₁ mn₂ r u} hr hu := by
    obtain ⟨a, ha, rfl⟩ := hu
    exact ⟨r • a, SetLike.GradedMul.mul_mem hr ha, rfl⟩

private lemma coeff_monomial_eq_zero_of_ne {R₀ : Type*} [Semiring R₀] {n k : ℕ} (hk : n ≠ k)
    (x : R₀) : (monomial n x).coeff k = 0 := by
  rw [Polynomial.coeff_monomial]
  exact Finsupp.single_eq_of_ne (Ne.symm hk)

/-- Direct-sum decomposition of the bigraded module $H = A / B$ when $I$, $P$, and $Q$ are
homogeneous with respect to `𝒜`. -/
@[instance_reducible]
noncomputable def reesQuotHDecomposition [SetLike σ R] [AddSubmonoidClass σ R]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {I P Q : Ideal R}
    (hI : I.IsHomogeneous 𝒜) (hP : P.IsHomogeneous 𝒜) (hQ : Q.IsHomogeneous 𝒜) :
    DirectSum.Decomposition (reesQuotHBigrade 𝒜 I P Q) :=
  reesQuotDecompositionAux hI
    (hA := fun a ha mn ↦ mem_reesColonA_iff.mpr fun k ↦ by
      change (monomial (ofLex mn).2
        (decompose 𝒜 ((a : R[X]).coeff (ofLex mn).2) (ofLex mn).1 : R)).coeff k ∈
          (I ^ (k + 1)).colon (P : Set R)
      by_cases hk : (ofLex mn).2 = k
      · subst hk
        rw [coeff_monomial_same]
        exact ((hI.pow _).colon hP).mem_iff.mp (mem_reesColonA_iff.mp ha _) _
      · rw [coeff_monomial_eq_zero_of_ne hk]
        exact Submodule.zero_mem _)
    (Submodule.mkQ (Submodule.comap (reesColonA I P).subtype (reesColonB I P Q))).toAddMonoidHom
    (Submodule.mkQ_surjective _)
    (fun a ha mn ↦ by
      change Submodule.Quotient.mk (reesSubComp hI _ a mn) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have haB : (a : reesAlgebra I) ∈ reesColonB I P Q := by
        change Submodule.Quotient.mk a = (0 : reesQuotH I P Q) at ha
        rw [Submodule.Quotient.mk_eq_zero] at ha
        exact ha
      change (reesComp hI (a : reesAlgebra I) mn : reesAlgebra I) ∈ reesColonB I P Q
      rw [mem_reesColonB_iff]
      intro k
      change (monomial (ofLex mn).2
        (decompose 𝒜 (((a : reesAlgebra I) : R[X]).coeff (ofLex mn).2) (ofLex mn).1 : R)).coeff k ∈
          colonAddSaturation (I ^ (k + 1)) P Q
      by_cases hk : (ofLex mn).2 = k
      · subst hk
        rw [coeff_monomial_same]
        exact (isHomogeneous_colonAddSaturation (hI.pow _) hP hQ).mem_iff.mp
          (mem_reesColonB_iff.mp haB _) _
      · rw [coeff_monomial_eq_zero_of_ne hk]
        exact Submodule.zero_mem _)
    (reesQuotHBigrade 𝒜 I P Q)
    (fun _ _ ↦ mem_reesQuotHBigrade_iff)

/-- Over a Noetherian ring $R$, the module $H = A / B$ is finitely generated over
$\mathcal{R}(I)$. -/
theorem reesQuotH_moduleFinite [IsNoetherianRing R] (I P Q : Ideal R) :
    Module.Finite (reesAlgebra I) (reesQuotH I P Q) := by
  have hfg : (reesColonA I P).FG := IsNoetherian.noetherian (reesColonA I P)
  have _ : Module.Finite (reesAlgebra I) (reesColonA I P) := Module.Finite.iff_fg.mpr hfg
  exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

/-- Exact characterization of nonvanishing of $H_{(w, n)}$ (Conca, lines 238–239):
$H_{(w, n)} \neq 0$ if and only if there exists $g \in \mathcal{A}_w$ with
$g \in (I^{n+1} : P) \cap I^n$ and $g \notin (I^{n+1} : (P + Q^\infty)) \cap I^n$. -/
theorem reesQuotH_nontrivial_iff [SetLike σ R] [AddSubmonoidClass σ R]
    {𝒜 : ℕ → σ} {I P Q : Ideal R} {w n : ℕ} :
    (∃ u ∈ reesQuotHBigrade 𝒜 I P Q (toLex (w, n)), u ≠ 0) ↔
      ∃ g ∈ 𝒜 w, g ∈ (I ^ (n + 1)).colon (P : Set R) ⊓ I ^ n ∧
        g ∉ colonAddSaturation (I ^ (n + 1)) P Q ⊓ I ^ n := by
  constructor
  · rintro ⟨u, ⟨a, ha_big, rfl⟩, hne⟩
    obtain ⟨ha_mon, ha_deg⟩ := mem_reesBigrade_iff.mp ha_big
    simp only [ofLex_toLex] at ha_mon ha_deg
    refine ⟨((a : reesAlgebra I) : R[X]).coeff n, ha_deg,
      ⟨mem_reesColonA_iff.mp a.2 n, (mem_reesAlgebra_iff I _).mp (a : reesAlgebra I).2 n⟩,
      fun hB ↦ hne ?_⟩
    rw [Submodule.Quotient.mk_eq_zero]
    change (a : reesAlgebra I) ∈ reesColonB I P Q
    rw [mem_reesColonB_iff]
    intro k
    by_cases hk : n = k
    · subst hk; exact hB.1
    · rw [ha_mon, coeff_monomial_eq_zero_of_ne hk]
      exact Submodule.zero_mem _
  · rintro ⟨g, hg_deg, ⟨hg_col, hg_In⟩, hg_not⟩
    let f : reesAlgebra I := ⟨monomial n g, reesAlgebra.monomial_mem.mpr hg_In⟩
    have hfA : f ∈ reesColonA I P := mem_reesColonA_iff.mpr fun k ↦ by
      change (monomial n g).coeff k ∈ (I ^ (k + 1)).colon (P : Set R)
      by_cases hk : n = k
      · subst hk; rwa [coeff_monomial_same]
      · rw [coeff_monomial_eq_zero_of_ne hk]
        exact Submodule.zero_mem _
    refine ⟨Submodule.Quotient.mk ⟨f, hfA⟩,
      ⟨⟨f, hfA⟩, monomial_mem_reesBigrade hg_In hg_deg, rfl⟩, fun h0 ↦ hg_not ⟨?_, hg_In⟩⟩
    rw [Submodule.Quotient.mk_eq_zero] at h0
    have hcoeff := mem_reesColonB_iff.mp h0 n
    simpa [f] using hcoeff

/-- For all sufficiently large $n$, $H_{(w, n)}$ is nonempty for some $w$ and
$v_P(I^{n+1}) = \min \{ w \mid H_{(w, n)} \neq 0 \}$ (Conca, lines 240–242). -/
theorem vInvariant_pow_succ_eq_sInf [IsDomain R] [IsNoetherianRing R]
    [SetLike σ R] [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I P : Ideal R} (hI_ne : I ≠ ⊥) (hI_hom : I.IsHomogeneous 𝒜)
    (hP : P ∈ I.asymptoticAssociatedPrimes) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (∃ w : ℕ, ∃ u ∈ reesQuotHBigrade 𝒜 I P (asymptoticProductLarger I P) (toLex (w, n)),
        u ≠ 0) ∧
      vInvariant 𝒜 (I ^ (n + 1)) P =
        sInf { w : ℕ | ∃ u ∈ reesQuotHBigrade 𝒜 I P (asymptoticProductLarger I P) (toLex (w, n)),
          u ≠ 0 } := by
  obtain ⟨N₁, hN₁⟩ := Ideal.exists_associatedPrimes_quotient_pow_eq_asymptotic I
  obtain ⟨N₂, hN₂⟩ := Ideal.exists_colon_pow_eq hI_ne
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hAss : associatedPrimes R (R ⧸ I ^ (n + 1)) = I.asymptoticAssociatedPrimes :=
    hN₁ (n + 1) (by omega)
  have hP_ass : P ∈ associatedPrimes R (R ⧸ I ^ (n + 1)) := by rwa [hAss]
  have hQ_eq : asymptoticProductLarger I P = productLargerAssPrimes (I ^ (n + 1)) P :=
    asymptoticProductLarger_eq_productLargerAssPrimes hAss
  have hrat : (I ^ (n + 1)).colon (P : Set R) ≤ I ^ n := by
    have hIP : I ≤ P := Ideal.le_of_mem_asymptoticAssociatedPrimes hP
    exact (Submodule.colon_mono le_rfl hIP).trans (hN₂ n (le_trans (le_max_right _ _) hn)).le
  have hset : { w : ℕ | ∃ u ∈ reesQuotHBigrade 𝒜 I P (asymptoticProductLarger I P) (toLex (w, n)),
        u ≠ 0 } =
      { w : ℕ | ∃ g ∈ 𝒜 w, g ∈ (I ^ (n + 1)).colon (P : Set R) ∧
        g ∉ colonAddSaturation (I ^ (n + 1)) P (productLargerAssPrimes (I ^ (n + 1)) P) } := by
    ext w
    simp only [Set.mem_ofPred_eq, reesQuotH_nontrivial_iff, hQ_eq, Submodule.mem_inf]
    refine exists_congr fun g ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨⟨hg_col, _⟩, hg_not⟩
      exact ⟨hg_col, fun hsat ↦ hg_not ⟨hsat, hrat hg_col⟩⟩
    · rintro ⟨hg_col, hg_nsat⟩
      exact ⟨⟨hg_col, hrat hg_col⟩, fun h ↦ hg_nsat h.1⟩
  have hne := lemma_main2_nonempty (𝒜 := 𝒜) (hI_hom.pow (n + 1)) hP_ass
  rw [← hset] at hne
  refine ⟨hne, ?_⟩
  rw [lemma_main2 (𝒜 := 𝒜) (hI_hom.pow (n + 1)) hP_ass, ← hset]

end ExtendedIdealsAndH

/-! ### Section 3: Presentation of $\mathcal{R}(J)$, reductions, and unified linearity -/

section PresentationAndReduction

variable {R σ : Type*} [CommRing R]

/-- The $R$-algebra presentation $R[y_1, \dots, y_c] \to \mathcal{R}(J)$ sending $y_i \mapsto g_i t$
for a generating tuple $g : \mathrm{Fin}\, c \to R$ of an ideal $J \subseteq R$. -/
noncomputable def reesPresentation {J : Ideal R} {c : ℕ} {g : Fin c → R}
    (hJ_span : J = Ideal.span (Set.range g)) :
    MvPolynomial (Fin c) R →ₐ[R] reesAlgebra J :=
  MvPolynomial.aeval fun i ↦
    reesAlgebra.monomialDegreeOne (hJ_span ▸ Ideal.subset_span (Set.mem_range_self i) : g i ∈ J)

/-- Action of `reesPresentation` on indeterminates. -/
@[simp]
theorem reesPresentation_X {J : Ideal R} {c : ℕ} {g : Fin c → R}
    (hJ_span : J = Ideal.span (Set.range g)) (i : Fin c) :
    reesPresentation hJ_span (MvPolynomial.X i) =
      reesAlgebra.monomialDegreeOne
        (hJ_span ▸ Ideal.subset_span (Set.mem_range_self i) : g i ∈ J) := by
  rw [reesPresentation]
  exact MvPolynomial.aeval_X _ i

/-- Action of `reesPresentation` on scalars. -/
theorem reesPresentation_C {J : Ideal R} {c : ℕ} {g : Fin c → R}
    (hJ_span : J = Ideal.span (Set.range g)) (r : R) :
    reesPresentation hJ_span (MvPolynomial.C r) = algebraMap R (reesAlgebra J) r := by
  rw [reesPresentation]
  exact MvPolynomial.aeval_C _ r

/-- The presentation $R[y_1, \dots, y_c] \to \mathcal{R}(J)$ is surjective. -/
theorem reesPresentation_surjective {J : Ideal R} {c : ℕ} {g : Fin c → R}
    (hJ_span : J = Ideal.span (Set.range g)) :
    Function.Surjective (reesPresentation hJ_span) := by
  have hdeg1 : ∀ (b : R) (hb : b ∈ J),
      reesAlgebra.monomialDegreeOne hb ∈ (reesPresentation hJ_span).range := by
    intro b hb
    have hb' : b ∈ Ideal.span (Set.range g) := hJ_span ▸ hb
    induction hb' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨MvPolynomial.X i, reesPresentation_X hJ_span i⟩
    | zero =>
      refine ⟨0, ?_⟩
      apply Subtype.ext; simp [reesAlgebra.coe_monomialDegreeOne]
    | add x y hx hy ihx ihy =>
      have hxJ : x ∈ J := hJ_span.symm ▸ hx
      have hyJ : y ∈ J := hJ_span.symm ▸ hy
      have hadd : reesAlgebra.monomialDegreeOne (J.add_mem hxJ hyJ) =
          reesAlgebra.monomialDegreeOne hxJ + reesAlgebra.monomialDegreeOne hyJ := by
        apply Subtype.ext
        simp only [reesAlgebra.coe_monomialDegreeOne, Subalgebra.coe_add, map_add]
      rw [hadd]
      exact add_mem (ihx hxJ) (ihy hyJ)
    | smul s x hx ihx =>
      have hxJ : x ∈ J := hJ_span.symm ▸ hx
      have hsmul : reesAlgebra.monomialDegreeOne (J.smul_mem s hxJ) =
          algebraMap R (reesAlgebra J) s * reesAlgebra.monomialDegreeOne hxJ := by
        apply Subtype.ext
        have hC : (algebraMap R (reesAlgebra J) s : R[X]) = C s := rfl
        simp only [reesAlgebra.coe_monomialDegreeOne, Subalgebra.coe_mul, hC, smul_eq_mul,
          C_mul_monomial]
      rw [hsmul]
      exact mul_mem ⟨MvPolynomial.C s, reesPresentation_C hJ_span s⟩ (ihx hxJ)
  have hmon : ∀ (n : ℕ) (r : R) (hr : r ∈ J ^ n),
      (⟨monomial n r, reesAlgebra.monomial_mem.mpr hr⟩ : reesAlgebra J) ∈
        (reesPresentation hJ_span).range := by
    intro n
    induction n with
    | zero =>
      intro r hr
      refine ⟨MvPolynomial.C r, ?_⟩
      change reesPresentation hJ_span (MvPolynomial.C r) = _
      rw [reesPresentation_C]
      apply Subtype.ext
      change C r = monomial 0 r
      rw [monomial_zero_left]
    | succ k ih =>
      intro r hr
      have hr' : r ∈ J ^ k * J := by rwa [pow_succ] at hr
      have hex : ∃ h : r ∈ J ^ (k + 1),
          (⟨monomial (k + 1) r, reesAlgebra.monomial_mem.mpr h⟩ : reesAlgebra J) ∈
            (reesPresentation hJ_span).range := by
        refine Submodule.mul_induction_on hr' (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
        · refine ⟨by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb, ?_⟩
          have hmul : (⟨monomial (k + 1) (a * b),
              reesAlgebra.monomial_mem.mpr (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb)⟩ :
              reesAlgebra J) =
              ⟨monomial k a, reesAlgebra.monomial_mem.mpr ha⟩ *
                reesAlgebra.monomialDegreeOne hb := by
            apply Subtype.ext
            simp only [Subalgebra.coe_mul, reesAlgebra.coe_monomialDegreeOne,
              monomial_mul_monomial]
          rw [hmul]
          exact mul_mem (ih a ha) (hdeg1 b hb)
        · obtain ⟨hxJ, hxmem⟩ := hx
          obtain ⟨hyJ, hymem⟩ := hy
          refine ⟨Ideal.add_mem _ hxJ hyJ, ?_⟩
          have hsum : (⟨monomial (k + 1) (x + y),
              reesAlgebra.monomial_mem.mpr (Ideal.add_mem _ hxJ hyJ)⟩ : reesAlgebra J) =
              ⟨monomial (k + 1) x, reesAlgebra.monomial_mem.mpr hxJ⟩ +
              ⟨monomial (k + 1) y, reesAlgebra.monomial_mem.mpr hyJ⟩ := by
            apply Subtype.ext
            exact map_add (monomial (k + 1)) x y
          rw [hsum]
          exact add_mem hxmem hymem
      exact hex.2
  intro f
  have hf : f ∈ (reesPresentation hJ_span).range := by
    rw [reesAlgebra.as_sum_support f]
    exact sum_mem fun n _ ↦ hmon n _ ((mem_reesAlgebra_iff J _).mp f.2 n)
  exact hf

/-- The presentation $R[y_1, \dots, y_c] \to \mathcal{R}(J)$ preserves `Lex (ℕ × ℕ)`-bidegrees. -/
theorem reesPresentation_mem_reesBigrade [SetLike σ R] [AddSubmonoidClass σ R]
    {𝒜 : ℕ → σ} [SetLike.GradedMonoid 𝒜] {J : Ideal R} {c : ℕ} {g : Fin c → R} {d : Fin c → ℕ}
    (hg : ∀ i, g i ∈ 𝒜 (d i)) (hJ_span : J = Ideal.span (Set.range g))
    {mn : Lex (ℕ × ℕ)} {p : MvPolynomial (Fin c) R} (hp : p ∈ mvPolyBigrade 𝒜 d mn) :
    reesPresentation hJ_span p ∈ reesBigrade 𝒜 J mn := by
  classical
  rw [p.as_sum, map_sum]
  refine sum_mem fun α hα ↦ ?_
  obtain ⟨htot, hwt, hcoeff⟩ := (mem_mvPolyBigrade_iff.mp hp) α (MvPolynomial.mem_support_iff.mp hα)
  rw [MvPolynomial.monomial_eq, map_mul, reesPresentation_C, Finsupp.prod, map_prod]
  have hprod : ∀ S : Finset (Fin c),
      (∏ i ∈ S, reesPresentation hJ_span (MvPolynomial.X i ^ α i)) ∈
        reesBigrade 𝒜 J (toLex (∑ i ∈ S, α i * d i, ∑ i ∈ S, α i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      change (1 : reesAlgebra J) ∈ reesBigrade 𝒜 J 0
      exact SetLike.GradedOne.one_mem
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      have hpow : ∀ k : ℕ, reesPresentation hJ_span (MvPolynomial.X a ^ k) ∈
          reesBigrade 𝒜 J (toLex (k * d a, k)) := fun k ↦ by
        induction k with
        | zero =>
          simp only [pow_zero, map_one, zero_mul]
          change (1 : reesAlgebra J) ∈ reesBigrade 𝒜 J 0
          exact SetLike.GradedOne.one_mem
        | succ m ihm =>
          rw [pow_succ, map_mul, reesPresentation_X]
          have hmul := SetLike.GradedMul.mul_mem ihm
            (monomialDegreeOne_mem_reesBigrade
              (hJ_span ▸ Ideal.subset_span (Set.mem_range_self a) : g a ∈ J) (hg a))
          have hidx : toLex (m * d a, m) + toLex (d a, 1) = toLex ((m + 1) * d a, m + 1) := by
            change toLex (m * d a + d a, m + 1) = toLex ((m + 1) * d a, m + 1)
            rw [Nat.add_mul, one_mul]
          rwa [hidx] at hmul
      exact SetLike.GradedMul.mul_mem (hpow (α a)) ih
  have hprod_mem := hprod α.support
  have hmul := SetLike.GradedMul.mul_mem (algebraMap_mem_reesBigrade (I := J) hcoeff) hprod_mem
  have hidx : toLex ((ofLex mn).1 - α.sum (fun i k ↦ k * d i), 0) +
      toLex (∑ i ∈ α.support, α i * d i, ∑ i ∈ α.support, α i) = mn := by
    apply ofLex.injective
    apply Prod.ext
    · change (ofLex mn).1 - α.sum (fun i k ↦ k * d i) + α.sum (fun i k ↦ k * d i) = (ofLex mn).1
      exact Nat.sub_add_cancel hwt
    · change 0 + α.sum (fun _ k ↦ k) = (ofLex mn).2
      rw [zero_add, htot]
  simpa only [map_pow, hidx] using hmul

/-- The inclusion $\mathcal{R}(J) \to \mathcal{R}(I)$ preserves `Lex (ℕ × ℕ)`-bidegrees. -/
theorem inclusionAlgHom_mem_reesBigrade [SetLike σ R] [AddSubmonoidClass σ R]
    {𝒜 : ℕ → σ} {J I : Ideal R} (hJI : J ≤ I) {mn : Lex (ℕ × ℕ)} {f : reesAlgebra J}
    (hf : f ∈ reesBigrade 𝒜 J mn) :
    reesAlgebra.inclusionAlgHom hJI f ∈ reesBigrade 𝒜 I mn := by
  rw [mem_reesBigrade_iff] at hf ⊢
  simpa only [reesAlgebra.coe_inclusionAlgHom] using hf

/-- Remark 1.3 (first part): if $J$ is a reduction of $I$ in a Noetherian ring $R$, then
$\mathcal{R}(I)$ is finitely generated as an $\mathcal{R}(J)$-module with respect to any algebra
structure induced by the inclusion $\mathcal{R}(J) \hookrightarrow \mathcal{R}(I)$. -/
theorem reesAlgebra_moduleFinite_of_isReduction [IsNoetherianRing R]
    {J I : Ideal R} (hred : J.IsReductionOn I R)
    [Algebra (reesAlgebra J) (reesAlgebra I)]
    (halg : ∀ x : reesAlgebra J,
      algebraMap (reesAlgebra J) (reesAlgebra I) x = reesAlgebra.inclusionAlgHom hred.le x) :
    Module.Finite (reesAlgebra J) (reesAlgebra I) := by
  obtain ⟨hJI, n₀, hn₀⟩ := (Ideal.isReductionOn_ring_iff J I).mp hred
  have hstable : Ideal.IsStableMulFiltration J (fun n : ℕ ↦ I ^ n) :=
    { toIsMulFiltration := Ideal.instIsMulFiltrationPow I
      le_one := by simpa only [pow_one] using hJI
      exists_mul_eq := ⟨n₀, fun n hn ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        induction k with
        | zero => simpa using hn₀
        | succ m ih =>
          have hstep : J * I ^ (n₀ + m) = I ^ (n₀ + m + 1) := ih (Nat.le_add_right n₀ m)
          calc J * I ^ (n₀ + (m + 1)) = J * (I ^ (n₀ + m) * I) := by rw [← add_assoc, pow_succ]
            _ = (J * I ^ (n₀ + m)) * I := by rw [mul_assoc]
            _ = I ^ (n₀ + m + 1) * I := by rw [hstep]
            _ = I ^ (n₀ + (m + 1) + 1) := by rw [← pow_succ, add_assoc n₀ m 1]⟩ }
  have hfg : (Ideal.reesSubalgebraOver (fun n : ℕ ↦ I ^ n) hstable.le_one).toSubmodule.FG :=
    hstable.fg_reesSubalgebraOver fun n ↦ IsNoetherian.noetherian (I ^ n)
  let Ssub := (Ideal.reesSubalgebraOver (fun n : ℕ ↦ I ^ n) hstable.le_one).toSubmodule
  let e : Ssub ≃ₗ[reesAlgebra J] reesAlgebra I :=
    { toFun := fun x ↦ ⟨x.1, (mem_reesAlgebra_iff I _).mpr
        ((Ideal.mem_reesSubalgebraOver_iff (fun n : ℕ ↦ I ^ n) hstable.le_one x.1).mp x.2)⟩
      invFun := fun y ↦ ⟨y.1,
        (Ideal.mem_reesSubalgebraOver_iff (fun n : ℕ ↦ I ^ n) hstable.le_one y.1).mpr
          ((mem_reesAlgebra_iff I _).mp y.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        apply Subtype.ext
        change (r : R[X]) * x.1 = ((r • (⟨x.1, _⟩ : reesAlgebra I) : reesAlgebra I) : R[X])
        rw [Algebra.smul_def, Subalgebra.coe_mul, halg r, reesAlgebra.coe_inclusionAlgHom] }
  have _ : Module.Finite (reesAlgebra J) Ssub := Module.Finite.iff_fg.mpr hfg
  exact Module.Finite.equiv e

/-- Remark 1.3 (ring-homomorphism form): if $J$ is a reduction of $I$ in a Noetherian ring $R$,
then the inclusion $\mathcal{R}(J) \hookrightarrow \mathcal{R}(I)$ is a finite ring
homomorphism. -/
theorem reesAlgebra_inclusion_finite_of_isReduction [IsNoetherianRing R]
    {J I : Ideal R} (hred : J.IsReductionOn I R) :
    (reesAlgebra.inclusionAlgHom hred.le).toRingHom.Finite := by
  let _ : Algebra (reesAlgebra J) (reesAlgebra I) :=
    (reesAlgebra.inclusionAlgHom hred.le).toRingHom.toAlgebra
  exact reesAlgebra_moduleFinite_of_isReduction hred fun _ ↦ rfl

private theorem exists_eventually_linear_of_subideal_finite
    [IsDomain R] [IsNoetherianRing R]
    [SetLike σ R] [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I J : Ideal R} (hI_ne : I ≠ ⊥) (hI_hom : I.IsHomogeneous 𝒜) (hJI : J ≤ I)
    (hfin_JI : (reesAlgebra.inclusionAlgHom hJI).toRingHom.Finite)
    {c : ℕ} {g : Fin c → R} {d : Fin c → ℕ}
    (hg : ∀ i, g i ∈ 𝒜 (d i)) (hJ_span : J = Ideal.span (Set.range g))
    {P : Ideal R} (hP : P ∈ I.asymptoticAssociatedPrimes) :
    ∃ (i : Fin c) (b : ℤ) (N : ℕ), ∀ n ≥ N,
      (vInvariant 𝒜 (I ^ n) P : ℤ) = (d i : ℤ) * n + b := by
  classical
  let Q : Ideal R := asymptoticProductLarger I P
  have hP_hom : P.IsHomogeneous 𝒜 := Ideal.isHomogeneous_of_mem_asymptoticAssociatedPrimes hI_hom hP
  have hQ_hom : Q.IsHomogeneous 𝒜 := isHomogeneous_asymptoticProductLarger hI_hom
  let φ : MvPolynomial (Fin c) R →ₐ[R] reesAlgebra J := reesPresentation hJ_span
  let ψ : MvPolynomial (Fin c) R →ₐ[R] reesAlgebra I := (reesAlgebra.inclusionAlgHom hJI).comp φ
  have hφ_surj : Function.Surjective φ := reesPresentation_surjective hJ_span
  have hψ_big : ∀ {mn : Lex (ℕ × ℕ)} {p : MvPolynomial (Fin c) R},
      p ∈ mvPolyBigrade 𝒜 d mn → ψ p ∈ reesBigrade 𝒜 I mn := fun hp ↦
    inclusionAlgHom_mem_reesBigrade hJI (reesPresentation_mem_reesBigrade hg hJ_span hp)
  have _ : Module.Finite (reesAlgebra I) (reesQuotH I P Q) :=
    reesQuotH_moduleFinite I P Q
  have _ : DirectSum.Decomposition (reesQuotHBigrade 𝒜 I P Q) :=
    reesQuotHDecomposition hI_hom hP_hom hQ_hom
  let _ : Module (MvPolynomial (Fin c) R) (reesQuotH I P Q) :=
    Module.compHom (reesQuotH I P Q) ψ.toRingHom
  have _ : SetLike.GradedSMul (mvPolyBigrade 𝒜 d) (reesQuotHBigrade 𝒜 I P Q) :=
    { smul_mem := fun {_ _ _ _} hp hu ↦
        instSetLikeGradedSMulReesQuotH.smul_mem (hψ_big hp) hu }
  have _ : Module.Finite (MvPolynomial (Fin c) R) (reesQuotH I P Q) := by
    let _ : Algebra (reesAlgebra J) (reesAlgebra I) :=
      (reesAlgebra.inclusionAlgHom hJI).toRingHom.toAlgebra
    have _ : Module.Finite (reesAlgebra J) (reesAlgebra I) := hfin_JI
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := reesAlgebra J) (M := reesAlgebra I)
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := reesAlgebra I) (M := reesQuotH I P Q)
    refine ⟨⟨S.biUnion fun s ↦ T.image fun t ↦ s • t, ?_⟩⟩
    rw [eq_top_iff]
    intro u _
    have huT : u ∈ Submodule.span (reesAlgebra I) (T : Set (reesQuotH I P Q)) := hT.symm ▸ trivial
    obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp huT
    rw [← hf]
    refine Submodule.sum_mem _ fun t ht ↦ ?_
    have hftS : f t ∈ Submodule.span (reesAlgebra J) (S : Set (reesAlgebra I)) :=
      hS.symm ▸ trivial
    obtain ⟨a, _, ha⟩ := Submodule.mem_span_finset.mp hftS
    rw [← ha, Finset.sum_smul]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    obtain ⟨p, hp⟩ := hφ_surj (a s)
    have hact : (a s • s) • t = p • (s • t) := by
      change (reesAlgebra.inclusionAlgHom hJI (a s) * s) • t = ψ p • (s • t)
      rw [← hp, mul_smul]
      rfl
    rw [hact]
    refine Submodule.smul_mem _ p (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩)
  obtain ⟨N₀, hN₀⟩ := vInvariant_pow_succ_eq_sInf (𝒜 := 𝒜) hI_ne hI_hom hP
  obtain ⟨i, b, N₁, hlin⟩ :=
    exists_eventually_linear_minDeg 𝒜 d (reesQuotHBigrade 𝒜 I P Q)
      ⟨N₀, fun n hn ↦ (hN₀ n hn).1⟩
  refine ⟨i, b - (d i : ℤ), max N₀ N₁ + 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hsub_ge : max N₀ N₁ ≤ m - 1 := by omega
  have hEq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  have hv := (hN₀ (m - 1) (le_trans (le_max_left _ _) hsub_ge)).2
  have hv' : vInvariant 𝒜 (I ^ m) P =
      sInf { w : ℕ | ∃ u ∈ reesQuotHBigrade 𝒜 I P Q (toLex (w, m - 1)), u ≠ 0 } :=
    hEq ▸ hv
  have hl := (hlin (m - 1) (le_trans (le_max_right _ _) hsub_ge)).2
  rw [hv', hl, Nat.cast_sub hm1, Nat.cast_one]
  ring

end PresentationAndReduction

/-! ### Section 4: Main theorems (Theorem 1.1 and Remark 1.3) -/

section MainTheorems

variable {R σ : Type*} [CommRing R] [IsDomain R]

/-- Remark 1.3 (general Noetherian graded domain form): if $J$ is a homogeneous reduction of a
nonzero homogeneous ideal $I$ generated by homogeneous elements of degrees $e_1, \dots, e_s$, then
for every $P \in \mathcal{A}(I)$ the function $n \mapsto v_P(I^n)$ is eventually linear with
leading coefficient in $\{e_1, \dots, e_s\}$. -/
theorem remark_reduction_of_noetherian [IsNoetherianRing R]
    [SetLike σ R] [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I : Ideal R} (hI_ne : I ≠ ⊥) (hI_hom : I.IsHomogeneous 𝒜)
    {J : Ideal R} (hred : J.IsReductionOn I R)
    {s : ℕ} {h : Fin s → R} {e : Fin s → ℕ}
    (hh : ∀ j, h j ∈ 𝒜 (e j)) (hJ_span : J = Ideal.span (Set.range h))
    {P : Ideal R} (hP : P ∈ I.asymptoticAssociatedPrimes) :
    ∃ (j : Fin s) (b : ℤ) (N : ℕ), ∀ n ≥ N,
      (vInvariant 𝒜 (I ^ n) P : ℤ) = (e j : ℤ) * n + b :=
  exists_eventually_linear_of_subideal_finite hI_ne hI_hom hred.le
    (reesAlgebra_inclusion_finite_of_isReduction hred) hh hJ_span hP

/-- Remark 1.3 (leading-coefficient uniqueness, general Noetherian graded domain form): if $J$ is
a homogeneous reduction of $I$ generated in degrees $e_1, \dots, e_s$, then the leading coefficient
of the eventually linear function $n \mapsto v_P(I^n)$ equals $e_j$ for some $j$. -/
theorem remark_reduction_leadingCoeff_of_noetherian [IsNoetherianRing R]
    [SetLike σ R] [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I : Ideal R} (hI_ne : I ≠ ⊥) (hI_hom : I.IsHomogeneous 𝒜)
    {J : Ideal R} (hred : J.IsReductionOn I R)
    {s : ℕ} {h : Fin s → R} {e : Fin s → ℕ}
    (hh : ∀ j, h j ∈ 𝒜 (e j)) (hJ_span : J = Ideal.span (Set.range h))
    {P : Ideal R} (hP : P ∈ I.asymptoticAssociatedPrimes)
    {a b : ℤ} {N : ℕ} (hlin : ∀ n ≥ N, (vInvariant 𝒜 (I ^ n) P : ℤ) = a * n + b) :
    ∃ j : Fin s, a = (e j : ℤ) := by
  obtain ⟨j, b₁, N₁, h₁⟩ :=
    remark_reduction_of_noetherian hI_ne hI_hom hred hh hJ_span hP
  let m : ℕ := max N N₁
  have hm0 := hlin m (le_max_left _ _)
  have hm1 := hlin (m + 1) (le_trans (le_max_left _ _) (Nat.le_succ m))
  have hk0 := h₁ m (le_max_right _ _)
  have hk1 := h₁ (m + 1) (le_trans (le_max_right _ _) (Nat.le_succ m))
  refine ⟨j, ?_⟩
  push_cast at hm1 hk1
  linarith

/-- Theorem 1.1 (general Noetherian graded domain form): for any nonzero homogeneous ideal $I$
generated by homogeneous elements of degrees $d_1, \dots, d_c$ and every $P \in \mathcal{A}(I)$,
$n \mapsto v_P(I^n)$ is eventually linear with leading coefficient in $\{d_1, \dots, d_c\}$. -/
theorem theorem_main1_of_noetherian [IsNoetherianRing R]
    [SetLike σ R] [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I : Ideal R} (hI_ne : I ≠ ⊥) {c : ℕ} {g : Fin c → R} {d : Fin c → ℕ}
    (hg : ∀ i, g i ∈ 𝒜 (d i)) (hI_span : I = Ideal.span (Set.range g))
    {P : Ideal R} (hP : P ∈ I.asymptoticAssociatedPrimes) :
    ∃ (i : Fin c) (b : ℤ) (N : ℕ), ∀ n ≥ N,
      (vInvariant 𝒜 (I ^ n) P : ℤ) = (d i : ℤ) * n + b := by
  have hI_hom : I.IsHomogeneous 𝒜 := by
    rw [hI_span]
    exact Ideal.homogeneous_span 𝒜 (Set.range g) fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hx
      exact ⟨d i, hg i⟩
  exact remark_reduction_of_noetherian hI_ne hI_hom (Ideal.isReductionOn_self I R) hg hI_span hP

end MainTheorems

/-- Theorem 1.1 (`\label{main1}`, Conca): let $R$ be a finitely generated $\mathbb{N}$-graded
algebra domain over a Noetherian ring $K$, and let $I$ be a nonzero homogeneous ideal generated
by homogeneous elements of degrees $d_1, \dots, d_c$. Then for every $P \in \mathcal{A}(I)$,
$v_P(I^n)$ is eventually linear in $n$ with leading coefficient in $\{d_1, \dots, d_c\}$. -/
theorem theorem_main1
    {K R : Type*} [CommRing K] [IsNoetherianRing K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R] {𝒜 : ℕ → Submodule K R} [GradedAlgebra 𝒜]
    {I : Ideal R} (hI_ne : I ≠ ⊥) {c : ℕ} {g : Fin c → R} {d : Fin c → ℕ}
    (hg : ∀ i, g i ∈ 𝒜 (d i)) (hI_span : I = Ideal.span (Set.range g))
    {P : Ideal R} (hP : P ∈ I.asymptoticAssociatedPrimes) :
    ∃ (i : Fin c) (b : ℤ) (N : ℕ), ∀ n ≥ N,
      (vInvariant 𝒜 (I ^ n) P : ℤ) = (d i : ℤ) * n + b := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  exact theorem_main1_of_noetherian hI_ne hg hI_span hP

/-- Remark 1.3 (standing-hypothesis form): over a finitely generated $\mathbb{N}$-graded algebra
domain $R$ over a Noetherian ring $K$, if $J$ is a homogeneous reduction of a nonzero homogeneous
ideal $I$ generated by homogeneous elements of degrees $e_1, \dots, e_s$, then for every
$P \in \mathcal{A}(I)$, $v_P(I^n)$ is eventually linear with leading coefficient in
$\{e_1, \dots, e_s\}$. -/
theorem remark_reduction
    {K R : Type*} [CommRing K] [IsNoetherianRing K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R] {𝒜 : ℕ → Submodule K R} [GradedAlgebra 𝒜]
    {I : Ideal R} (hI_ne : I ≠ ⊥) (hI_hom : I.IsHomogeneous 𝒜)
    {J : Ideal R} (hred : J.IsReductionOn I R)
    {s : ℕ} {h : Fin s → R} {e : Fin s → ℕ}
    (hh : ∀ j, h j ∈ 𝒜 (e j)) (hJ_span : J = Ideal.span (Set.range h))
    {P : Ideal R} (hP : P ∈ I.asymptoticAssociatedPrimes) :
    ∃ (j : Fin s) (b : ℤ) (N : ℕ), ∀ n ≥ N,
      (vInvariant 𝒜 (I ^ n) P : ℤ) = (e j : ℤ) * n + b := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  exact remark_reduction_of_noetherian hI_ne hI_hom hred hh hJ_span hP

/-- Remark 1.3 (leading-coefficient uniqueness, standing-hypothesis form): if $J$ is a homogeneous
reduction of $I$ generated in degrees $e_1, \dots, e_s$, then the leading coefficient of the
eventually linear function $n \mapsto v_P(I^n)$ equals $e_j$ for some $j$. -/
theorem remark_reduction_leadingCoeff
    {K R : Type*} [CommRing K] [IsNoetherianRing K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R] {𝒜 : ℕ → Submodule K R} [GradedAlgebra 𝒜]
    {I : Ideal R} (hI_ne : I ≠ ⊥) (hI_hom : I.IsHomogeneous 𝒜)
    {J : Ideal R} (hred : J.IsReductionOn I R)
    {s : ℕ} {h : Fin s → R} {e : Fin s → ℕ}
    (hh : ∀ j, h j ∈ 𝒜 (e j)) (hJ_span : J = Ideal.span (Set.range h))
    {P : Ideal R} (hP : P ∈ I.asymptoticAssociatedPrimes)
    {a b : ℤ} {N : ℕ} (hlin : ∀ n ≥ N, (vInvariant 𝒜 (I ^ n) P : ℤ) = a * n + b) :
    ∃ j : Fin s, a = (e j : ℤ) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  exact remark_reduction_leadingCoeff_of_noetherian hI_ne hI_hom hred hh hJ_span hP hlin

end Papers.arxiv_2401_00022
