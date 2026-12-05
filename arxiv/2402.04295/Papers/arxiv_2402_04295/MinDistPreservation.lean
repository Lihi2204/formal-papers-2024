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

public import Papers.arxiv_2402_04295.MultiplyingDimension

/-!
# Section 4: Minimum Distance Preservation for Multiplied Codes (Proposition 4.5)

This module formalizes Proposition 4.5 from Section 4 of José Joaquín Bernal, Diana H.
Bueno-Carreño, and Juan Jacobo Simón, *"Constructions of Abelian Codes multiplying dimension of
cyclic codes"* (`arXiv:2402.04295v1`): embedding 1D codewords into row $0$ via `embedRowZero2D`,
showing every row slice of a codeword in $C_n$ belongs to $C$, and proving $d(C_n) = d(C)$ and
the preservation of $sd^*(C) = d(C)$. All results are proved under standard Lean axioms.

## Main declarations

* `minDist1D_le_hammingWeight1D`, `minDist2D_le_hammingWeight2D`.
* `embedRowZero2D`, `sliceRow1D_mem_of_mem_multipliedCode`.
* Proposition 4.5: `minDist2D_multipliedCode_eq_minDist1D`, `exists_multipliedCode_minDist_eq`.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`): Proposition 4.5
  (lines 270–276).

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2402_04295

/-! ### Proposition 4.5: Preservation of minimum distance for $sd^*(C) = d(C)$ -/

section Proposition45

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {n r : ℕ}

theorem minDist1D_le_hammingWeight1D [NeZero r] {C : CyclicIdealCode F r}
    {c : CyclicGroupAlg F r} (hc : c ∈ C) (hc0 : c ≠ 0) :
    minDist1D C ≤ hammingWeight1D c := by
  classical
  rw [minDist1D_def, hammingWeight1D_def]
  exact Set.hammingMinDist_le_hammingNorm (toLinearCode1D C).zero_mem
    (mem_toLinearCode1D_iff.mpr (by rw [ofCoeffVec1D_coeffVec1D]; exact hc))
    (fun h0 ↦ hc0 (by ext i; simpa [coeffVec1D_apply] using congr_fun h0 i))

theorem minDist2D_le_hammingWeight2D [NeZero n] [NeZero r] {C : AbelianCode F n r}
    {c : AbelianGroupAlg F n r} (hc : c ∈ C) (hc0 : c ≠ 0) :
    minDist2D C ≤ hammingWeight2D c := by
  classical
  rw [minDist2D_def, hammingWeight2D_def]
  exact Set.hammingMinDist_le_hammingNorm (toLinearCode2D C).zero_mem
    (mem_toLinearCode2D_iff.mpr (by rw [ofCoeffMatrix2D_coeffMatrix2D]; exact hc))
    (fun h0 ↦ hc0 (by ext p; simpa [coeffMatrix2D_apply] using congr_fun h0 p))

/-- Embedding of a 1D group algebra element $c \in F(r)$ into row $0$ of $F(n, r)$. -/
noncomputable def embedRowZero2D [NeZero n] [NeZero r]
    (c : CyclicGroupAlg F r) : AbelianGroupAlg F n r :=
  ofCoeffMatrix2D (fun p : ZMod n × ZMod r ↦ if p.1 = 0 then c.coeff p.2 else 0)

theorem embedRowZero2D_def [NeZero n] [NeZero r] (c : CyclicGroupAlg F r) :
    embedRowZero2D (n := n) c =
      ofCoeffMatrix2D (fun p : ZMod n × ZMod r ↦ if p.1 = 0 then c.coeff p.2 else 0) := (rfl)

@[simp] theorem coeff_embedRowZero2D [NeZero n] [NeZero r]
    (c : CyclicGroupAlg F r) (p : ZMod n × ZMod r) :
    (embedRowZero2D (n := n) c).coeff p = if p.1 = 0 then c.coeff p.2 else 0 :=
  coeff_ofCoeffMatrix2D _ p

@[simp] theorem sliceRow1D_embedRowZero2D [NeZero n] [NeZero r]
    (c : CyclicGroupAlg F r) (i : ZMod n) :
    sliceRow1D (embedRowZero2D (n := n) c) i = if i = 0 then c else 0 := by
  ext j; by_cases hi : i = 0 <;> simp [hi]

@[simp] theorem embedRowZero2D_eq_zero_iff [NeZero n] [NeZero r] {c : CyclicGroupAlg F r} :
    embedRowZero2D (n := n) c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by ext j; simpa using congr_arg (fun f : AbelianGroupAlg F n r ↦ f.coeff (0, j)) h,
    fun h ↦ by ext p; simp [h]⟩

@[simp] theorem hammingWeight2D_embedRowZero2D [NeZero n] [NeZero r] (c : CyclicGroupAlg F r) :
    hammingWeight2D (embedRowZero2D (n := n) c) = hammingWeight1D c := by
  rw [hammingWeight2D_eq_sum_sliceRow1D, Finset.sum_eq_single (0 : ZMod n)]
  · simp
  · intro i _ hi0; simp [hi0, hammingWeight1D_def]
  · exact fun h ↦ absurd (Finset.mem_univ 0) h

@[simp] theorem evalAtRoot2D_embedRowZero2D [NeZero n] [NeZero r]
    (c : CyclicGroupAlg F r) (αp : L × L) (p : ZMod n × ZMod r) :
    evalAtRoot2D (embedRowZero2D (n := n) c) αp p = evalAtRoot1D c αp.2 p.2 := by
  rw [evalAtRoot2D_def, evalAtRoot1D_def, Fintype.sum_prod_type, Finset.sum_eq_single (0 : ZMod n)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [zmodPow_zero]
  · intro i _ hi0; simp [hi0]
  · exact fun h ↦ absurd (Finset.mem_univ 0) h

theorem embedRowZero2D_mem_multipliedCode [NeZero n] [NeZero r] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot n r αp) {C : CyclicIdealCode F r} {c : CyclicGroupAlg F r}
    (hc : c ∈ C) : embedRowZero2D (n := n) c ∈ multipliedCode F n αp C := by
  rw [multipliedCode_def, mem_codeOfDefiningSet2D_iff hα.fst.pow_eq_one hα.snd.pow_eq_one]
  intro p hp; rw [evalAtRoot2D_embedRowZero2D]
  exact (mem_definingSet1D_iff.mp (mem_multipliedDefiningSet_iff.mp hp)) c hc

variable [Fintype F]

/-- For any $f \in C_n$, every row slice $f_{i, \bullet}$ belongs to $C$. -/
theorem sliceRow1D_mem_of_mem_multipliedCode [NeZero n] [NeZero r] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot n r αp)
    (hcop_n : Nat.Coprime n (Fintype.card F)) (hcop_r : Nat.Coprime r (Fintype.card F))
    {C : CyclicIdealCode F r} {f : AbelianGroupAlg F n r}
    (hf : f ∈ multipliedCode F n αp C) (i : ZMod n) :
    sliceRow1D f i ∈ C := by
  rw [← codeOfDefiningSet1D_definingSet1D hα.snd hcop_r C,
    mem_codeOfDefiningSet1D_iff hα.snd.pow_eq_one]
  intro j hj
  let g : CyclicGroupAlg L n :=
    ofCoeffVec1D (fun x : ZMod n ↦ evalAtRoot1D (sliceRow1D f x) αp.2 j)
  have hg_eval : ∀ k : ZMod n, evalAtRoot1D g αp.1 k = evalAtRoot2D f αp (k, j) := fun k ↦ by
    rw [evalAtRoot1D_def, evalAtRoot2D_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [g, coeff_ofCoeffVec1D, evalAtRoot1D_def, coeff_sliceRow1D,
      Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; ring
  have hg_zero : g = 0 := by
    apply (dftAlgEquiv1D hα.fst (natCast_ne_zero_of_coprime_card (F := F) hcop_n)).injective
    ext k; rw [dftAlgEquiv1D_apply, hg_eval k, map_zero, Pi.zero_apply]
    rw [multipliedCode_def,
      mem_codeOfDefiningSet2D_iff hα.fst.pow_eq_one hα.snd.pow_eq_one] at hf
    exact hf (k, j) (mem_multipliedDefiningSet_iff.mpr hj)
  simpa [g, coeff_ofCoeffVec1D] using congr_arg (fun h : CyclicGroupAlg L n ↦ h.coeff i) hg_zero

/-- The minimum distance of the multiplied-dimension abelian code $C_n$ equals $d(C)$. -/
theorem minDist2D_multipliedCode_eq_minDist1D [NeZero n] [NeZero r] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot n r αp)
    (hcop_n : Nat.Coprime n (Fintype.card F)) (hcop_r : Nat.Coprime r (Fintype.card F))
    {C : CyclicIdealCode F r} (hC : C ≠ ⊥) :
    minDist2D (multipliedCode F n αp C) = minDist1D C := by
  obtain ⟨c, hcC, hc0, hwt_c⟩ := exists_mem_ne_zero_hammingWeight1D_eq_minDist1D hC
  have hembed_mem := embedRowZero2D_mem_multipliedCode (n := n) hα hcC
  have hembed_ne : embedRowZero2D (n := n) c ≠ 0 := by rwa [Ne, embedRowZero2D_eq_zero_iff]
  have hCn_ne : multipliedCode F n αp C ≠ ⊥ := fun hbot ↦
    hembed_ne (by rwa [hbot, Submodule.mem_bot] at hembed_mem)
  obtain ⟨f, hfC, hf0, hwt_f⟩ := exists_mem_ne_zero_hammingWeight2D_eq_minDist2D hCn_ne
  have hex_i : ∃ i : ZMod n, sliceRow1D f i ≠ 0 := by
    by_contra h; push Not at h; apply hf0
    ext ⟨i, j⟩; simpa [coeff_sliceRow1D] using
      congr_arg (fun g : CyclicGroupAlg F r ↦ g.coeff j) (h i)
  rcases hex_i with ⟨i₀, hi₀⟩
  refine le_antisymm ?_ ?_
  · rw [← hwt_c, ← hammingWeight2D_embedRowZero2D (n := n) c]
    exact minDist2D_le_hammingWeight2D hembed_mem hembed_ne
  · rw [← hwt_f, hammingWeight2D_eq_sum_sliceRow1D]
    exact le_trans (minDist1D_le_hammingWeight1D
      (sliceRow1D_mem_of_mem_multipliedCode hα hcop_n hcop_r hfC i₀) hi₀)
      (Finset.single_le_sum (f := fun i : ZMod n ↦ hammingWeight1D (sliceRow1D f i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))

/-- **Proposition 4.5**:
if $\gcd(q, nr) = 1$ and $C$ is a nonzero cyclic code in $\mathbb{F}_q(r)$ with $sd^*(C) = d(C)$,
then there exists $\hat\alpha = (\alpha_1, \alpha_2) \in U_n \times \mathcal{R}(C)$ such that
$d(C_n) = d(C)$ and $sd^*(C_n) = d(C_n)$. -/
theorem exists_multipliedCode_minDist_eq [NeZero n] [NeZero r]
    (hUn : ∃ α₁ : L, IsPrimitiveRoot α₁ n) (hUr : ∃ α₂ : L, IsPrimitiveRoot α₂ r)
    (hcop_n : Nat.Coprime n (Fintype.card F)) (hcop_r : Nat.Coprime r (Fintype.card F))
    {C : CyclicIdealCode F r} (hC : C ≠ ⊥)
    (hsd : strongApparentDistCode1D L C = minDist1D C) :
    ∃ α₁ α₂ : L, IsPrimitiveRoot α₁ n ∧ α₂ ∈ optimizedRoots1D L C ∧
      minDist2D (multipliedCode F n (α₁, α₂) C) = minDist1D C ∧
      strongApparentDistCode2D L (multipliedCode F n (α₁, α₂) C) =
        minDist2D (multipliedCode F n (α₁, α₂) C) := by
  rcases hUn with ⟨α₁, hα₁⟩; rcases optimizedRoots1D_nonempty (L := L) C hUr with ⟨α₂, hα₂⟩
  have hα : IsBivariatePrimitiveRoot n r (α₁, α₂) :=
    (isBivariatePrimitiveRoot_def n r (α₁, α₂)).mpr ⟨hα₁, (mem_optimizedRoots1D_iff.mp hα₂).1⟩
  have hmin := minDist2D_multipliedCode_eq_minDist1D hα hcop_n hcop_r hC
  have hthm := multipliedCode_strongApparentDist_and_finrank hα₁ hα₂ hcop_n hcop_r hC
  exact ⟨α₁, α₂, hα₁, hα₂, hmin, by rw [hthm.2.1, hsd, hmin]⟩

end Proposition45

end Papers.arxiv_2402_04295
