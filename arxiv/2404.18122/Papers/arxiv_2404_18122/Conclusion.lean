module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ashley Clayton, Catherine Reilly, and Nik Ruškuc, "A characterisation of semigroups with only
countably many subdirect products with Z", arXiv:2404.18122 (v1, 2024-04-28),
https://arxiv.org/abs/2404.18122. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.GroupTheory.Semigroup.Brandt
public import Papers.arxiv_2404_18122.RegularDirect
public import Papers.arxiv_2404_18122.NonRegularDirect

/-!
# Main Theorem, Subsemigroup Characterizations, and $\mathbb{N} \times S$ Equivalence

Formalizes the Main Theorem (`\label{thm:main}`) and Section 5 (`\label{co:subs}` and the final
$\mathbb{N} \times S$ vs $\mathbb{Z} \times S$ corollary) of Ashley Clayton, Catherine Reilly, and
Nik Ruškuc, "A characterisation of semigroups with only countably many subdirect products with
$\mathbb{Z}$" (`arXiv:2404.18122v1`).

In particular, to obtain the final comparison with $\mathbb{N} \times S$ (where $\mathbb{N}$
denotes the additive semigroup $\mathbb{N}_+$ of positive integers) under standard Lean axioms
alone, this module also includes a self-contained proof of Clayton–Ruškuc's characterization of when
$\mathbb{N}_+ \times S$ (and $\mathbb{N} \times S$) has only countably many subsemigroups (up to
isomorphism): both are equivalent to $S$ being completely regular (`Semigroup.IsUnionOfGroups S`).

## Main declarations

- `Papers.arxiv_2404_18122.mainTheorem_tfae`,
  `Papers.arxiv_2404_18122.isRegular_iff_countable_isSubdirectProduct`,
  `Papers.arxiv_2404_18122.isRegular_iff_countable_quotient_isSubdirectProduct`: Main Theorem
  (`\label{thm:main}`) characterizing finite semigroups $S$ for which $\mathbb{Z} \times S$ has
  only countably many subdirect products (up to isomorphism).
- `Papers.arxiv_2404_18122.not_countable_quotient_isoSetoid_of_not_isRegular`,
  `Papers.arxiv_2404_18122.not_countable_quotient_isoSetoid_of_not_isUnionOfGroups`,
  `Papers.arxiv_2404_18122.isUnionOfGroups_tfae`,
  `Papers.arxiv_2404_18122.isUnionOfGroups_iff_countable_subsemigroup`,
  `Papers.arxiv_2404_18122.isUnionOfGroups_iff_countable_quotient_isoSetoid`:
  Corollary `\label{co:subs}` characterizing finite semigroups $S$ for which $\mathbb{Z} \times S$
  has only countably many subsemigroups (up to isomorphism).
- `Papers.arxiv_2404_18122.isUnionOfGroups_pnat_tfae`,
  `Papers.arxiv_2404_18122.isUnionOfGroups_nat_tfae`,
  `Papers.arxiv_2404_18122.countable_quotient_isoSetoid_pnat_iff_int`,
  `Papers.arxiv_2404_18122.countable_quotient_isoSetoid_nat_iff_int`:
  self-contained characterization for $\mathbb{N}_+ \times S$ (and $\mathbb{N} \times S$) and the
  final comparison corollary between $\mathbb{N} \times S$ and $\mathbb{Z} \times S$.
- `Papers.arxiv_2404_18122.brandt_unit_fin2_regular_noncompletely_regular_witness`,
  `Papers.arxiv_2404_18122.zmod_two_completely_regular_witness`,
  `Papers.arxiv_2404_18122.finMonogenic_two_one_nonregular_witness`:
  concrete `[Nontrivial]` separation witnesses across all three regimes (`regular ∧ completely
  regular`, `regular ∧ ¬ completely regular`, and `¬ regular`).

## Source correspondence

- `main.tex` (`arXiv:2404.18122v1`):
  - Main Theorem `\label{thm:main}`: `mainTheorem_tfae`,
    `isRegular_iff_countable_isSubdirectProduct`,
    `isRegular_iff_countable_quotient_isSubdirectProduct`.
  - Section 5 (Conclusion):
    - Corollary `\label{co:subs}`: `isUnionOfGroups_tfae`,
      `isUnionOfGroups_iff_countable_subsemigroup`,
      `isUnionOfGroups_iff_countable_quotient_isoSetoid`.
    - Unlabelled Corollary (`\N \times S` vs `\Z \times S`, lines 688–690):
      `countable_quotient_isoSetoid_pnat_iff_int` (for $\mathbb{N} = \mathbb{N}_+$, matching line
      141 of the source) and `countable_quotient_isoSetoid_nat_iff_int` (for $\mathbb{N}_0$).
-/

@[expose] public section

namespace Papers.arxiv_2404_18122

/-! ### 1. Main Theorem (`thm:main`) -/

section MainTheorem

/-- **Main Theorem**: for a finite semigroup `S`, the following are equivalent:
1. `S` is regular (`Semigroup.IsRegular S`);
2. `Multiplicative ℤ × S` contains only countably many subdirect products;
3. `Multiplicative ℤ × S` contains only countably many subdirect products up to isomorphism. -/
theorem mainTheorem_tfae (S : Type*) [Semigroup S] [Finite S] :
    List.TFAE
      [Semigroup.IsRegular S,
       ({T : Subsemigroup (Multiplicative ℤ × S) | T.IsSubdirectProduct}).Countable,
       Countable (Quotient (Subsemigroup.isoSetoidOn
         {T : Subsemigroup (Multiplicative ℤ × S) | T.IsSubdirectProduct}))] := by
  tfae_have 1 → 2 := fun hS ↦ countable_setOf_isSubdirectProduct_of_isRegular hS
  tfae_have 2 → 3 := fun hcnt ↦ Subsemigroup.countable_quotient_isoSetoidOn_of_countable hcnt
  tfae_have 3 → 1 := by
    intro hq
    by_contra hnonreg
    exact not_countable_quotient_isoSetoidOn_isSubdirectProduct_of_not_isRegular hnonreg hq
  tfae_finish

/-- A finite semigroup `S` is regular if and only if `Multiplicative ℤ × S` has only countably many
subdirect products. -/
theorem isRegular_iff_countable_isSubdirectProduct (S : Type*) [Semigroup S] [Finite S] :
    Semigroup.IsRegular S ↔
      ({T : Subsemigroup (Multiplicative ℤ × S) | T.IsSubdirectProduct}).Countable :=
  (mainTheorem_tfae S).out 1 2

/-- A finite semigroup `S` is regular if and only if `Multiplicative ℤ × S` has only countably many
subdirect products up to isomorphism. -/
theorem isRegular_iff_countable_quotient_isSubdirectProduct (S : Type*) [Semigroup S] [Finite S] :
    Semigroup.IsRegular S ↔
      Countable (Quotient (Subsemigroup.isoSetoidOn
        {T : Subsemigroup (Multiplicative ℤ × S) | T.IsSubdirectProduct})) :=
  (mainTheorem_tfae S).out 1 3

end MainTheorem

/-! ### 2. Subsemigroups of `ℤ × S` and Complete Regularity (`co:subs`) -/

section SubsemigroupsInt

/-- If `S` is a finite non-regular semigroup, then `Multiplicative ℤ × S` has uncountably many
subsemigroups up to isomorphism. -/
theorem not_countable_quotient_isoSetoid_of_not_isRegular {S : Type*} [Semigroup S] [Finite S]
    (hnonreg : ¬ Semigroup.IsRegular S) :
    ¬ Countable (Quotient (Subsemigroup.isoSetoid (Multiplicative ℤ × S))) := by
  intro hcnt
  have hsub : Countable (Quotient (Subsemigroup.isoSetoidOn
      {T : Subsemigroup (Multiplicative ℤ × S) | T.IsSubdirectProduct})) :=
    Subsemigroup.countable_quotient_isoSetoidOn_mono (Set.subset_univ _)
      ((Subsemigroup.quotientIsoSetoidOnUnivEquiv (Multiplicative ℤ × S)).countable_iff.mpr hcnt)
  exact not_countable_quotient_isoSetoidOn_isSubdirectProduct_of_not_isRegular hnonreg hsub

/-- If `S` is a finite semigroup that is not completely regular (`¬ Semigroup.IsUnionOfGroups S`),
then `Multiplicative ℤ × S` has uncountably many subsemigroups up to isomorphism. -/
theorem not_countable_quotient_isoSetoid_of_not_isUnionOfGroups {S : Type*} [Semigroup S]
    [Finite S] (hnot : ¬ Semigroup.IsUnionOfGroups S) :
    ¬ Countable (Quotient (Subsemigroup.isoSetoid (Multiplicative ℤ × S))) := by
  have hex : ∃ s : S, ¬ Semigroup.MemSubgroup s := by
    rw [Semigroup.isUnionOfGroups_iff] at hnot
    push Not at hnot
    exact hnot
  obtain ⟨s, hs⟩ := hex
  let T : Subsemigroup S := Subsemigroup.closure ({s} : Set S)
  have hT_nonreg : ¬ Semigroup.IsRegular T := by
    rwa [Semigroup.isRegular_closure_singleton_iff_memSubgroup_of_finite s]
  let incl : Multiplicative ℤ × ↥T →ₙ* Multiplicative ℤ × S :=
    { toFun := fun p ↦ (p.1, p.2.1)
      map_mul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective incl := by
    rintro ⟨a₁, ⟨x₁, hx₁⟩⟩ ⟨a₂, ⟨x₂, hx₂⟩⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    rfl
  exact Subsemigroup.not_countable_quotient_isoSetoid_of_injective incl hinj
    (not_countable_quotient_isoSetoid_of_not_isRegular hT_nonreg)

/-- **Subsemigroup characterization**: for a finite semigroup `S`, the following are equivalent:
1. `S` is completely regular (`Semigroup.IsUnionOfGroups S`);
2. `Multiplicative ℤ × S` contains only countably many subsemigroups;
3. `Multiplicative ℤ × S` contains only countably many subsemigroups up to isomorphism. -/
theorem isUnionOfGroups_tfae (S : Type*) [Semigroup S] [Finite S] :
    List.TFAE
      [Semigroup.IsUnionOfGroups S,
       Countable (Subsemigroup (Multiplicative ℤ × S)),
       Countable (Quotient (Subsemigroup.isoSetoid (Multiplicative ℤ × S)))] := by
  tfae_have 1 → 2 := fun hS ↦ countable_subsemigroup_of_isUnionOfGroups hS
  tfae_have 2 → 3 := fun hcnt ↦ @Subsemigroup.countable_quotient_isoSetoid_of_countable _ _ hcnt
  tfae_have 3 → 1 := by
    intro hq
    by_contra hnot
    exact not_countable_quotient_isoSetoid_of_not_isUnionOfGroups hnot hq
  tfae_finish

/-- A finite semigroup `S` is completely regular if and only if `Multiplicative ℤ × S` contains only
countably many subsemigroups. -/
theorem isUnionOfGroups_iff_countable_subsemigroup (S : Type*) [Semigroup S] [Finite S] :
    Semigroup.IsUnionOfGroups S ↔ Countable (Subsemigroup (Multiplicative ℤ × S)) :=
  (isUnionOfGroups_tfae S).out 1 2

/-- A finite semigroup `S` is completely regular if and only if `Multiplicative ℤ × S` contains only
countably many subsemigroups up to isomorphism. -/
theorem isUnionOfGroups_iff_countable_quotient_isoSetoid (S : Type*) [Semigroup S] [Finite S] :
    Semigroup.IsUnionOfGroups S ↔
      Countable (Quotient (Subsemigroup.isoSetoid (Multiplicative ℤ × S))) :=
  (isUnionOfGroups_tfae S).out 1 3

end SubsemigroupsInt

/-! ### 3. Comparison with `ℕ_+ × S` and `ℕ × S` -/

section SubsemigroupsNat

private lemma subsemigroup_map_injective {M N : Type*} [Mul M] [Mul N]
    (g : M →ₙ* N) (hg : Function.Injective g) :
    Function.Injective (Subsemigroup.map g) := by
  intro U V hUV
  ext x
  have hmem : g x ∈ U.map g ↔ g x ∈ V.map g := by rw [hUV]
  simp only [Subsemigroup.mem_map] at hmem
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := hmem.mp ⟨x, hx, rfl⟩
    exact hg hyx ▸ hy
  · intro hx
    obtain ⟨y, hy, hyx⟩ := hmem.mpr ⟨x, hx, rfl⟩
    exact hg hyx ▸ hy

private inductive IsProdOfLen {U : Type*} [Mul U] : ℕ → U → Prop
  | one (x : U) : IsProdOfLen 1 x
  | mul {n : ℕ} {x y : U} : IsProdOfLen n x → IsProdOfLen (n + 1) (x * y)

private lemma exists_mul_of_isProdOfLen_two {U : Type*} [Mul U] {p : U}
    (h : IsProdOfLen 2 p) : ∃ x y : U, p = x * y := by
  cases h with
  | @mul _ x y _ => exact ⟨x, y, rfl⟩

private lemma isProdOfLen_map {U V : Type*} [Mul U] [Mul V] (φ : U ≃* V) :
    ∀ {n : ℕ} {x : U}, IsProdOfLen n x → IsProdOfLen n (φ x) := by
  intro n x hx
  induction hx with
  | one a => exact IsProdOfLen.one (φ a)
  | mul _ ih =>
    rw [map_mul]
    exact IsProdOfLen.mul ih

private lemma isProdOfLen_mulEquiv_iff {U V : Type*} [Mul U] [Mul V] (φ : U ≃* V)
    {n : ℕ} {x : U} : IsProdOfLen n (φ x) ↔ IsProdOfLen n x :=
  ⟨fun h ↦ by simpa only [φ.symm_apply_apply] using isProdOfLen_map φ.symm h,
   fun h ↦ isProdOfLen_map φ h⟩

private def recoveredSet (U : Type*) [Mul U] : Set ℕ :=
  {n : ℕ | 2 ≤ n ∧ ∃ p : U, ¬ IsProdOfLen 2 p ∧
    IsProdOfLen (2 * n) (p * p) ∧ ¬ IsProdOfLen (2 * n + 1) (p * p)}

private lemma recoveredSet_eq_of_mulEquiv {U V : Type*} [Mul U] [Mul V] (φ : U ≃* V) :
    recoveredSet U = recoveredSet V := by
  ext n
  simp only [recoveredSet, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p, hp2, h2n, h2n1⟩ ↦ ?_, fun ⟨q, hq2, h2n, h2n1⟩ ↦ ?_⟩
  · refine ⟨φ p, fun h ↦ hp2 ((isProdOfLen_mulEquiv_iff φ).mp h), ?_, fun h ↦ ?_⟩
    · rw [← map_mul]
      exact (isProdOfLen_mulEquiv_iff φ).mpr h2n
    · rw [← map_mul] at h
      exact h2n1 ((isProdOfLen_mulEquiv_iff φ).mp h)
  · refine ⟨φ.symm q, fun h ↦ hq2 ((isProdOfLen_mulEquiv_iff φ.symm).mp h), ?_, fun h ↦ ?_⟩
    · rw [← map_mul]
      exact (isProdOfLen_mulEquiv_iff φ.symm).mpr h2n
    · rw [← map_mul] at h
      exact h2n1 ((isProdOfLen_mulEquiv_iff φ.symm).mp h)

private def pnatNonregSub {S : Type*} [Semigroup S] (K_elem : S) (I : Set S)
    (hKK : K_elem * K_elem ∈ I) (hKI : ∀ y ∈ I, K_elem * y ∈ I)
    (hIK : ∀ y ∈ I, y * K_elem ∈ I) (hII : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I)
    (M : Set ℕ) : Subsemigroup (Multiplicative ℕ+ × S) where
  carrier := {p : Multiplicative ℕ+ × S |
    (((Multiplicative.toAdd p.1 : ℕ+) : ℕ) ∈ M ∧ p.2 = K_elem) ∨ p.2 ∈ I}
  mul_mem' {a b} ha hb := by
    refine Or.inr ?_
    rcases ha with ⟨_, haK⟩ | haI <;> rcases hb with ⟨_, hbK⟩ | hbI
    · exact show a.2 * b.2 ∈ I by rw [haK, hbK]; exact hKK
    · exact show a.2 * b.2 ∈ I by rw [haK]; exact hKI b.2 hbI
    · exact show a.2 * b.2 ∈ I by rw [hbK]; exact hIK a.2 haI
    · exact show a.2 * b.2 ∈ I from hII a.2 haI b.2 hbI

private lemma pnatNonregSub_prod_snd_mem {S : Type*} [Semigroup S] {K_elem : S} {I : Set S}
    {hKK : K_elem * K_elem ∈ I} {hKI : ∀ y ∈ I, K_elem * y ∈ I}
    {hIK : ∀ y ∈ I, y * K_elem ∈ I} {hII : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I}
    {M : Set ℕ} (p q : ↥(pnatNonregSub K_elem I hKK hKI hIK hII M)) :
    (p * q).1.2 ∈ I := by
  rcases p.2 with ⟨_, hpK⟩ | hpI <;> rcases q.2 with ⟨_, hqK⟩ | hqI
  · exact show p.1.2 * q.1.2 ∈ I by rw [hpK, hqK]; exact hKK
  · exact show p.1.2 * q.1.2 ∈ I by rw [hpK]; exact hKI q.1.2 hqI
  · exact show p.1.2 * q.1.2 ∈ I by rw [hqK]; exact hIK p.1.2 hpI
  · exact show p.1.2 * q.1.2 ∈ I from hII p.1.2 hpI q.1.2 hqI

private lemma isProdOfLen_le_fst {S : Type*} [Semigroup S] {K_elem : S} {I : Set S}
    {hKK : K_elem * K_elem ∈ I} {hKI : ∀ y ∈ I, K_elem * y ∈ I}
    {hIK : ∀ y ∈ I, y * K_elem ∈ I} {hII : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I}
    {M : Set ℕ} {n : ℕ} {p : ↥(pnatNonregSub K_elem I hKK hKI hIK hII M)}
    (hp : IsProdOfLen n p) : n ≤ ((Multiplicative.toAdd p.1.1 : ℕ+) : ℕ) := by
  induction hp with
  | one x => exact (Multiplicative.toAdd x.1.1).pos
  | @mul k x y _ ih =>
    have hy : 1 ≤ ((Multiplicative.toAdd y.1.1 : ℕ+) : ℕ) := (Multiplicative.toAdd y.1.1).pos
    have hadd : ((Multiplicative.toAdd (x * y).1.1 : ℕ+) : ℕ) =
        ((Multiplicative.toAdd x.1.1 : ℕ+) : ℕ) + ((Multiplicative.toAdd y.1.1 : ℕ+) : ℕ) := by
      change ((Multiplicative.toAdd (x.1.1 * y.1.1) : ℕ+) : ℕ) = _
      rw [toAdd_mul, PNat.add_coe]
    omega

private lemma isProdOfLen_of_mem_ideal {S : Type*} [Semigroup S] {K_elem e : S} {I : Set S}
    {hKK : K_elem * K_elem ∈ I} {hKI : ∀ y ∈ I, K_elem * y ∈ I}
    {hIK : ∀ y ∈ I, y * K_elem ∈ I} {hII : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I}
    (heI : e ∈ I) (he_mul : ∀ y ∈ I, e * y = y) {M : Set ℕ} :
    ∀ a : ℕ, 1 ≤ a → ∀ q : ↥(pnatNonregSub K_elem I hKK hKI hIK hII M),
      q.1.2 ∈ I → a ≤ ((Multiplicative.toAdd q.1.1 : ℕ+) : ℕ) → IsProdOfLen a q := by
  intro a ha
  induction a with
  | zero => omega
  | succ b ih =>
    intro q hqI hle
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · exact IsProdOfLen.one q
    · let k : ℕ := ((Multiplicative.toAdd q.1.1 : ℕ+) : ℕ)
      have hk_ge : 2 ≤ k := by omega
      let km1 : ℕ+ := ⟨k - 1, by omega⟩
      let q₁ : ↥(pnatNonregSub K_elem I hKK hKI hIK hII M) :=
        ⟨(Multiplicative.ofAdd km1, e), Or.inr heI⟩
      let q₂ : ↥(pnatNonregSub K_elem I hKK hKI hIK hII M) :=
        ⟨(Multiplicative.ofAdd (1 : ℕ+), q.1.2), Or.inr hqI⟩
      have hq_eq : q = q₁ * q₂ := by
        apply Subtype.ext
        apply Prod.ext
        · change q.1.1 = Multiplicative.ofAdd km1 * Multiplicative.ofAdd (1 : ℕ+)
          rw [← ofAdd_add]
          apply Multiplicative.toAdd.injective
          rw [toAdd_ofAdd]
          apply PNat.eq
          rw [PNat.add_coe, PNat.one_coe]
          change k = (k - 1) + 1
          omega
        · exact (he_mul q.1.2 hqI).symm
      rw [hq_eq]
      refine IsProdOfLen.mul (ih hb_pos q₁ heI ?_)
      change b ≤ k - 1
      omega

private lemma recoveredSet_pnatNonregSub {S : Type*} [Semigroup S] {K_elem e : S} {I : Set S}
    (hK_not_mem_I : K_elem ∉ I) (heI : e ∈ I) (he_mul : ∀ y ∈ I, e * y = y)
    {hKK : K_elem * K_elem ∈ I} {hKI : ∀ y ∈ I, K_elem * y ∈ I}
    {hIK : ∀ y ∈ I, y * K_elem ∈ I} {hII : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I}
    {M : Set ℕ} (hM : ∀ m ∈ M, 2 ≤ m) :
    recoveredSet ↥(pnatNonregSub K_elem I hKK hKI hIK hII M) = M := by
  let Q := pnatNonregSub K_elem I hKK hKI hIK hII M
  ext n
  constructor
  · rintro ⟨hn2, p, hp2, h2n, h2n1⟩
    rcases p.2 with ⟨hmM, hpK⟩ | hpI
    · let m : ℕ := ((Multiplicative.toAdd p.1.1 : ℕ+) : ℕ)
      have hppI : (p * p).1.2 ∈ I := pnatNonregSub_prod_snd_mem p p
      have hpp_fst : ((Multiplicative.toAdd (p * p).1.1 : ℕ+) : ℕ) = 2 * m := by
        change ((Multiplicative.toAdd (p.1.1 * p.1.1) : ℕ+) : ℕ) = 2 * m
        rw [toAdd_mul, PNat.add_coe]
        omega
      have hle : 2 * n ≤ 2 * m := (isProdOfLen_le_fst h2n).trans_eq hpp_fst
      have hn_lt : ¬ n < m := by
        intro hlt
        have hle1 : 2 * n + 1 ≤ ((Multiplicative.toAdd (p * p).1.1 : ℕ+) : ℕ) := by omega
        exact h2n1 (isProdOfLen_of_mem_ideal heI he_mul (2 * n + 1) (by omega) (p * p) hppI hle1)
      have hnm : n = m := by omega
      exact hnm ▸ hmM
    · exfalso
      let k : ℕ := ((Multiplicative.toAdd p.1.1 : ℕ+) : ℕ)
      by_cases hk2 : 2 ≤ k
      · exact hp2 (isProdOfLen_of_mem_ideal heI he_mul 2 (by omega) p hpI hk2)
      · have hk1 : k = 1 := by
          have hkpos := (Multiplicative.toAdd p.1.1).pos
          omega
        have hpp_fst : ((Multiplicative.toAdd (p * p).1.1 : ℕ+) : ℕ) = 2 := by
          change ((Multiplicative.toAdd (p.1.1 * p.1.1) : ℕ+) : ℕ) = 2
          rw [toAdd_mul, PNat.add_coe]
          change k + k = 2
          omega
        have hle : 2 * n ≤ 2 := (isProdOfLen_le_fst h2n).trans_eq hpp_fst
        omega
  · intro hnM
    have hn2 : 2 ≤ n := hM n hnM
    let np : ℕ+ := ⟨n, by omega⟩
    let p : ↥Q := ⟨(Multiplicative.ofAdd np, K_elem),
      Or.inl ⟨by simpa only [toAdd_ofAdd], rfl⟩⟩
    refine ⟨hn2, p, ?_, ?_, ?_⟩
    · intro hp2
      obtain ⟨x, y, hxy⟩ := exists_mul_of_isProdOfLen_two hp2
      have hmem : p.1.2 ∈ I := by
        have hval := congrArg (fun r : ↥Q ↦ r.1.2) hxy
        exact hval ▸ pnatNonregSub_prod_snd_mem x y
      exact hK_not_mem_I hmem
    · have hppI : (p * p).1.2 ∈ I := pnatNonregSub_prod_snd_mem p p
      have hpp_fst : ((Multiplicative.toAdd (p * p).1.1 : ℕ+) : ℕ) = 2 * n := by
        change ((Multiplicative.toAdd (p.1.1 * p.1.1) : ℕ+) : ℕ) = 2 * n
        rw [toAdd_mul, PNat.add_coe]
        change n + n = 2 * n
        omega
      exact isProdOfLen_of_mem_ideal heI he_mul (2 * n) (by omega) (p * p) hppI (by omega)
    · intro h2n1
      have hle := isProdOfLen_le_fst h2n1
      have hpp_fst : ((Multiplicative.toAdd (p * p).1.1 : ℕ+) : ℕ) = 2 * n := by
        change ((Multiplicative.toAdd (p.1.1 * p.1.1) : ℕ+) : ℕ) = 2 * n
        rw [toAdd_mul, PNat.add_coe]
        change n + n = 2 * n
        omega
      omega

/-- If `S` is a finite semigroup that is not completely regular (`¬ Semigroup.IsUnionOfGroups S`),
then `Multiplicative ℕ+ × S` contains uncountably many subsemigroups up to isomorphism. -/
theorem not_countable_quotient_isoSetoid_pnat_of_not_isUnionOfGroups {S : Type*} [Semigroup S]
    [Finite S] (hnot : ¬ Semigroup.IsUnionOfGroups S) :
    ¬ Countable (Quotient (Subsemigroup.isoSetoid (Multiplicative ℕ+ × S))) := by
  have hex : ∃ s : S, ¬ Semigroup.MemSubgroup s := by
    rw [Semigroup.isUnionOfGroups_iff] at hnot
    push Not at hnot
    exact hnot
  obtain ⟨s, hs⟩ := hex
  obtain ⟨m₀, r, hm₀⟩ :=
    Semigroup.exists_hasIndexPeriod_iff_finite_closure_singleton.mpr
      ((Semigroup.IsPeriodic.of_finite S) s)
  have hm₀_ne_one : m₀ ≠ 1 := fun h1 ↦ hs (hm₀.memSubgroup_iff_index_eq_one.mpr h1)
  have hm₀_ge_two : 2 ≤ (m₀ : ℕ) := by
    have hpos := m₀.pos
    have hne : (m₀ : ℕ) ≠ 1 := fun h ↦ hm₀_ne_one (PNat.eq h)
    omega
  let mPrev : ℕ+ := ⟨(m₀ : ℕ) - 1, by omega⟩
  let K_elem : S := Semigroup.ppow s mPrev
  let I : Set S := {y : S | ∃ k : ℕ+, m₀ ≤ k ∧ y = Semigroup.ppow s k}
  have hK_not_mem_I : K_elem ∉ I := by
    rintro ⟨k, hk, hEq⟩
    have hkk : Semigroup.ppow s (k + r) = Semigroup.ppow s k := by
      simpa only [one_mul] using Semigroup.ppow_add_mul_eq_of_le hm₀.1 hk 1
    have hkr_gt : (mPrev : ℕ) < (k : ℕ) + (r : ℕ) := by
      have hk_nat : (m₀ : ℕ) ≤ (k : ℕ) := hk
      have hr_pos := r.pos
      change (m₀ : ℕ) - 1 < (k : ℕ) + (r : ℕ)
      omega
    let r' : ℕ+ := ⟨(k : ℕ) + (r : ℕ) - (mPrev : ℕ), Nat.sub_pos_of_lt hkr_gt⟩
    have hsum : mPrev + r' = k + r := PNat.eq (by
      change (mPrev : ℕ) + ((k : ℕ) + (r : ℕ) - (mPrev : ℕ)) = (k : ℕ) + (r : ℕ)
      omega)
    have hpow : Semigroup.ppow s mPrev = Semigroup.ppow s (mPrev + r') := by
      rw [hsum, hkk]
      exact hEq
    have hm_le := hm₀.2.1 mPrev r' hpow
    have hm_nat : (m₀ : ℕ) ≤ (mPrev : ℕ) := hm_le
    change (m₀ : ℕ) ≤ (m₀ : ℕ) - 1 at hm_nat
    omega
  have hKK : K_elem * K_elem ∈ I := by
    refine ⟨mPrev + mPrev, (PNat.coe_le_coe _ _).mp ?_, ?_⟩
    · rw [PNat.add_coe]
      change (m₀ : ℕ) ≤ ((m₀ : ℕ) - 1) + ((m₀ : ℕ) - 1)
      omega
    · exact (Semigroup.ppow_add s mPrev mPrev).symm
  have hKI : ∀ y ∈ I, K_elem * y ∈ I := by
    rintro y ⟨k, hk, rfl⟩
    refine ⟨mPrev + k, (PNat.coe_le_coe _ _).mp ?_, (Semigroup.ppow_add s mPrev k).symm⟩
    have hk_nat : (m₀ : ℕ) ≤ (k : ℕ) := hk
    rw [PNat.add_coe]
    omega
  have hIK : ∀ y ∈ I, y * K_elem ∈ I := by
    rintro y ⟨k, hk, rfl⟩
    refine ⟨k + mPrev, (PNat.coe_le_coe _ _).mp ?_, (Semigroup.ppow_add s k mPrev).symm⟩
    have hk_nat : (m₀ : ℕ) ≤ (k : ℕ) := hk
    rw [PNat.add_coe]
    omega
  obtain ⟨e, heI, _, hid, hII, _⟩ := hm₀.isSubgroupSet_ge
  let M : Set ℕ → Set ℕ := fun A ↦ {n : ℕ | ∃ a ∈ A, n = a + 2}
  have hM_ge : ∀ A : Set ℕ, ∀ m ∈ M A, 2 ≤ m := by
    rintro A m ⟨a, -, rfl⟩
    omega
  have hM_inj : Function.Injective M := by
    intro A₁ A₂ hA
    ext a
    have hmem : a + 2 ∈ M A₁ ↔ a + 2 ∈ M A₂ := by rw [hA]
    have hiff : ∀ A : Set ℕ, a + 2 ∈ M A ↔ a ∈ A := fun A ↦
      ⟨fun ⟨b, hb, hab⟩ ↦ (by omega : b = a) ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
    rwa [hiff A₁, hiff A₂] at hmem
  have hUnc : Uncountable (Set ℕ) := not_countable_iff.mp fun hcnt ↦ by
    obtain ⟨f, hf⟩ := exists_injective_nat (Set ℕ)
    exact Function.cantor_injective f hf
  exact @Subsemigroup.not_countable_quotient_isoSetoid_of_iso_imp_eq
    (Multiplicative ℕ+ × S) (Set ℕ) _ hUnc
    (fun A ↦ pnatNonregSub K_elem I hKK hKI hIK hII (M A))
    (fun A₁ A₂ ⟨φ⟩ ↦ by
      have hid1 : ∀ y ∈ I, e * y = y := fun y hy ↦ (hid y hy).1
      have hrec1 := recoveredSet_pnatNonregSub hK_not_mem_I heI hid1
        (hKK := hKK) (hKI := hKI) (hIK := hIK) (hII := hII) (hM_ge A₁)
      have hrec2 := recoveredSet_pnatNonregSub hK_not_mem_I heI hid1
        (hKK := hKK) (hKI := hKI) (hIK := hIK) (hII := hII) (hM_ge A₂)
      exact hM_inj (hrec1.symm.trans ((recoveredSet_eq_of_mulEquiv φ).trans hrec2)))

/-- If `S` is a finite completely regular semigroup (`Semigroup.IsUnionOfGroups S`), then
`Multiplicative ℕ+ × S` contains only countably many subsemigroups. -/
theorem countable_subsemigroup_pnat_of_isUnionOfGroups {S : Type*} [Semigroup S] [Finite S]
    (hS : Semigroup.IsUnionOfGroups S) :
    Countable (Subsemigroup (Multiplicative ℕ+ × S)) := by
  have hcnt_int : Countable (Subsemigroup (Multiplicative ℤ × S)) :=
    countable_subsemigroup_of_isUnionOfGroups hS
  let g : Multiplicative ℕ+ × S →ₙ* Multiplicative ℤ × S :=
    { toFun := fun p ↦ (Multiplicative.ofAdd (((Multiplicative.toAdd p.1 : ℕ+) : ℕ) : ℤ), p.2)
      map_mul' := fun a b ↦ Prod.ext (by
        change Multiplicative.ofAdd (((Multiplicative.toAdd (a.1 * b.1) : ℕ+) : ℕ) : ℤ) =
          Multiplicative.ofAdd (((Multiplicative.toAdd a.1 : ℕ+) : ℕ) : ℤ) *
            Multiplicative.ofAdd (((Multiplicative.toAdd b.1 : ℕ+) : ℕ) : ℤ)
        rw [toAdd_mul, PNat.add_coe, Nat.cast_add, ofAdd_add]) rfl }
  have hg : Function.Injective g := by
    rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ h
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h
    have h1' : (((Multiplicative.toAdd a₁ : ℕ+) : ℕ) : ℤ) =
        (((Multiplicative.toAdd a₂ : ℕ+) : ℕ) : ℤ) :=
      Multiplicative.ofAdd.injective h1
    exact Prod.ext (Multiplicative.toAdd.injective (PNat.eq (Int.ofNat.inj h1'))) rfl
  exact (subsemigroup_map_injective g hg).countable

/-- **Positive-integer product characterization**: for a finite semigroup `S`, the following are
equivalent:
1. `S` is completely regular (`Semigroup.IsUnionOfGroups S`);
2. `Multiplicative ℕ+ × S` contains only countably many subsemigroups;
3. `Multiplicative ℕ+ × S` contains only countably many subsemigroups up to isomorphism. -/
theorem isUnionOfGroups_pnat_tfae (S : Type*) [Semigroup S] [Finite S] :
    List.TFAE
      [Semigroup.IsUnionOfGroups S,
       Countable (Subsemigroup (Multiplicative ℕ+ × S)),
       Countable (Quotient (Subsemigroup.isoSetoid (Multiplicative ℕ+ × S)))] := by
  tfae_have 1 → 2 := fun hS ↦ countable_subsemigroup_pnat_of_isUnionOfGroups hS
  tfae_have 2 → 3 := fun hcnt ↦ @Subsemigroup.countable_quotient_isoSetoid_of_countable _ _ hcnt
  tfae_have 3 → 1 := by
    intro hq
    by_contra hnot
    exact not_countable_quotient_isoSetoid_pnat_of_not_isUnionOfGroups hnot hq
  tfae_finish

/-- **Nonnegative-integer product characterization**: for a finite semigroup `S`, the following are
equivalent:
1. `S` is completely regular (`Semigroup.IsUnionOfGroups S`);
2. `Multiplicative ℕ × S` contains only countably many subsemigroups;
3. `Multiplicative ℕ × S` contains only countably many subsemigroups up to isomorphism. -/
theorem isUnionOfGroups_nat_tfae (S : Type*) [Semigroup S] [Finite S] :
    List.TFAE
      [Semigroup.IsUnionOfGroups S,
       Countable (Subsemigroup (Multiplicative ℕ × S)),
       Countable (Quotient (Subsemigroup.isoSetoid (Multiplicative ℕ × S)))] := by
  tfae_have 1 → 2 := fun hS ↦ by
    have hcnt_int : Countable (Subsemigroup (Multiplicative ℤ × S)) :=
      countable_subsemigroup_of_isUnionOfGroups hS
    let g : Multiplicative ℕ × S →ₙ* Multiplicative ℤ × S :=
      { toFun := fun p ↦ (Multiplicative.ofAdd ((Multiplicative.toAdd p.1 : ℕ) : ℤ), p.2)
        map_mul' := fun a b ↦ Prod.ext (by
          change Multiplicative.ofAdd ((Multiplicative.toAdd (a.1 * b.1) : ℕ) : ℤ) =
            Multiplicative.ofAdd ((Multiplicative.toAdd a.1 : ℕ) : ℤ) *
              Multiplicative.ofAdd ((Multiplicative.toAdd b.1 : ℕ) : ℤ)
          rw [toAdd_mul, Nat.cast_add, ofAdd_add]) rfl }
    have hg : Function.Injective g := by
      rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ h
      obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h
      exact Prod.ext
        (Multiplicative.toAdd.injective (Int.ofNat.inj (Multiplicative.ofAdd.injective h1))) rfl
    exact (subsemigroup_map_injective g hg).countable
  tfae_have 2 → 3 := fun hcnt ↦ @Subsemigroup.countable_quotient_isoSetoid_of_countable _ _ hcnt
  tfae_have 3 → 1 := by
    intro hq
    by_contra hnot
    let g : Multiplicative ℕ+ × S →ₙ* Multiplicative ℕ × S :=
      { toFun := fun p ↦ (Multiplicative.ofAdd ((Multiplicative.toAdd p.1 : ℕ+) : ℕ), p.2)
        map_mul' := fun a b ↦ Prod.ext (by
          change Multiplicative.ofAdd ((Multiplicative.toAdd (a.1 * b.1) : ℕ+) : ℕ) =
            Multiplicative.ofAdd ((Multiplicative.toAdd a.1 : ℕ+) : ℕ) *
              Multiplicative.ofAdd ((Multiplicative.toAdd b.1 : ℕ+) : ℕ)
          rw [toAdd_mul, PNat.add_coe, ofAdd_add]) rfl }
    have hg : Function.Injective g := by
      rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ h
      obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h
      exact Prod.ext
        (Multiplicative.toAdd.injective (PNat.eq (Multiplicative.ofAdd.injective h1))) rfl
    exact Subsemigroup.not_countable_quotient_isoSetoid_of_injective g hg
      (not_countable_quotient_isoSetoid_pnat_of_not_isUnionOfGroups hnot) hq
  tfae_finish

/-- **Final comparison corollary (`ℕ_+ × S` vs `ℤ × S`)**: for a finite semigroup `S`,
`Multiplicative ℕ+ × S` has only countably many subsemigroups up to isomorphism if and only if
`Multiplicative ℤ × S` has only countably many subsemigroups up to isomorphism. -/
theorem countable_quotient_isoSetoid_pnat_iff_int (S : Type*) [Semigroup S] [Finite S] :
    Countable (Quotient (Subsemigroup.isoSetoid (Multiplicative ℕ+ × S))) ↔
      Countable (Quotient (Subsemigroup.isoSetoid (Multiplicative ℤ × S))) :=
  ((isUnionOfGroups_pnat_tfae S).out 3 1).trans ((isUnionOfGroups_tfae S).out 1 3)

/-- **Final comparison corollary (`ℕ × S` vs `ℤ × S`)**: for a finite semigroup `S`,
`Multiplicative ℕ × S` has only countably many subsemigroups up to isomorphism if and only if
`Multiplicative ℤ × S` has only countably many subsemigroups up to isomorphism. -/
theorem countable_quotient_isoSetoid_nat_iff_int (S : Type*) [Semigroup S] [Finite S] :
    Countable (Quotient (Subsemigroup.isoSetoid (Multiplicative ℕ × S))) ↔
      Countable (Quotient (Subsemigroup.isoSetoid (Multiplicative ℤ × S))) :=
  ((isUnionOfGroups_nat_tfae S).out 3 1).trans ((isUnionOfGroups_tfae S).out 1 3)

end SubsemigroupsNat

/-! ### 4. Concrete `[Nontrivial]` Witnesses Across Regimes -/

section NontrivialWitnesses

private theorem brandtUnitFin2Finite : Finite (Semigroup.BrandtSemigroup Unit (Fin 2)) :=
  Finite.of_surjective
    (fun o : Option (Fin 2 × Unit × Fin 2) ↦
      match o with
      | none => Semigroup.BrandtSemigroup.zero
      | some (i, u, j) => Semigroup.BrandtSemigroup.mk i u j)
    fun x ↦ by
      cases x with
      | zero => exact ⟨none, rfl⟩
      | mk i u j => exact ⟨some (i, u, j), rfl⟩

/-- Separating witness on the 5-element Brandt semigroup `BrandtSemigroup Unit (Fin 2)`: it is
finite, nontrivial, and regular (`Multiplicative ℤ × S` has only countably many subdirect
products), yet not completely regular (both `Multiplicative ℤ × S` and `Multiplicative ℕ+ × S`
have uncountably many subsemigroups up to isomorphism). -/
theorem brandt_unit_fin2_regular_noncompletely_regular_witness :
    Nontrivial (Semigroup.BrandtSemigroup Unit (Fin 2)) ∧
      Semigroup.IsRegular (Semigroup.BrandtSemigroup Unit (Fin 2)) ∧
      ({T : Subsemigroup (Multiplicative ℤ × Semigroup.BrandtSemigroup Unit (Fin 2)) |
        T.IsSubdirectProduct}).Countable ∧
      ¬ Semigroup.IsUnionOfGroups (Semigroup.BrandtSemigroup Unit (Fin 2)) ∧
      ¬ Countable (Quotient (Subsemigroup.isoSetoid
        (Multiplicative ℤ × Semigroup.BrandtSemigroup Unit (Fin 2)))) ∧
      ¬ Countable (Quotient (Subsemigroup.isoSetoid
        (Multiplicative ℕ+ × Semigroup.BrandtSemigroup Unit (Fin 2)))) := by
  have hfin : Finite (Semigroup.BrandtSemigroup Unit (Fin 2)) := brandtUnitFin2Finite
  have hreg : Semigroup.IsRegular (Semigroup.BrandtSemigroup Unit (Fin 2)) :=
    InverseSemigroup.isRegular (Semigroup.BrandtSemigroup Unit (Fin 2))
  have hnot_cr : ¬ Semigroup.IsUnionOfGroups (Semigroup.BrandtSemigroup Unit (Fin 2)) := by
    intro hU
    let a : Semigroup.BrandtSemigroup Unit (Fin 2) :=
      Semigroup.BrandtSemigroup.mk 0 () 1
    have hmem : Semigroup.MemSubgroup a := hU a
    obtain ⟨r, hr⟩ :=
      (Semigroup.memSubgroup_iff_exists_ppow_succ_eq_of_isPeriodic
        (Semigroup.IsPeriodic.of_finite _) a).mp hmem
    have haa : a * a = 0 := Semigroup.BrandtSemigroup.mk_mul_mk_of_ne (by decide)
    have hppow_ge_two : ∀ n : ℕ+, 2 ≤ (n : ℕ) → Semigroup.ppow a n = 0 := by
      intro n hn
      let km1 : ℕ+ := ⟨(n : ℕ) - 1, by omega⟩
      have hex : n = 1 + km1 := PNat.eq (by
        rw [PNat.add_coe, PNat.one_coe]
        change (n : ℕ) = 1 + ((n : ℕ) - 1)
        omega)
      rw [hex]
      induction km1 using PNat.recOn with
      | one =>
        rw [Semigroup.ppow_add, Semigroup.ppow_one, haa]
      | succ m ih =>
        rw [← add_assoc, Semigroup.ppow_succ, ih, Semigroup.BrandtSemigroup.zero_mul]
    have h0 : Semigroup.ppow a (1 + r) = 0 :=
      hppow_ge_two (1 + r) (by rw [PNat.add_coe, PNat.one_coe]; have := r.pos; omega)
    rw [h0] at hr
    exact Semigroup.BrandtSemigroup.zero_ne_mk 0 () 1 hr
  exact ⟨inferInstance, hreg,
    (isRegular_iff_countable_isSubdirectProduct _).mp hreg,
    hnot_cr,
    mt (isUnionOfGroups_iff_countable_quotient_isoSetoid _).mpr hnot_cr,
    mt ((isUnionOfGroups_pnat_tfae _).out 3 1).mp hnot_cr⟩

/-- Positive witness on `Multiplicative (ZMod 2)`: it is finite, nontrivial, and completely regular,
so `Multiplicative ℤ × S` has countably many subdirect products and subsemigroups, and
`Multiplicative ℕ+ × S` has countably many subsemigroups (up to isomorphism). -/
theorem zmod_two_completely_regular_witness :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      Semigroup.IsRegular (Multiplicative (ZMod 2)) ∧
      Semigroup.IsUnionOfGroups (Multiplicative (ZMod 2)) ∧
      Countable (Quotient (Subsemigroup.isoSetoidOn
        {T : Subsemigroup (Multiplicative ℤ × Multiplicative (ZMod 2)) |
          T.IsSubdirectProduct})) ∧
      Countable (Subsemigroup (Multiplicative ℤ × Multiplicative (ZMod 2))) ∧
      Countable (Quotient (Subsemigroup.isoSetoid
        (Multiplicative ℕ+ × Multiplicative (ZMod 2)))) :=
  ⟨inferInstance,
   Semigroup.Group.isRegular _,
   Semigroup.isUnionOfGroups_multiplicative_zmod_two,
   (isRegular_iff_countable_quotient_isSubdirectProduct _).mp (Semigroup.Group.isRegular _),
   (isUnionOfGroups_iff_countable_subsemigroup _).mp
     Semigroup.isUnionOfGroups_multiplicative_zmod_two,
   ((isUnionOfGroups_pnat_tfae _).out 1 3).mp
     Semigroup.isUnionOfGroups_multiplicative_zmod_two⟩

/-- Negative witness on `Semigroup.FinMonogenic 2 1`: it is finite, nontrivial, and non-regular, so
`Multiplicative ℤ × S` has uncountably many subdirect products up to isomorphism, and both
`Multiplicative ℤ × S` and `Multiplicative ℕ+ × S` have uncountably many subsemigroups up to
isomorphism. -/
theorem finMonogenic_two_one_nonregular_witness :
    Nontrivial (Semigroup.FinMonogenic 2 1) ∧
      ¬ Semigroup.IsRegular (Semigroup.FinMonogenic 2 1) ∧
      ¬ Countable (Quotient (Subsemigroup.isoSetoidOn
        {T : Subsemigroup (Multiplicative ℤ × Semigroup.FinMonogenic 2 1) |
          T.IsSubdirectProduct})) ∧
      ¬ Countable (Quotient (Subsemigroup.isoSetoid
        (Multiplicative ℤ × Semigroup.FinMonogenic 2 1))) ∧
      ¬ Countable (Quotient (Subsemigroup.isoSetoid
        (Multiplicative ℕ+ × Semigroup.FinMonogenic 2 1))) := by
  have hnonreg : ¬ Semigroup.IsRegular (Semigroup.FinMonogenic 2 1) :=
    Semigroup.not_isRegular_finMonogenic_two_one
  have hnot_cr : ¬ Semigroup.IsUnionOfGroups (Semigroup.FinMonogenic 2 1) :=
    fun hU ↦ hnonreg hU.isRegular
  exact ⟨Semigroup.nontrivial_finMonogenic_two_one, hnonreg,
    mt (isRegular_iff_countable_quotient_isSubdirectProduct _).mpr hnonreg,
    mt (isUnionOfGroups_iff_countable_quotient_isoSetoid _).mpr hnot_cr,
    mt ((isUnionOfGroups_pnat_tfae _).out 3 1).mp hnot_cr⟩

end NontrivialWitnesses

end Papers.arxiv_2404_18122
