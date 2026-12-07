module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2404_02244.Entropy.Defs
public import Papers.arxiv_2404_02244.Entropy.RuzsaCalculus
public import Papers.arxiv_2404_02244.Entropy.RuzsaBounds

/-!
# Combinatorial PFR in Bounded Torsion Abelian Groups

Formalization of Appendix B and the deduction of the main combinatorial
theorem (`Theorem \label{mainthm}`) of `arXiv:2404.02244` from the entropic Polynomial
Freiman--Ruzsa theorem (`Theorem \label{main-entropy}`).

## Main declarations
- `Papers.arxiv_2404_02244.iterSumSet`: inductive `k`-fold sumset $k S = S + \cdots + S$.
- `Papers.arxiv_2404_02244.EntropicPFRBoundedTorsion`: uniform-constant statement of
  `Theorem \label{main-entropy}` for bounded-torsion abelian groups.
- `Papers.arxiv_2404_02244.exists_subgroup_le_card_of_torsion`: subgroup subdivision lemma for
  finite torsion-$m$ abelian groups.
- `Papers.arxiv_2404_02244.combinatorialPFRBoundedTorsion_of_entropic` and
  `Papers.arxiv_2404_02244.marton_conjecture_bounded_torsion_of_entropic`: uniform-constant
  Appendix B deduction of `Theorem \label{mainthm}` from `EntropicPFRBoundedTorsion` under
  standard Lean axioms.

## Source correspondence
- `main.tex`: `Theorem \label{mainthm}`,
  `Theorem \label{main-entropy}`, and Appendix B.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section IterSumSet

variable {G : Type*} [AddCommMonoid G]

/-- The `k`-fold iterated sumset $k S = S + \cdots + S$ (with $0 S = \{0\}$). -/
def iterSumSet : ℕ → Set G → Set G
  | 0, _ => {0}
  | k + 1, S => iterSumSet k S + S

@[simp]
theorem iterSumSet_zero (S : Set G) : iterSumSet 0 S = {0} := rfl

@[simp]
theorem iterSumSet_succ (k : ℕ) (S : Set G) : iterSumSet (k + 1) S = iterSumSet k S + S := rfl

/-- The `1`-fold sumset `iterSumSet 1 S` equals `S`. -/
theorem iterSumSet_one (S : Set G) : iterSumSet 1 S = S := by
  simp

/-- If `0 ∈ S`, then `0 ∈ iterSumSet k S` for every `k : ℕ`. -/
theorem zero_mem_iterSumSet {S : Set G} (h0 : (0 : G) ∈ S) : ∀ k : ℕ, (0 : G) ∈ iterSumSet k S
  | 0 => Set.mem_singleton 0
  | k + 1 => ⟨0, zero_mem_iterSumSet h0 k, 0, h0, zero_add 0⟩

/-- If `0 ∈ S` and `k ≤ l`, then `iterSumSet k S ⊆ iterSumSet l S`. -/
theorem iterSumSet_mono_nat {S : Set G} (h0 : (0 : G) ∈ S) {k l : ℕ} (hkl : k ≤ l) :
    iterSumSet k S ⊆ iterSumSet l S := by
  induction hkl with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    intro x hx
    exact ⟨x, ih hx, 0, h0, add_zero x⟩

/-- Monotonicity of `iterSumSet k` in the set argument. -/
theorem iterSumSet_mono {S T : Set G} (hST : S ⊆ T) : ∀ k : ℕ, iterSumSet k S ⊆ iterSumSet k T
  | 0 => Subset.rfl
  | k + 1 => Set.add_subset_add (iterSumSet_mono hST k) hST

end IterSumSet

section IterSumSetGroup

variable {G : Type*} [AddCommGroup G]

/-- Every element of `iterSumSet k (S ∪ -S)` lies in `iterSumSet k S - iterSumSet k S` when
`0 ∈ S`. -/
theorem iterSumSet_union_neg_subset {S : Set G} (h0 : (0 : G) ∈ S) :
    ∀ k : ℕ, iterSumSet k (S ∪ -S) ⊆ iterSumSet k S - iterSumSet k S
  | 0 => by
    intro x hx
    rw [iterSumSet_zero, Set.mem_singleton_iff] at hx
    exact ⟨0, Set.mem_singleton 0, 0, Set.mem_singleton 0, by simp [hx]⟩
  | k + 1 => by
    intro z hz
    rw [iterSumSet_succ] at hz
    obtain ⟨w, hw, y, hy, rfl⟩ := hz
    obtain ⟨u, hu, v, hv, rfl⟩ := iterSumSet_union_neg_subset h0 k hw
    have hk_le : k ≤ k + 1 := Nat.le_succ k
    rcases hy with hyS | hyNeg
    · refine ⟨u + y, ⟨u, hu, y, hyS, rfl⟩, v, iterSumSet_mono_nat h0 hk_le hv, ?_⟩
      dsimp only
      abel_nf
    · rw [Set.mem_neg] at hyNeg
      refine ⟨u, iterSumSet_mono_nat h0 hk_le hu, v + (-y), ⟨v, hv, -y, hyNeg, rfl⟩, ?_⟩
      dsimp only
      abel_nf

/-- Elements of `iterSumSet k ((· - a₀) '' A)` are translates by `- k • a₀` of elements of
`iterSumSet k A`. -/
private lemma iterSumSet_sub_const_subset {A : Set G} (a₀ : G) :
    ∀ (k : ℕ) {x : G}, x ∈ iterSumSet k ((· - a₀) '' A) →
      ∃ u ∈ iterSumSet k A, x = u - k • a₀
  | 0, x, hx => by
    rw [iterSumSet_zero, Set.mem_singleton_iff] at hx
    exact ⟨0, Set.mem_singleton 0, by simp [hx]⟩
  | k + 1, x, hx => by
    rw [iterSumSet_succ] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨u, hu, hy_eq⟩ := iterSumSet_sub_const_subset a₀ k hy
    obtain ⟨a, ha, rfl⟩ := hz
    refine ⟨u + a, ⟨u, hu, a, ha, rfl⟩, ?_⟩
    rw [hy_eq, succ_nsmul]
    abel_nf

/-- Translating a set by `-a₀` (with `a₀ ∈ A`) and taking `iterSumSet k (A₀ ∪ -A₀)` stays inside
`iterSumSet k A - iterSumSet k A`. -/
theorem iterSumSet_translate_union_neg_subset {A : Set G} {a₀ : G} (ha₀ : a₀ ∈ A) (k : ℕ) :
    iterSumSet k (((· - a₀) '' A) ∪ -((· - a₀) '' A)) ⊆
      iterSumSet k A - iterSumSet k A := by
  have h0 : (0 : G) ∈ (· - a₀) '' A := ⟨a₀, ha₀, sub_self a₀⟩
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := iterSumSet_union_neg_subset h0 k hz
  obtain ⟨u, hu, hx_eq⟩ := iterSumSet_sub_const_subset a₀ k hx
  obtain ⟨v, hv, hy_eq⟩ := iterSumSet_sub_const_subset a₀ k hy
  refine ⟨u, hu, v, hv, ?_⟩
  rw [hx_eq, hy_eq]
  abel_nf

end IterSumSetGroup

section EntropicPFRStatement

/-- Uniform-constant statement of `Theorem \label{main-entropy}` (entropic PFR in bounded-torsion
abelian groups): there exist absolute constants `C₁ C₂ C₃ > 0` such that for every abelian group
`G : Type u` of torsion `m ≥ 2` and finitely supported `G`-valued distributions `p, q`, there
exists a finite subgroup `H ≤ G` with `d[p; U_H] ≤ C₁ * m^3 * d[p; q]` and
`d[q; U_H] ≤ C₁ * m^3 * d[p; q]`, such that for every symmetric set `S` containing `0` and the
supports of `p, q`, there exists `ℓ : ℕ` with `H ⊆ iterSumSet ℓ S` and
`(ℓ : ℝ) ≤ C₂ * (2 + m * d[p; q]) ^ (C₃ * m^3 * Real.log m)`. -/
def EntropicPFRBoundedTorsion.{u} : Prop :=
  ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    ∀ {G : Type u} [AddCommGroup G] {m : ℕ},
      2 ≤ m → (∀ g : G, m • g = 0) →
      ∀ (p q : PMF G), IsFinSupp p → IsFinSupp q →
        ∃ (H : AddSubgroup G) (_ : Finite H),
          ruzsaDistPMF p (uniformSubgroupPMF H) ≤ C₁ * (m : ℝ) ^ 3 * ruzsaDistPMF p q ∧
          ruzsaDistPMF q (uniformSubgroupPMF H) ≤ C₁ * (m : ℝ) ^ 3 * ruzsaDistPMF p q ∧
          ∀ {S : Set G}, (0 : G) ∈ S → (∀ x ∈ S, -x ∈ S) →
            (p.support : Set G) ⊆ S → (q.support : Set G) ⊆ S →
            ∃ ℓ : ℕ, (H : Set G) ⊆ iterSumSet ℓ S ∧
              (ℓ : ℝ) ≤
                C₂ * (2 + (m : ℝ) * ruzsaDistPMF p q) ^ (C₃ * (m : ℝ) ^ 3 * Real.log m)

end EntropicPFRStatement

section SubgroupSubdivision

variable {G : Type*} [AddCommGroup G]

/-- Every cyclic subgroup of a torsion-`m` abelian group (`m ≥ 1`) has cardinality at most `m`. -/
private lemma natCard_zmultiples_le_of_torsion {m : ℕ} (hm : 1 ≤ m)
    (htors : ∀ g : G, m • g = 0) (x : G) :
    Nat.card (AddSubgroup.zmultiples x) ≤ m := by
  let f : Fin m → AddSubgroup.zmultiples x :=
    fun i ↦ ⟨(i : ℕ) • x, AddSubgroup.nsmul_mem_zmultiples x (i : ℕ)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨y, k, rfl⟩
    have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
    have hrem_nonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm_pos.ne'
    have hrem_lt : (k % (m : ℤ)).toNat < m := by
      have hlt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hm_pos
      omega
    refine ⟨⟨(k % (m : ℤ)).toNat, hrem_lt⟩, Subtype.ext ?_⟩
    dsimp only [f]
    have hdiv : (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) = k := Int.mul_ediv_add_emod k (m : ℤ)
    have hrem_cast : (((k % (m : ℤ)).toNat : ℕ) : ℤ) = k % (m : ℤ) :=
      Int.toNat_of_nonneg hrem_nonneg
    calc ((k % (m : ℤ)).toNat : ℕ) • x
        = (((k % (m : ℤ)).toNat : ℕ) : ℤ) • x := (natCast_zsmul x _).symm
      _ = (k % (m : ℤ)) • x := by rw [hrem_cast]
      _ = (k / (m : ℤ)) • ((m : ℤ) • x) + (k % (m : ℤ)) • x := by
          rw [natCast_zsmul, htors x, smul_zero, zero_add]
      _ = ((m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ)) • x := by
          rw [add_zsmul, mul_zsmul, zsmul_comm]
      _ = k • x := by rw [hdiv]
  have : Finite (AddSubgroup.zmultiples x) := Finite.of_surjective f hsurj
  let : Fintype (AddSubgroup.zmultiples x) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_surjective f hsurj

/-- Every nontrivial finite torsion-`m` abelian group contains a proper subgroup of index at
most `m`. -/
private lemma exists_proper_addSubgroup_index_le {K : Type*} [AddCommGroup K] [Finite K]
    [Nontrivial K] {m : ℕ} (hm : 1 ≤ m) (htors : ∀ g : K, m • g = 0) :
    ∃ M : AddSubgroup K, Nat.card M < Nat.card K ∧ Nat.card K ≤ m * Nat.card M := by
  let S : Set (AddSubgroup K) := {L : AddSubgroup K | L < ⊤}
  have hS_ne : S.Nonempty := ⟨⊥, show (⊥ : AddSubgroup K) < ⊤ from bot_lt_top⟩
  obtain ⟨M, hM_prop, hM_max⟩ := (Set.toFinite S).exists_maximal hS_ne
  change M < ⊤ at hM_prop
  have hQ_nontriv : Nontrivial (K ⧸ M) := by
    rw [nontrivial_iff]
    obtain ⟨x, hx⟩ : ∃ x : K, x ∉ M := by
      by_contra hall
      push Not at hall
      exact hM_prop.ne (eq_top_iff.mpr fun x _ ↦ hall x)
    refine ⟨QuotientAddGroup.mk x, 0, fun h0 ↦ hx ?_⟩
    rwa [QuotientAddGroup.eq_zero_iff] at h0
  obtain ⟨q, hq0⟩ := exists_ne (0 : K ⧸ M)
  let C : AddSubgroup (K ⧸ M) := AddSubgroup.zmultiples q
  have hC_top : C = ⊤ := by
    let M' : AddSubgroup K := C.comap (QuotientAddGroup.mk' M)
    have hMM' : M ≤ M' := fun x hx ↦ by
      change QuotientAddGroup.mk x ∈ C
      rw [(QuotientAddGroup.eq_zero_iff x).mpr hx]
      exact C.zero_mem
    have hM_ne_M' : M ≠ M' := by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      intro heq
      have hxM' : x ∈ M' := AddSubgroup.mem_zmultiples (QuotientAddGroup.mk x)
      rw [← heq] at hxM'
      exact hq0 ((QuotientAddGroup.eq_zero_iff x).mpr hxM')
    have hM'_top : M' = ⊤ := by
      by_contra hne
      have hlt : M' < ⊤ := lt_top_iff_ne_top.mpr hne
      exact hM_ne_M' (le_antisymm hMM' (hM_max hlt hMM'))
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hx : x ∈ M' := hM'_top ▸ trivial
    exact hx
  have hqtors : ∀ u : K ⧸ M, m • u = 0 := by
    intro u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    rw [← QuotientAddGroup.mk_nsmul, htors x, QuotientAddGroup.mk_zero]
  have hQ_le_m : Nat.card (K ⧸ M) ≤ m := by
    have hcardC : Nat.card C = Nat.card (K ⧸ M) := by
      rw [hC_top]
      exact Nat.card_congr (Equiv.Set.univ (K ⧸ M))
    rw [← hcardC]
    exact natCard_zmultiples_le_of_torsion hm hqtors q
  have hlagrange : Nat.card K = Nat.card (K ⧸ M) * Nat.card M :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup M
  let : Fintype (K ⧸ M) := Fintype.ofFinite _
  have hQ_pos : 2 ≤ Nat.card (K ⧸ M) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hM_pos : 0 < Nat.card M := Nat.card_pos
  refine ⟨M, ?_, ?_⟩
  · rw [hlagrange]
    nlinarith
  · rw [hlagrange]
    exact Nat.mul_le_mul_right _ hQ_le_m

/-- **Subgroup subdivision lemma in torsion-`m` abelian groups** (`Appendix B`):
if `H ≤ G` is finite (`G` of torsion `m ≥ 2`) and `1 ≤ N`, there exists a subgroup `H' ≤ H` with
`Nat.card H' ≤ N` and `(Nat.card H : ℝ) ≤ max 1 ((m : ℝ) * Nat.card H / N) * Nat.card H'`. -/
theorem exists_subgroup_le_card_of_torsion {m : ℕ} (hm : 2 ≤ m)
    (htors : ∀ g : G, m • g = 0) (H : AddSubgroup G) [Finite H] {N : ℕ} (hN : 1 ≤ N) :
    ∃ (H' : AddSubgroup G) (_ : Finite H'),
      H' ≤ H ∧ Nat.card H' ≤ N ∧
      (Nat.card H : ℝ) ≤ max 1 ((m : ℝ) * (Nat.card H : ℝ) / (N : ℝ)) * (Nat.card H' : ℝ) := by
  by_cases hHN : Nat.card H ≤ N
  · refine ⟨H, inferInstance, le_rfl, hHN, ?_⟩
    have h1 : (1 : ℝ) ≤ max 1 ((m : ℝ) * (Nat.card H : ℝ) / (N : ℝ)) := le_max_left _ _
    have hH_nonneg : (0 : ℝ) ≤ (Nat.card H : ℝ) := Nat.cast_nonneg _
    nlinarith
  · push Not at hHN
    have hex : ∀ (n : ℕ) (K : AddSubgroup G) [Finite K],
        Nat.card K = n → N < Nat.card K →
        ∃ (H' : AddSubgroup G) (_ : Finite H'),
          H' ≤ K ∧ Nat.card H' ≤ N ∧ N < m * Nat.card H' := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro K _ hKn hNK
        have hK2 : 2 ≤ Nat.card K := by omega
        have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        have hKtors : ∀ x : K, m • x = 0 := fun x ↦ Subtype.ext (htors x.1)
        obtain ⟨M, hMK_lt, hKM_le⟩ :=
          exists_proper_addSubgroup_index_le (by omega : 1 ≤ m) hKtors
        have hMK_lt_n : Nat.card M < n := hKn ▸ hMK_lt
        let M' : AddSubgroup G := M.map K.subtype
        let eM : M ≃ M' := (M.equivMapOfInjective K.subtype K.subtype_injective).toEquiv
        have hM'_fin : Finite M' := Finite.of_equiv M eM
        have hM'_card : Nat.card M' = Nat.card M := (Nat.card_congr eM).symm
        have hM'_le_K : M' ≤ K := by
          rintro _ ⟨x, _, rfl⟩
          exact x.2
        by_cases hMN : Nat.card M' ≤ N
        · refine ⟨M', hM'_fin, hM'_le_K, hMN, ?_⟩
          have hKM'_le : n ≤ m * Nat.card M' := by
            rw [hM'_card, ← hKn]
            exact hKM_le
          omega
        · push Not at hMN
          have hM'_lt_n : Nat.card M' < n := by omega
          obtain ⟨H', hH'fin, hH'M', hH'N, hNH'⟩ :=
            ih (Nat.card M') hM'_lt_n M' rfl hMN
          exact ⟨H', hH'fin, hH'M'.trans hM'_le_K, hH'N, hNH'⟩
    obtain ⟨H', hH'fin, hH'H, hH'N, hNH'⟩ := hex (Nat.card H) H rfl hHN
    refine ⟨H', hH'fin, hH'H, hH'N, ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNH'_real : (N : ℝ) ≤ (m : ℝ) * (Nat.card H' : ℝ) := by
      exact_mod_cast le_of_lt hNH'
    have hdiv_nonneg : (0 : ℝ) ≤ (Nat.card H : ℝ) / (N : ℝ) := by positivity
    calc (Nat.card H : ℝ)
        = ((Nat.card H : ℝ) / (N : ℝ)) * (N : ℝ) := by field_simp
      _ ≤ ((Nat.card H : ℝ) / (N : ℝ)) * ((m : ℝ) * (Nat.card H' : ℝ)) :=
          mul_le_mul_of_nonneg_left hNH'_real hdiv_nonneg
      _ = ((m : ℝ) * (Nat.card H : ℝ) / (N : ℝ)) * (Nat.card H' : ℝ) := by ring
      _ ≤ max 1 ((m : ℝ) * (Nat.card H : ℝ) / (N : ℝ)) * (Nat.card H' : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

end SubgroupSubdivision

section CombinatorialPFR

variable {G : Type*} [AddCommGroup G]

/-- Uniform probability mass function on a nonempty `Finset α`. -/
private noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
          (ENNReal.natCast_ne_top _)])
    (fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha)

private lemma uniformFinsetPMF_apply {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformFinsetPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

private lemma support_uniformFinsetPMF {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) :
    (uniformFinsetPMF s hs).support = (s : Set α) := by
  ext a
  simp only [PMF.mem_support_iff, uniformFinsetPMF_apply, Finset.mem_coe]
  by_cases ha : a ∈ s
  · simp [ha, ENNReal.natCast_ne_top]
  · simp [ha]

omit [AddCommGroup G] in
/-- Shannon entropy of `uniformFinsetPMF s hs` equals `Real.log s.card`. -/
private lemma entropyPMF_uniformFinsetPMF [DecidableEq G] (s : Finset G) (hs : s.Nonempty) :
    entropyPMF (uniformFinsetPMF s hs) = Real.log s.card := by
  have hsub : (uniformFinsetPMF s hs).support ⊆ (s : Set G) := by
    rw [support_uniformFinsetPMF]
  rw [entropyPMF_eq_sum_of_subset hsub]
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hterm : ∀ x ∈ s, Real.negMulLog ((uniformFinsetPMF s hs) x).toReal =
      (s.card : ℝ)⁻¹ * Real.log (s.card : ℝ) := by
    intro x hx
    simp [uniformFinsetPMF_apply, hx, Real.negMulLog, Real.log_inv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcard_pos.ne', one_mul]

omit [AddCommGroup G] in
/-- Entropy pigeonhole (`\cite[(A.2)]{gmt}`): every finitely supported distribution `p` attains at
least `Real.exp (-entropyPMF p)` at some point. -/
private lemma exists_exp_neg_entropyPMF_le {p : PMF G} (hp : IsFinSupp p) :
    ∃ x₀ : G, Real.exp (-entropyPMF p) ≤ (p x₀).toReal := by
  by_contra hall
  push Not at hall
  have hne : hp.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := p.support_nonempty
    exact ⟨x, hp.mem_toFinset.mpr hx⟩
  have hlt : ∀ x ∈ hp.toFinset, (p x).toReal * entropyPMF p < Real.negMulLog (p x).toReal := by
    intro x hx
    have hx_supp : x ∈ p.support := hp.mem_toFinset.mp hx
    have hx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx_supp (p.apply_ne_top x)
    have hlog : Real.log (p x).toReal < -entropyPMF p :=
      (Real.log_lt_iff_lt_exp hx_pos).mpr (hall x)
    have hneg : entropyPMF p < -Real.log (p x).toReal := by linarith
    calc (p x).toReal * entropyPMF p
        < (p x).toReal * (-Real.log (p x).toReal) := mul_lt_mul_of_pos_left hneg hx_pos
      _ = Real.negMulLog (p x).toReal := by simp [Real.negMulLog]
  have hsum_lt : (∑ x ∈ hp.toFinset, (p x).toReal) * entropyPMF p <
      ∑ x ∈ hp.toFinset, Real.negMulLog (p x).toReal := by
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum_of_nonempty hne hlt
  have hsum1 : ∑ x ∈ hp.toFinset, (p x).toReal = 1 := by
    have h1 : ∑' x : G, (p x).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun x ↦ p.apply_ne_top x, p.tsum_coe, ENNReal.toReal_one]
    rw [← h1, tsum_eq_sum (s := hp.toFinset) (L := .unconditional _) (fun x hx ↦ by
      have hx0 : p x = 0 := (p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm)
      simp [hx0])]
  rw [hsum1, one_mul, ← entropyPMF_eq_sum hp] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- Exact fiber evaluation of the convolution of `uniformFinsetPMF A₀ hA₀` with
`uniformSubgroupPMF H`. -/
private lemma uniformFinsetPMF_add_uniformSubgroupPMF_apply [DecidableEq G]
    (A₀ : Finset G) (hA₀ : A₀.Nonempty) (H : AddSubgroup G) [Finite H] (x₀ : G)
    [DecidablePred (fun a ↦ x₀ - a ∈ H)] :
    (((uniformFinsetPMF A₀ hA₀).prod (uniformSubgroupPMF H)).map (fun u ↦ u.1 + u.2) x₀).toReal =
      ((A₀.filter (fun a ↦ x₀ - a ∈ H)).card : ℝ) /
        ((A₀.card : ℝ) * (Nat.card H : ℝ)) := by
  let : Fintype H := Fintype.ofFinite H
  have : Nonempty H := ⟨0⟩
  have hU_def : uniformSubgroupPMF H = (PMF.uniformFintype H).map Subtype.val := rfl
  have hU_H : ∀ h : G, uniformSubgroupPMF H h =
      @ite ℝ≥0∞ (h ∈ H) (Classical.propDecidable _) (Nat.card H : ℝ≥0∞)⁻¹ 0 := by
    intro h
    rw [hU_def]
    simp only [PMF.map_apply, PMF.uniformFintype_apply, tsum_fintype,
      Nat.card_eq_fintype_card]
    by_cases hh : h ∈ H
    · rw [Finset.sum_eq_single (⟨h, hh⟩ : H)]
      · simp [hh]
      · intro u _ hne
        have hne' : h ≠ u.1 := fun h1 ↦ hne (Subtype.ext h1.symm)
        simp [hne']
      · intro habs; exact absurd (Finset.mem_univ (⟨h, hh⟩ : H)) habs
    · simp only [hh, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : h ≠ u.1 := fun h1 ↦ hh (h1 ▸ u.2)
      simp [hne]
  have hval : ((uniformFinsetPMF A₀ hA₀).prod (uniformSubgroupPMF H)).map
      (fun u ↦ u.1 + u.2) x₀ =
      ((A₀.filter (fun a ↦ x₀ - a ∈ H)).card : ℝ≥0∞) *
        ((A₀.card : ℝ≥0∞)⁻¹ * (Nat.card H : ℝ≥0∞)⁻¹) := by
    simp only [PMF.map_apply, PMF.prod_apply]
    rw [tsum_prod', tsum_eq_sum (s := A₀) (L := .unconditional _) (fun a ha ↦ by
      simp [uniformFinsetPMF_apply, ha])]
    have hinner : ∀ a ∈ A₀,
        (∑' b : G, if x₀ = a + b then
          (uniformFinsetPMF A₀ hA₀) a * uniformSubgroupPMF H b else 0) =
        if x₀ - a ∈ H then (A₀.card : ℝ≥0∞)⁻¹ * (Nat.card H : ℝ≥0∞)⁻¹ else 0 := by
      intro a ha
      rw [tsum_eq_single (x₀ - a) (fun b hb ↦ by
        have hne : x₀ ≠ a + b := fun h ↦ hb (eq_sub_of_add_eq' h.symm)
        simp [hne])]
      simp [uniformFinsetPMF_apply, ha, hU_H]
    dsimp only
    rw [Finset.sum_congr rfl (fun a ha ↦ by convert hinner a ha),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hval, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_mul_inv, mul_inv]

/-- Covering a finite subgroup `H` by cosets of a subgroup `H' ≤ H`. -/
private lemma exists_coset_cover_subgroup (H H' : AddSubgroup G) [Finite H]
    (hH'H : H' ≤ H) :
    ∃ T_H : Finset G,
      (H : Set G) ⊆ (T_H : Set G) + (H' : Set G) ∧
      T_H.card * Nat.card H' ≤ Nat.card H := by
  classical
  let K : AddSubgroup H := H'.comap H.subtype
  have hK_map : K.map H.subtype = H' := by
    ext x
    constructor
    · rintro ⟨⟨y, _⟩, hyK, rfl⟩
      exact hyK
    · intro hx
      exact ⟨⟨x, hH'H hx⟩, hx, rfl⟩
  have hK_card : Nat.card K = Nat.card H' := by
    rw [← hK_map]
    exact Nat.card_congr (K.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
  let : Fintype K := Fintype.ofFinite K
  let : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
  let T_H : Finset G :=
    (Finset.univ : Finset (H ⧸ K)).image (fun q ↦ (Quotient.out q : H).1)
  refine ⟨T_H, ?_, ?_⟩
  · intro h hh
    let q : H ⧸ K := QuotientAddGroup.mk ⟨h, hh⟩
    let r : H := Quotient.out q
    have hr_mem : r.1 ∈ T_H := Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
    have hdiff : ⟨h, hh⟩ - r ∈ K := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
      exact (Quotient.out_eq q).symm
    exact ⟨r.1, hr_mem, h - r.1, hdiff, add_sub_cancel r.1 h⟩
  · have hlagrange : Nat.card H = Nat.card (H ⧸ K) * Nat.card K :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
    calc T_H.card * Nat.card H'
        ≤ (Finset.univ : Finset (H ⧸ K)).card * Nat.card K := by
          rw [hK_card]
          exact Nat.mul_le_mul_right _ Finset.card_image_le
      _ = Nat.card H := by
          rw [hlagrange, Finset.card_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

omit [AddCommGroup G] in
/-- Real-analytic upper bound combining the covering bounds for `A` by `H` and `H` by `H'`. -/
private lemma covering_card_rpow_bound {m : ℕ} (hm : 2 ≤ m) {K C₁ t₁ t₂ : ℝ}
    (hK : 1 ≤ K) (hC₁ : 0 < C₁) (ht₂0 : 0 ≤ t₂)
    (ht₁ : t₁ ≤ K * K ^ (2 * C₁ * (m : ℝ) ^ 3))
    (ht₂ : t₂ ≤ (m : ℝ) * K ^ (2 * C₁ * (m : ℝ) ^ 3)) :
    t₁ * t₂ ≤ (2 * K) ^ ((2 + 4 * C₁) * (m : ℝ) ^ 3) := by
  have hK_pos : 0 < K := by linarith
  have h2K_pos : 0 < 2 * K := by linarith
  have h2K_ge_two : 2 ≤ 2 * K := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_ge_two : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_le_m3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    calc (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
      _ ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hm_pos.le
      _ = (m : ℝ) ^ 3 := by ring
  have hm3_ge_one : (1 : ℝ) ≤ (m : ℝ) ^ 3 := hm_ge_one.trans hm_le_m3
  have hm_le_2K_m3 : (m : ℝ) ≤ (2 * K) ^ ((m : ℝ) ^ 3) := by
    have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self.le
    calc (m : ℝ)
        ≤ (2 : ℝ) ^ (m : ℝ) := hm_le_pow
      _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ 3) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le_m3
      _ ≤ (2 * K) ^ ((m : ℝ) ^ 3) := Real.rpow_le_rpow (by norm_num) h2K_ge_two (by positivity)
  have hexp_le : 1 + 4 * C₁ * (m : ℝ) ^ 3 ≤ (1 + 4 * C₁) * (m : ℝ) ^ 3 := by nlinarith
  have hK_pow : K ^ (1 + 4 * C₁ * (m : ℝ) ^ 3) ≤
      (2 * K) ^ ((1 + 4 * C₁) * (m : ℝ) ^ 3) := by
    calc K ^ (1 + 4 * C₁ * (m : ℝ) ^ 3)
        ≤ K ^ ((1 + 4 * C₁) * (m : ℝ) ^ 3) :=
          Real.rpow_le_rpow_of_exponent_le hK hexp_le
      _ ≤ (2 * K) ^ ((1 + 4 * C₁) * (m : ℝ) ^ 3) :=
          Real.rpow_le_rpow hK_pos.le (by linarith) (by positivity)
  have hexp1 : 1 + (2 * C₁ * (m : ℝ) ^ 3 + 2 * C₁ * (m : ℝ) ^ 3) =
      1 + 4 * C₁ * (m : ℝ) ^ 3 := by ring
  have hexp2 : (m : ℝ) ^ 3 + (1 + 4 * C₁) * (m : ℝ) ^ 3 =
      (2 + 4 * C₁) * (m : ℝ) ^ 3 := by ring
  calc t₁ * t₂
      ≤ (K * K ^ (2 * C₁ * (m : ℝ) ^ 3)) * ((m : ℝ) * K ^ (2 * C₁ * (m : ℝ) ^ 3)) :=
        mul_le_mul ht₁ ht₂ ht₂0 (by positivity)
    _ = (m : ℝ) * (K ^ (1 : ℝ) * (K ^ (2 * C₁ * (m : ℝ) ^ 3) * K ^ (2 * C₁ * (m : ℝ) ^ 3))) := by
        rw [Real.rpow_one]; ring
    _ = (m : ℝ) * K ^ (1 + 4 * C₁ * (m : ℝ) ^ 3) := by
        rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos, hexp1]
    _ ≤ (2 * K) ^ ((m : ℝ) ^ 3) * (2 * K) ^ ((1 + 4 * C₁) * (m : ℝ) ^ 3) :=
        mul_le_mul hm_le_2K_m3 hK_pow (by positivity) (by positivity)
    _ = (2 * K) ^ ((2 + 4 * C₁) * (m : ℝ) ^ 3) := by
        rw [← Real.rpow_add h2K_pos, hexp2]

/-- **Uniform-constant combinatorial PFR deduction (`Theorem \label{mainthm}`,
Appendix B `\label{comb-app}`)**: given explicit entropic PFR constants `C₁, C₂, C₃ > 0`,
deduces the combinatorial covering and subgroup bounds with explicit constants
`C_cov = 2 + 4 * C₁`, `C_len = C₂`, `C_len_exp = C₃` independent of `G, m, A, K`. -/
theorem marton_conjecture_of_entropic_constants [DecidableEq G]
    {m : ℕ} (hm : 2 ≤ m) (htors : ∀ g : G, m • g = 0)
    {C₁ C₂ C₃ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hEnt_app : ∀ (p q : PMF G), IsFinSupp p → IsFinSupp q →
      ∀ (S : Set G), (0 : G) ∈ S → (∀ x ∈ S, -x ∈ S) →
        (p.support : Set G) ⊆ S → (q.support : Set G) ⊆ S →
        ∃ (H : AddSubgroup G) (_ : Finite H) (ℓ : ℕ),
          ruzsaDistPMF p (uniformSubgroupPMF H) ≤ C₁ * (m : ℝ) ^ 3 * ruzsaDistPMF p q ∧
          ruzsaDistPMF q (uniformSubgroupPMF H) ≤ C₁ * (m : ℝ) ^ 3 * ruzsaDistPMF p q ∧
          (H : Set G) ⊆ iterSumSet ℓ S ∧
          (ℓ : ℝ) ≤ C₂ * (2 + (m : ℝ) * ruzsaDistPMF p q) ^ (C₃ * (m : ℝ) ^ 3 * Real.log m))
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hdouble : ((A + A).card : ℝ) ≤ K * A.card) :
    ∃ (H' : AddSubgroup G) (_ : Finite H') (T : Finset G) (ℓ' : ℕ),
      (A : Set G) ⊆ (T : Set G) + (H' : Set G) ∧
      (T.card : ℝ) ≤ (2 * K) ^ ((2 + 4 * C₁) * (m : ℝ) ^ 3) ∧
      Nat.card H' ≤ A.card ∧
      (H' : Set G) ⊆ iterSumSet ℓ' (A : Set G) - iterSumSet ℓ' (A : Set G) ∧
      (ℓ' : ℝ) ≤
        C₂ * (2 + (m : ℝ) * Real.log K) ^ (C₃ * (m : ℝ) ^ 3 * Real.log m) := by
  classical
  -- Step 1: Lower bound `1 ≤ K`
  have hA_pos_nat : 0 < A.card := Finset.Nonempty.card_pos hA
  have hA_card_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos_nat
  have hA_ne : A.Nonempty := hA
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have hA_le_AA : A.card ≤ (A + A).card := by
    calc A.card = (A.image (· + a₀)).card :=
          (Finset.card_image_of_injective A (add_left_injective a₀)).symm
      _ ≤ (A + A).card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.add_mem_add ha ha₀
  have hK_ge_one : 1 ≤ K := by
    have h1 : (1 : ℝ) * (A.card : ℝ) ≤ K * (A.card : ℝ) := by
      have : (A.card : ℝ) ≤ ((A + A).card : ℝ) := by exact_mod_cast hA_le_AA
      linarith
    exact le_of_mul_le_mul_right h1 hA_card_pos
  have hK_pos : 0 < K := by linarith
  have hlogK_nonneg : 0 ≤ Real.log K := Real.log_nonneg hK_ge_one
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge_two : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  -- Step 2: Translate `A` to `A₀` containing `0`
  let A₀ : Finset G := A.image (· - a₀)
  have hA₀ : A₀.Nonempty := Finset.Nonempty.image hA _
  have hA₀_card : A₀.card = A.card := Finset.card_image_of_injective A sub_left_injective
  have hA₀_coe : (A₀ : Set G) = (· - a₀) '' (A : Set G) := by
    ext x; simp [A₀]
  have h0A₀ : (0 : G) ∈ (A₀ : Set G) := by
    rw [hA₀_coe]; exact ⟨a₀, ha₀, sub_self a₀⟩
  have hA₀_double : ((A₀ + A₀).card : ℝ) ≤ K * A₀.card := by
    have heq : A₀ + A₀ = (A + A).image (· - (a₀ + a₀)) := by
      ext z
      simp only [A₀, Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨a - a₀, ⟨a, ha, rfl⟩, b - a₀, ⟨b, hb, rfl⟩, by abel⟩
    have hcard_eq : (A₀ + A₀).card = (A + A).card := by
      rw [heq]
      exact Finset.card_image_of_injective _ sub_left_injective
    rw [hcard_eq, hA₀_card]
    exact hdouble
  -- Step 3: Ruzsa self-distance bound `d[U_{A₀}; U_{A₀}] ≤ log K`
  let U_A₀ : PMF G := uniformFinsetPMF A₀ hA₀
  have hU_supp_eq : U_A₀.support = (A₀ : Set G) := support_uniformFinsetPMF A₀ hA₀
  have hU_fin : IsFinSupp U_A₀ := by
    rw [isFinSupp_def, hU_supp_eq]
    exact A₀.finite_toSet
  have hU_ent : entropyPMF U_A₀ = Real.log A₀.card := entropyPMF_uniformFinsetPMF A₀ hA₀
  have hsum_supp : ((U_A₀.prod U_A₀).map (fun u ↦ u.1 + u.2)).support ⊆
      ((A₀ + A₀ : Finset G) : Set G) := by
    rw [PMF.support_map, PMF.support_prod, hU_supp_eq, Finset.coe_add]
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  have hAA₀_card_pos : (0 : ℝ) < ((A₀ + A₀).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hA₀.add hA₀))
  have hdist_AA₀ : ruzsaDistPMF U_A₀ U_A₀ ≤ Real.log K := by
    have hle1 : entropyPMF ((U_A₀.prod U_A₀).map (fun u ↦ u.1 + u.2)) ≤
        Real.log ((A₀ + A₀).card : ℝ) := entropyPMF_le_log_card hsum_supp
    have hle2 : Real.log ((A₀ + A₀).card : ℝ) ≤ Real.log K + Real.log A₀.card := by
      rw [← Real.log_mul hK_pos.ne' (by rw [hA₀_card]; exact hA_card_pos.ne')]
      exact Real.log_le_log hAA₀_card_pos hA₀_double
    have hd_self : ruzsaDistPMF U_A₀ U_A₀ =
        entropyPMF ((U_A₀.prod U_A₀).map (fun u ↦ u.1 + u.2)) -
          (1 / 2 : ℝ) * entropyPMF U_A₀ - (1 / 2 : ℝ) * entropyPMF U_A₀ := rfl
    rw [hd_self, hU_ent]
    linarith
  have hdist_AA₀_nonneg : 0 ≤ ruzsaDistPMF U_A₀ U_A₀ := ruzsaDistPMF_nonneg hU_fin hU_fin
  -- Step 4: Apply `EntropicPFRBoundedTorsion` to `U_{A₀}` with `S₀ := A₀ ∪ -A₀`
  let S₀ : Set G := (A₀ : Set G) ∪ -(A₀ : Set G)
  have h0S₀ : (0 : G) ∈ S₀ := Or.inl h0A₀
  have hS₀_symm : ∀ x ∈ S₀, -x ∈ S₀ := by
    rintro x (hx | hx)
    · exact Or.inr (Set.mem_neg.mpr (by simpa using hx))
    · exact Or.inl (Set.mem_neg.mp hx)
  have hU_S₀ : U_A₀.support ⊆ S₀ := by
    rw [hU_supp_eq]
    exact Set.subset_union_left
  obtain ⟨H, hH_fin, ℓ, hdist_UH, _, hH_sub_S₀, hℓ_bound⟩ :=
    hEnt_app U_A₀ U_A₀ hU_fin hU_fin S₀ h0S₀ hS₀_symm hU_S₀ hU_S₀
  let D : ℝ := C₁ * (m : ℝ) ^ 3 * Real.log K
  have hD_nonneg : 0 ≤ D := by positivity
  have hdist_UH_le : ruzsaDistPMF U_A₀ (uniformSubgroupPMF H) ≤ D :=
    hdist_UH.trans (mul_le_mul_of_nonneg_left hdist_AA₀ (by positivity))
  -- Step 5: Entropy comparison `log |H| = log |A₀| + O(D)` and `H[U_{A₀} + U_H] ≤ log |H| + 2D`
  let U_H : PMF G := uniformSubgroupPMF H
  have hUH_fin : IsFinSupp U_H := isFinSupp_uniformSubgroupPMF H
  have hUH_ent : entropyPMF U_H = Real.log (Nat.card H : ℝ) := entropyPMF_uniformSubgroupPMF H
  have habs_ent : |Real.log A₀.card - Real.log (Nat.card H : ℝ)| ≤ 2 * D := by
    have h := half_abs_entropyPMF_sub_le_ruzsaDistPMF hU_fin hUH_fin
    rw [hU_ent, hUH_ent] at h
    linarith
  have hH_card_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hA₀_card_pos : (0 : ℝ) < (A₀.card : ℝ) := by rw [hA₀_card]; exact hA_card_pos
  have hH_card_le : (Nat.card H : ℝ) ≤ (A₀.card : ℝ) * K ^ (2 * C₁ * (m : ℝ) ^ 3) := by
    have hlogH : Real.log (Nat.card H : ℝ) ≤ Real.log A₀.card + 2 * D :=
      (abs_le.mp habs_ent).1 |> fun h ↦ by linarith
    have hexp_D : 2 * D = Real.log K * (2 * C₁ * (m : ℝ) ^ 3) := by
      dsimp only [D]; ring
    calc (Nat.card H : ℝ)
        = Real.exp (Real.log (Nat.card H : ℝ)) := (Real.exp_log hH_card_pos).symm
      _ ≤ Real.exp (Real.log A₀.card + 2 * D) := Real.exp_le_exp.mpr hlogH
      _ = (A₀.card : ℝ) * Real.exp (Real.log K * (2 * C₁ * (m : ℝ) ^ 3)) := by
          rw [Real.exp_add, Real.exp_log hA₀_card_pos, hexp_D]
      _ = (A₀.card : ℝ) * K ^ (2 * C₁ * (m : ℝ) ^ 3) := by
          rw [← Real.rpow_def_of_pos hK_pos]
  have hsum_ent_le : entropyPMF ((U_A₀.prod U_H).map (fun u ↦ u.1 + u.2)) ≤
      Real.log (Nat.card H : ℝ) + 2 * D := by
    have hlogA : Real.log A₀.card ≤ Real.log (Nat.card H : ℝ) + 2 * D :=
      (abs_le.mp habs_ent).2 |> fun h ↦ by linarith
    have hd_eq : ruzsaDistPMF U_A₀ U_H =
        entropyPMF ((U_A₀.prod U_H).map (fun u ↦ u.1 + u.2)) -
          (1 / 2 : ℝ) * entropyPMF U_A₀ - (1 / 2 : ℝ) * entropyPMF U_H := rfl
    rw [hd_eq, hU_ent, hUH_ent] at hdist_UH_le
    linarith
  -- Step 6: Entropy pigeonhole gives a dense coset intersection `B := A₀ ∩ (x₀ - H)`
  let W : PMF G := (U_A₀.prod U_H).map (fun u ↦ u.1 + u.2)
  have hW_fin : IsFinSupp W := (hU_fin.prod hUH_fin).map _
  obtain ⟨x₀, hx₀⟩ := exists_exp_neg_entropyPMF_le hW_fin
  let B : Finset G := A₀.filter (fun a ↦ x₀ - a ∈ H)
  have hB_card_ge : (A₀.card : ℝ) * Real.exp (-2 * D) ≤ (B.card : ℝ) := by
    have hw_eval := uniformFinsetPMF_add_uniformSubgroupPMF_apply A₀ hA₀ H x₀
    have hexp_le : (Nat.card H : ℝ)⁻¹ * Real.exp (-2 * D) ≤
        (B.card : ℝ) / ((A₀.card : ℝ) * (Nat.card H : ℝ)) := by
      have harg : -Real.log (Nat.card H : ℝ) + -2 * D = -(Real.log (Nat.card H : ℝ) + 2 * D) := by
        ring
      calc (Nat.card H : ℝ)⁻¹ * Real.exp (-2 * D)
          = Real.exp (-Real.log (Nat.card H : ℝ)) * Real.exp (-2 * D) := by
            rw [Real.exp_neg, Real.exp_log hH_card_pos]
        _ = Real.exp (-(Real.log (Nat.card H : ℝ) + 2 * D)) := by
            rw [← Real.exp_add, harg]
        _ ≤ Real.exp (-entropyPMF W) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ (W x₀).toReal := hx₀
        _ = (B.card : ℝ) / ((A₀.card : ℝ) * (Nat.card H : ℝ)) := hw_eval
    have hmul := (le_div_iff₀ (mul_pos hA₀_card_pos hH_card_pos)).mp hexp_le
    have hcancel : (Nat.card H : ℝ)⁻¹ * Real.exp (-2 * D) * ((A₀.card : ℝ) * (Nat.card H : ℝ)) =
        (A₀.card : ℝ) * Real.exp (-2 * D) := by
      field_simp
    rwa [hcancel] at hmul
  have hB_pos : 0 < B.card := by
    have hpos : (0 : ℝ) < (B.card : ℝ) :=
      lt_of_lt_of_le (mul_pos hA₀_card_pos (Real.exp_pos _)) hB_card_ge
    exact Nat.cast_pos.mp hpos
  have hB_nonempty : B.Nonempty := Finset.card_pos.mp hB_pos
  have hA₀_le_B : (A₀.card : ℝ) ≤ (B.card : ℝ) * K ^ (2 * C₁ * (m : ℝ) ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_right hB_card_ge (Real.exp_pos (2 * D)).le
    have harg : -2 * D + 2 * D = 0 := by ring
    rw [mul_assoc, ← Real.exp_add, harg, Real.exp_zero, mul_one] at h1
    have hexp_eq : Real.exp (2 * D) = K ^ (2 * C₁ * (m : ℝ) ^ 3) := by
      rw [Real.rpow_def_of_pos hK_pos]
      congr 1
      dsimp only [D]
      ring
    rwa [hexp_eq] at h1
  -- Step 7: Ruzsa covering covers `A₀` by translates of `B - B ⊆ H`
  have hA₀B_double : ((A₀ + B).card : ℝ) ≤
      (K * K ^ (2 * C₁ * (m : ℝ) ^ 3)) * (B.card : ℝ) := by
    have hsub : A₀ + B ⊆ A₀ + A₀ := Finset.add_subset_add_left (Finset.filter_subset _ _)
    calc ((A₀ + B).card : ℝ)
        ≤ ((A₀ + A₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ K * A₀.card := hA₀_double
      _ ≤ K * ((B.card : ℝ) * K ^ (2 * C₁ * (m : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hA₀_le_B hK_pos.le
      _ = (K * K ^ (2 * C₁ * (m : ℝ) ^ 3)) * (B.card : ℝ) := by ring
  obtain ⟨T₀, _, hT₀_card, hA₀_cov⟩ := Finset.ruzsa_covering_add hB_nonempty hA₀B_double
  have hBB_sub_H : ((B - B : Finset G) : Set G) ⊆ (H : Set G) := by
    rw [Finset.coe_sub]
    rintro _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    have hb₁' : x₀ - b₁ ∈ H := (Finset.mem_filter.mp hb₁).2
    have hb₂' : x₀ - b₂ ∈ H := (Finset.mem_filter.mp hb₂).2
    have hdiff : (x₀ - b₂) - (x₀ - b₁) ∈ H := H.sub_mem hb₂' hb₁'
    rw [SetLike.mem_coe]
    convert hdiff using 1
    abel_nf
  let T₁ : Finset G := T₀.image (· + a₀)
  have hT₁_card : T₁.card = T₀.card :=
    Finset.card_image_of_injective T₀ (add_left_injective a₀)
  have hA_cov_H : (A : Set G) ⊆ (T₁ : Set G) + (H : Set G) := by
    intro a ha
    have ha' : a - a₀ ∈ A₀ := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have hmem : a - a₀ ∈ ((T₀ + (B - B) : Finset G) : Set G) :=
      Finset.mem_coe.mpr (hA₀_cov ha')
    rw [Finset.coe_add] at hmem
    obtain ⟨t, ht, d, hd, htd⟩ := hmem
    dsimp only at htd
    refine ⟨t + a₀, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, ht, rfl⟩), d, hBB_sub_H hd, ?_⟩
    calc (t + a₀) + d = (t + d) + a₀ := by abel
      _ = (a - a₀) + a₀ := by rw [htd]
      _ = a := sub_add_cancel a a₀
  -- Step 8: Subdivide `H` into cosets of `H' ≤ H` with `Nat.card H' ≤ A.card`
  obtain ⟨H', hH'_fin, hH'H, hH'_card_le, hH_div_H'⟩ :=
    exists_subgroup_le_card_of_torsion hm htors H hA_pos_nat
  obtain ⟨T_H, hH_cov_H', hTH_mul⟩ := exists_coset_cover_subgroup H H' hH'H
  have hH'_card_pos : (0 : ℝ) < (Nat.card H' : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hTH_card_le : (T_H.card : ℝ) ≤ (m : ℝ) * K ^ (2 * C₁ * (m : ℝ) ^ 3) := by
    have h1 : (T_H.card : ℝ) * (Nat.card H' : ℝ) ≤ (Nat.card H : ℝ) := by
      exact_mod_cast hTH_mul
    have h2 : (T_H.card : ℝ) ≤ max 1 ((m : ℝ) * (Nat.card H : ℝ) / (A.card : ℝ)) :=
      le_of_mul_le_mul_right (h1.trans hH_div_H') hH'_card_pos
    have hratio : (m : ℝ) * (Nat.card H : ℝ) / (A.card : ℝ) ≤
        (m : ℝ) * K ^ (2 * C₁ * (m : ℝ) ^ 3) := by
      rw [div_le_iff₀ hA_card_pos]
      calc (m : ℝ) * (Nat.card H : ℝ)
          ≤ (m : ℝ) * ((A₀.card : ℝ) * K ^ (2 * C₁ * (m : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left hH_card_le hm_pos.le
        _ = (m : ℝ) * K ^ (2 * C₁ * (m : ℝ) ^ 3) * (A.card : ℝ) := by
            rw [hA₀_card]; ring
    have hrpow_ge_one : 1 ≤ K ^ (2 * C₁ * (m : ℝ) ^ 3) :=
      Real.one_le_rpow hK_ge_one (by positivity)
    have hge_one : 1 ≤ (m : ℝ) * K ^ (2 * C₁ * (m : ℝ) ^ 3) := by nlinarith
    exact h2.trans (max_le hge_one hratio)
  let T : Finset G := T₁ + T_H
  have hA_cov_H' : (A : Set G) ⊆ (T : Set G) + (H' : Set G) := by
    intro a ha
    obtain ⟨t₁, ht₁, h, hh, rfl⟩ := hA_cov_H ha
    obtain ⟨t₂, ht₂, h', hh', rfl⟩ := hH_cov_H' hh
    refine ⟨t₁ + t₂, ?_, h', hh', by abel_nf⟩
    rw [Finset.coe_add]
    exact ⟨t₁, ht₁, t₂, ht₂, rfl⟩
  have hT_card_bound : (T.card : ℝ) ≤ (2 * K) ^ ((2 + 4 * C₁) * (m : ℝ) ^ 3) := by
    have hT_le : (T.card : ℝ) ≤ (T₁.card : ℝ) * (T_H.card : ℝ) := by
      exact_mod_cast Finset.card_add_le
    refine hT_le.trans (covering_card_rpow_bound hm hK_ge_one hC₁
      (Nat.cast_nonneg _) ?_ hTH_card_le)
    rw [hT₁_card]
    exact hT₀_card
  have hH'_sub_sum : (H' : Set G) ⊆ iterSumSet ℓ (A : Set G) - iterSumSet ℓ (A : Set G) := by
    have h1 : (H' : Set G) ⊆ (H : Set G) := hH'H
    have h2 : iterSumSet ℓ S₀ ⊆ iterSumSet ℓ (A : Set G) - iterSumSet ℓ (A : Set G) := by
      simpa only [S₀, hA₀_coe] using iterSumSet_translate_union_neg_subset ha₀ ℓ
    exact h1.trans (hH_sub_S₀.trans h2)
  have hℓ_bound' : (ℓ : ℝ) ≤
      C₂ * (2 + (m : ℝ) * Real.log K) ^ (C₃ * (m : ℝ) ^ 3 * Real.log m) := by
    have hmul_le : (m : ℝ) * ruzsaDistPMF U_A₀ U_A₀ ≤ (m : ℝ) * Real.log K :=
      mul_le_mul_of_nonneg_left hdist_AA₀ hm_pos.le
    have hbase : 2 + (m : ℝ) * ruzsaDistPMF U_A₀ U_A₀ ≤ 2 + (m : ℝ) * Real.log K := by
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hbase
      (by positivity : 0 ≤ C₃ * (m : ℝ) ^ 3 * Real.log m)
    exact hℓ_bound.trans (mul_le_mul_of_nonneg_left hpow hC₂.le)
  exact ⟨H', hH'_fin, T, ℓ, hA_cov_H', hT_card_bound, hH'_card_le, hH'_sub_sum, hℓ_bound'⟩

end CombinatorialPFR

section UniformCombinatorialPFR

/-- **Uniform-constant combinatorial PFR from `EntropicPFRBoundedTorsion`**: produces absolute
constants `C_cov, C_len, C_len_exp > 0` uniform over all bounded-torsion abelian groups
`G : Type u`, nonempty finite subsets `A ⊆ G`, and doubling parameters `K`. -/
theorem combinatorialPFRBoundedTorsion_of_entropic.{u}
    (hEnt : EntropicPFRBoundedTorsion.{u}) :
    ∃ C_cov C_len C_len_exp : ℝ, 0 < C_cov ∧ 0 < C_len ∧ 0 < C_len_exp ∧
      ∀ {G : Type u} [AddCommGroup G] [DecidableEq G] {m : ℕ},
        2 ≤ m → (∀ g : G, m • g = 0) →
        ∀ {A : Finset G}, A.Nonempty → ∀ {K : ℝ},
          ((A + A).card : ℝ) ≤ K * A.card →
          ∃ (H' : AddSubgroup G) (_ : Finite H') (T : Finset G) (ℓ' : ℕ),
            (A : Set G) ⊆ (T : Set G) + (H' : Set G) ∧
            (T.card : ℝ) ≤ (2 * K) ^ (C_cov * (m : ℝ) ^ 3) ∧
            Nat.card H' ≤ A.card ∧
            (H' : Set G) ⊆ iterSumSet ℓ' (A : Set G) - iterSumSet ℓ' (A : Set G) ∧
            (ℓ' : ℝ) ≤
              C_len * (2 + (m : ℝ) * Real.log K) ^ (C_len_exp * (m : ℝ) ^ 3 * Real.log m) := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hEnt_app⟩ := hEnt
  refine ⟨2 + 4 * C₁, C₂, C₃, by linarith, hC₂, hC₃, ?_⟩
  intro G _ _ m hm htors A hA K hdouble
  refine marton_conjecture_of_entropic_constants hm htors hC₁ hC₂ hC₃ ?_ hA hdouble
  intro p q hp hq S h0 hS_symm hpS hqS
  obtain ⟨H, hH_fin, hpH, hqH, hsupp⟩ := hEnt_app hm htors p q hp hq
  obtain ⟨ℓ, hH_sub, hℓ⟩ := hsupp h0 hS_symm hpS hqS
  exact ⟨H, hH_fin, ℓ, hpH, hqH, hH_sub, hℓ⟩

/-- **Main Combinatorial Theorem (`Theorem \label{mainthm}`, Appendix B `\label{comb-app}`)**:
deduction of Marton's conjecture in bounded-torsion abelian groups with uniform absolute
constants `C_cov, C_len, C_len_exp > 0` from `EntropicPFRBoundedTorsion`. -/
theorem marton_conjecture_bounded_torsion_of_entropic.{u}
    (hEnt : EntropicPFRBoundedTorsion.{u}) :
    ∃ C_cov C_len C_len_exp : ℝ, 0 < C_cov ∧ 0 < C_len ∧ 0 < C_len_exp ∧
      ∀ {G : Type u} [AddCommGroup G] [DecidableEq G] {m : ℕ},
        2 ≤ m → (∀ g : G, m • g = 0) →
        ∀ {A : Finset G}, A.Nonempty → ∀ {K : ℝ},
          ((A + A).card : ℝ) ≤ K * A.card →
          ∃ (H' : AddSubgroup G) (_ : Finite H') (T : Finset G) (ℓ' : ℕ),
            (A : Set G) ⊆ (T : Set G) + (H' : Set G) ∧
            (T.card : ℝ) ≤ (2 * K) ^ (C_cov * (m : ℝ) ^ 3) ∧
            Nat.card H' ≤ A.card ∧
            (H' : Set G) ⊆ iterSumSet ℓ' (A : Set G) - iterSumSet ℓ' (A : Set G) ∧
            (ℓ' : ℝ) ≤
              C_len * (2 + (m : ℝ) * Real.log K) ^ (C_len_exp * (m : ℝ) ^ 3 * Real.log m) :=
  combinatorialPFRBoundedTorsion_of_entropic hEnt

end UniformCombinatorialPFR

end Papers.arxiv_2404_02244

end
