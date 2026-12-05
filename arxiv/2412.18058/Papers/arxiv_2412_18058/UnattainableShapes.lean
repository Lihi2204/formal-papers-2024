module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha Du Preez, William Q. Erickson,
   Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski,
   Kyle Rosengartner, "Robinson-Schensted shapes arising from cycle decompositions",
   arXiv:2412.18058 (v1), https://arxiv.org/abs/2412.18058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.InvolutionColumns
public import Papers.arxiv_2412_18058.BoundingBox

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Factors
import TauCeti.Combinatorics.Young.Schensted.Symmetry

/-!
# Unattainable Shapes in the Bounding Box

Formalizes Section 5 (Lemma 5.1, `main.tex:1579-1709`) of
`arXiv:2412.18058v1` under standard Lean axioms inside `namespace Papers.arxiv_2412_18058`:
`unattainable_one_fixed_balanced`, `unattainable_equal_almost_hook_row`,
`unattainable_equal_almost_hook_col`, `unattainable_four_two_two_two_two`,
`unattainable_five_three_two_two_two_two`, and `lemma_unattainable`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2412_18058
open TauCeti

/-! ### Partition, cycle-factor, and subsequence helpers -/

private theorem rowLen_ofPartition_eq_getD_of_parts_eq {n : ℕ} {lam : n.Partition} {l : List ℕ}
    (hlam : lam.parts = (l : Multiset ℕ)) (hsort : l.Pairwise (· ≥ ·)) (i : ℕ) :
    (YoungDiagram.ofPartition lam).rowLen i = l.getD i 0 := by
  rw [YoungDiagram.rowLen_ofPartition, List.Perm.eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) (lam.parts.pairwise_sort (· ≥ ·)) hsort
    (by rw [hlam]; exact Multiset.coe_eq_coe.mp ((l : Multiset ℕ).sort_eq (r := (· ≥ ·))))]

private theorem maxIncUnion_one_le_of_indiscrete {k : ℕ} (hk : 2 ≤ k) {τ : Equiv.Perm (Fin k)}
    (hτ : τ ∈ conjClass (Nat.Partition.indiscrete k)) :
    List.maxIncUnion 1 (List.ofFn τ) ≤ k - 1 := by
  have h := (mem_boundingBox_iff.mp (rskShape_mem_boundingBox hτ)).2
  rw [boundingColBound_apply, Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton,
    Multiset.count_singleton] at h
  simp only [show (1 : ℕ) ≠ k by omega, ↓reduceIte, add_zero] at h
  rwa [maxIncUnion_one_eq_rowLen_zero_rsk, ← rskShape_apply]

private theorem maxDecUnion_one_le_of_indiscrete {k : ℕ} (hk : 3 ≤ k) {τ : Equiv.Perm (Fin k)}
    (hτ : τ ∈ conjClass (Nat.Partition.indiscrete k)) :
    List.maxDecUnion 1 (List.ofFn τ) ≤ k - 1 := by
  have h := (mem_boundingBox_iff.mp (rskShape_mem_boundingBox hτ)).1
  rw [boundingRowBound_apply, Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton,
    Multiset.count_singleton] at h
  simp only [Multiset.mem_singleton, show (2 : ℕ) ≠ k by omega, show (1 : ℕ) ≠ k by omega,
    ↓reduceIte, add_zero] at h
  rwa [maxDecUnion_one_eq_colLen_zero_rsk, ← rskShape_apply]

private theorem cycle_pow_eq_one_of_apply_eq {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : c.IsCycle)
    {x : Fin n} (hx : x ∈ c.support) {r : ℕ} (heq : (c ^ r) x = x) : c ^ r = 1 := by
  apply Equiv.Perm.ext; intro y; rw [Equiv.Perm.one_apply]
  by_cases hy : y ∈ c.support
  · obtain ⟨k, hky⟩ := hc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
    rw [← hky, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add,
      Equiv.Perm.mul_apply, zpow_natCast, heq]
  · have hfix : c y = y := Equiv.Perm.notMem_support.mp hy
    clear heq; induction r with | zero => simp | succ _ ih => simp [pow_succ', ih, hfix]

private theorem orderOf_eq_of_indiscrete {m : ℕ} (hm : 2 ≤ m) {τ : Equiv.Perm (Fin m)}
    (hτ : τ ∈ conjClass (Nat.Partition.indiscrete m)) : orderOf τ = m := by
  rw [← Equiv.Perm.lcm_parts_partition, ← Equiv.Perm.fullCycleType_def, mem_conjClass_iff.mp hτ,
    Nat.Partition.indiscrete_parts (by omega), Multiset.lcm_singleton, normalize_eq]

private theorem cycle_pow_ne_self_of_lt {m : ℕ} (hm : 2 ≤ m) {τ : Equiv.Perm (Fin m)}
    (hτ : τ ∈ conjClass (Nat.Partition.indiscrete m)) (a : Fin m) (r : ℕ)
    (hr0 : 0 < r) (hrm : r < m) : (τ ^ r) a ≠ a := fun heq ↦ by
  have hcyc : τ.IsCycle ∧ τ.support.card = m := by
    rw [← Equiv.Perm.cycleType_eq_singleton_iff, ← Equiv.Perm.filter_fullCycleType_eq_cycleType,
      mem_conjClass_iff.mp hτ, Nat.Partition.indiscrete_parts (by omega)]; simp [hm]
  have hpow := cycle_pow_eq_one_of_apply_eq hcyc.1 (Finset.eq_univ_of_card τ.support
    (by rw [hcyc.2, Fintype.card_fin]) ▸ Finset.mem_univ a) heq
  exact absurd (Nat.le_of_dvd hr0 (orderOf_eq_of_indiscrete hm hτ ▸
    orderOf_dvd_of_pow_eq_one hpow)) (not_le_of_gt hrm)

private theorem cycle_pow_self {m : ℕ} (hm : 2 ≤ m) {τ : Equiv.Perm (Fin m)}
    (hτ : τ ∈ conjClass (Nat.Partition.indiscrete m)) (a : Fin m) : (τ ^ m) a = a := by
  have hp := pow_orderOf_eq_one τ; rw [orderOf_eq_of_indiscrete hm hτ] at hp; rw [hp]; rfl

private theorem card_le_maxIncUnion_of_forall_lt {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} (hS : ∀ ⦃x y : Fin n⦄, x ∈ S → y ∈ S → x < y → σ x < σ y) :
    S.card ≤ List.maxIncUnion 1 (List.ofFn σ) :=
  le_maxIncUnion_one_iff_exists_strictMono.mpr
    ⟨(S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _), fun _ _ h ↦ hS
      ((S.orderIsoOfFin rfl) _).2 ((S.orderIsoOfFin rfl) _).2
      ((S.orderIsoOfFin rfl).strictMono h)⟩

private theorem card_le_maxDecUnion_of_forall_lt {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} (hS : ∀ ⦃x y : Fin n⦄, x ∈ S → y ∈ S → x < y → σ y < σ x) :
    S.card ≤ List.maxDecUnion 1 (List.ofFn σ) :=
  le_maxDecUnion_one_iff_exists_strictAnti.mpr
    ⟨(S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _), fun _ _ h ↦ hS
      ((S.orderIsoOfFin rfl) _).2 ((S.orderIsoOfFin rfl) _).2
      ((S.orderIsoOfFin rfl).strictMono h)⟩

private def emb3 {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun | 0 => a | 1 => b | 2 => c) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact hab | exact hab.trans hbc | exact hbc

private theorem three_le_maxIncUnion_one {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (h1 : σ a < σ b) (h2 : σ b < σ c) :
    3 ≤ List.maxIncUnion 1 (List.ofFn σ) :=
  le_maxIncUnion_one_iff_exists_strictMono.mpr ⟨emb3 hab hbc, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact h1 | exact h1.trans h2 | exact h2⟩

private theorem three_le_maxDecUnion_one {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (h1 : σ b < σ a) (h2 : σ c < σ b) :
    3 ≤ List.maxDecUnion 1 (List.ofFn σ) :=
  le_maxDecUnion_one_iff_exists_strictAnti.mpr ⟨emb3 hab hbc, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact h1 | exact h2.trans h1 | exact h2⟩

private theorem two_cycles_missing_pair {n m : ℕ} (hm : 2 ≤ m) (hn : n = 2 * m)
    {σ : Equiv.Perm (Fin n)} (hσ : σ.fullCycleType = (([m, m] : List ℕ) : Multiset ℕ))
    (S : Finset (Fin n)) (hScard : S.card = 2 * m - 2)
    (hS_le : ∀ (h : Fin m ↪o Fin n) (π : Equiv.Perm (Fin m)), (∀ r, σ (h r) = h (π r)) →
      π ∈ conjClass (Nat.Partition.indiscrete m) →
      (Finset.univ.filter fun r ↦ h r ∈ S).card ≤ m - 1) :
    ∃ (f g : Fin m ↪o Fin n) (τ υ : Equiv.Perm (Fin m)) (a b : Fin m),
      τ ∈ conjClass (Nat.Partition.indiscrete m) ∧ υ ∈ conjClass (Nat.Partition.indiscrete m) ∧
      Disjoint (Set.range f) (Set.range g) ∧ (∀ r, σ (f r) = f (τ r)) ∧
      (∀ r, σ (g r) = g (υ r)) ∧ (∀ r ≠ a, f r ∈ S) ∧ (∀ s ≠ b, g s ∈ S) ∧
      (∀ x ∉ S, x = f a ∨ x = g b) ∧ f a < g b := by
  have hct : σ.cycleType = (([m, m] : List ℕ) : Multiset ℕ) := by
    rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType, hσ]; simp [hm]
  obtain ⟨c₁, c₂, hne, hset⟩ := Finset.card_eq_two.mp (by
    simpa [Equiv.Perm.cycleType_def] using congrArg Multiset.card hct)
  have ⟨hc₁, hc₂⟩ : c₁ ∈ σ.cycleFactorsFinset ∧ c₂ ∈ σ.cycleFactorsFinset := by simp [hset]
  have hc₁p := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁
  have hc₂p := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂
  have hdisj_s : Disjoint c₁.support c₂.support := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (σ.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂ hne x).elim
      (Equiv.Perm.mem_support.mp h1) (Equiv.Perm.mem_support.mp h2)
  have hc_len (c : Equiv.Perm (Fin n)) (hc : c ∈ σ.cycleFactorsFinset) : c.support.card = m := by
    simpa [hct] using (Equiv.Perm.cycleType_def σ ▸ Multiset.mem_map.mpr ⟨c, hc, rfl⟩ :
      c.support.card ∈ σ.cycleType)
  have hc1m := hc_len c₁ hc₁; have hc2m := hc_len c₂ hc₂
  let e₁ := c₁.support.orderIsoOfFin hc1m; let e₂ := c₂.support.orderIsoOfFin hc2m
  let f : Fin m ↪o Fin n := e₁.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ c₁.support))
  let g : Fin m ↪o Fin n := e₂.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ c₂.support))
  let τ := e₁.toEquiv.symm.permCongr c₁.subtypePermOfSupport
  let υ := e₂.toEquiv.symm.permCongr c₂.subtypePermOfSupport
  have hcyc (c : Equiv.Perm (Fin n)) (hc : c.IsCycle) (e : Fin m ≃o ↥c.support) :
      e.toEquiv.symm.permCongr c.subtypePermOfSupport ∈
        conjClass (Nat.Partition.indiscrete m) := by
    rw [mem_conjClass_iff, Nat.Partition.indiscrete_parts (by omega)]
    simpa only [Fintype.card_fin] using Equiv.Perm.fullCycleType_of_forall_sameCycle _
      (x := (⟨0, by omega⟩ : Fin m)) fun s ↦ by
        simpa using (Equiv.Perm.sameCycle_permCongr c.subtypePermOfSupport e.toEquiv.symm).mpr
          (Equiv.Perm.sameCycle_subtypePerm.mpr (hc.sameCycle
            (Equiv.Perm.mem_support.mp (e ⟨0, by omega⟩).2)
            (Equiv.Perm.mem_support.mp (e s).2)))
  have hdisj : Disjoint (Set.range f) (Set.range g) := Set.disjoint_range_iff.mpr fun r s h ↦
    Finset.disjoint_left.mp hdisj_s (e₁ r).2 (show f r ∈ c₂.support from h ▸ (e₂ s).2)
  have hu : c₁.support ∪ c₂.support = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_union_of_disjoint hdisj_s, hc1m, hc2m, Fintype.card_fin]; omega)
  have hcov (x : Fin n) : x ∈ Set.range f ∨ x ∈ Set.range g :=
    (Finset.mem_union.mp (hu ▸ Finset.mem_univ x)).elim
      (fun h ↦ .inl ⟨e₁.symm ⟨x, h⟩, congrArg Subtype.val (e₁.apply_symm_apply ⟨x, h⟩)⟩)
      (fun h ↦ .inr ⟨e₂.symm ⟨x, h⟩, congrArg Subtype.val (e₂.apply_symm_apply ⟨x, h⟩)⟩)
  have hfσ (r : Fin m) : σ (f r) = f (τ r) := (hc₁p.2 _ (e₁ r).2).symm.trans
    (by simp [f, τ, Equiv.permCongr_apply, Equiv.Perm.subtypePermOfSupport])
  have hgσ (r : Fin m) : σ (g r) = g (υ r) := (hc₂p.2 _ (e₂ r).2).symm.trans
    (by simp [g, υ, Equiv.permCongr_apply, Equiv.Perm.subtypePermOfSupport])
  let S₁ := Finset.univ.filter fun r ↦ f r ∈ S; let S₂ := Finset.univ.filter fun r ↦ g r ∈ S
  have hτ := hcyc c₁ hc₁p.1 e₁; have hυ := hcyc c₂ hc₂p.1 e₂
  have hS₁ : S₁.card ≤ m - 1 := hS_le f τ hfσ hτ; have hS₂ : S₂.card ≤ m - 1 := hS_le g υ hgσ hυ
  have hS_sum : S₁.card + S₂.card = S.card := by
    rw [← Finset.card_image_of_injective S₁ f.injective,
      ← Finset.card_image_of_injective S₂ g.injective, ← Finset.card_union_of_disjoint
        (Finset.disjoint_coe.mp (hdisj.mono (by simp) (by simp)))]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_image, S₁, S₂, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨by rintro (⟨_, h, rfl⟩ | ⟨_, h, rfl⟩) <;> exact h, fun hx ↦ (hcov x).elim
      (fun ⟨r, hr⟩ ↦ .inl ⟨r, hr ▸ hx, hr⟩) (fun ⟨s, hs⟩ ↦ .inr ⟨s, hs ▸ hx, hs⟩)⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ((Finset.card_compl S₁).trans (by simp; omega))
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp ((Finset.card_compl S₂).trans (by simp; omega))
  have hf_mem (r : Fin m) (hr : r ≠ a) : f r ∈ S :=
    by_contra fun hn ↦ hr (Finset.mem_singleton.mp (ha ▸ by simp [S₁, hn]))
  have hg_mem (s : Fin m) (hs : s ≠ b) : g s ∈ S :=
    by_contra fun hn ↦ hs (Finset.mem_singleton.mp (hb ▸ by simp [S₂, hn]))
  have hmiss (x : Fin n) (hx : x ∉ S) : x = f a ∨ x = g b := (hcov x).elim
    (fun ⟨r, hr⟩ ↦ .inl (hr ▸ congrArg f (by_contra fun h ↦ hx (hr ▸ hf_mem r h))))
    (fun ⟨s, hs⟩ ↦ .inr (hs ▸ congrArg g (by_contra fun h ↦ hx (hs ▸ hg_mem s h))))
  exact (lt_or_gt_of_ne fun h ↦ Set.disjoint_left.mp hdisj ⟨a, rfl⟩ ⟨b, h.symm⟩).elim
    (fun h ↦ ⟨f, g, τ, υ, a, b, hτ, hυ, hdisj, hfσ, hgσ, hf_mem, hg_mem, hmiss, h⟩)
    (fun h ↦ ⟨g, f, υ, τ, b, a, hυ, hτ, hdisj.symm, hgσ, hfσ, hg_mem, hf_mem,
      fun x hx ↦ (hmiss x hx).symm, h⟩)

/-! ### Part (1): `(n/2, n/2) ∉ attainableShapes (n - 1, 1)` for even `n ≥ 2` -/

/-- Lemma 5.1(1): for even $n \ge 2$, $(n/2, n/2) \notin \mathcal{S}_{(n-1, 1)}$. -/
theorem unattainable_one_fixed_balanced {n : ℕ} (hdvd : 2 ∣ n) {α lam : n.Partition}
    (hα : α.parts = (([n - 1, 1] : List ℕ) : Multiset ℕ))
    (hlam : lam.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ)) :
    lam ∉ attainableShapes α := by
  have hm_pos : 0 < n / 2 := lam.parts_pos (by rw [hlam]; simp)
  rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | _
  · intro hmem; have hb := (mem_boundingBox_iff.mp (attainableShapes_subset_boundingBox α hmem)).1
    rw [boundingRowBound_apply, hα, YoungDiagram.colLen_zero_ofPartition, hlam] at hb; simp at hb
  · obtain ⟨m, rfl⟩ := hdvd; have hm2 : 2 ≤ m := by omega
    rw [show 2 * m / 2 = m by omega] at hlam
    intro hmem; obtain ⟨σ, hσ_parts, hσ_sh⟩ := mem_attainableShapes_iff.mp hmem
    have hdesc1 : List.maxDecUnion 1 (List.ofFn σ) = 2 := by
      rw [maxDecUnion_one_eq_colLen_zero_rsk, ← rskShape_apply, hσ_sh,
        YoungDiagram.colLen_zero_ofPartition, hlam]; simp
    have hrow := rowLen_ofPartition_eq_getD_of_parts_eq hlam (by simp)
    have hasc1 : List.maxIncUnion 1 (List.ofFn σ) = m := by
      rw [maxIncUnion_one_eq_rowLen_zero_rsk, ← rskShape_apply, hσ_sh, hrow 0]; simp
    have hasc2 : List.maxIncUnion 2 (List.ofFn σ) = 2 * m := by
      rw [← Equiv.Perm.sum_range_rowLen_ofPartition_rsk, ← rskShape_apply, hσ_sh,
        Finset.sum_range_succ, Finset.sum_range_one, hrow 0, hrow 1]; simp [two_mul]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (show σ.supportᶜ.card = 1 by
      rw [Finset.card_compl, ← Equiv.Perm.count_one_fullCycleType, hσ_parts, hα]
      simp [show 2 * m - 1 ≠ 1 by omega])
    have hσu : σ u = u := Equiv.Perm.notMem_support.mp (by rw [← Finset.mem_compl, hu_eq]; simp)
    have hpig (A : Finset (Fin (2 * m))) (h : A.image (⇑σ) ⊆ A) : A.image (⇑σ) = A :=
      Finset.eq_of_subset_of_card_le h (by rw [Finset.card_image_of_injective _ σ.injective])
    have hlt_u (x : Fin (2 * m)) (hxu : x < u) : σ x < u := by_contra fun hge ↦ by
      have hux := lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ hxu.ne (σ.injective (hσu.trans h)).symm)
      obtain ⟨y, huy, hσyu⟩ : ∃ y : Fin (2 * m), u < y ∧ σ y < u := by_contra fun hnone ↦ by
        push Not at hnone
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp ((hpig (Finset.Ici u) fun z hz ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_Ici.mpr ((Finset.mem_Ici.mp hy).eq_or_lt.elim (· ▸ hσu.ge) (hnone y))
          ).symm ▸ Finset.mem_Ici.mpr hux.le)
        exact absurd (σ.injective hyx) (lt_of_lt_of_le hxu (Finset.mem_Ici.mp hy)).ne'
      have := three_le_maxDecUnion_one hxu huy (hσu.symm ▸ hux) (hσu.symm ▸ hσyu); omega
    have hgt_u (y : Fin (2 * m)) (huy : u < y) : u < σ y := by_contra fun hle ↦ by
      rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
      · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp ((hpig (Finset.Iio u) fun z hz ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_Iio.mpr (hlt_u x (Finset.mem_Iio.mp hx))).symm ▸
            Finset.mem_Iio.mpr hlt)
        exact absurd (σ.injective hxy) (lt_trans (Finset.mem_Iio.mp hx) huy).ne
      · exact huy.ne' (σ.injective (heq.trans hσu.symm))
    obtain ⟨U, ⟨C, hC, rfl⟩, hUcard⟩ := List.exists_isIncUnion_card_eq_maxIncUnion 2 (List.ofFn σ)
    rw [hasc2] at hUcard
    let e := Fin.castOrderIso (List.length_ofFn (f := σ))
    have hUu : Finset.univ.biUnion C = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hUcard])
    let col : Fin (2 * m) → Fin 2 := fun x ↦ if e.symm x ∈ C 0 then 0 else 1
    have hcol : ∀ ⦃x y : Fin (2 * m)⦄, col x = col y → x < y → σ x < σ y := fun x y hxy hlt ↦ by
      have hlt' : e.symm x < e.symm y := e.symm.strictMono hlt
      by_cases hx : e.symm x ∈ C 0
      · have hy : e.symm y ∈ C 0 := by_contra fun hy ↦ by simp [col, hx, hy] at hxy
        simpa [e] using (hC 0) hx hy hlt'
      · have hy : e.symm y ∉ C 0 := fun hy ↦ by simp [col, hx, hy] at hxy
        have hmem (z : Fin (2 * m)) (hz : e.symm z ∉ C 0) : e.symm z ∈ C 1 := by
          obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.mp (hUu ▸ Finset.mem_univ (e.symm z))
          fin_cases t
          · exact absurd ht hz
          · exact ht
        simpa [e] using (hC 1) (hmem x hx) (hmem y hy) hlt'
    set I := Finset.univ.erase u; have hI : I.card = 2 * m - 1 := by simp [I]
    have hsplit := Finset.card_filter_add_card_filter_not (s := I) (col · = 0)
    have hle1 : (I.filter (fun x ↦ ¬ col x = 0)).card ≤ (I.filter (col · = 1)).card :=
      Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        Fin.ext (by have := (col x).isLt; have := (Finset.mem_filter.mp hx).2; omega)⟩
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 2, m ≤ (I.filter (col · = c₀)).card :=
      if h0 : m ≤ (I.filter (col · = 0)).card then ⟨0, h0⟩ else ⟨1, by omega⟩
    have hT_le : (insert u (I.filter (col · = c₀))).card ≤ List.maxIncUnion 1 (List.ofFn σ) :=
      card_le_maxIncUnion_of_forall_lt fun x y hx hy hxy ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
        exacts [absurd hxy (lt_irrefl _), hσu.symm ▸ hgt_u y hxy, hσu.symm ▸ hlt_u x hxy,
          hcol ((Finset.mem_filter.mp hx').2.trans (Finset.mem_filter.mp hy').2.symm) hxy]
    rw [Finset.card_insert_of_notMem (by simp [I]), hasc1] at hT_le; omega

/-! ### Parts (2) & (3): `(n - 2, 1, 1)` and `(3, 1^(n-3))` outside `attainableShapes` -/

/-- Lemma 5.1(2): for even $n \ge 4$, $(n - 2, 1, 1) \notin \mathcal{S}_{(n/2, n/2)}$. -/
theorem unattainable_equal_almost_hook_row {n : ℕ} (hdvd : 2 ∣ n) {α lam : n.Partition}
    (hα : α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ))
    (hlam : lam.parts = (([n - 2, 1, 1] : List ℕ) : Multiset ℕ)) :
    lam ∉ attainableShapes α := by
  have hn2_pos : 0 < n - 2 := lam.parts_pos (by rw [hlam]; simp)
  obtain ⟨m, rfl⟩ := hdvd; have hm2 : 2 ≤ m := by omega
  rw [show 2 * m / 2 = m by omega] at hα
  intro hmem; obtain ⟨σ, hσ_parts, hσ_sh⟩ := mem_attainableShapes_iff.mp hmem
  rcases eq_or_lt_of_le hm2 with rfl | _
  · have hord : orderOf σ = 2 := by
      rw [← Equiv.Perm.lcm_parts_partition, ← Equiv.Perm.fullCycleType_def, hσ_parts, hα]; decide
    have h0 := Equiv.Perm.numOddCols_rsk_eq_count_one_fullCycleType
      (sq σ ▸ hord ▸ pow_orderOf_eq_one σ)
    rw [hσ_parts, hα, show (([2, 2] : List ℕ) : Multiset ℕ).count 1 = 0 by decide] at h0
    have hpos : 0 < (YoungDiagram.ofPartition lam).numOddCols := by
      rw [YoungDiagram.numOddCols_def]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by rw [rowLen_ofPartition_eq_getD_of_parts_eq hlam (by decide) 0]; decide),
        by rw [YoungDiagram.colLen_zero_ofPartition, hlam]; decide⟩⟩
    rw [← hσ_sh, rskShape_apply] at hpos; omega
  · have hsort : [2 * m - 2, 1, 1].Pairwise (· ≥ ·) := by simp [show 1 ≤ 2 * m - 2 by omega]
    have hrow := rowLen_ofPartition_eq_getD_of_parts_eq hlam hsort
    have hasc1 : List.maxIncUnion 1 (List.ofFn σ) = 2 * m - 2 := by
      rw [maxIncUnion_one_eq_rowLen_zero_rsk, ← rskShape_apply, hσ_sh, hrow 0]; simp
    have hasc2 : List.maxIncUnion 2 (List.ofFn σ) = 2 * m - 1 := by
      rw [← Equiv.Perm.sum_range_rowLen_ofPartition_rsk, ← rskShape_apply, hσ_sh,
        Finset.sum_range_succ, Finset.sum_range_one, hrow 0, hrow 1]; simp; omega
    obtain ⟨emb, hemb⟩ := le_maxIncUnion_one_iff_exists_strictMono.mp hasc1.ge
    let S : Finset (Fin (2 * m)) := Finset.univ.map emb.toEmbedding
    have hSmono : ∀ ⦃x y : Fin (2 * m)⦄, x ∈ S → y ∈ S → x < y → σ x < σ y :=
      fun x y hx hy hxy ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hy
        exact hemb (emb.lt_iff_lt.mp hxy)
    obtain ⟨f, g, τ, υ, a, b, hτ, hυ, hdisj, hfσ, hgσ, hf_mem, hg_mem, hmiss, hlt⟩ :=
      two_cycles_missing_pair hm2 rfl (hσ_parts.trans hα) S (by simp [S]) fun h π hσπ hπ ↦
        le_trans (card_le_maxIncUnion_of_forall_lt fun r s hr hs hrs ↦ h.lt_iff_lt.mp
          (hσπ r ▸ hσπ s ▸ hSmono (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2
            (h.strictMono hrs))) (maxIncUnion_one_le_of_indiscrete hm2 hπ)
    have hnot_asc : ¬ f (τ a) < g (υ b) := fun hinc ↦ by
      let e := Fin.castOrderIso (List.length_ofFn (f := σ))
      let S₀ := Finset.univ.filter (fun i : Fin (List.ofFn σ).length ↦ e i ∈ S)
      let S₁ := Finset.univ.filter (fun i : Fin (List.ofFn σ).length ↦ e i ∉ S)
      let C : Fin 2 → Finset (Fin (List.ofFn σ).length) := ![S₀, S₁]
      have hC : ∀ t, List.IsIncPosChain (List.ofFn σ) (C t) := fun t i j hi hj hij ↦ by
        simp only [Fin.getElem_fin, List.getElem_ofFn]
        fin_cases t
        · obtain ⟨_, hiS⟩ := Finset.mem_filter.mp hi
          obtain ⟨_, hjS⟩ := Finset.mem_filter.mp hj
          exact hSmono hiS hjS (e.strictMono hij)
        · obtain ⟨_, hiS⟩ := Finset.mem_filter.mp hi
          obtain ⟨_, hjS⟩ := Finset.mem_filter.mp hj
          rcases hmiss (e i) hiS with hii | hii <;> rcases hmiss (e j) hjS with hjj | hjj
          · exact absurd (e.strictMono hij) (by rw [hii, hjj]; exact lt_irrefl _)
          · change σ (e i) < σ (e j); rw [hii, hjj, hfσ, hgσ]; exact hinc
          · exact absurd (lt_trans hlt (hii ▸ hjj ▸ e.strictMono hij)) (lt_irrefl _)
          · exact absurd (e.strictMono hij) (by rw [hii, hjj]; exact lt_irrefl _)
      have hU : List.IsIncUnion 2 (List.ofFn σ) Finset.univ := ⟨C, hC, by
        ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
        by_cases hi : e i ∈ S
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
      have h2m := hU.card_le_maxIncUnion
      simp only [Finset.card_univ, Fintype.card_fin, List.length_ofFn] at h2m
      omega
    have hstep (k : ℕ) (hk : k ≤ m - 1) : g ((υ ^ (k + 1)) b) < f ((τ ^ (k + 1)) a) := by
      induction k with
      | zero =>
        simpa using lt_of_le_of_ne (not_lt.mp hnot_asc)
          (fun h ↦ Set.disjoint_left.mp hdisj ⟨τ a, h.symm⟩ ⟨υ b, rfl⟩)
      | succ k ih =>
        have ha' := cycle_pow_ne_self_of_lt hm2 hτ a (k + 1) (by omega) (by omega)
        have hb' := cycle_pow_ne_self_of_lt hm2 hυ b (k + 1) (by omega) (by omega)
        have hasc := hSmono (hg_mem _ hb') (hf_mem _ ha') (ih (by omega))
        rw [hgσ, hfσ] at hasc; simpa [pow_succ', Equiv.Perm.mul_apply] using hasc
    exact lt_asymm hlt <| by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ m), cycle_pow_self hm2 hτ a,
        cycle_pow_self hm2 hυ b] using hstep (m - 1) le_rfl

/-- Lemma 5.1(3): for $4 \mid n$, $(3, 1^{n-3}) \notin \mathcal{S}_{(n/2, n/2)}$. -/
theorem unattainable_equal_almost_hook_col {n : ℕ} (hdvd : 4 ∣ n) {α lam : n.Partition}
    (hα : α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ))
    (hlam : lam.parts = ((3 :: List.replicate (n - 3) 1 : List ℕ) : Multiset ℕ)) :
    lam ∉ attainableShapes α := by
  have hm_pos : 0 < n / 2 := α.parts_pos (by rw [hα]; simp)
  obtain ⟨l, rfl⟩ := hdvd; have hl1 : 1 ≤ l := by omega
  rw [show 4 * l / 2 = 2 * l by omega] at hα; intro hmem
  rcases eq_or_lt_of_le hl1 with rfl | hl2
  · have hb := (mem_boundingBox_iff.mp (attainableShapes_subset_boundingBox α hmem)).2
    rw [boundingColBound_apply, hα, rowLen_ofPartition_eq_getD_of_parts_eq hlam (by decide) 0]
      at hb; simp at hb
  · have h4l : 4 * l = 2 * (2 * l) := by omega
    obtain ⟨σ, hσ_parts, hσ_sh⟩ := mem_attainableShapes_iff.mp hmem
    have hsort : (3 :: List.replicate (4 * l - 3) 1).Pairwise (· ≥ ·) :=
      List.pairwise_cons.mpr ⟨fun x hx ↦ by rw [List.mem_replicate] at hx; omega,
        List.pairwise_replicate.mpr (.inr le_rfl)⟩
    have hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 2 * (2 * l) - 2 := by
      rw [YoungDiagram.colLen_zero_ofPartition, hlam]; simp [h4l]; omega
    have hcol1 : (YoungDiagram.ofPartition lam).colLen 1 = 1 := by
      have h0 : (0, 1) ∈ YoungDiagram.ofPartition lam := by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofPartition_eq_getD_of_parts_eq hlam hsort 0]
        simp
      have h1 : (1, 1) ∉ YoungDiagram.ofPartition lam := by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofPartition_eq_getD_of_parts_eq hlam hsort 1]
        simp [show 0 < 4 * l - 3 by omega]
      rw [YoungDiagram.mem_iff_lt_colLen] at h0 h1; omega
    have hdesc1 : List.maxDecUnion 1 (List.ofFn σ) = 2 * (2 * l) - 2 := by
      rw [maxDecUnion_one_eq_colLen_zero_rsk, ← rskShape_apply, hσ_sh, hcol0]
    have hdesc2 : List.maxDecUnion 2 (List.ofFn σ) = 2 * (2 * l) - 1 := by
      rw [← Equiv.Perm.sum_range_colLen_ofPartition_rsk, ← rskShape_apply, hσ_sh,
        Finset.sum_range_succ, Finset.sum_range_one, hcol0, hcol1]; omega
    obtain ⟨emb, hemb⟩ := le_maxDecUnion_one_iff_exists_strictAnti.mp hdesc1.ge
    let S : Finset (Fin (4 * l)) := Finset.univ.map emb.toEmbedding
    have hSanti : ∀ ⦃x y : Fin (4 * l)⦄, x ∈ S → y ∈ S → x < y → σ y < σ x :=
      fun x y hx hy hxy ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hy
        exact hemb (emb.lt_iff_lt.mp hxy)
    obtain ⟨f, g, τ, υ, a, b, hτ, hυ, hdisj, hfσ, hgσ, hf_mem, hg_mem, hmiss, hlt⟩ :=
      two_cycles_missing_pair (by omega : 2 ≤ 2 * l) h4l (hσ_parts.trans hα) S (by simp [S])
        fun h π hσπ hπ ↦ le_trans (card_le_maxDecUnion_of_forall_lt fun r s hr hs hrs ↦
          h.lt_iff_lt.mp (hσπ s ▸ hσπ r ▸ hSanti (Finset.mem_filter.mp hr).2
            (Finset.mem_filter.mp hs).2 (h.strictMono hrs)))
          (maxDecUnion_one_le_of_indiscrete (by omega) hπ)
    have hnot_desc : ¬ g (υ b) < f (τ a) := fun hdec ↦ by
      let e := Fin.castOrderIso (List.length_ofFn (f := σ))
      let S₀ := Finset.univ.filter (fun i : Fin (List.ofFn σ).length ↦ e i ∈ S)
      let S₁ := Finset.univ.filter (fun i : Fin (List.ofFn σ).length ↦ e i ∉ S)
      let C : Fin 2 → Finset (Fin (List.ofFn σ).length) := ![S₀, S₁]
      have hC : ∀ t, List.IsDecPosChain (List.ofFn σ) (C t) := fun t i j hi hj hij ↦ by
        simp only [Fin.getElem_fin, List.getElem_ofFn]
        fin_cases t
        · obtain ⟨_, hiS⟩ := Finset.mem_filter.mp hi
          obtain ⟨_, hjS⟩ := Finset.mem_filter.mp hj
          exact hSanti hiS hjS (e.strictMono hij)
        · obtain ⟨_, hiS⟩ := Finset.mem_filter.mp hi
          obtain ⟨_, hjS⟩ := Finset.mem_filter.mp hj
          rcases hmiss (e i) hiS with hii | hii <;> rcases hmiss (e j) hjS with hjj | hjj
          · exact absurd (e.strictMono hij) (by rw [hii, hjj]; exact lt_irrefl _)
          · change σ (e j) < σ (e i); rw [hii, hjj, hfσ, hgσ]; exact hdec
          · exact absurd (lt_trans hlt (hii ▸ hjj ▸ e.strictMono hij)) (lt_irrefl _)
          · exact absurd (e.strictMono hij) (by rw [hii, hjj]; exact lt_irrefl _)
      have hU : List.IsDecUnion 2 (List.ofFn σ) Finset.univ := ⟨C, hC, by
        ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
        by_cases hi : e i ∈ S
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
      have h2m := hU.card_le_maxDecUnion
      simp only [Finset.card_univ, Fintype.card_fin, List.length_ofFn] at h2m
      omega
    have hstep (t : ℕ) (ht : t ≤ 2 * l - 1) :
        if Even t then f ((τ ^ (t + 1)) a) < g ((υ ^ (t + 1)) b)
        else g ((υ ^ (t + 1)) b) < f ((τ ^ (t + 1)) a) := by
      induction t with
      | zero =>
        simpa using lt_of_le_of_ne (not_lt.mp hnot_desc)
          (fun h ↦ Set.disjoint_left.mp hdisj ⟨τ a, h⟩ ⟨υ b, rfl⟩)
      | succ t ih =>
        have ha' := cycle_pow_ne_self_of_lt (by omega) hτ a (t + 1) (by omega) (by omega)
        have hb' := cycle_pow_ne_self_of_lt (by omega) hυ b (t + 1) (by omega) (by omega)
        by_cases hEt : Even t
        · simpa [Nat.even_add_one, hEt, pow_succ', Equiv.Perm.mul_apply, hfσ, hgσ] using
            hSanti (hf_mem _ ha') (hg_mem _ hb') (by simpa [hEt] using ih (by omega))
        · simpa [Nat.even_add_one, hEt, pow_succ', Equiv.Perm.mul_apply, hfσ, hgσ] using
            hSanti (hg_mem _ hb') (hf_mem _ ha') (by simpa [hEt] using ih (by omega))
    exact lt_asymm hlt <| by
      simpa [(show ¬ Even (2 * l - 1) from Nat.not_even_iff_odd.mpr ⟨l - 1, by omega⟩),
        Nat.sub_add_cancel (by omega : 1 ≤ 2 * l), cycle_pow_self (by omega) hτ a,
        cycle_pow_self (by omega) hυ b] using hstep (2 * l - 1) le_rfl

/-! ### Part (4): Ballot characterization of `(2^k)`-shapes and `(4,2)`, `(5,3)` exclusions -/

private def leftToRightMinima {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∀ h : Fin n, h < i → σ i < σ h

private theorem leftToRightMinima_ballot {k : ℕ} {σ : Equiv.Perm (Fin (2 * k))}
    (hasc : List.maxIncUnion 1 (List.ofFn σ) = 2)
    (hdesc : List.maxDecUnion 1 (List.ofFn σ) = k) :
    let M := leftToRightMinima σ
    ∃ (hM : M.card = k) (hMc : Mᶜ.card = k),
      (∀ ⦃i j : Fin (2 * k)⦄, i ∈ M → j ∈ M → i < j → σ j < σ i) ∧
      (∀ ⦃i j : Fin (2 * k)⦄, i ∈ Mᶜ → j ∈ Mᶜ → i < j → σ j < σ i) ∧
      (∀ r : Fin k, (M.orderEmbOfFin hM r).1 < (Mᶜ.orderEmbOfFin hMc r).1) := by
  intro M
  have hM_anti : ∀ ⦃i j : Fin (2 * k)⦄, i ∈ M → j ∈ M → i < j → σ j < σ i :=
    fun _ _ _ hj hij ↦ (Finset.mem_filter.mp hj).2 _ hij
  have hMc_anti : ∀ ⦃i j : Fin (2 * k)⦄, i ∈ Mᶜ → j ∈ Mᶜ → i < j → σ j < σ i :=
    fun i j hi _ hij ↦ by
      obtain ⟨h, hhi, hle⟩ : ∃ h : Fin (2 * k), h < i ∧ σ h ≤ σ i := by
        simpa [M, leftToRightMinima] using Finset.mem_compl.mp hi
      by_contra hnot
      have h3 := three_le_maxIncUnion_one hhi hij
        (lt_of_le_of_ne hle fun heq ↦ hhi.ne (σ.injective heq))
        (lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ hij.ne (σ.injective heq)); omega
  have hM : M.card = k := by
    have h1 := (card_le_maxDecUnion_of_forall_lt hM_anti).trans_eq hdesc
    have h2 := (card_le_maxDecUnion_of_forall_lt hMc_anti).trans_eq hdesc
    rw [Finset.card_compl, Fintype.card_fin] at h2; omega
  have hMc : Mᶜ.card = k := by rw [Finset.card_compl, Fintype.card_fin, hM]; omega
  refine ⟨hM, hMc, hM_anti, hMc_anti, fun r ↦ by_contra fun hle ↦ ?_⟩
  let m := M.orderEmbOfFin hM; let c := Mᶜ.orderEmbOfFin hMc
  have hm := Finset.orderEmbOfFin_mem M hM; have hc := Finset.orderEmbOfFin_mem Mᶜ hMc
  have hcr_lt : c r < m r :=
    lt_of_le_of_ne (not_lt.mp hle) fun h ↦ Finset.mem_compl.mp (hc r) (h ▸ hm r)
  let T := (Finset.Iic r).image (c ·) ∪ (Finset.Ici r).image (m ·)
  have hT_card : T.card = k + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨s, _, hts⟩ := Finset.mem_image.mp h2
        exact Finset.mem_compl.mp (hc t) (hts ▸ hm s)),
      Finset.card_image_of_injective _ c.injective, Finset.card_image_of_injective _ m.injective,
      Fin.card_Iic, Fin.card_Ici]; omega
  refine absurd (hT_card ▸ card_le_maxDecUnion_of_forall_lt (σ := σ)
    fun x y hx hy hxy ↦ ?_) (by omega)
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy; exact hMc_anti (hc _) (hc _) hxy
  · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy; exact (Finset.mem_filter.mp (hm _)).2 x hxy
  · obtain ⟨_, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, ht, rfl⟩ := Finset.mem_image.mp hy
    exact absurd (lt_of_lt_of_le (lt_of_le_of_lt (c.monotone (Finset.mem_Iic.mp ht)) hcr_lt)
      (m.monotone (Finset.mem_Ici.mp hs))) (lt_asymm hxy)
  · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy; exact hM_anti (hm _) (hm _) hxy

private theorem ballot_orderEmbOfFin_le_two_mul {k : ℕ} {S : Finset (Fin (2 * k))}
    (hS : S.card = k) (hSc : Sᶜ.card = k)
    (hbal : ∀ r : Fin k, (S.orderEmbOfFin hS r).1 < (Sᶜ.orderEmbOfFin hSc r).1)
    (r : Fin k) : (S.orderEmbOfFin hS r).1 ≤ 2 * r.1 := by
  by_contra hgt
  have hsub : Finset.Iic (⟨2 * r.1, by omega⟩ : Fin (2 * k)) ⊆
      (Finset.Iio r).image (S.orderEmbOfFin hS) ∪
        (Finset.Iio r).image (Sᶜ.orderEmbOfFin hSc) := by
    intro x hx; have hxb : x.1 ≤ 2 * r.1 := Fin.le_def.mp (Finset.mem_Iic.mp hx)
    by_cases hxS : x ∈ S
    · obtain ⟨s, rfl⟩ := (Finset.range_orderEmbOfFin S hS).symm ▸ Finset.mem_coe.mpr hxS
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_Iio.mpr
        ((S.orderEmbOfFin hS).lt_iff_lt.mp (Fin.lt_def.mpr (by omega))), rfl⟩)
    · obtain ⟨t, rfl⟩ := (Finset.range_orderEmbOfFin Sᶜ hSc).symm ▸
        Finset.mem_coe.mpr (Finset.mem_compl.mpr hxS)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_Iio.mpr
        (by_contra fun h ↦ by
          have := (Sᶜ.orderEmbOfFin hSc).monotone (not_lt.mp h); have := hbal r; omega), rfl⟩)
  have hcard := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (add_le_add Finset.card_image_le Finset.card_image_le)
  simp only [Fin.card_Iic, Fin.card_Iio] at hcard; omega

private def permOfMV {n : ℕ} (ml vl : List (Fin n)) (x : Fin n) : Fin n :=
  let mcl := (List.finRange n).filter (fun y ↦ !ml.contains y)
  let vcl := (List.finRange n).filter (fun y ↦ !vl.contains y)
  if x ∈ ml then vl.getD (vl.length - 1 - ml.idxOf x) x
  else vcl.getD (vcl.length - 1 - mcl.idxOf x) x

private theorem sort_compl_eq_filter_finRange {n : ℕ} (S : Finset (Fin n)) :
    Sᶜ.sort (· ≤ ·) = (List.finRange n).filter (fun y ↦ !(S.sort (· ≤ ·)).contains y) := by
  have hpw := (List.pairwise_lt_finRange n).filter (fun y ↦ !(S.sort (· ≤ ·)).contains y)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _))
    (Finset.sortedLT_sort Sᶜ).pairwise hpw (List.perm_of_nodup_nodup_toFinset_eq (Sᶜ.sort_nodup _)
      (hpw.imp fun h ↦ ne_of_lt h).nodup (by ext y; simp [Finset.mem_sort]))

private theorem perm_eq_permOfMV {n k : ℕ} {σ : Equiv.Perm (Fin n)} {M V : Finset (Fin n)}
    (hM : M.card = k) (hMc : Mᶜ.card = k) (hV : V.card = k) (hVc : Vᶜ.card = k)
    (hM_eq : ∀ r : Fin k, σ (M.orderEmbOfFin hM r) = V.orderEmbOfFin hV r.rev)
    (hMc_eq : ∀ r : Fin k, σ (Mᶜ.orderEmbOfFin hMc r) = Vᶜ.orderEmbOfFin hVc r.rev)
    (x : Fin n) : σ x = permOfMV (M.sort (· ≤ ·)) (V.sort (· ≤ ·)) x := by
  have hlook (A B : Finset (Fin n)) (hA : A.card = k) (hB : B.card = k)
      (hAB : ∀ r : Fin k, σ (A.orderEmbOfFin hA r) = B.orderEmbOfFin hB r.rev) (hxA : x ∈ A) :
      σ x = (B.sort (· ≤ ·)).getD
        ((B.sort (· ≤ ·)).length - 1 - (A.sort (· ≤ ·)).idxOf x) x := by
    obtain ⟨r, rfl⟩ := (Finset.range_orderEmbOfFin A hA).symm ▸ Finset.mem_coe.mpr hxA
    have hidx : (A.sort (· ≤ ·)).idxOf (A.orderEmbOfFin hA r) = r.1 := by
      rw [← (Finset.orderEmbOfFin_apply A hA r).symm]
      exact List.Nodup.idxOf_getElem (A.sort_nodup _) _ _
    have hltB : k - 1 - r.1 < (B.sort (· ≤ ·)).length := by rw [Finset.length_sort, hB]; omega
    have hrev : k - 1 - r.1 = r.rev.1 := by simp [Fin.val_rev]; omega
    rw [hidx, Finset.length_sort, hB, List.getD_eq_getElem _ _ hltB, hAB r]
    simpa only [Fin.getElem_fin, ← hrev] using Finset.orderEmbOfFin_apply B hB r.rev
  dsimp only [permOfMV]; rw [← sort_compl_eq_filter_finRange M, ← sort_compl_eq_filter_finRange V]
  by_cases hx : x ∈ M
  · simp only [(Finset.mem_sort (· ≤ ·)).mpr hx, ↓reduceIte]; exact hlook M V hM hV hM_eq hx
  · simp only [show x ∉ M.sort (· ≤ ·) by simpa [Finset.mem_sort] using hx, ↓reduceIte]
    exact hlook Mᶜ Vᶜ hMc hVc hMc_eq (Finset.mem_compl.mpr hx)

private theorem perm_pow_eq_iterate {n : ℕ} {σ : Equiv.Perm (Fin n)} {ml vl : List (Fin n)}
    (h : ∀ x : Fin n, σ x = permOfMV ml vl x) (t : ℕ) (x : Fin n) :
    (σ ^ t) x = (permOfMV ml vl)^[t] x := by
  induction t generalizing x with | zero => simp | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', h, ih]

private theorem sort_eq_ofFn_orderEmbOfFin {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k) :
    S.sort (· ≤ ·) = List.ofFn (S.orderEmbOfFin hS) :=
  List.ext_getElem (by rw [Finset.length_sort, List.length_ofFn, hS]) fun i _ hi₂ ↦ by
    rw [List.getElem_ofFn]; exact (Finset.orderEmbOfFin_apply S hS ⟨i, by simpa using hi₂⟩).symm

private def ballotLists3 : List (List (Fin 6)) :=
  [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 2, 3], [0, 2, 4]]

private theorem ballotLists3_complete :
    ∀ a b : Fin 6, a.1 ≤ 2 → b.1 ≤ 4 → 0 < a.1 → a.1 < b.1 →
      ([0, a, b] : List (Fin 6)) ∈ ballotLists3 := by decide

private theorem mem_ballotLists3_of_ballot {S : Finset (Fin 6)} (hS : S.card = 3)
    (hSc : Sᶜ.card = 3)
    (hbal : ∀ r : Fin 3, (S.orderEmbOfFin hS r).1 < (Sᶜ.orderEmbOfFin hSc r).1) :
    S.sort (· ≤ ·) ∈ ballotLists3 := by
  set m := S.orderEmbOfFin hS; have hle := ballot_orderEmbOfFin_le_two_mul hS hSc hbal
  have h0 : m 0 = 0 := Fin.ext (Nat.le_zero.mp (hle 0))
  rw [sort_eq_ofFn_orderEmbOfFin hS, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero]
  change [m 0, m 1, m 2] ∈ ballotLists3; rw [h0]
  exact ballotLists3_complete (m 1) (m 2) (hle 1) (hle 2)
    (Fin.lt_def.mp (h0 ▸ m.strictMono (by decide : (0 : Fin 3) < 1))) (m.strictMono (by decide))

private def ballotLists4 : List (List (Fin 8)) :=
  [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 6], [0, 1, 3, 4], [0, 1, 3, 5],
   [0, 1, 3, 6], [0, 1, 4, 5], [0, 1, 4, 6], [0, 2, 3, 4], [0, 2, 3, 5], [0, 2, 3, 6],
   [0, 2, 4, 5], [0, 2, 4, 6]]

private theorem ballotLists4_complete :
    ∀ p : Fin 3 × Fin 5 × Fin 7, 0 < p.1.1 → p.1.1 < p.2.1.1 → p.2.1.1 < p.2.2.1 →
      ([0, ⟨p.1.1, by omega⟩, ⟨p.2.1.1, by omega⟩, ⟨p.2.2.1, by omega⟩] : List (Fin 8)) ∈
        ballotLists4 := by decide

private theorem mem_ballotLists4_of_ballot {S : Finset (Fin 8)} (hS : S.card = 4)
    (hSc : Sᶜ.card = 4)
    (hbal : ∀ r : Fin 4, (S.orderEmbOfFin hS r).1 < (Sᶜ.orderEmbOfFin hSc r).1) :
    S.sort (· ≤ ·) ∈ ballotLists4 := by
  set m := S.orderEmbOfFin hS; have hle := ballot_orderEmbOfFin_le_two_mul hS hSc hbal
  have h0 : m 0 = 0 := Fin.ext (Nat.le_zero.mp (hle 0))
  rw [sort_eq_ofFn_orderEmbOfFin hS, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_zero]
  change [m 0, m 1, m 2, m 3] ∈ ballotLists4; rw [h0]
  exact ballotLists4_complete ⟨⟨_, lt_of_le_of_lt (hle 1) (by decide)⟩,
      ⟨_, lt_of_le_of_lt (hle 2) (by decide)⟩, ⟨_, lt_of_le_of_lt (hle 3) (by decide)⟩⟩
    (Fin.lt_def.mp (h0 ▸ m.strictMono (by decide : (0 : Fin 4) < 1))) (m.strictMono (by decide))
    (m.strictMono (by decide))

private def isCycleType42Bool (ml vl : List (Fin 6)) : Bool :=
  let f := permOfMV ml vl
  (List.finRange 6).all (fun x ↦ f x != x && f^[4] x == x) &&
    (List.finRange 6).any (fun x ↦ f^[2] x != x)

private def isCycleType53Bool (ml vl : List (Fin 8)) : Bool :=
  let f := permOfMV ml vl
  (List.finRange 8).all (fun x ↦ f x != x && f^[2] x != x && (f^[3] x == x || f^[5] x == x))

private theorem not_ct42 :
    (ballotLists3.product ballotLists3).all (fun p ↦ !isCycleType42Bool p.1 p.2) := by decide

private theorem not_ct53 :
    (ballotLists4.product ballotLists4).all (fun p ↦ !isCycleType53Bool p.1 p.2) := by decide

private theorem perm_fixed_point_free_of_count_one_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hcnt : σ.fullCycleType.count 1 = 0) (x : Fin n) : σ x ≠ x := by
  rw [Equiv.Perm.count_one_fullCycleType] at hcnt
  have := σ.support.card_le_univ; simp only [Fintype.card_fin] at this hcnt
  exact Equiv.Perm.mem_support.mp
    ((Finset.eq_univ_of_card σ.support (by rw [Fintype.card_fin]; omega)) ▸ Finset.mem_univ x)

private theorem exists_ballot_permOfMV_of_two_col (k : ℕ) (hk : 0 < k)
    {σ : Equiv.Perm (Fin (2 * k))} {lam : (2 * k).Partition}
    (hlam : lam.parts = (List.replicate k 2 : Multiset ℕ)) (hsh : rskShape σ = lam) :
    ∃ (M V : Finset (Fin (2 * k))) (hM : M.card = k) (hMc : Mᶜ.card = k)
      (hV : V.card = k) (hVc : Vᶜ.card = k),
      (∀ r : Fin k, (M.orderEmbOfFin hM r).1 < (Mᶜ.orderEmbOfFin hMc r).1) ∧
      (∀ r : Fin k, (V.orderEmbOfFin hV r).1 < (Vᶜ.orderEmbOfFin hVc r).1) ∧
      ∀ x : Fin (2 * k), σ x = permOfMV (M.sort (· ≤ ·)) (V.sort (· ≤ ·)) x := by
  have hasc : List.maxIncUnion 1 (List.ofFn σ) = 2 := by
    rw [maxIncUnion_one_eq_rowLen_zero_rsk, ← rskShape_apply, hsh,
      rowLen_ofPartition_eq_getD_of_parts_eq hlam (List.pairwise_replicate.mpr (.inr le_rfl)) 0]
    simp [hk]
  have hdesc : List.maxDecUnion 1 (List.ofFn σ) = k := by
    rw [maxDecUnion_one_eq_colLen_zero_rsk, ← rskShape_apply, hsh,
      YoungDiagram.colLen_zero_ofPartition, hlam]; simp
  set M := leftToRightMinima σ; set V := M.image σ
  obtain ⟨hM, hMc, hM_anti, hMc_anti, hbalM⟩ := leftToRightMinima_ballot hasc hdesc
  have hVM' : V = leftToRightMinima σ⁻¹ := by
    ext x; simp only [V, M, leftToRightMinima, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Equiv.Perm.inv_def]
    refine ⟨fun ⟨i, hi, his⟩ y hy ↦ ?_, fun hx ↦ ⟨σ.symm x, fun h' hh ↦ ?_, σ.apply_symm_apply x⟩⟩
    · subst his; rw [σ.symm_apply_apply]; exact by_contra fun hle ↦ (not_lt.mp hle).lt_or_eq.elim
        (fun h ↦ lt_asymm hy (by simpa using hi _ h))
        (fun h ↦ hy.ne (by simpa [h] using (σ.apply_symm_apply y).symm))
    · by_contra hle; refine (not_lt.mp hle).lt_or_eq.elim
        (fun h ↦ lt_asymm hh (by rw [σ.apply_symm_apply] at h; simpa using hx (σ h') h))
        (fun h ↦ hh.ne (σ.injective h))
  obtain ⟨hV', hVc', _, _, hbalV'⟩ := leftToRightMinima_ballot
    (by rw [maxIncUnion_one_eq_rowLen_zero_rsk, Equiv.Perm.rsk_inv,
      ← maxIncUnion_one_eq_rowLen_zero_rsk, hasc])
    (by rw [maxDecUnion_one_eq_colLen_zero_rsk, Equiv.Perm.rsk_inv,
      ← maxDecUnion_one_eq_colLen_zero_rsk, hdesc])
  have hV : V.card = k := hVM'.symm ▸ hV'; have hVc : Vᶜ.card = k := hVM'.symm ▸ hVc'
  have hrev {A B : Finset (Fin (2 * k))} (hA : A.card = k) (hB : B.card = k)
      (hanti : ∀ ⦃i j⦄, i ∈ A → j ∈ A → i < j → σ j < σ i) (hAB : ∀ i ∈ A, σ i ∈ B)
      (r : Fin k) : σ (A.orderEmbOfFin hA r) = B.orderEmbOfFin hB r.rev := by
    simpa only [Fin.rev_rev] using congrFun (Finset.orderEmbOfFin_unique hB
      (fun s ↦ hAB _ (Finset.orderEmbOfFin_mem A hA s.rev)) fun s t hst ↦
        hanti (Finset.orderEmbOfFin_mem A hA t.rev) (Finset.orderEmbOfFin_mem A hA s.rev)
          ((A.orderEmbOfFin hA).strictMono (Fin.rev_lt_rev.mpr hst))) r.rev
  exact ⟨M, V, hM, hMc, hV, hVc, hbalM,
    fun r ↦ by revert hV hVc; rw [hVM']; exact fun _ _ ↦ hbalV' r,
    perm_eq_permOfMV hM hMc hV hVc
      (hrev hM hV hM_anti (fun _ hi ↦ Finset.mem_image_of_mem σ hi))
      (hrev hMc hVc hMc_anti fun _ hi ↦ Finset.mem_compl.mpr fun hm ↦ by
        obtain ⟨i, hi', his⟩ := Finset.mem_image.mp hm
        exact Finset.mem_compl.mp hi ((σ.injective his.symm) ▸ hi'))⟩

/-- Lemma 5.1(4a): $(2, 2, 2) \notin \mathcal{S}_{(4, 2)}$. -/
theorem unattainable_four_two_two_two_two {α lam : (6 : ℕ).Partition}
    (hα : α.parts = (([4, 2] : List ℕ) : Multiset ℕ))
    (hlam : lam.parts = (([2, 2, 2] : List ℕ) : Multiset ℕ)) :
    lam ∉ attainableShapes α := by
  intro hmem; obtain ⟨σ, hσ_parts, hσ_sh⟩ := mem_attainableShapes_iff.mp hmem
  obtain ⟨M, V, hM, hMc, hV, hVc, hbalM, hbalV, hperm_eq⟩ :=
    exists_ballot_permOfMV_of_two_col 3 (by decide) hlam hσ_sh
  have hfix := perm_fixed_point_free_of_count_one_zero (by rw [hσ_parts, hα]; decide)
  have hord : orderOf σ = 4 := by
    rw [← Equiv.Perm.lcm_parts_partition, ← Equiv.Perm.fullCycleType_def, hσ_parts, hα]; decide
  obtain ⟨x₄, hx₄⟩ : ∃ x : Fin 6, (σ ^ 2) x ≠ x := by_contra fun h ↦ by
    push Not at h; have hd := orderOf_dvd_of_pow_eq_one (Equiv.Perm.ext h); rw [hord] at hd; omega
  have htrue : isCycleType42Bool (M.sort (· ≤ ·)) (V.sort (· ≤ ·)) = true := by
    simp only [isCycleType42Bool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_const, bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_true, true_and]
    exact ⟨fun x ↦ ⟨hperm_eq x ▸ hfix x, by rw [← perm_pow_eq_iterate hperm_eq 4 x, ← hord,
        pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩,
      ⟨x₄, by rw [← perm_pow_eq_iterate hperm_eq 2 x₄]; exact hx₄⟩⟩
  exact Bool.false_ne_true ((by simpa using List.all_eq_true.mp not_ct42 _ (List.mem_product.mpr
    ⟨mem_ballotLists3_of_ballot hM hMc hbalM, mem_ballotLists3_of_ballot hV hVc hbalV⟩) :
    isCycleType42Bool (M.sort (· ≤ ·)) (V.sort (· ≤ ·)) = false).symm.trans htrue)

/-- Lemma 5.1(4b): $(2, 2, 2, 2) \notin \mathcal{S}_{(5, 3)}$. -/
theorem unattainable_five_three_two_two_two_two {α lam : (8 : ℕ).Partition}
    (hα : α.parts = (([5, 3] : List ℕ) : Multiset ℕ))
    (hlam : lam.parts = (([2, 2, 2, 2] : List ℕ) : Multiset ℕ)) :
    lam ∉ attainableShapes α := by
  intro hmem; obtain ⟨σ, hσ_parts, hσ_sh⟩ := mem_attainableShapes_iff.mp hmem
  obtain ⟨M, V, hM, hMc, hV, hVc, hbalM, hbalV, hperm_eq⟩ :=
    exists_ballot_permOfMV_of_two_col 4 (by decide) hlam hσ_sh
  have hfix := perm_fixed_point_free_of_count_one_zero (by rw [hσ_parts, hα]; decide)
  have hcycle_len (x : Fin 8) : (σ ^ 2) x ≠ x ∧ ((σ ^ 3) x = x ∨ (σ ^ 5) x = x) := by
    obtain ⟨c, hc, hxc⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
      (Equiv.Perm.mem_support.mpr (hfix x))
    have hcp := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
    have hlen : c.support.card = 5 ∨ c.support.card = 3 := by
      have h1 : c.support.card ∈ σ.cycleType :=
        Equiv.Perm.cycleType_def σ ▸ Multiset.mem_map.mpr ⟨c, hc, rfl⟩
      rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType, hσ_parts, hα] at h1
      simpa using (Multiset.mem_filter.mp h1).1
    have hpow (t : ℕ) : (σ ^ t) x = (c ^ t) x ∧ (c ^ t) x ∈ c.support := by
      induction t with | zero => exact ⟨rfl, hxc⟩ | succ t ih =>
        simp only [pow_succ', Equiv.Perm.mul_apply, ih.1]
        exact ⟨(hcp.2 _ ih.2).symm, Equiv.Perm.apply_mem_support.mpr ih.2⟩
    refine ⟨fun ht ↦ ?_, hlen.elim
      (fun h ↦ .inr (by rw [(hpow 5).1, ← h, ← hcp.1.orderOf, pow_orderOf_eq_one]; rfl))
      (fun h ↦ .inl (by rw [(hpow 3).1, ← h, ← hcp.1.orderOf, pow_orderOf_eq_one]; rfl))⟩
    have hd := hcp.1.orderOf ▸ orderOf_dvd_of_pow_eq_one
      (cycle_pow_eq_one_of_apply_eq hcp.1 hxc ((hpow 2).1 ▸ ht))
    rcases hlen with h | h <;> rw [h] at hd <;> omega
  have htrue : isCycleType53Bool (M.sort (· ≤ ·)) (V.sort (· ≤ ·)) = true := by
    simp only [isCycleType53Bool, List.all_eq_true, List.mem_finRange, Bool.and_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, forall_const]
    intro x; obtain ⟨h2, h35⟩ := hcycle_len x
    rw [← perm_pow_eq_iterate hperm_eq 2 x, ← perm_pow_eq_iterate hperm_eq 3 x,
      ← perm_pow_eq_iterate hperm_eq 5 x]
    exact ⟨⟨hperm_eq x ▸ hfix x, h2⟩, h35⟩
  exact Bool.false_ne_true ((by simpa using List.all_eq_true.mp not_ct53 _ (List.mem_product.mpr
    ⟨mem_ballotLists4_of_ballot hM hMc hbalM, mem_ballotLists4_of_ballot hV hVc hbalV⟩) :
    isCycleType53Bool (M.sort (· ≤ ·)) (V.sort (· ≤ ·)) = false).symm.trans htrue)

/-! ### Bundled Lemma 5.1 -/

/-- Bundled Lemma 5.1: all four families of unattainable pairs
$(\alpha, \lambda)$ satisfying $\lambda \notin \mathcal{S}_\alpha$. -/
theorem lemma_unattainable :
    (∀ {n : ℕ}, 2 ∣ n → ∀ {α lam : n.Partition},
      α.parts = (([n - 1, 1] : List ℕ) : Multiset ℕ) →
      lam.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ) → lam ∉ attainableShapes α) ∧
    (∀ {n : ℕ}, 2 ∣ n → ∀ {α lam : n.Partition},
      α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ) →
      lam.parts = (([n - 2, 1, 1] : List ℕ) : Multiset ℕ) → lam ∉ attainableShapes α) ∧
    (∀ {n : ℕ}, 4 ∣ n → ∀ {α lam : n.Partition},
      α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ) →
      lam.parts = ((3 :: List.replicate (n - 3) 1 : List ℕ) : Multiset ℕ) →
      lam ∉ attainableShapes α) ∧
    (∀ {α lam : (6 : ℕ).Partition}, α.parts = (([4, 2] : List ℕ) : Multiset ℕ) →
      lam.parts = (([2, 2, 2] : List ℕ) : Multiset ℕ) → lam ∉ attainableShapes α) ∧
    (∀ {α lam : (8 : ℕ).Partition}, α.parts = (([5, 3] : List ℕ) : Multiset ℕ) →
      lam.parts = (([2, 2, 2, 2] : List ℕ) : Multiset ℕ) → lam ∉ attainableShapes α) :=
  ⟨unattainable_one_fixed_balanced, unattainable_equal_almost_hook_row,
   unattainable_equal_almost_hook_col, unattainable_four_two_two_two_two,
   unattainable_five_three_two_two_two_two⟩

end Papers.arxiv_2412_18058
