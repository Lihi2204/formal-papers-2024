module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Conley, Colin Jahel, Aristotelis
   Panagiotopoulos, "QUASI-INVARIANT MEASURES CONCENTRATING ON COUNTABLE STRUCTURES",
   arXiv:2408.07454, https://arxiv.org/abs/2408.07454, DOI:
   https://doi.org/10.1017/jsl.2025.10133. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07454.HighlyAlgebraic

import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Continuum Disjoint Translates of Compacts and Non-Quasi-Randomness

Formalization of Subsection 3.2, Lemma 5, and the forward ($\Rightarrow$)
direction of Theorem 1 from Conley–Jahel–Panagiotopoulos (`arXiv:2408.07454`,
*J. Symb. Logic*, DOI `10.1017/jsl.2025.10133`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_07454.exists_finset_relations_cover_of_isCompact`,
  `Papers.arxiv_2408_07454.case1_bounds_of_isCompact`,
  `Papers.arxiv_2408_07454.case2_bounds_of_isCompact`
- `Papers.arxiv_2408_07454.exists_cantor_disjoint_translates_of_isCompact`
- `Papers.arxiv_2408_07454.not_isHighlyAlgebraic_of_isQuasiRandom`,
  `Papers.arxiv_2408_07454.not_isHighlyAlgebraic_of_isCountablyQuasiRandom`,
  `Papers.arxiv_2408_07454.not_isHighlyAlgebraic_of_isQuasiRandom_carrier`

## Source correspondence

- `main.tex` (`arXiv:2408.07454`):
  - Claim 8 (`\label{Claim:1in}`, `main.tex:295-304`):
    `exists_finset_relations_cover_of_isCompact`
  - Claim 9 (Case 1 finite-stage bounds, `main.tex:320-342`): `case1_bounds_of_isCompact`
  - Claim 10 (Case 2 finite-stage bounds, `main.tex:360-374`): `case2_bounds_of_isCompact`
  - Lemma 5 (`\label{L:aris2}`, `main.tex:177-179, 270-388`):
    `exists_cantor_disjoint_translates_of_isCompact`
  - Theorem 1 ($\Rightarrow$ direction, `main.tex:183-187`):
    `not_isHighlyAlgebraic_of_isQuasiRandom`, `not_isHighlyAlgebraic_of_isCountablyQuasiRandom`,
    `not_isHighlyAlgebraic_of_isQuasiRandom_carrier`

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2408_07454

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language MeasureTheory Set Topology
open scoped ENNReal Pointwise

/-! ### Relational Covering and Ultrahomogeneity Helpers -/

private lemma perm_smul_eq_of_aut {L : Language.{u, v}} (N : StructureSpace L ℕ)
    (h : @Language.Equiv L ℕ ℕ N.toStructure N.toStructure) :
    @Language.Equiv.toEquiv L ℕ ℕ N.toStructure N.toStructure h • N = N := by
  let _ : L.Structure ℕ := N.toStructure; ext n s x
  · rw [StructureSpace.relEval_smul, Bool.eq_iff_iff, ← StructureSpace.toStructure_relMap,
      ← StructureSpace.toStructure_relMap]; exact h.symm.map_rel s x
  · rw [StructureSpace.funEval_smul, ← StructureSpace.toStructure_funMap,
      ← StructureSpace.toStructure_funMap]
    exact (h.map_fun s (h.symm ∘ x)).trans (congrArg _ (by ext i; simp))

private lemma relEval_of_perm_smul_eq {L : Language.{u, v}} {M N : StructureSpace L ℕ}
    {g : Equiv.Perm ℕ} (hg : g • M = N) {k : ℕ} (R : L.Relations k) (x : Fin k → ℕ) :
    M.relEval R x = N.relEval R (g ∘ x) := by
  rw [(inv_smul_eq_iff.mpr hg.symm).symm, StructureSpace.relEval_smul]; rfl

private lemma relEval_of_captures {L : Language.{u, v}} {N M : StructureSpace L ℕ}
    {g : Equiv.Perm ℕ} (hg : g • M = N) {k : ℕ} {R : L.Relations k} {u x : Fin k → ℕ}
    (hR : @CapturesQFType L ℕ N.toStructure k R u)
    (hqf : @SameQFType L ℕ N.toStructure k u ((g : ℕ → ℕ) ∘ x)) : M.relEval R x = true := by
  let _ : L.Structure ℕ := N.toStructure
  rw [relEval_of_perm_smul_eq hg, ← StructureSpace.toStructure_relMap, capturesQFType_iff.mp hR _]
  exact hqf

private lemma exists_perm_map_tuple {L : Language.{u, v}} {N M : StructureSpace L ℕ}
    (hUH : @IsUltrahomogeneous L ℕ N.toStructure) (hM : M ∈ N.isoClass) {k : ℕ}
    {R : L.Relations k} {a b : Fin k → ℕ} (hR : @CapturesQFType L ℕ N.toStructure k R a)
    (hMb : M.relEval R b = true) : ∃ g : Equiv.Perm ℕ, g • M = N ∧ (g : ℕ → ℕ) ∘ b = a := by
  let _ : L.Structure ℕ := N.toStructure
  obtain ⟨g₀, hg₀⟩ := MulAction.mem_orbit_iff.mp (StructureSpace.isoClass_eq_orbit N ▸ hM)
  have hN : N.relEval R (g₀.symm ∘ b) = true := by
    simpa [← hg₀, StructureSpace.relEval_smul] using hMb
  obtain ⟨h, hh⟩ := (isUltrahomogeneous_iff_sameQFType.mp hUH (g₀.symm ∘ b) a).mp
    ((capturesQFType_iff.mp hR _).mp hN).symm
  refine ⟨h.toEquiv * g₀⁻¹, ?_, hh⟩
  rw [mul_smul, ← hg₀, inv_smul_smul]; exact perm_smul_eq_of_aut N h

private lemma exists_capturing_rel_of_mem_isoClass {L : Language.{u, v}}
    {N M : StructureSpace L ℕ} (hRUH : @IsRUltrahomogeneous L ℕ N.toStructure)
    (hM : M ∈ N.isoClass) {k : ℕ} (x : Fin k → ℕ) : ∃ (S : L.Relations k) (u : Fin k → ℕ),
      @CapturesQFType L ℕ N.toStructure k S u ∧ N.relEval S u = true ∧ M.relEval S x = true := by
  let _ : L.Structure ℕ := N.toStructure
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (StructureSpace.isoClass_eq_orbit N ▸ hM)
  obtain ⟨S, hS⟩ := (isRUltrahomogeneous_iff.mp hRUH).2 (g.symm ∘ x)
  have hN : N.relEval S (g.symm ∘ x) = true := by
    rw [← StructureSpace.toStructure_relMap, capturesQFType_iff.mp hS _]
  exact ⟨S, g.symm ∘ x, hS, hN, by simpa [← hg, StructureSpace.relEval_smul] using hN⟩

private lemma exists_lt_of_compact_iUnion_mono {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (P : ℕ → Set X) (hPo : ∀ k, IsOpen (P k))
    (hPmono : Monotone P) (hcov : K ⊆ ⋃ k, P k) (ℓ₀ : ℕ) : ∃ ℓ > ℓ₀, K ⊆ P ℓ := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover P hPo hcov
  refine ⟨max (ℓ₀ + 1) (t.sup id), by omega, fun x hx ↦ ?_⟩
  obtain ⟨k, hkt, hxk⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact hPmono (le_trans (Finset.le_sup (f := id) hkt) (le_max_right _ _)) hxk

private lemma fiber_bound_of_isCompact {L : Language.{u, v}} (N : StructureSpace L ℕ)
    (hUH : @IsUltrahomogeneous L ℕ N.toStructure) {K : Set (StructureSpace L ℕ)}
    (hKsub : K ⊆ N.isoClass) (hK : IsCompact K) {k m : ℕ} {T : L.Relations k}
    {u x : Fin k → ℕ} (hT : @CapturesQFType L ℕ N.toStructure k T u)
    {R : L.Relations m} (mkX mkU : ℕ → (Fin m → ℕ))
    (hcov : ∀ g : Equiv.Perm ℕ, (g : ℕ → ℕ) ∘ x = u → ∀ y, (g : ℕ → ℕ) ∘ mkX y = mkU (g y))
    (hfin_N : {z : ℕ | N.relEval R (mkU z) = true}.Finite) :
    ∃ bd : ℕ, ∀ M ∈ K, M.relEval T x = true → ∀ y ≥ bd, M.relEval R (mkX y) = false := by
  classical
  have hfib M (hM : M ∈ K) (hMT : M.relEval T x = true) : ∃ s : Finset ℕ,
      s.card = hfin_N.toFinset.card ∧ ∀ y, y ∈ s ↔ M.relEval R (mkX y) = true := by
    obtain ⟨g, hgM, hgx⟩ := exists_perm_map_tuple hUH (hKsub hM) hT hMT
    refine ⟨hfin_N.toFinset.image g.symm, Finset.card_image_of_injective _ g.symm.injective,
      fun y ↦ ?_⟩
    simp only [Finset.mem_image, hfin_N.mem_toFinset]
    rw [relEval_of_perm_smul_eq hgM, hcov g hgx y]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ (by simpa using hz),
      fun hy ↦ ⟨g y, hy, g.symm_apply_apply y⟩⟩
  let ι := {s : Finset ℕ // s.card = hfin_N.toFinset.card}
  obtain ⟨t, ht⟩ := (hK.inter_right
    (StructureSpace.isClopen_setOf_relEval T x true).isClosed).elim_finite_subcover
    (fun s : ι ↦ ⋂ y ∈ s.1, {M | M.relEval R (mkX y) = true})
    (fun s ↦ s.1.finite_toSet.isOpen_biInter fun y _ ↦
      (StructureSpace.isClopen_setOf_relEval R (mkX y) true).isOpen)
    (fun M ⟨hM, hMT⟩ ↦ let ⟨s, hc, hs⟩ := hfib M hM hMT; Set.mem_iUnion.mpr
      ⟨⟨s, hc⟩, Set.mem_iInter₂.mpr fun y hy ↦ (hs y).mp hy⟩)
  refine ⟨t.sup (fun s ↦ s.1.sup id + 1), fun M hM hMT y hy ↦ ?_⟩
  obtain ⟨s, hst, hsM⟩ := Set.mem_iUnion₂.mp (ht ⟨hM, hMT⟩)
  obtain ⟨sM, hcM, hsM_iff⟩ := hfib M hM hMT
  have hs_eq := Finset.eq_of_subset_of_card_le
    (fun z hz ↦ (hsM_iff z).mpr (Set.mem_iInter₂.mp hsM z hz)) (by rw [hcM, s.2])
  cases hval : M.relEval R (mkX y)
  · rfl
  · have h1 := Finset.le_sup (f := id) (hs_eq ▸ (hsM_iff y).mpr hval)
    have h2 := Finset.le_sup (f := fun s : ι ↦ s.1.sup id + 1) hst
    dsimp only [id] at h1; omega

private lemma exists_tuple_of_finset_biUnion {α : Type*} {I : Finset α} {k : ℕ}
    (f : α → Fin k → ℕ) : ∃ (m : ℕ) (c : Fin m → ℕ), Set.range c = ⋃ i ∈ I, Set.range (f i) := by
  classical
  obtain ⟨t, ht⟩ := (I.finite_toSet.biUnion fun i _ ↦ Set.finite_range (f i)).exists_finset_coe
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  have ht' : (t : Set ℕ) = ⋃ i ∈ I, Set.range (f i) := ht
  refine ⟨Fintype.card t, fun j ↦ (e j : ℕ), ?_⟩
  rw [← ht']; ext x; simp only [Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- **Claim 8**: for any $R$-ultrahomogeneous structure
`N : StructureSpace L ℕ`, any compact `K ⊆ N.isoClass`, and any prefix length `ℓs : ℕ`, there
exists a finite set `I : Finset (L.Relations ℓs)` covering `K` by type-capturing clopen cylinders
on `(0, 1, ..., ℓs - 1)`. -/
theorem exists_finset_relations_cover_of_isCompact
    {L : Language.{u, v}} (N : StructureSpace L ℕ)
    (hRUH : @IsRUltrahomogeneous L ℕ N.toStructure)
    {K : Set (StructureSpace L ℕ)} (hKsub : K ⊆ N.isoClass) (hK : IsCompact K) (ℓs : ℕ) :
    ∃ I : Finset (L.Relations ℓs),
      (∀ M ∈ K, ∃ S ∈ I, M.relEval S (fun i : Fin ℓs ↦ i.1) = true) ∧
      (∀ S ∈ I, (∃ c : Fin ℓs → ℕ, N.relEval S c = true) ∧
        ∀ e : Fin ℓs → ℕ, N.relEval S e = true → @CapturesQFType L ℕ N.toStructure ℓs S e) := by
  classical
  let _ : L.Structure ℕ := N.toStructure
  let ι := {S : L.Relations ℓs // (∃ c : Fin ℓs → ℕ, N.relEval S c = true) ∧
    ∀ e : Fin ℓs → ℕ, N.relEval S e = true → CapturesQFType L S e}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun S : ι ↦ {M | M.relEval S.1 (fun i : Fin ℓs ↦ i.1) = true})
    (fun S ↦ (StructureSpace.isClopen_setOf_relEval S.1 (fun i : Fin ℓs ↦ i.1) true).isOpen)
    (fun M hM ↦ by
      obtain ⟨S, u, hS, hNu, hMu⟩ := exists_capturing_rel_of_mem_isoClass hRUH (hKsub hM) _
      exact Set.mem_iUnion.mpr ⟨⟨S, ⟨u, hNu⟩, fun e' he' b ↦ (capturesQFType_iff.mp hS b).trans
        ⟨fun h ↦ ((capturesQFType_iff.mp hS e').mp he').symm.trans h,
         fun h ↦ ((capturesQFType_iff.mp hS e').mp he').trans h⟩⟩, hMu⟩)
  refine ⟨t.image Subtype.val, fun M hM ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨S, hSt, hMU⟩ := Set.mem_iUnion₂.mp (ht hM)
    exact ⟨S.1, Finset.mem_image_of_mem _ hSt, hMU⟩
  · obtain ⟨S', -, rfl⟩ := Finset.mem_image.mp hS; exact S'.2

/-! ### Finite Permutation Extension and Subset Swapping Helpers -/

private def extendPerm {m n : ℕ} (h : m ≤ n) (γ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) where
  toFun i := if hi : i.1 < m then ⟨(γ ⟨i.1, hi⟩).1, lt_of_lt_of_le (γ ⟨i.1, hi⟩).2 h⟩ else i
  invFun i :=
    if hi : i.1 < m then ⟨(γ⁻¹ ⟨i.1, hi⟩).1, lt_of_lt_of_le (γ⁻¹ ⟨i.1, hi⟩).2 h⟩ else i
  left_inv i := by by_cases hi : i.1 < m <;> simp [hi, Fin.is_lt]
  right_inv i := by by_cases hi : i.1 < m <;> simp [hi, Fin.is_lt]

private lemma extendPerm_lt {m n : ℕ} (h : m ≤ n) (γ : Equiv.Perm (Fin m)) (i : Fin m) :
    (extendPerm h γ ⟨i.1, lt_of_lt_of_le i.2 h⟩).1 = (γ i).1 := by simp [extendPerm, i.2]

private lemma extendPerm_ge {m n : ℕ} (h : m ≤ n) (γ : Equiv.Perm (Fin m)) {i : Fin n}
    (hi : m ≤ i.1) : extendPerm h γ i = i := by simp [extendPerm, not_lt.mpr hi]

section SwapSub
variable {n : ℕ} {p q : Fin n → Prop} [DecidablePred p] [DecidablePred q]
  (hd : ∀ i, ¬ (p i ∧ q i)) (e : {i // p i} ≃ {i // q i})

private def swapSub : Equiv.Perm (Fin n) :=
  let f (i : Fin n) : Fin n :=
    if hp : p i then (e ⟨i, hp⟩).1 else if hq : q i then (e.symm ⟨i, hq⟩).1 else i
  have hinv : Function.Involutive f := fun i ↦ by
    by_cases hp : p i
    · have hp' : ¬ p (e ⟨i, hp⟩).1 := fun h ↦ hd _ ⟨h, (e ⟨i, hp⟩).2⟩
      rw [(by simp [f, hp] : f i = (e ⟨i, hp⟩).1)]; simp [f, hp', (e ⟨i, hp⟩).2]
    · by_cases hq : q i
      · rw [(by simp [f, hp, hq] : f i = (e.symm ⟨i, hq⟩).1)]; simp [f, (e.symm ⟨i, hq⟩).2]
      · simp [f, hp, hq]
  ⟨f, f, hinv, hinv⟩

private lemma swapSub_of_not {i : Fin n} (hp : ¬ p i) (hq : ¬ q i) : swapSub hd e i = i := by
  change (if _ : p i then _ else if _ : q i then _ else i) = i; simp [hp, hq]

private lemma swapSub_of_p {i : Fin n} (hp : p i) : swapSub hd e i = (e ⟨i, hp⟩).1 := by
  change (if hp' : p i then (e ⟨i, hp'⟩).1 else _) = _; simp [hp]

private lemma swapSub_of_q {i : Fin n} (hq : q i) : swapSub hd e i = (e.symm ⟨i, hq⟩).1 := by
  have hp : ¬ p i := fun h ↦ hd i ⟨h, hq⟩
  change (if _ : p i then _ else if hq' : q i then (e.symm ⟨i, hq'⟩).1 else _) = _; simp [hp, hq]

end SwapSub

private lemma swapSub_extendPerm_lt {m n : ℕ} (hlt : m < n) (γ : Equiv.Perm (Fin m))
    {p q : Fin n → Prop} [DecidablePred p] [DecidablePred q] (hd : ∀ i, ¬ (p i ∧ q i))
    (e : {i // p i} ≃ {i // q i}) (hp : ∀ i : Fin n, p i → m ≤ i.1)
    (hq : ∀ i : Fin n, q i → m ≤ i.1) (i : Fin m) :
    ((swapSub hd e * extendPerm (le_of_lt hlt) γ) ⟨i.1, lt_trans i.2 hlt⟩).1 = (γ i).1 := by
  have hlt' : (extendPerm (le_of_lt hlt) γ ⟨i.1, lt_trans i.2 hlt⟩).1 < m :=
    (extendPerm_lt _ _ _).trans_lt (γ i).2
  change (swapSub hd e (extendPerm (le_of_lt hlt) γ ⟨i.1, lt_trans i.2 hlt⟩)).1 = (γ i).1
  rw [swapSub_of_not hd e (fun h ↦ by have := hp _ h; omega) (fun h ↦ by have := hq _ h; omega),
    extendPerm_lt]

private lemma g_eq_of_extend_swap {n k : ℕ} (hlt : n < k) (γ : Equiv.Perm (Fin n))
    (sw : Equiv.Perm (Fin k)) {g₀ g₁ : Equiv.Perm ℕ}
    (hg₀ : ∀ i : Fin k, g₀ i.1 = (extendPerm (le_of_lt hlt) γ i).1)
    (hg₁ : ∀ i : Fin k, g₁ i.1 = ((sw * extendPerm (le_of_lt hlt) γ) i).1)
    {x z : ℕ} (hx1 : n ≤ x) (hx2 : x < k) (hz1 : n ≤ z) (hz2 : z < k)
    (hsw : (sw ⟨z, hz2⟩).1 = x) : (g₁⁻¹ * g₀) x = z := by
  have h0 : g₀ x = x := by rw [hg₀ ⟨x, hx2⟩, extendPerm_ge (le_of_lt hlt) γ hx1]
  have hγ : ((sw * extendPerm (le_of_lt hlt) γ) ⟨z, hz2⟩).1 = x := by
    change (sw (extendPerm (le_of_lt hlt) γ ⟨z, hz2⟩)).1 = x
    rw [extendPerm_ge (le_of_lt hlt) γ hz1, hsw]
  change g₁.symm (g₀ x) = z; rw [h0, ← (hg₁ ⟨z, hz2⟩).trans hγ, g₁.symm_apply_apply]

private noncomputable def swapIcoEquiv {ℓs ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') (Z : Finset ℕ)
    (hZsub : ∀ z ∈ Z, ℓ ≤ z ∧ z < ℓ') (hZcard : Z.card = ℓ - ℓs) :
    {i : Fin ℓ' // ℓs ≤ i.1 ∧ i.1 < ℓ} ≃ {i : Fin ℓ' // i.1 ∈ Z} :=
  ((⟨fun i ↦ ⟨i.1.1, Finset.mem_Ico.mpr i.2⟩,
    fun j ↦ ⟨⟨j.1, lt_of_lt_of_le (Finset.mem_Ico.mp j.2).2 hℓ⟩, Finset.mem_Ico.mp j.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ Finset.Ico ℓs ℓ).trans
    (((Finset.Ico ℓs ℓ).orderIsoOfFin (Nat.card_Ico ℓs ℓ)).symm.toEquiv.trans
      (Z.orderIsoOfFin hZcard).toEquiv)).trans
    ⟨fun z ↦ ⟨⟨z.1, (hZsub z.1 z.2).2⟩, z.2⟩, fun i ↦ ⟨i.1.1, i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def shiftSubEquiv {ℓs ℓ ℓ'' : ℕ} :
    {i : Fin (ℓ'' + ℓ) // ℓs ≤ i.1 ∧ i.1 < ℓ} ≃
      {i : Fin (ℓ'' + ℓ) // ℓs + ℓ'' ≤ i.1 ∧ i.1 < ℓ + ℓ''} where
  toFun i := ⟨⟨i.1.1 + ℓ'', by have := i.2; omega⟩, by have := i.2; simp only; omega⟩
  invFun i := ⟨⟨i.1.1 - ℓ'', by have := i.2; omega⟩, by have := i.2; simp only; omega⟩
  left_inv i := Subtype.ext (Fin.ext (by dsimp; omega))
  right_inv i := Subtype.ext (Fin.ext (by have := i.2; dsimp; omega))

/-! ### Case (1) and Case (2) Finite-Stage Separation -/

private lemma finite_rel_of_acl {L : Language.{u, v}} {N : StructureSpace L ℕ}
    (hUH : @IsUltrahomogeneous L ℕ N.toStructure) {p₀ q₀ : ℕ}
    (hqacl : q₀ ∈ @autAcl L ℕ N.toStructure {p₀}) {R : L.Relations 2}
    (pair : ℕ → ℕ → (Fin 2 → ℕ)) (j₀ j₁ : Fin 2)
    (hj0 : ∀ u y, pair u y j₀ = u) (hj1 : ∀ u y, pair u y j₁ = y)
    (hR : @CapturesQFType L ℕ N.toStructure 2 R (pair p₀ q₀)) (u : ℕ) :
    {y : ℕ | N.relEval R (pair u y) = true}.Finite := by
  let _ : L.Structure ℕ := N.toStructure
  by_cases hne : {y : ℕ | N.relEval R (pair u y) = true}.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨g₀, hg₀⟩ := (isUltrahomogeneous_iff_sameQFType.mp hUH _ _).mp
      ((capturesQFType_iff.mp hR (pair u y₀)).mp hy₀)
    have hp : g₀ p₀ = u := by simpa [hj0] using congr_fun hg₀ j₀
    have hq : g₀ q₀ = y₀ := by simpa [hj1] using congr_fun hg₀ j₁
    have hy₀_acl : y₀ ∈ autAcl L {u} := by
      simpa [hq, hp] using (PaperLib.FirstOrder.Language.Equiv.mem_autAcl_iff g₀).mpr hqacl
    refine hy₀_acl.subset fun y hy ↦ ?_
    obtain ⟨g, hg⟩ := (isUltrahomogeneous_iff_sameQFType.mp hUH _ _).mp
      ((capturesQFType_iff.mp hR (pair u y)).mp hy)
    refine ⟨g.comp g₀.symm, mem_autFixingSubgroup_iff.mpr fun x hx ↦ ?_, ?_⟩
    · rw [Set.mem_singleton_iff.mp hx]; change g (g₀.symm u) = u
      rw [show g₀.symm u = p₀ from hp ▸ g₀.symm_apply_apply p₀]
      simpa [hj0] using congr_fun hg j₀
    · change g (g₀.symm y₀) = y
      rw [show g₀.symm y₀ = q₀ from hq ▸ g₀.symm_apply_apply q₀]
      simpa [hj1] using congr_fun hg j₁
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

private lemma exists_bound_rel_side_of_compact {L : Language.{u, v}} (N : StructureSpace L ℕ)
    (hRUH : @IsRUltrahomogeneous L ℕ N.toStructure) {K : Set (StructureSpace L ℕ)}
    (hKsub : K ⊆ N.isoClass) (hK : IsCompact K) {R : L.Relations 2} (pairAt : ℕ → ℕ → Fin 2 → ℕ)
    (hfin_N : ∀ u : ℕ, {q : ℕ | N.relEval R (pairAt u q) = true}.Finite)
    (hpair_eq : ∀ (g : Equiv.Perm ℕ) (p q : ℕ), (g : ℕ → ℕ) ∘ pairAt p q = pairAt (g p) (g q))
    (p : ℕ) : ∃ m : ℕ, ∀ M ∈ K, ∀ q ≥ m, M.relEval R (pairAt p q) = false := by
  classical
  let _ : L.Structure ℕ := N.toStructure
  let ι := Σ' (T : L.Relations 1) (u : ℕ), CapturesQFType L T ![u]
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : ι ↦ {M | M.relEval x.1 ![p] = true})
    (fun x ↦ (StructureSpace.isClopen_setOf_relEval x.1 ![p] true).isOpen) (fun M hM ↦ by
      obtain ⟨T, u, hT, -, hMT⟩ := exists_capturing_rel_of_mem_isoClass hRUH (hKsub hM) ![p]
      have hu : u = ![u 0] := by ext i; rw [Fin.eq_zero i]; rfl
      exact Set.mem_iUnion.mpr ⟨⟨T, u 0, hu ▸ hT⟩, hMT⟩)
  have hbd : ∀ x : ι, ∃ bd : ℕ, ∀ M ∈ K, M.relEval x.1 ![p] = true →
      ∀ q ≥ bd, M.relEval R (pairAt p q) = false := fun x ↦
    fiber_bound_of_isCompact N (isRUltrahomogeneous_iff.mp hRUH).1 hKsub hK x.2.2 (pairAt p)
      (pairAt x.2.1) (fun g hg y ↦ by rw [← (by simpa using congr_fun hg 0 : g p = x.2.1),
        hpair_eq]) (hfin_N x.2.1)
  refine ⟨t.sup (fun x ↦ (hbd x).choose), fun M hM q hq ↦ ?_⟩
  obtain ⟨x, hxt, hMx⟩ := Set.mem_iUnion₂.mp (ht hM)
  exact (hbd x).choose_spec M hM hMx q
    (le_trans (Finset.le_sup (f := fun x ↦ (hbd x).choose) hxt) hq)

/-- **Case 1 finite-stage bounds (`main.tex:320-342`)**: given mutually algebraic `a₀ ≠ b₀` outside
`Set.range c` and a compact `K ⊆ N.isoClass` with avoidance permutations outside `[0, ℓs)`, there
exist `ℓ > ℓs` and `Z ⊆ [ℓ, ∞)` of cardinality `ℓ - ℓs` separating witnesses in `K` from pairs in
`Z`. -/
theorem case1_bounds_of_isCompact {L : Language.{u, v}} (N : StructureSpace L ℕ)
    (hRUH : @IsRUltrahomogeneous L ℕ N.toStructure) {K : Set (StructureSpace L ℕ)}
    (hKsub : K ⊆ N.isoClass) (hK : IsCompact K) {ℓs m : ℕ} {c : Fin m → ℕ}
    (hAvoid : ∀ M ∈ K,
      ∃ g : Equiv.Perm ℕ, g • M = N ∧ ∀ {x₀}, x₀ ∉ Set.range c → ℓs ≤ g.symm x₀)
    {a₀ b₀ : ℕ} (hne : a₀ ≠ b₀) (ha₀c : a₀ ∉ Set.range c) (hb₀c : b₀ ∉ Set.range c)
    (hbacl : b₀ ∈ @autAcl L ℕ N.toStructure {a₀}) (haacl : a₀ ∈ @autAcl L ℕ N.toStructure {b₀})
    {R : L.Relations 2} (hR : @CapturesQFType L ℕ N.toStructure 2 R ![a₀, b₀]) :
    ∃ (ℓ : ℕ) (Z : Finset ℕ), ℓs < ℓ ∧ Z.card = ℓ - ℓs ∧ (∀ z ∈ Z, ℓ ≤ z) ∧
      (∀ M ∈ K, ∃ a b : ℕ, ℓs ≤ a ∧ a < ℓ ∧ ℓs ≤ b ∧ b < ℓ ∧ M.relEval R ![a, b] = true) ∧
      (∀ M ∈ K, ∀ p ∈ Z, ∀ q ∈ Z, M.relEval R ![p, q] = false) := by
  classical
  let _ : L.Structure ℕ := N.toStructure; have hUH := (isRUltrahomogeneous_iff.mp hRUH).1
  obtain ⟨ℓ, hℓgt, hℓsub⟩ := exists_lt_of_compact_iUnion_mono hK
    (fun k ↦ ⋃ a ∈ Set.Ico ℓs k, ⋃ b ∈ Set.Ico ℓs k, {M | M.relEval R ![a, b] = true})
    (fun _ ↦ isOpen_biUnion fun _ _ ↦ isOpen_biUnion fun _ _ ↦
      (StructureSpace.isClopen_setOf_relEval R _ true).isOpen)
    (fun _ _ h ↦ Set.biUnion_mono (Set.Ico_subset_Ico_right h) fun _ _ ↦
      Set.biUnion_mono (Set.Ico_subset_Ico_right h) fun _ _ ↦ le_rfl)
    (fun M hM ↦ by
      obtain ⟨g, hgM, hge⟩ := hAvoid M hM
      have hMab := relEval_of_captures hgM hR (by
        rw [show (g : ℕ → ℕ) ∘ ![g.symm a₀, g.symm b₀] = ![a₀, b₀]
          from by ext i; fin_cases i <;> simp])
      exact Set.mem_iUnion.mpr ⟨max (g.symm a₀) (g.symm b₀) + 1, Set.mem_iUnion₂.mpr
        ⟨g.symm a₀, ⟨hge ha₀c, by omega⟩, Set.mem_iUnion₂.mpr
          ⟨g.symm b₀, ⟨hge hb₀c, by omega⟩, hMab⟩⟩⟩) ℓs
  have hRr := exists_bound_rel_side_of_compact N hRUH hKsub hK (fun u v ↦ ![u, v])
    (finite_rel_of_acl hUH hbacl (fun u v ↦ ![u, v]) 0 1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hR)
    (fun g p q ↦ by ext i; fin_cases i <;> rfl)
  have hRl := exists_bound_rel_side_of_compact N hRUH hKsub hK (fun u v ↦ ![v, u])
    (finite_rel_of_acl hUH haacl (fun u v ↦ ![v, u]) 1 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hR)
    (fun g p q ↦ by ext i; fin_cases i <;> rfl)
  have hZ : ∀ r : ℕ, ∃ Z : Finset ℕ, Z.card = r ∧ (∀ z ∈ Z, ℓ ≤ z) ∧
      (∀ M ∈ K, ∀ p ∈ Z, ∀ q ∈ Z, M.relEval R ![p, q] = false) := fun r ↦ by
    induction r with
    | zero => exact ⟨∅, rfl, by simp, by simp⟩
    | succ r ih =>
      obtain ⟨Y, hYcard, hYge, hYfalse⟩ := ih
      let z' := max (max ℓ (Y.sup id + 1))
        (max (Y.sup fun p ↦ (hRr p).choose) (Y.sup fun p ↦ (hRl p).choose))
      have hz' : z' ∉ Y := fun h ↦ by
        have hle := Finset.le_sup (f := id) h; dsimp only [id] at hle; omega
      refine ⟨insert z' Y, by rw [Finset.card_insert_of_notMem hz', hYcard], fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | h <;> [omega; exact hYge z h],
        fun M hM p hp q hq ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hpY <;>
        rcases Finset.mem_insert.mp hq with rfl | hqY
      · cases h : M.relEval R ![z', z']
        · rfl
        · obtain ⟨g, -, hg⟩ := exists_perm_map_tuple hUH (hKsub hM) hR h
          exact absurd ((congr_fun hg 0).symm.trans (congr_fun hg 1)) hne
      · exact (hRl q).choose_spec M hM z' (le_trans (Finset.le_sup
          (f := fun p ↦ (hRl p).choose) hqY) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · exact (hRr p).choose_spec M hM z' (le_trans (Finset.le_sup
          (f := fun p ↦ (hRr p).choose) hpY) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact hYfalse M hM p hpY q hqY
  obtain ⟨Z, hZcard, hZge, hZfalse⟩ := hZ (ℓ - ℓs)
  refine ⟨ℓ, Z, hℓgt, hZcard, hZge, fun M hM ↦ ?_, hZfalse⟩
  obtain ⟨a, ha, rest⟩ := Set.mem_iUnion₂.mp (hℓsub hM)
  obtain ⟨b, hb, hMab⟩ := Set.mem_iUnion₂.mp rest; exact ⟨a, b, ha.1, ha.2, hb.1, hb.2, hMab⟩

/-- **Case 2 finite-stage bounds (`main.tex:360-374`)**: given `b ∈ tupleAutAcl L a` outside
`Set.range c`, pairwise disjoint copies `aSeq` preserving `SameQFType`, and capturing relations
`P, Q, R`, there exist thresholds `ℓs < ℓ < ℓ' < ℓ''` locating witnesses `b' ∈ [ℓs, ℓ)`, fibers
`a' ∈ [ℓ, ℓ')^n`, and avoiding all completions `y ≥ ℓ''`. -/
theorem case2_bounds_of_isCompact {L : Language.{u, v}} (N : StructureSpace L ℕ)
    (hRUH : @IsRUltrahomogeneous L ℕ N.toStructure) {K : Set (StructureSpace L ℕ)}
    (hKsub : K ⊆ N.isoClass) (hK : IsCompact K) {ℓs m : ℕ} {c : Fin m → ℕ}
    (hAvoid : ∀ M ∈ K,
      ∃ g : Equiv.Perm ℕ, g • M = N ∧ ∀ {x₀}, x₀ ∉ Set.range c → ℓs ≤ g.symm x₀)
    {n : ℕ} (a : Fin n → ℕ) (b : ℕ) (hb_not : b ∉ Set.range c)
    (hbacl : b ∈ @tupleAutAcl L ℕ N.toStructure n a) (aSeq : ℕ → Fin n → ℕ)
    (hpair : Pairwise (fun i j ↦ Disjoint (Set.range (aSeq i)) (Set.range (aSeq j))))
    (hqft : ∀ i : ℕ, @SameQFType L ℕ N.toStructure (n + 1) (Fin.snoc (aSeq i) b) (Fin.snoc a b))
    {P : L.Relations n} (hP : @CapturesQFType L ℕ N.toStructure n P a)
    {Q : L.Relations 1} (hQ : @CapturesQFType L ℕ N.toStructure 1 Q ![b])
    {R : L.Relations (n + 1)} (hR : @CapturesQFType L ℕ N.toStructure (n + 1) R (Fin.snoc a b)) :
    ∃ ℓ ℓ' ℓ'' : ℕ, ℓs < ℓ ∧ ℓ < ℓ' ∧ ℓ' < ℓ'' ∧
      (∀ M ∈ K, ∃ b' : ℕ, ℓs ≤ b' ∧ b' < ℓ ∧ M.relEval Q ![b'] = true) ∧
      (∀ M ∈ K, ∀ b' < ℓ, M.relEval Q ![b'] = true →
        ∃ a' : Fin n → ℕ, (∀ j : Fin n, ℓ ≤ a' j ∧ a' j < ℓ') ∧
          M.relEval R (Fin.snoc a' b') = true) ∧
      (∀ M ∈ K, ∀ a' : Fin n → ℕ, (∀ j : Fin n, ℓ ≤ a' j ∧ a' j < ℓ') →
        M.relEval P a' = true → ∀ y ≥ ℓ'', M.relEval R (Fin.snoc a' y) = false) := by
  classical
  let _ : L.Structure ℕ := N.toStructure; have hUH := (isRUltrahomogeneous_iff.mp hRUH).1
  obtain ⟨ℓ, hℓgt, hℓsub⟩ := exists_lt_of_compact_iUnion_mono hK
    (fun k ↦ ⋃ b' ∈ Set.Ico ℓs k, {M | M.relEval Q ![b'] = true})
    (fun _ ↦ isOpen_biUnion fun _ _ ↦ (StructureSpace.isClopen_setOf_relEval Q _ true).isOpen)
    (fun _ _ h ↦ Set.biUnion_mono (Set.Ico_subset_Ico_right h) fun _ _ ↦ le_rfl)
    (fun M hM ↦ by
      obtain ⟨g, hgM, hge⟩ := hAvoid M hM
      have hMQ := relEval_of_captures hgM hQ (by
        rw [show (g : ℕ → ℕ) ∘ ![g.symm b] = ![b] from by ext i; simp])
      exact Set.mem_iUnion.mpr ⟨g.symm b + 1, Set.mem_iUnion₂.mpr
        ⟨g.symm b, ⟨hge hb_not, by omega⟩, hMQ⟩⟩) ℓs
  have hfor_b' (b' : Fin ℓ) := exists_lt_of_compact_iUnion_mono
    (hK.inter_right (StructureSpace.isClopen_setOf_relEval Q ![b'.1] true).isClosed)
    (fun k ↦ ⋃ (a' : Fin n → ℕ) (_ : ∀ j, a' j ∈ Set.Ico ℓ k),
      {M | M.relEval R (Fin.snoc a' b'.1) = true})
    (fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      (StructureSpace.isClopen_setOf_relEval R _ true).isOpen)
    (fun _ _ h ↦ Set.iUnion_mono fun _ ↦ Set.iUnion_subset fun ha' ↦
      Set.subset_iUnion_of_subset (fun j ↦ Set.Ico_subset_Ico_right h (ha' j)) le_rfl)
    (fun M ⟨hM, (hMQ : M.relEval Q ![b'.1] = true)⟩ ↦ by
      obtain ⟨g, hgM, hgb⟩ := exists_perm_map_tuple hUH (hKsub hM) hQ hMQ
      have hbad : (⋃ y ∈ (Finset.range ℓ).image (g : ℕ → ℕ),
          {i : ℕ | y ∈ Set.range (aSeq i)}).Finite :=
        (Finset.finite_toSet _).biUnion fun _ _ ↦ Set.Subsingleton.finite fun i hi j hj ↦
          by_contra fun hne ↦ Set.disjoint_left.mp (hpair hne) hi hj
      obtain ⟨i, hi_not⟩ := (Set.infinite_univ.sdiff hbad).nonempty
      let a' : Fin n → ℕ := fun j ↦ g.symm (aSeq i j)
      have ha'_ge : ∀ j, ℓ ≤ a' j := fun j ↦ by_contra fun hlt ↦ hi_not.2 <| Set.mem_iUnion₂.mpr
        ⟨g (a' j), Finset.mem_image.mpr ⟨a' j, Finset.mem_range.mpr (not_le.mp hlt), rfl⟩,
          ⟨j, by simp [a']⟩⟩
      have hcomp : (g : ℕ → ℕ) ∘ Fin.snoc a' b'.1 = Fin.snoc (aSeq i) b := by
        funext j; exact Fin.lastCases (by simpa using congr_fun hgb 0) (fun r ↦ by simp [a']) j
      exact Set.mem_iUnion.mpr ⟨Finset.univ.sup (fun j ↦ a' j + 1), Set.mem_iUnion.mpr
        ⟨a', Set.mem_iUnion.mpr ⟨fun j ↦ ⟨ha'_ge j, lt_of_lt_of_le (Nat.lt_succ_self _)
          (Finset.le_sup (f := fun j ↦ a' j + 1) (Finset.mem_univ j))⟩,
          relEval_of_captures hgM hR (hcomp ▸ (hqft i).symm)⟩⟩⟩) ℓ
  let ℓ' := max (ℓ + 1) (Finset.univ.sup fun b' ↦ (hfor_b' b').choose)
  have hSN_fin : {y : ℕ | N.relEval R (Fin.snoc a y) = true}.Finite := hbacl.subset fun y hy ↦ by
    obtain ⟨g, hg⟩ := (isUltrahomogeneous_iff_sameQFType.mp hUH _ _).mp
      ((capturesQFType_iff.mp hR (Fin.snoc a y)).mp hy)
    refine ⟨g, mem_autFixingSubgroup_iff.mpr ?_,
      by simpa using congr_fun hg (Fin.last n)⟩
    rintro _ ⟨i, rfl⟩; simpa using congr_fun hg i.castSucc
  have hbd_a' (a' : Fin n → Fin ℓ') := fiber_bound_of_isCompact N hUH hKsub hK hP
    (fun y ↦ Fin.snoc (fun j ↦ (a' j).1) y) (fun z ↦ Fin.snoc a z)
    (fun g hg y ↦ by funext j; exact Fin.lastCases (by simp) (by simpa using congr_fun hg) j)
    hSN_fin
  let ℓ'' := max (ℓ' + 1) (Finset.univ.sup fun a' ↦ (hbd_a' a').choose)
  refine ⟨ℓ, ℓ', ℓ'', hℓgt, by omega, by omega, fun M hM ↦ ?_, fun M hM b' hb' hMQ ↦ ?_,
    fun M hM a' ha' hMP y hy ↦ ?_⟩
  · obtain ⟨b', hb', hMb'⟩ := Set.mem_iUnion₂.mp (hℓsub hM); exact ⟨b', hb'.1, hb'.2, hMb'⟩
  · obtain ⟨a', rest⟩ := Set.mem_iUnion.mp ((hfor_b' ⟨b', hb'⟩).choose_spec.2 ⟨hM, hMQ⟩)
    obtain ⟨ha'm, hMR'⟩ := Set.mem_iUnion.mp rest
    have hsup : (hfor_b' ⟨b', hb'⟩).choose ≤ ℓ' := le_trans (Finset.le_sup
      (f := fun x ↦ (hfor_b' x).choose) (Finset.mem_univ (⟨b', hb'⟩ : Fin ℓ))) (le_max_right _ _)
    exact ⟨a', fun j ↦ ⟨(ha'm j).1, lt_of_lt_of_le (ha'm j).2 hsup⟩, hMR'⟩
  · let aFin : Fin n → Fin ℓ' := fun j ↦ ⟨a' j, (ha' j).2⟩
    have hsup : (hbd_a' aFin).choose ≤ ℓ'' := le_trans (Finset.le_sup
      (f := fun x ↦ (hbd_a' x).choose) (Finset.mem_univ aFin)) (le_max_right _ _)
    exact (hbd_a' aFin).choose_spec M hM hMP y (le_trans hsup hy)

/-! ### Cantor Splitting Tree and Lemma 5 -/

private structure TreeNode where
  len : ℕ
  perm : Equiv.Perm (Fin len)

private structure StepOut (L : Language.{u, v}) (K : Set (StructureSpace L ℕ))
    (node : TreeNode) where
  len : ℕ
  lt : node.len < len
  γ₀ : Equiv.Perm (Fin len)
  γ₁ : Equiv.Perm (Fin len)
  ext₀ : ∀ i : Fin node.len, (γ₀ ⟨i.1, lt_trans i.2 lt⟩).1 = (node.perm i).1
  ext₁ : ∀ i : Fin node.len, (γ₁ ⟨i.1, lt_trans i.2 lt⟩).1 = (node.perm i).1
  disj : ∀ g₀ g₁ : Equiv.Perm ℕ, (∀ i : Fin len, g₀ i.1 = (γ₀ i).1) →
    (∀ i : Fin len, g₁ i.1 = (γ₁ i).1) → Disjoint (g₀ • K) (g₁ • K)

private noncomputable def stepNode {L : Language.{u, v}} {K : Set (StructureSpace L ℕ)}
    (out : (node : TreeNode) → StepOut L K node) (node : TreeNode) (b : Bool) : TreeNode :=
  ⟨(out node).len, if b then (out node).γ₁ else (out node).γ₀⟩

private noncomputable def buildTree {L : Language.{u, v}} {K : Set (StructureSpace L ℕ)}
    (out : (node : TreeNode) → StepOut L K node) : (k : ℕ) → (Fin k → Bool) → TreeNode
  | 0, _ => ⟨0, 1⟩
  | k + 1, s => stepNode out (buildTree out k (Fin.init s)) (s (Fin.last k))

private noncomputable def permOfTree (t : ℕ → TreeNode) (hlen : ∀ k : ℕ, k ≤ (t k).len)
    (hmono : Monotone (fun k ↦ (t k).len))
    (hext : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin (t m).len),
      ((t n).perm ⟨i.1, lt_of_lt_of_le i.2 (hmono h)⟩).1 = ((t m).perm i).1) :
    Equiv.Perm ℕ :=
  have hext_inv : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin (t m).len),
      ((t n).perm.symm ⟨i.1, lt_of_lt_of_le i.2 (hmono h)⟩).1 = ((t m).perm.symm i).1 := by
    intro m n h i; let u := (t m).perm.symm i
    have hu : (t n).perm ⟨u.1, lt_of_lt_of_le u.2 (hmono h)⟩ =
        ⟨i.1, lt_of_lt_of_le i.2 (hmono h)⟩ :=
      Fin.ext ((hext h u).trans (congrArg Fin.val ((t m).perm.apply_symm_apply i)))
    exact ((congrArg (Fin.val ∘ (t n).perm.symm) hu).symm).trans (by simp [u])
  have hlt_succ z : z < (t (z + 1)).len := lt_of_lt_of_le (Nat.lt_succ_self z) (hlen _)
  have hinv_aux (f₀ f₁ : ∀ k, Equiv.Perm (Fin (t k).len)) (hinv : ∀ k, (f₀ k).symm = f₁ k)
      (he₀ : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin (t m).len),
        (f₀ n ⟨i.1, lt_of_lt_of_le i.2 (hmono h)⟩).1 = (f₀ m i).1)
      (he₁ : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin (t m).len),
        (f₁ n ⟨i.1, lt_of_lt_of_le i.2 (hmono h)⟩).1 = (f₁ m i).1) (x : ℕ) :
      (f₁ ((f₀ (x + 1) ⟨x, hlt_succ x⟩).1 + 1)
        ⟨(f₀ (x + 1) ⟨x, hlt_succ x⟩).1, hlt_succ _⟩).1 = x := by
    let k := (f₀ (x + 1) ⟨x, hlt_succ x⟩).1; let m := max (x + 1) (k + 1)
    have h1 : f₀ m ⟨x, lt_of_lt_of_le (hlt_succ x) (hmono (le_max_left _ _))⟩ =
        ⟨k, lt_of_lt_of_le (hlt_succ k) (hmono (le_max_right _ _))⟩ :=
      Fin.ext (he₀ (le_max_left _ _) ⟨x, hlt_succ x⟩)
    have h2 := he₁ (le_max_right (x + 1) (k + 1)) ⟨k, hlt_succ k⟩
    rw [← h2, ← h1, ← hinv m, Equiv.symm_apply_apply]
  { toFun := fun x ↦ ((t (x + 1)).perm ⟨x, hlt_succ x⟩).1
    invFun := fun y ↦ ((t (y + 1)).perm.symm ⟨y, hlt_succ y⟩).1
    left_inv :=
      hinv_aux (fun k ↦ (t k).perm) (fun k ↦ (t k).perm.symm) (fun _ ↦ rfl) hext hext_inv
    right_inv :=
      hinv_aux (fun k ↦ (t k).perm.symm) (fun k ↦ (t k).perm) (fun _ ↦ Equiv.symm_symm _)
        hext_inv hext }

private lemma permOfTree_apply (t : ℕ → TreeNode) (hlen : ∀ k : ℕ, k ≤ (t k).len)
    (hmono : Monotone (fun k ↦ (t k).len))
    (hext : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin (t m).len),
      ((t n).perm ⟨i.1, lt_of_lt_of_le i.2 (hmono h)⟩).1 = ((t m).perm i).1)
    {k x : ℕ} (hx : x < (t k).len) : permOfTree t hlen hmono hext x = ((t k).perm ⟨x, hx⟩).1 :=
  (hext (le_max_right k (x + 1)) ⟨x, lt_of_lt_of_le (Nat.lt_succ_self _) (hlen _)⟩).symm.trans
    (hext (le_max_left k (x + 1)) ⟨x, hx⟩)

private lemma cantor_tree_step {L : Language.{u, v}} (N : StructureSpace L ℕ)
    (hHA : @IsHighlyAlgebraic L ℕ N.toStructure)
    (hRUH : @IsRUltrahomogeneous L ℕ N.toStructure)
    {K : Set (StructureSpace L ℕ)} (hKsub : K ⊆ N.isoClass) (hK : IsCompact K)
    (node : TreeNode) : Nonempty (StepOut L K node) := by
  classical
  let _ : L.Structure ℕ := N.toStructure; have hUH := (isRUltrahomogeneous_iff.mp hRUH).1
  obtain ⟨I, hI_cov, hI_cap⟩ :=
    exists_finset_relations_cover_of_isCompact N hRUH hKsub hK node.len
  let cMap (S : L.Relations node.len) : Fin node.len → ℕ :=
    if hS : S ∈ I then (hI_cap S hS).1.choose else fun _ ↦ 0
  obtain ⟨m, c, hc_eq⟩ := exists_tuple_of_finset_biUnion (I := I) cMap
  have hAvoid : ∀ M ∈ K, ∃ g : Equiv.Perm ℕ,
      g • M = N ∧ ∀ {x₀}, x₀ ∉ Set.range c → node.len ≤ g.symm x₀ := fun M hM ↦ by
    obtain ⟨S, hSI, hMS⟩ := hI_cov M hM
    have hcS_rel : N.relEval S (cMap S) = true := by
      simpa [cMap, hSI] using (hI_cap S hSI).1.choose_spec
    have hcS_sub : Set.range (cMap S) ⊆ Set.range c :=
      hc_eq ▸ Set.subset_biUnion_of_mem (u := fun S ↦ Set.range (cMap S)) hSI
    obtain ⟨g, hgM, hgc⟩ := exists_perm_map_tuple hUH (hKsub hM) ((hI_cap S hSI).2 _ hcS_rel) hMS
    refine ⟨g, hgM, fun {x₀} hx₀ ↦ by_contra fun hlt ↦
      hx₀ (hcS_sub ⟨⟨g.symm x₀, not_le.mp hlt⟩, ?_⟩)⟩
    simpa [g.apply_symm_apply] using (congr_fun hgc ⟨g.symm x₀, not_le.mp hlt⟩).symm
  rcases isHighlyAlgebraic_dichotomy hHA c with
      ⟨a₀, b₀, hne, ha₀c, hb₀c, hbacl, haacl⟩ |
      ⟨n, a, b, -, -, hb_not, hbacl, aSeq, hpair, hqft⟩
  · obtain ⟨R, hR⟩ := (isRUltrahomogeneous_iff.mp hRUH).2 ![a₀, b₀]
    obtain ⟨ℓ, Z, hℓgt, hZcard, hZge, hℓa, hZfalse⟩ :=
      case1_bounds_of_isCompact N hRUH hKsub hK hAvoid hne ha₀c hb₀c hbacl haacl hR
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
    have hℓle : ℓ ≤ Z.sup id := le_trans (hZge z₀ hz₀) (Finset.le_sup (f := id) hz₀)
    let ℓ' := Z.sup id + 1; have hlt : node.len < ℓ' := by omega
    have hZsub : ∀ z ∈ Z, ℓ ≤ z ∧ z < ℓ' := fun z hz ↦
      ⟨hZge z hz, lt_of_le_of_lt (Finset.le_sup (f := id) hz) (Nat.lt_succ_self _)⟩
    let hd : ∀ i : Fin ℓ', ¬ ((node.len ≤ i.1 ∧ i.1 < ℓ) ∧ i.1 ∈ Z) := fun i ⟨_, h2⟩ ↦ by
      have := (hZsub i.1 h2).1; omega
    let sw := swapSub hd (swapIcoEquiv (by omega : ℓ ≤ ℓ') Z hZsub hZcard)
    let γ₀ := extendPerm (le_of_lt hlt) node.perm
    refine ⟨⟨ℓ', hlt, γ₀, sw * γ₀, fun i ↦ extendPerm_lt _ _ i,
      swapSub_extendPerm_lt hlt node.perm hd _ (fun _ h ↦ h.1)
        (fun i h ↦ le_trans (le_of_lt hℓgt) (hZsub i.1 h).1), fun g₀ g₁ hg₀ hg₁ ↦ ?_⟩⟩
    rw [Set.disjoint_left]; rintro _ ⟨M₀, hM₀, rfl⟩ ⟨M₁, hM₁, hEq⟩
    let g : Equiv.Perm ℕ := g₁⁻¹ * g₀
    have hgM : g • M₀ = M₁ := by rw [mul_smul, inv_smul_eq_iff]; exact hEq.symm
    obtain ⟨x, y, hx1, hx2, hy1, hy2, hMxy⟩ := hℓa M₀ hM₀
    have hg_in_Z (u : ℕ) (hu1 : node.len ≤ u) (hu2 : u < ℓ) : g u ∈ Z := by
      let w := sw ⟨u, by omega⟩
      have hwZ : w.1 ∈ Z := by
        change (sw ⟨u, by omega⟩).1 ∈ Z
        rw [swapSub_of_p hd _ (⟨hu1, hu2⟩ : node.len ≤ u ∧ u < ℓ)]; exact Subtype.coe_prop _
      rwa [g_eq_of_extend_swap hlt node.perm sw hg₀ hg₁ hu1 (by omega)
        (le_trans (le_of_lt hℓgt) (hZsub w.1 hwZ).1) (hZsub w.1 hwZ).2
        (congrArg Fin.val (sw.left_inv ⟨u, by omega⟩))]
    have hM₁_false := hZfalse M₁ hM₁ (g x) (hg_in_Z x hx1 hx2) (g y) (hg_in_Z y hy1 hy2)
    rw [← hgM, StructureSpace.relEval_smul, show (g.symm : ℕ → ℕ) ∘ ![g x, g y] = ![x, y]
      from by ext i; fin_cases i <;> simp, hMxy] at hM₁_false; cases hM₁_false
  · obtain ⟨P, hP⟩ := (isRUltrahomogeneous_iff.mp hRUH).2 a
    obtain ⟨Q, hQ⟩ := (isRUltrahomogeneous_iff.mp hRUH).2 ![b]
    obtain ⟨R, hR⟩ := (isRUltrahomogeneous_iff.mp hRUH).2 (Fin.snoc a b)
    obtain ⟨ℓ, ℓ', ℓ'', hℓgt, hℓ'gt, hℓ''gt, ha_p, hb_p, hc_p⟩ :=
      case2_bounds_of_isCompact N hRUH hKsub hK hAvoid a b hb_not hbacl aSeq hpair hqft hP hQ hR
    let ℓ_next := ℓ'' + ℓ; have hlt : node.len < ℓ_next := by omega
    have hd : ∀ i : Fin ℓ_next, ¬ ((node.len ≤ i.1 ∧ i.1 < ℓ) ∧
        (node.len + ℓ'' ≤ i.1 ∧ i.1 < ℓ + ℓ'')) := fun i ⟨h1, h2⟩ ↦ by omega
    let sw := swapSub hd shiftSubEquiv; let γ₀ := extendPerm (le_of_lt hlt) node.perm
    refine ⟨⟨ℓ_next, hlt, γ₀, sw * γ₀, fun i ↦ extendPerm_lt _ _ i,
      swapSub_extendPerm_lt hlt node.perm hd _ (fun _ h ↦ h.1) (fun _ h ↦ by omega),
      fun g₀ g₁ hg₀ hg₁ ↦ ?_⟩⟩
    rw [Set.disjoint_left]; rintro _ ⟨M₀, hM₀, rfl⟩ ⟨M₁, hM₁, hEq⟩
    let g : Equiv.Perm ℕ := g₁⁻¹ * g₀
    have hgM : g • M₀ = M₁ := by rw [mul_smul, inv_smul_eq_iff]; exact hEq.symm
    obtain ⟨b', hb'1, hb'2, hMQ⟩ := ha_p M₀ hM₀
    obtain ⟨a', ha', hMR⟩ := hb_p M₀ hM₀ b' hb'2 hMQ
    have hg_fix x (hx1 : ℓ ≤ x) (hx2 : x < ℓ'') : g x = x :=
      g_eq_of_extend_swap hlt node.perm sw hg₀ hg₁ (le_trans (le_of_lt hℓgt) hx1) (by omega)
        (le_trans (le_of_lt hℓgt) hx1) (by omega) (congrArg Fin.val <|
          swapSub_of_not hd _ (by dsimp; omega) (by dsimp; omega))
    have hg_b' : g b' = b' + ℓ'' := g_eq_of_extend_swap hlt node.perm sw hg₀ hg₁ hb'1 (by omega)
      (by omega) (show b' + ℓ'' < ℓ_next by omega) <| by
        rw [swapSub_of_q hd _ (show node.len + ℓ'' ≤ b' + ℓ'' ∧ b' + ℓ'' < ℓ + ℓ'' by omega)]
        dsimp [shiftSubEquiv]; omega
    have hga' : (g.symm : ℕ → ℕ) ∘ a' = a' := funext fun j ↦
      g.symm_apply_eq.mpr (hg_fix (a' j) (ha' j).1 (lt_trans (ha' j).2 hℓ''gt)).symm
    have hMP₁ : M₁.relEval P a' = true := by
      obtain ⟨g₀, hg₀⟩ :=
        MulAction.mem_orbit_iff.mp (StructureSpace.isoClass_eq_orbit N ▸ hKsub hM₀)
      have hNR : N.relEval R ((g₀⁻¹ : Equiv.Perm ℕ) ∘ Fin.snoc a' b') = true := by
        simpa [← hg₀, StructureSpace.relEval_smul] using hMR
      rw [← hgM, StructureSpace.relEval_smul, hga']
      refine relEval_of_captures (g := g₀⁻¹) (inv_smul_eq_iff.mpr hg₀.symm) hP fun φ hφ ↦ ?_
      simpa [Formula.realize_relabel, Function.comp_def] using
        (capturesQFType_iff.mp hR _).mp hNR (Formula.relabel Fin.castSucc φ)
          (hφ.relabel (Sum.inl ∘ Fin.castSucc))
    have hcomp : (g.symm : ℕ → ℕ) ∘ Fin.snoc a' (g b') = Fin.snoc a' b' := by
      funext j; exact Fin.lastCases (by simp) (fun r ↦ by simpa using congr_fun hga' r) j
    have hM₁_false := hc_p M₁ hM₁ a' ha' hMP₁ (g b') (by omega)
    rw [← hgM, StructureSpace.relEval_smul, hcomp, hMR] at hM₁_false; cases hM₁_false

/-- **Lemma 5**: for any highly algebraic, $R$-ultrahomogeneous structure
`N : StructureSpace L ℕ` and any compact subset `K ⊆ N.isoClass`, there exists a Cantor family
`g : (ℕ → Bool) → Equiv.Perm ℕ` such that `g α • K` and `g β • K` are disjoint whenever
`α ≠ β`. -/
theorem exists_cantor_disjoint_translates_of_isCompact
    {L : Language.{u, v}} (N : StructureSpace L ℕ)
    (hHA : @IsHighlyAlgebraic L ℕ N.toStructure)
    (hRUH : @IsRUltrahomogeneous L ℕ N.toStructure)
    {K : Set (StructureSpace L ℕ)} (hKsub : K ⊆ N.isoClass) (hK : IsCompact K) :
    ∃ g : (ℕ → Bool) → Equiv.Perm ℕ, ∀ α β : ℕ → Bool, α ≠ β → Disjoint (g α • K) (g β • K) := by
  classical
  let out (node : TreeNode) : StepOut L K node :=
    Classical.choice (cantor_tree_step N hHA hRUH hKsub hK node)
  let pref (α : ℕ → Bool) (k : ℕ) : Fin k → Bool := fun i ↦ α i.1
  have hpref_init (α : ℕ → Bool) (k : ℕ) : Fin.init (pref α (k + 1)) = pref α k := by ext i; rfl
  let tree := buildTree out
  have hlt k s : (tree k (Fin.init s)).len < (tree (k + 1) s).len := (out _).lt
  have hstep_ext k s (i : Fin (tree k (Fin.init s)).len) :
      ((tree (k + 1) s).perm ⟨i.1, lt_trans i.2 (hlt k s)⟩).1 =
        ((tree k (Fin.init s)).perm i).1 := by
    cases hs : s (Fin.last k) <;> dsimp only [tree, buildTree, stepNode] <;> rw [hs]
    · exact (out _).ext₀ i
    · exact (out _).ext₁ i
  have hlen (α : ℕ → Bool) (k : ℕ) : k ≤ (tree k (pref α k)).len := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => have hk := hlt k (pref α (k + 1)); rw [hpref_init] at hk; omega
  have hmono (α : ℕ → Bool) : Monotone (fun k ↦ (tree k (pref α k)).len) :=
    monotone_nat_of_le_succ fun n ↦ le_of_lt (by simpa [hpref_init] using hlt n (pref α (n + 1)))
  have hext (α : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) (i : Fin (tree m (pref α m)).len) :
      ((tree n (pref α n)).perm ⟨i.1, lt_of_lt_of_le i.2 (hmono α hmn)⟩).1 =
        ((tree m (pref α m)).perm i).1 := by
    induction n with
    | zero => obtain rfl := Nat.le_zero.mp hmn; rfl
    | succ n ih =>
      rcases Nat.le_succ_iff.mp hmn with hmn' | rfl
      · simpa [hpref_init] using (hstep_ext n (pref α (n + 1))
          ⟨i.1, lt_of_lt_of_le i.2 (hmono α hmn')⟩).trans (ih hmn')
      · rfl
  let g (α : ℕ → Bool) : Equiv.Perm ℕ :=
    permOfTree (fun k ↦ tree k (pref α k)) (hlen α) (hmono α) (hext α)
  refine ⟨g, fun α β hne ↦ ?_⟩
  have hdiff : ∃ k : ℕ, α k ≠ β k := Function.ne_iff.mp hne
  let k := Nat.find hdiff
  have hk_pref : pref α k = pref β k := by ext i; exact not_not.mp (Nat.find_min hdiff i.2)
  let root := tree k (pref α k)
  have hperm_val {a b : TreeNode} (h : a = b) (j : ℕ) (hj : j < a.len) :
      (a.perm ⟨j, hj⟩).1 = (b.perm ⟨j, h ▸ hj⟩).1 := by subst h; rfl
  have h_apply (γ : ℕ → Bool) (hγ : pref γ k = pref α k) (i : Fin (out root).len) :
      g γ i.1 = ((if γ k then (out root).γ₁ else (out root).γ₀) i).1 := by
    have htree_eq : tree (k + 1) (pref γ (k + 1)) = stepNode out root (γ k) := by
      change stepNode out (tree k (Fin.init (pref γ (k + 1)))) (γ k) = _; rw [hpref_init, hγ]
    have hxi : i.1 < (tree (k + 1) (pref γ (k + 1))).len := htree_eq ▸ i.2
    rw [permOfTree_apply _ (hlen γ) (hmono γ) (hext γ) hxi, hperm_val htree_eq]; rfl
  cases hαk : α k <;> cases hβk : β k
  · exact absurd (hαk.trans hβk.symm) (Nat.find_spec hdiff)
  · exact (out root).disj (g α) (g β) (fun i ↦ by simpa [hαk] using h_apply α rfl i)
      (fun i ↦ by simpa [hβk] using h_apply β hk_pref.symm i)
  · exact ((out root).disj (g β) (g α) (fun i ↦ by simpa [hβk] using h_apply β hk_pref.symm i)
      (fun i ↦ by simpa [hαk] using h_apply α rfl i)).symm
  · exact absurd (hαk.trans hβk.symm) (Nat.find_spec hdiff)

/-! ### Forward Direction of Theorem 1 -/

private lemma not_countable_seq_bool : ¬ Countable (ℕ → Bool) := by
  intro _; obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun n ↦ !(f n n)); have := congrFun hn n; simp at this

/-- **Theorem 1 ($\Rightarrow$ direction, `main.tex:183-187`)**: no highly algebraic structure
on `ℕ` is quasi-random in a countable language `L`. -/
theorem not_isHighlyAlgebraic_of_isQuasiRandom {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    {N : StructureSpace L ℕ} (hqr : IsQuasiRandom N) :
    ¬ @IsHighlyAlgebraic L ℕ N.toStructure := by
  intro hHA; obtain ⟨μ, hprob, hqi, hfull⟩ := isQuasiRandom_iff.mp hqr
  let S' := N.orbitCompletion; let L' := @orbitLanguage L ℕ N.toStructure
  have _ : ∀ n, Countable (L'.Functions n) := fun n ↦ inferInstanceAs (Countable (L.Functions n))
  have _ : ∀ n, Countable (L'.Relations n) :=
    @countable_orbitLanguage_relations L ℕ N.toStructure _ _
  have hemb : MeasurableEmbedding (Subtype.val : N.isoClass → StructureSpace L ℕ) :=
    MeasurableEmbedding.subtype_coe (StructureSpace.measurableSet_isoClass N)
  let μN : Measure N.isoClass := μ.comap Subtype.val
  have hμN_univ : μN Set.univ = 1 := by
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe, hfull]
  have _ : IsProbabilityMeasure μN := ⟨hμN_univ⟩
  have _ : IsSMulQuasiInvariant (Equiv.Perm ℕ) N.isoClass μN := ⟨fun c s _ hs0 ↦ by
    rw [hemb.comap_apply] at hs0 ⊢
    rw [show Subtype.val '' ((c • ·) ⁻¹' s) = (c • ·) ⁻¹' (Subtype.val '' s) from by
      ext x; refine ⟨fun ⟨T, hT, hTx⟩ ↦ ⟨c • T, hT, hTx ▸ rfl⟩, fun ⟨T, hT, hTx⟩ ↦
        ⟨c⁻¹ • T, by simpa [Set.mem_preimage] using hT, by simp [hTx]⟩⟩]
    exact IsSMulQuasiInvariant.measure_preimage_smul_null c hs0⟩
  let Φ := (StructureSpace.orbitReductIsoClassMeasurableEquiv N).symm
  let μX : Measure S'.isoClass := μN.map Φ
  have hμX_univ : μX Set.univ = 1 := by
    rw [Measure.map_apply Φ.measurable MeasurableSet.univ, Set.preimage_univ, hμN_univ]
  have _ : IsProbabilityMeasure μX := ⟨hμX_univ⟩
  have _ : IsSMulQuasiInvariant (Equiv.Perm ℕ) S'.isoClass μX :=
    IsSMulQuasiInvariant.map_measurableEquiv Φ
      (StructureSpace.orbitReductIsoClassMeasurableEquiv_symm_smul N)
  have _ : PolishSpace S'.isoClass := StructureSpace.instPolishSpaceIsoClassOrbitCompletion N
  have _ : BorelSpace S'.isoClass := Subtype.borelSpace _
  have _ : μX.InnerRegular :=
    MeasureTheory.instInnerRegularOfIsCompletelyPseudoMetrizableSpace μX
  obtain ⟨K₀, hK₀_comp, hK₀_ne⟩ := (Measure.InnerRegular.exists_isCompact_not_null (μ := μX)).mpr
    (fun h0 ↦ by simp [h0] at hμX_univ)
  obtain ⟨g, hg⟩ := exists_cantor_disjoint_translates_of_isCompact S'
    ((isHighlyAlgebraic_orbitCompletion_iff N).mpr hHA)
    (StructureSpace.isRUltrahomogeneous_orbitCompletion N)
    (Subtype.coe_image_subset _ K₀) (hK₀_comp.image continuous_subtype_val)
  have hdisj_K₀ : ∀ α β : ℕ → Bool, α ≠ β → Disjoint (g α • K₀) (g β • K₀) := fun α β hne ↦
    Set.disjoint_left.mpr fun _ ⟨T₀, hT₀, hE₀⟩ ⟨T₁, hT₁, hE₁⟩ ↦ Set.disjoint_left.mp (hg α β hne)
      ⟨T₀.1, ⟨T₀, hT₀, rfl⟩, rfl⟩
      ⟨T₁.1, ⟨T₁, hT₁, rfl⟩, congrArg Subtype.val (hE₁.trans hE₀.symm)⟩
  have hpos : ∀ α : ℕ → Bool, 0 < μX (g α • K₀) := fun α ↦ pos_iff_ne_zero.mpr fun h0 ↦
    hK₀_ne ((IsSMulQuasiInvariant.measure_smul_eq_zero_iff μX (g α) K₀).mp h0)
  let A : ℕ → Set (ℕ → Bool) := fun m ↦ {α | ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ < μX (g α • K₀)}
  have hcovA : (⋃ m : ℕ, A m) = Set.univ := Set.eq_univ_iff_forall.mpr fun α ↦ by
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (hpos α).ne'
    cases n with | zero => exact absurd hn (by simp) | succ m => exact Set.mem_iUnion.mpr ⟨m, hn⟩
  obtain ⟨m, hm_inf⟩ : ∃ m : ℕ, (A m).Infinite := by_contra fun hall ↦
    not_countable_seq_bool (Set.countable_univ_iff.mp (hcovA ▸ Set.countable_iUnion fun m ↦
      (not_not.mp (not_exists.mp hall m)).countable))
  obtain ⟨s, hs_sub, hs_card⟩ := hm_inf.exists_subset_card_eq (m + 2)
  have hsum_le : ((m + 2 : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 := calc
    ((m + 2 : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ = ∑ _α ∈ s, ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      simp [hs_card]
    _ ≤ ∑ α ∈ s, μX (g α • K₀) := Finset.sum_le_sum fun α hα ↦ (hs_sub hα).le
    _ = μX (⋃ α ∈ s, g α • K₀) := (measure_biUnion_finset (fun α _ β _ hne ↦ hdisj_K₀ α β hne)
      fun α _ ↦ by rw [← Set.preimage_smul_inv]
                   exact (measurable_const_smul (g α)⁻¹) hK₀_comp.isClosed.measurableSet).symm
    _ ≤ 1 := hμX_univ ▸ measure_mono (Set.subset_univ _)
  have hmul := mul_le_mul_left hsum_le ((m + 1 : ℕ) : ℝ≥0∞)
  rw [mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.natCast_ne_top _), mul_one, one_mul] at hmul
  have hnat : m + 2 ≤ m + 1 := Nat.cast_le.mp hmul; omega

/-- **Theorem 1 ($\Rightarrow$ direction on arbitrary countably infinite structures)**: if `M` is
countably infinite and `IsCountablyQuasiRandom L M`, then `M` is not highly algebraic. -/
theorem not_isHighlyAlgebraic_of_isCountablyQuasiRandom {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    {M : Type w} [L.Structure M] (hqr : IsCountablyQuasiRandom L M) :
    ¬ IsHighlyAlgebraic L M := by
  intro hHA; obtain ⟨e, he⟩ := (isCountablyQuasiRandom_def L M ▸ hqr)
  refine not_isHighlyAlgebraic_of_isQuasiRandom he ?_
  rw [StructureSpace.toStructure_mapEquiv, StructureSpace.toStructure_ofStructure]
  let _ : L.Structure ℕ := @Equiv.inducedStructure L M ℕ ‹L.Structure M› e
  exact (isHighlyAlgebraic_iff_of_equiv (@Equiv.inducedStructureEquiv L M ℕ _ e)).mp hHA

/-- **Theorem 1 ($\Rightarrow$ direction on arbitrary countably infinite carriers `V`)**: if
`V` is countably infinite with the discrete σ-algebra and `N : StructureSpace L V` is
quasi-random, then `N.toStructure` is not highly algebraic. -/
theorem not_isHighlyAlgebraic_of_isQuasiRandom_carrier {L : Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    {V : Type w} [Countable V] [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {N : StructureSpace L V} (hqr : IsQuasiRandom N) :
    ¬ @IsHighlyAlgebraic L V N.toStructure := by
  let _ : L.Structure V := N.toStructure
  obtain ⟨e⟩ := Function.Embedding.antisymm
    ⟨_, (Countable.exists_injective_nat V).choose_spec⟩ (Infinite.natEmbedding V)
  exact not_isHighlyAlgebraic_of_isCountablyQuasiRandom
    ((isCountablyQuasiRandom_iff_of_equiv e).mpr
      (by simpa using (isQuasiRandom_mapEquiv_iff e N).mpr hqr))

end Papers.arxiv_2408_07454
